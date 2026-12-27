import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 936839987864404006) (lf 57349)) (node (lf 1335331) (lf 7895981166252251250712) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 138004548091912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933))) (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 936857580050448454) (lf 7305658333200028598407)) (node (lf 11068262641749675245580) (lf 9371756723147742019612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99135164195684672269221896) (lf 10403102742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 202317119488048) (lf 8781587005880947834894) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 11879440521) (lf 98960543219752) (lf 11879440521) (lf 11879440521)) (node (lf 11289920812058490978322) (lf 963864884028997672) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 12544182333624451366932) (lf 1071946881670430756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445881521099197104318) (lf 107763145932836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879239) (lf 963875879145463872) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 8265042160611307880494) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 108862053744710) (lf 6510338135) (lf 6510338135)) (node (lf 3506477) (lf 2097240) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3309943) (lf 8560172052492199690288) (lf 1335435)) (node (lf 125905692565637) (lf 7896107267041817853976) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 891797947766325260) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 9002839845076273135624) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 864776894858919964) (lf 17181802584) (lf 900803497552822404)) (node (lf 130304812884109) (lf 783713199668396062) (lf 130304812884109) (lf 130304812884109)) (node (lf 876619) (lf 1098963531296833558) (lf 876619) (lf 876619)) (node (lf 134705544077493) (lf 15838904340) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161191059) (lf 864785690951942188) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 900825483422728232) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 15839051814) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846103) (lf 963886874261880867) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 7896161325630509187124) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1098992668690514000) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 1153049059767681072) (lf 9463472261)) (node (lf 26940786663461) (lf 7895918118056491204636) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736542807803314182) (lf 828747553117241358) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241481) (lf 129751499603976) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049483) (lf 1144021518205829148) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221931) (lf 6641611579735509680158) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681671) (lf 16845946950) (lf 16040681671) (lf 16040681671)) (node (lf 16577781975) (lf 90170020102166) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 900815587818102830) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606359) (lf 7895990184446622285868) (lf 12416606359) (lf 12416606359)) (node (lf 48934106505241) (lf 1071953478740197424) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 108863999754296) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 1144037459110920259) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074909) (lf 7896161336625625464904) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1099009161364930670) (lf 942183) (lf 942183)) (node (lf 3375437) (lf 9002839860469435924516) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 810731500307120152) (lf 140753327554616) (lf 1543626759)) (node (lf 31339370061833) (lf 7822194192156302082076) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874311) (lf 1130494775867523092) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735147) (lf 129751768039436) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671480967) (lf 954852741804097566) (lf 10671480967) (lf 10671480967)) (node (lf 26941189365801) (lf 8265006123018195828766) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712329) (lf 2097307) (lf 1712329) (lf 1712329)) (node (lf 2056427) (lf 6789194535126662774806) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 963869287243235380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974287171734) (lf 8265096202707324796972) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810587) (lf 891820488761327684) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 114362497499206) (lf 3440927) (lf 3440927))) (node (node (lf 990895282651873428) (lf 7084261376612771282968) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 1130493675550572552) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283)) (node (lf 3293529) (lf 6789194543922755797030) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 1044926379995103270) (lf 155659)) (node (lf 417827) (lf 7084333434206809341976) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 1130537656016338952) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 1062940780651659272) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143286557491204) (lf 89620666974236) (lf 129755660353606) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 8265006121918684200988) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 747682760361295894) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224480056519836713138) (lf 1107963581578280974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026907785) (lf 116559171977256) (lf 14026907785) (lf 14026907785)) (node (lf 1466515) (lf 864786790262095912) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 140748495478820) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358772929) (lf 127554355527716) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 8265105211006091182126) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 1071965573368102982) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 17181769832) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1062958375522320432) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 8265096191712208519192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 1044920335097200652) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 882780299661443080) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 954849988058611742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5033730061) (lf 16845668388) (lf 5033730061) (lf 5033730061)) (node (lf 1684411689229664342) (lf 6125057704176870785044) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 15944596496403) (lf 954857684640227372) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 954873077803057192) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 140748629696550) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 17181229094) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 1008922875703066708) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466523) (lf 9371909858729212428340) (lf 1466523) (lf 1466523)) (node (lf 193520556818512) (lf 15838412827) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195205) (lf 9002758795676143108132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 734172511369134104) (lf 1153056756349190192) (lf 10000375941)) (node (lf 31339370061863) (lf 783712100156768284) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 85221681332238) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 140753327161352) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458762415) (lf 7895990176750040891422) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065159878) (lf 2056280) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17249001657) (lf 114359276273686) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525703317) (lf 1008901984982138926) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577405095) (lf 7822230229749414133804) (lf 16577405095) (lf 16577405095)) (node (lf 53332287234073) (lf 882806692436803640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 15839199288) (lf 3277079) (lf 3277079))) (node (node (lf 1286299) (lf 6346382606463792283672) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 9371954905720602493000) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 5534689829625983565832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490125) (lf 8560172045895129923620) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 900803493190197272) (lf 1062958376864497732) (lf 4764917767)) (node (lf 1400875) (lf 6641611578635998052380) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1130504671472320532) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 135249460641806) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302671) (lf 963857187447791646) (lf 1302671) (lf 1302671)) (node (lf 3288719401) (lf 9371846796239801221150) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 792723704772952100) (lf 14430150867) (lf 14430150867)) (node (lf 3113020) (lf 1153018271696814102) (lf 3113020) (lf 3113020))) (node (node (lf 47830836371475) (lf 1008905279020490804) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 9371954890327439704108) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 107762542116932) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 135253218738246) (lf 3195173) (lf 3195173))) (node (node (lf 34636696838159) (lf 8264852997332330070040) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575599) (lf 1130500272620437512) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 15838806024) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 1062946280223146022) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 140753327407142) (lf 1138821)) (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545776) (lf 698139315498287116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986815079) (lf 8560081958509419560968) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083657170948) (lf 774704902311346204) (lf 129756331442256) (lf 9740205152083657170948)) (node (lf 103915728511141) (lf 8265042150715703230492) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 1130511268676403222) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 114358739894408) (lf 123156241842216) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339638579237) (lf 1008901980485435432) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 1130504672680280102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 954873077803057219) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 7822284277342989189172) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (node (lf 3211577) (lf 2097388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 8560226095687728234544) (lf 2483101701)) (node (lf 10847144907794660253730) (lf 9371954879332323426328) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 117111478853765) (lf 1107970729880502284) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 963859940924637212) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 6420241643651337650206) (lf 26941189349415) (lf 26941189349415)) (node (lf 182524299526156) (lf 16845766704) (lf 182524299526156) (lf 182524299526156)) (node (lf 2023667) (lf 6789149498030877360148) (lf 2023667) (lf 2023667))) (node (node (lf 46732801155093) (lf 1008900880973979692) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1008922871206674472) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1130511270421233712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227913) (lf 11811881008) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462613) (lf 1144030862041055299) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 134150821412952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 792723700276658212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 878288798956634136) (lf 8560226100085774745656) (lf 13221666949)) (node (lf 57728185999399) (lf 954848888546983964) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 1130534357884059662) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 15838838796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 810734798842003486) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 7379508364282998194206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065127054) (lf 2056428) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443580601) (lf 130851950936086) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516339626117) (lf 1144021519413788718) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577355927) (lf 7822284272944942678060) (lf 16577355927) (lf 16577355927)) (node (lf 778323) (lf 1130517868027969592) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 7822122132363240767512) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371954913417183887446) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 6789077433839769534472) (lf 1876163) (lf 1876163)) (node (lf 3424597) (lf 1044925280483475492) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 954870333587488792) (lf 1062963874422718532) (lf 11208302727)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 85222083985428) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944145) (lf 7674593210272011567118) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745222795) (lf 1144003926154002462) (lf 11745222795) (lf 11745222795)) (node (lf 4362477613) (lf 8265105202209998159902) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 882787996242837526) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777031044682629126) (lf 1144021519816441908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 8264952088618760306734) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1071964473856475204) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 15839395920) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399822) (lf 864774695634141208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564831) (lf 1130511267736879112) (lf 1564831) (lf 1564831)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549)) (node (lf 3375457) (lf 8560118003799113007142) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1062950678940811312) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 7822284261949826400280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620096901296) (lf 747682759690207244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 7674674271766769500168) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778629) (lf 878297595318222876) (lf 140753327751248) (lf 10268778629)) (node (lf 130304812916909) (lf 9371900838335818137628) (lf 130304812916909) (lf 130304812916909)) (node (lf 936859236700815496) (lf 137998776336406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 134706483601589) (lf 107762072190996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114361021595784) (lf 139646432993320) (lf 114361021595784) (lf 114361021595784)) (node (lf 64325255864357) (lf 954862082686615592) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 91269867700262) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 1008916274136809539) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1044949473161969744) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 17181868148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 129754183958576) (lf 4630618117)) (node (lf 11745419399) (lf 6641539521041959993372) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 10403037198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 1153030365385375752) (lf 7047274569) (lf 7047274569))) (node (node (lf 3020136461) (lf 1008892084880957468) (lf 3020136461) (lf 3020136461)) (node (lf 61026049777679) (lf 7822194193255813709854) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730823) (lf 13154607172) (lf 16040730823) (lf 16040730823)) (node (lf 16577781975) (lf 129752304910356) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 864786796906020910) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 6641611587432091074604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 96767425839152) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 134152230699056) (lf 3195149) (lf 3195149))) (node (node (lf 84122707067016) (lf 1144031964036055126) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 9371900858127027437632) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668560) (lf 1071984265065775208) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293511) (lf 7231952429390097743908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 774702703288090648) (lf 140749837107256) (lf 1006706695)) (node (lf 57727649128485) (lf 6420241642551826022428) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 16845537300) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906717868) (lf 882782498684698636) (lf 15906717868) (lf 15906717868))) (node (node (lf 1215997190170861574) (lf 878307491057238046) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8781505959783715651726) (lf 9371756724247253647390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663625) (lf 16846323828) (lf 663625) (lf 663625)) (node (lf 135256306679992) (lf 6493992586751244533782) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822122132367603810436) (lf 878307492533633076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855785096216887446) (lf 7822320301741961707564) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827037) (lf 138004548485176) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 15839297604) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 711652306692849688) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 698140414741495816) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 90169080578056) (lf 1892547) (lf 1892547)) (node (lf 3424599) (lf 1153049058962374692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 140750642413636) (lf 13355835527)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 1098963531162615828) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522337872) (lf 828740402667782158) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 11745353871) (lf 107213926793256) (lf 11745353871) (lf 11745353871)) (node (lf 12953460911) (lf 810742494416699432) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 90170356072484) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887615) (lf 140753327276054) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421443301511) (lf 954868685058244672) (lf 87421443301511) (lf 87421443301511)) (node (lf 1581241) (lf 7896071250339426730030) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 1107993270875504708) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 15570108504) (lf 3326247) (lf 3326247))) (node (node (lf 999886538786652302) (lf 1143997876691861528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1130517864806744072) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1062939681140015112) (lf 16443580645) (lf 16443580645)) (node (lf 3490145) (lf 882796792335859750) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 8560226090190170095654) (lf 90117)) (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 1071941932593037320) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 7231871349203642138632) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 734173611149213724) (lf 8560226107782356140102) (lf 1122313)) (node (lf 11068316686594672508940) (lf 7379562406379015110684) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912455614661) (lf 16845553686) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986913395) (lf 9002947934765865107470) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924169) (lf 105564055535656) (lf 14026924169) (lf 14026924169)) (node (lf 1482931) (lf 1008900880973791272) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623764) (lf 1130534359360454692) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9408965512754617893054) (lf 108862657576996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 7896161322331974303790) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 138001997561926) (lf 8523620447) (lf 8523620447)) (node (lf 3359023) (lf 15839592552) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1062957276010676272) (lf 1597579)) (node (lf 810742502000967812) (lf 8265042148516679974936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 1130512367516958732) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1153022668803866632) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 878307490923020316) (lf 1071986469256413288) (lf 1138699)) (node (lf 6936768500368374268044) (lf 810734797835272222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 1107970730551590934) (lf 1925323) (lf 1925323)) (node (lf 1103514964915290292) (lf 134150351650836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 963875879145439272) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1098969578946330662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 130853024677926) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 963886879429279828) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 8265096207105371308084) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 1130537660848177232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 747687704002871332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 1071986465498316848) (lf 10000343173)) (node (lf 31338833174565) (lf 8264852999531353325596) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 882790748645785614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 140746615881736) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537246853) (lf 89620801191966) (lf 10537246853) (lf 10537246853)) (node (lf 105015240155303) (lf 7084333437505344225310) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 13959913552) (lf 13624729743) (lf 13624729743)) (node (lf 17249001717) (lf 96767089967126) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283283) (lf 900827139535339566) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308711) (lf 8264925065921484406828) (lf 12819308711) (lf 12819308711)) (node (lf 53332287332425) (lf 1130537658700693552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 114361557975096) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 8265096218100487585864) (lf 499765) (lf 499765)) (node (lf 843843) (lf 1108016360619688046) (lf 843843) (lf 843843)) (node (lf 3391821) (lf 1153022670682914852) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 864780748853870616) (lf 1153052358839484472) (lf 2617368583)) (node (lf 57728186064937) (lf 7895981168451274506268) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453641) (lf 792718756500865044) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 140753327194124) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222791) (lf 954849988058832926) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622125) (lf 9371810767442782191646) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843409) (lf 2097403) (lf 1843409) (lf 1843409)) (node (lf 3113076) (lf 7305703369191469744150) (lf 3113076) (lf 3113076))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 9371900847131911159852) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827027) (lf 1130512371275055172) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 13288276038) (lf 3490079) (lf 3490079))) (node (node (lf 990895282651873420) (lf 7379409281792660979736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 747682759421771784) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 108860778528776) (lf 1990851) (lf 1990851)) (node (lf 3359067) (lf 7674638259462424887334) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 129753512869926) (lf 548883)) (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 141300197728433) (lf 1107970729612066824) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 9002758780282980319240) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205152082650513412) (lf 85766403588124) (lf 140750776631366) (lf 9740205152082650513412)) (node (lf 130304007577771) (lf 9371810766343270563868) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 792718756635082774) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 82473304375316) (lf 2007157) (lf 2007157))) (node (node (lf 14027202701) (lf 116561319460904) (lf 14027202701) (lf 14027202701)) (node (lf 1990835) (lf 900815587817930792) (lf 1990835) (lf 1990835)) (node (lf 134704470204565) (lf 792724804284579878) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248821441) (lf 15839035428) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 9371909855430677545006) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 1098987171132375110) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 15973843054) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3375485) (lf 9076689893756261417008) (lf 1089541)) (node (lf 8412526040113556504708) (lf 9371900836136794882072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 138004548124684) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 954848888547205148) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 963857187447570462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436383245) (lf 11141341222) (lf 5436383245) (lf 5436383245)) (node (lf 1684415537855905878) (lf 6493992585651732906004) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 29139004465171) (lf 963864884028997667) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 963880277192015912) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 828759098861748272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3547567) (lf 101166881374256) (lf 3547567) (lf 3547567))) (node (node (lf 10330428896601853558792) (lf 1008922871206674499) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056371) (lf 9371954894725486215220) (lf 2056371) (lf 2056371)) (node (lf 193520556769360) (lf 16846258264) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260741) (lf 1153012775078117412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 702645109250031640) (lf 1062957276547547192) (lf 11074117765)) (node (lf 26940786663433) (lf 810733698323644444) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 137998239465486) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 6051207673089068548108) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 783713201077731358) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971431) (lf 8264925058224903012382) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480043151502) (lf 15570526312) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577798329) (lf 10067050518) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516071190661) (lf 1008901980485607470) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577405079) (lf 7896017206044386557996) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438565960) (lf 1130511270958104632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326231) (lf 134152767569976) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 6420169582758764707864) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 8265105231896812109908) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (node (lf 3539277) (lf 1062957275205369892) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4765048839) (lf 900827138058944536) (lf 1153030369411907652) (lf 4765048839)) (node (lf 3154485291) (lf 7084333436405832597532) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 882790749048438804) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718439) (lf 17181032462) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433743) (lf 963877533244899358) (lf 1433743) (lf 1433743)) (node (lf 4362477615) (lf 7896161313535881281566) (lf 4362477615) (lf 4362477615)) (node (lf 16309199059) (lf 1130500274499485732) (lf 16309199059) (lf 16309199059)) (node (lf 25502318652) (lf 7674674279463350894614) (lf 25502318652) (lf 25502318652))) (node (node (lf 47830836371463) (lf 1008913530995081268) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638497305) (lf 7084360467899201519662) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 138001863344196) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 17181491270) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850382935736334) (lf 9371657641756916432920) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 828747552714588168) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 135249057988616) (lf 7852597349) (lf 7852597349)) (node (lf 3490139) (lf 1153018272770555942) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7305739412282139934768) (lf 1204357)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 698140415009931276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1062946278209880072) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 878296495806578716) (lf 1062977069367754832) (lf 10268778631)) (node (lf 97318390243469) (lf 9371846795140289593372) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 891797948437413910) (lf 128106595131529) (lf 128106595131529)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489046913160) (lf 123151745310760) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 64325255864371) (lf 1144009971319816232) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098995421161226388) (lf 882796796832153638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 954873085252239432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 7896071253637961613364) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 140750777180230) (lf 15101321375) (lf 15101321375)) (node (lf 3277113) (lf 135255903092846) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 1062963873080541232) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 711654505716105244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 140747891376140) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 891787498916200456) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888517) (lf 963856087936163868) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189316623) (lf 6641602572536254922782) (lf 26941189316623) (lf 26941189316623)) (node (lf 182523896823820) (lf 12349300792) (lf 182523896823820) (lf 182523896823820)) (node (lf 17114783975) (lf 9002758786880050085908) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465157) (lf 1008913530458210348) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 1008923970718318632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 891809493645049904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260681) (lf 127555160834096) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 1144030866671910996) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 9371846814931498893376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 138005084799064) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 8560081973902582349860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 89620398538776) (lf 1062963873617412152) (lf 13221798021)) (node (lf 57727112241161) (lf 963856087935942684) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1098963530759962638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906717924) (lf 135249326424076) (lf 15906717924) (lf 15906717924))) (node (node (lf 1215988393071165446) (lf 878300893987373086) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7010555477762724118670) (lf 7822230222052832739358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 15973179502) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248886969) (lf 135249997512726) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670533) (lf 864790088797028387) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 7896071249239915102252) (lf 12819161239) (lf 12819161239)) (node (lf 778315) (lf 101165472350264) (lf 778315) (lf 778315)) (node (lf 3391773) (lf 114362363281476) (lf 3391773) (lf 3391773))) (node (node (lf 10478020865789331144716) (lf 7895909108658213191704) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 698134917183275016) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 7674521149379438624776) (lf 1876131) (lf 1876131)) (node (lf 3539285) (lf 129753378652196) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355786375) (lf 963853888912908312) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 1044920335634071572) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944113) (lf 747675609374965774) (lf 7449944113) (lf 7449944113))) (node (node (lf 96217938911367) (lf 1144001175226966046) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477609) (lf 9371909846634584522782) (lf 4362477609) (lf 4362477609)) (node (lf 16309182611) (lf 1130511269615927332) (lf 16309182611) (lf 16309182611)) (node (lf 1720444884026638398) (lf 936831191771381782) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87421443301523) (lf 900825489529700416) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 9371756733043346669614) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 130855843250256) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572064459407374) (lf 900803493189976088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2089151) (lf 891797947497889800) (lf 2089151) (lf 2089151)) (node (lf 7852564517) (lf 7231862342004387381256) (lf 7852564517) (lf 7852564517)) (node (lf 3408225) (lf 1062950678269722662) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1153022671488221232) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7896071238244798824472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 792718755963994124) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 828737104132898824) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 810737553593761820) (lf 129757942186072) (lf 13490004101)) (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 1044920335768289302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 963869282075574312) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 137999850078246) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 114360350015526) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346069) (lf 1008916280780783688) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 138004548681808) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 17181884534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1107982273275953200) (lf 2483200005)) (node (lf 15503581351) (lf 7084261378811794538524) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 738675560569667598) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047028777) (lf 936823495189987336) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887652997285959254020) (lf 1008913529384468508) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91277957943850287122169894) (lf 7895981169550786134046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027382927) (lf 16845930564) (lf 14027382927) (lf 14027382927)) (node (lf 2023655) (lf 9003056024455457079316) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190675) (lf 864786790463569966) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 138000521166896) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 135251742343216) (lf 3162383) (lf 3162383))) (node (node (lf 101165338640532) (lf 1144031961552699459) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 8265105220901695832128) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652176) (lf 1108013062084804712) (lf 140752589652176) (lf 140752589652176)) (node (lf 3342663) (lf 828752497295687716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 783709901133471768) (lf 1062977067757142072) (lf 1543577607)) (node (lf 31338833158153) (lf 6641602571436743295004) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 738675560972320788) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 936825694213242892) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480971) (lf 900809546275553310) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 7379562407478526738462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794705) (lf 16510050422) (lf 794705) (lf 794705)) (node (lf 140753864818872) (lf 6789140491931134230550) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7822230220957885309074) (lf 900818886352986164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974287270054) (lf 7896107278036934131756) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810643) (lf 1071957876786708536) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 134153572876356) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 6346391613663047041048) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 10402988040) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 3178841) (lf 1099008062457282596) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 1143997876691820568) (lf 1062977068562448452) (lf 11208417415)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 1130537656821645332) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317522337840) (lf 882783598196326414) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 9597722761) (lf 95668450738216) (lf 9597722761) (lf 9597722761)) (node (lf 12953460909) (lf 864785690750451752) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 137999715860516) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445881521099734106334) (lf 91270471270436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671562903) (lf 954868679756505152) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 8265006131814288850990) (lf 1515673) (lf 1515673)) (node (lf 14832803997) (lf 140750642962500) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 1933400) (lf 3375405) (lf 3375405))) (node (node (lf 999903581552459926) (lf 6420241640352802766872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 85221278679048) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 1062963872409452582) (lf 90119)) (node (lf 319523) (lf 9371720692151699734552) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 1130534357481406472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 747672310840082440) (lf 16443547845) (lf 16443547845))) (node (node (lf 40134926082057) (lf 711654507528044572) (lf 1062963874556936262) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 7822284264148849655836) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128106595147973) (lf 738675561106538518) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 9076734911060837531662) (lf 16577896691) (lf 16577896691))) (node (node (lf 14027202703) (lf 109955995164712) (lf 14027202703) (lf 14027202703)) (node (lf 12148170899) (lf 1144008871808172072) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 1098968479434702884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067233) (lf 114360215797796) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671546515) (lf 1008911880586788928) (lf 10671546515) (lf 10671546515)) (node (lf 516157) (lf 8265096203806836424750) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 1044943975603830854) (lf 6510338079) (lf 6510338079)) (node (lf 3408175) (lf 130857453863016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1153029268558086192) (lf 1335443)) (node (lf 1026919682631049378) (lf 9371846792941266337816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 936833944040112140) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7305793433487435923464) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 900805692213452828) (lf 140753327947880) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 864777994169024542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1130538756467507222) (lf 1663115) (lf 1663115)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1008911876090232872) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3449251) (lf 134151559610406) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 963886874261880899) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056383) (lf 9371900851529957670964) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 127553751547992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 1099008063262588976) (lf 11074084997)) (node (lf 22542605918217) (lf 9371657643955939688476) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 891797947900542990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1062977064535916552) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 774708756708950046) (lf 11610988677) (lf 11610988677)) (node (lf 97318524477583) (lf 7379481342685233922078) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 720923) (lf 14966907023) (lf 14966907023)) (node (lf 16577896681) (lf 101165136543766) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657349) (lf 963865983540813870) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819308695) (lf 9371729710346070769708) (lf 12819308695) (lf 12819308695)) (node (lf 53332287332377) (lf 140749300785200) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 12348751928) (lf 3277077) (lf 3277077))) (node (node (lf 237595) (lf 5829873772398985314328) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 9371900862525073948744) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 1130538762373087342) (lf 843811) (lf 843811)) (node (lf 3440973) (lf 7305793448880598712356) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764852231) (lf 864774695835664408) (lf 7674737355146901635140) (lf 4764852231)) (node (lf 57727649128457) (lf 8264916049926136627228) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745223) (lf 1130500273425743892) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718443) (lf 90169483231246) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171591) (lf 963857187447529502) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 7822320294045380313118) (lf 3288719405) (lf 3288719405)) (node (lf 15101206729) (lf 747687708499165220) (lf 15101206729) (lf 15101206729)) (node (lf 25502318652) (lf 792716003695263766) (lf 25502318652) (lf 25502318652))) (node (node (lf 17044108140563) (lf 963877534721294388) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 8265105209906579554348) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 936856485035114564) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847))) (node (node (lf 8117414155484147122316) (lf 7822131139562495524888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 1130494775062216712) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 9127526408) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 792724799788285990) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 1062977066549182502) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 140747891343368) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869319544422404) (lf 107212853018652) (lf 1062977068696666182) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 7822320292945868685340) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1130500273559961622) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679253) (lf 6789077440436839301140) (lf 7852679253) (lf 7852679253))) (node (node (lf 14027202697) (lf 117653516083240) (lf 14027202697) (lf 14027202697)) (node (lf 16308920467) (lf 954858784151683112) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 1130500274633703462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304291655872) (lf 130852890460196) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118208171532423) (lf 1144019866924638272) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 9371954891426951331886) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 16376496244) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3391869) (lf 1153030368069730352) (lf 872488965)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 5704851525) (lf 1071941932861472780) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 1062957273326321672) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 954870333855924252) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1008893184392364062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524299526212) (lf 16845684774) (lf 182524299526212) (lf 182524299526212)) (node (lf 17114783987) (lf 738671708655091732) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004497941) (lf 963864884029186092) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 1008916274136809512) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 1130504673351368752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178761) (lf 107763951239216) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988180) (lf 1008922877850550356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1400987) (lf 7822320312737077985344) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 130852286480472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 734173610880778264) (lf 8560181064089500958776) (lf 13221601413)) (node (lf 57727649128487) (lf 864776894657396764) (lf 57727649128487) (lf 57727649128487)) (node (lf 118210990497927) (lf 1044920335231418382) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 9371729702649489375262) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074081079438) (lf 16846225512) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17248985321) (lf 127553416003606) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108257235077) (lf 1008913530592428078) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013854871) (lf 8264952087519248678956) (lf 12013854871) (lf 12013854871)) (node (lf 12691760790363645214744) (lf 891813891691561016) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408153) (lf 135252279214136) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 7084252369413516525592) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 9371909876321398472788) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 666607517547266056) (lf 1925349) (lf 1925349)) (node (lf 3375445) (lf 891802892078989348) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597689991) (lf 954852741401444376) (lf 936856480538820676) (lf 9597689991)) (node (lf 11745468587) (lf 7379481341585722294300) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1130511268542185492) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 6125057700878335901710) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605737) (lf 8265096195010743402526) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 828752501791981604) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 828744800714293270) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 1144013272338382900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953443865) (lf 7822230230848925761582) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 1044942876092203076) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 13959364688) (lf 3326245) (lf 3326245))) (node (node (lf 10551960965571011592206) (lf 774702701744554008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 1130504670667014152) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 17180983304) (lf 7047258181) (lf 7047258181)) (node (lf 3539291) (lf 7231952430489609371686) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 828759094365454384) (lf 1335429)) (node (lf 29140078370853) (lf 9371756720948718764056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151792) (lf 10403020812) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 1153018270757289992) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 783715955829489692) (lf 1071986467645800528) (lf 13490004103)) (node (lf 130304007577765) (lf 7896161312436369653788) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 936833944711200790) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662549) (lf 96766955749396) (lf 16443662549) (lf 16443662549))) (node (node (lf 114361021612172) (lf 123158389325864) (lf 114361021612172) (lf 114361021612172)) (node (lf 64324987412517) (lf 864790088797028392) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 96768163708966) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 963880277192015939) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 114359611883600) (lf 1827031) (lf 1827031)) (node (lf 3359035) (lf 17181818990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 8781587024572645507120) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 6346391615862070296604) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 954873085387358340) (lf 698139315632504846) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263557) (lf 963877533110681628) (lf 1946263557) (lf 1946263557)) (node (lf 61026184060967) (lf 7084324430306089467934) (lf 61026184060967) (lf 61026184060967)) (node (lf 182524299477004) (lf 16845832248) (lf 182524299477004) (lf 182524299477004)) (node (lf 17114783959) (lf 1153018271562596372) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 1144008874291871788) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1144031961552699432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 936845489918836784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 15839133744) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 1008923970718318659) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 7896161332227578953792) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 138005219033176) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227975) (lf 1062946280088928292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 83567380332568) (lf 1044936275599753272) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 1008892084880736284) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 698140415546802196) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 738667310608580620) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1215997189164187654) (lf 864780749256523806) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781505959783715651750) (lf 7896017198347805163550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 16846274670) (lf 1712209) (lf 1712209)) (node (lf 1153056760913526968) (lf 17181098006) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117110136348821) (lf 864790095440904244) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577454231) (lf 8265006130714777223212) (lf 16577454231) (lf 16577454231)) (node (lf 680011) (lf 138001058037816) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 13154058308) (lf 3440925) (lf 3440925))) (node (node (lf 1279055281468424212) (lf 8264843990133075312664) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 698136016694919176) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 675614716802023432) (lf 1925351) (lf 1925351)) (node (lf 3359063) (lf 1107975676206186532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 963877532842246168) (lf 1044942872669519940) (lf 10134610055)) (node (lf 15772016811) (lf 9371729701549977747484) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 138004548190228) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449747505) (lf 7674638246268285353998) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783085) (lf 9371954882630858309662) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 891802896575283236) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 129752439128086) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268893331) (lf 900825483422752832) (lf 10268893331) (lf 10268893331)) (node (lf 1515701) (lf 7379562416274619760686) (lf 1515701) (lf 1515701)) (node (lf 9224371956932425629850) (lf 1098986071620747332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260711) (lf 135253889826896) (lf 3260711) (lf 3260711))) (node (node (lf 105014031999119) (lf 963853888912687128) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1130512367248523272) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 738665111585325064) (lf 6778560549) (lf 6778560549)) (node (lf 3440993) (lf 9002839861568947552294) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 7674728336952530599984) (lf 1335431)) (node (lf 99517413499013) (lf 8265006119719660945432) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 828747552983023628) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 8560117987306438590472) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370117) (lf 810733699330375708) (lf 130857722298456) (lf 110511187370117)) (node (lf 130304812884133) (lf 9371909845535072895004) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 1071941933532561430) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547829) (lf 9932832788) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 810742495423397932) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 1008905279020367912) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 11140792358) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 1144024264971190339) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 8265042163909842763828) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 1071971070926241872) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 6494001601647080685604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 140749300236336) (lf 4630683653)) (node (lf 15503515783) (lf 7379409283991684235292) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 747682759824424974) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8560226073697495678984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246859) (lf 1144003926019784732) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 8264916051025648255006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845521) (lf 13288128539) (lf 16040845521) (lf 16040845521)) (node (lf 2023639) (lf 140753327259668) (lf 2023639) (lf 2023639))) (node (node (lf 117108257235091) (lf 878307492130979886) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7379481350381815316524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 1044931880975925296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 17181311024) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 1144031966183538774) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 9371909865326282195008) (lf 532541) (lf 532541)) (node (lf 843877) (lf 138004683128942) (lf 843877) (lf 843877)) (node (lf 3375433) (lf 8560118002699601379364) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617319431) (lf 878297595049787416) (lf 1071986466035187768) (lf 2617319431)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906668716) (lf 8560226075896518934540) (lf 15906668716) (lf 15906668716))) (node (node (lf 11745222795) (lf 900806791725080606) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 7822284265248361283614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 16846340214) (lf 6510223433) (lf 6510223433)) (node (lf 2089211) (lf 7305649325995941199894) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 900827139937992756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287270038) (lf 8265042159511796252716) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810635) (lf 1130534360702631992) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 135253084520516) (lf 3359007) (lf 3359007))) (node (node (lf 846763051944411276) (lf 6420178589958019465240) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 16845438984) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 96766150443016) (lf 1990891) (lf 1990891)) (node (lf 3211609) (lf 140753327390756) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 1144003925751349272) (lf 1071986466840494148) (lf 13355901063)) (node (lf 26941055082509) (lf 7896017197248293535772) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 1107970730417373204) (lf 57730333745161) (lf 57730333745161)) (node (lf 202317522141232) (lf 891790797451083790) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879440525) (lf 98959536488483) (lf 11879440525) (lf 11879440525)) (node (lf 105564995961004) (lf 900814488306286632) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106302) (lf 96768029491236) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171548823) (lf 954870336271843392) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 9371810776238875213870) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160135106716) (lf 936857584546742342) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391789) (lf 16375513176) (lf 3391789) (lf 3391789))) (node (node (lf 999903581552459918) (lf 6641602569237720039448) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 137997836812296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445)) (node (lf 3539297) (lf 1062957275339587622) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 8781587019075087368230) (lf 548871)) (node (lf 352291) (lf 6641611576436974796824) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 1098963530357309448) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061028098481635332) (lf 878288799225069596) (lf 1044943972181147718) (lf 9740061028098481635332)) (node (lf 97318390292645) (lf 7896071240443822080028) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 1130493676490096662) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 1098956382189322254) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879424137) (lf 109964249595944) (lf 11879424137) (lf 11879424137)) (node (lf 16308936883) (lf 810743593928343592) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 1130537657895387172) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249067201) (lf 11006574628) (lf 17249067201) (lf 17249067201))) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 9371900848231422787630) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 138004548599878) (lf 8523604055) (lf 8523604055)) (node (lf 3457327) (lf 135255500439656) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3187075) (lf 891809489148756016) (lf 1597587)) (node (lf 1026915284114751620) (lf 7896161310237346398232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 85221547114508) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7674728314962298044424) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 900806791724859422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 11007123492) (lf 15772246155) (lf 15772246155)) (node (lf 1684415537856004182) (lf 17181081620) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 1220629) (lf 954857684640038947) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 1144019866924613672) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 1130538757541249062) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 135251071254566) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846101) (lf 963886881576763476) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466539) (lf 8265105214304626065460) (lf 1466539) (lf 1466539)) (node (lf 193520556818520) (lf 138004279394392) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178821) (lf 1062940782530707492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 98966985793588) (lf 140753327489072) (lf 13221568645)) (node (lf 57727112241189) (lf 774704900767809564) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052551) (lf 936833944174329870) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 1153049057083326472) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 774706001822973982) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221927) (lf 7822203200455068467230) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 1269848) (lf 16040648847) (lf 16040648847)) (node (lf 17249001705) (lf 108861718052886) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339658901) (lf 963877534318641198) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416508055) (lf 7084360466799689891884) (lf 12416508055) (lf 12416508055)) (node (lf 48933972287513) (lf 140754334122032) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 127555697705016) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 702645107438092312) (lf 253979) (lf 253979)) (node (lf 499757) (lf 8265105225299742343240) (lf 499757) (lf 499757)) (node (lf 942147) (lf 140753461534830) (lf 942147) (lf 942147)) (node (lf 3457357) (lf 882795692824231972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 878307490654584856) (lf 891820484265033796) (lf 2617434119)) (node (lf 57728185999369) (lf 9371720694350722990108) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 828747553519894548) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 96766553096206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745353871) (lf 963859941058854942) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622121) (lf 8265042151815214858270) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 9076590800270807924758) (lf 25502318652) (lf 25502318652))) (node (node (lf 47830836387863) (lf 1008905283517022260) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 9371909854331165917228) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1130517868833275972) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 15839313990) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 792718755695558664) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440987) (lf 8560081975002093977638) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1153049059096592422) (lf 1106053)) (node (lf 1400995) (lf 9371729699350954491928) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 698136016963354636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 6789194527430081380360) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152083657170950) (lf 774708756574732316) (lf 1044949469739286608) (lf 9740205152083657170950)) (node (lf 130303739125901) (lf 7896107269240841109532) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 882790749182656534) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564565) (lf 675621313871790100) (lf 7852564565) (lf 7852564565))) (node (node (lf 96766553849992) (lf 117660831105064) (lf 96766553849992) (lf 96766553849992)) (node (lf 1482805) (lf 963865983540641832) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 828753601303609382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371))) (node (node (lf 14429708439) (lf 1144021520621748288) (lf 14429708439) (lf 14429708439)) (node (lf 516123) (lf 7379562419573154644020) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 1107994370387132486) (lf 1843423) (lf 1843423)) (node (lf 3178809) (lf 16510713974) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 936845485422542896) (lf 1409359877)) (node (lf 10846892702916925472774) (lf 9371909843336049639448) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115941660810297348) (lf 1098963530625744908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 963856087935901724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1144001175226744862) (lf 1433647) (lf 1433647)) (node (lf 1495239061718728716) (lf 11812429872) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 1144024264971190312) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 882802294390292528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 114361021104176) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 1144030864524427348) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 7896107289032050409536) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 138004682096728) (lf 141302345474257) (lf 141302345474257)) (node (lf 3342661) (lf 7305703376888051138596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 711652308504789016) (lf 936849883469054008) (lf 11074183301)) (node (lf 31338833174537) (lf 900805692213231644) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 1071941932995690510) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 101164465455116) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 810737553727979550) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458746023) (lf 7084360459103108497438) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065159822) (lf 1933467) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248985273) (lf 15838920726) (lf 17248985273) (lf 17248985273))) (node (node (lf 117110136316053) (lf 1144009971319988270) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577355943) (lf 9371756731943835041836) (lf 16577355943) (lf 16577355943)) (node (lf 12691792317210438467608) (lf 936849887965347896) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424537) (lf 17181376568) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 7379400274593406222360) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 9371954912317672259668) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 82472499068936) (lf 1990885) (lf 1990885)) (node (lf 3391829) (lf 8560181053094384680996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134560903) (lf 954846689523949592) (lf 8560226106682844512324) (lf 10134560903)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 891797948303196180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983726) (lf 738668410120208398) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 3288703017) (lf 9371900839435329765406) (lf 3288703017) (lf 3288703017)) (node (lf 16309215443) (lf 1130504672546062372) (lf 16309215443) (lf 16309215443)) (node (lf 1720444884563640382) (lf 1062950677195980822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777027746147745798) (lf 1144013269854871604) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423310975000) (lf 7896017207143898185774) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1728667) (lf 138004548583492) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 127557308317776) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613777399830) (lf 810731499300388888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564847) (lf 882790748243132424) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 828753596807315494) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 8560118009296671146032) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 7379562404179991855128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231119024) (lf 738675560435449868) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986864231) (lf 7231952413996934955016) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370119) (lf 783712101566103580) (lf 1099008065410072656) (lf 110511187370119)) (node (lf 103915728511117) (lf 8265096193911231774748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 85222218203158) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662517) (lf 101165002326036) (lf 16443662517) (lf 16443662517))) (node (node (lf 114361021612168) (lf 139648916504616) (lf 114361021612168) (lf 114361021612168)) (node (lf 31339638464533) (lf 900818886352863272) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 936839992360697894) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 101166210285606) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 9371810779537410097204) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 138002668650576) (lf 17114587351) (lf 17114587351)) (node (lf 3391803) (lf 135256305746036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 1044931877553242160) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 6420178592157042720796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 698140415144149006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1062958372837965832) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 1008895937198424092) (lf 3020005381) (lf 3020005381)) (node (lf 61026184060943) (lf 7379472335485979164702) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027415751) (lf 13153894427) (lf 14027415751) (lf 14027415751)) (node (lf 2089207) (lf 9002839851673342902292) (lf 2089207) (lf 2089207))) (node (node (lf 83418980840614172431630340) (lf 810743601377476654) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1144037459110920232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1130517867491098672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 130853695766576) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 1008923977362178134) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 8265096213702441074752) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 138004548878440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 1153018272636338212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 129754720829496) (lf 1105927)) (node (lf 26940786647049) (lf 1144000075715117084) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 10403086356) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 7674728317161321299980) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1215997190170861578) (lf 864777994370547742) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8781442908838841073806) (lf 8264952079822667284510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223433) (lf 16375832692) (lf 6510223433) (lf 6510223433)) (node (lf 140753999134904) (lf 6125057705276382412822) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 6641530511650192507012) (lf 864790088998453300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577257623) (lf 9371810775139363586092) (lf 16577257623) (lf 16577257623)) (node (lf 1558297153620230170) (lf 1044936279022436408) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))) (node (node (lf 1279055281468424204) (lf 9371648634557661675544) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 864795044384964764) (lf 698139315229851656) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990887) (lf 1062931984558505992) (lf 1990887) (lf 1990887)) (node (lf 3408215) (lf 1062977066414964772) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 1008889885857701912) (lf 129755526135876) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1071941933398343700) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047094321) (lf 7674674275065304383502) (lf 7047094321) (lf 7047094321))) (node (node (lf 11745222791) (lf 94568939094056) (lf 11745222791) (lf 11745222791)) (node (lf 11879702701) (lf 783720896249823272) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 1130512369127571492) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304358953199) (lf 140747555405846) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118207768879251) (lf 900827140743299136) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 7822284274044454305838) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 1130537660042870852) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 17181573200) (lf 3309863) (lf 3309863))) (node (node (lf 855771350710796430) (lf 1008889885857480728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 936833943771676680) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 3473761) (lf 1153022670817132582) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 882802289893998640) (lf 1597575)) (node (lf 125906229502117) (lf 9371810764144247308312) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 882790748511567884) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1062950676256456712) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490135177) (lf 864780749122306076) (lf 134156257230936) (lf 13490135177)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 1130534358420930582) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443416757) (lf 127553281785876) (lf 16443416757) (lf 16443416757))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1144013269854748712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 138004548337702) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346057) (lf 1144024269602144328) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1130534362313244752) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 6789149506826970382372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 1062977067220271152) (lf 4630814725)) (node (lf 1035923583015338118) (lf 7822131141761518780444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 792718756098211854) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 1044909887320686600) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988683) (lf 1144000075715338268) (lf 11610988683) (lf 11610988683)) (node (lf 97318524510375) (lf 9371720695450234617886) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730767) (lf 13288824902) (lf 16040730767) (lf 16040730767)) (node (lf 17114783959) (lf 1153055654958497812) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626131) (lf 900815593925050414) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416606375) (lf 7822203208151649861676) (lf 12416606375) (lf 12416606375)) (node (lf 53332287348761) (lf 1130531061630828592) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 107764488110136) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640520) (lf 1144037461594194016) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 9371954901322555981888) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 138005085782132) (lf 942181) (lf 942181)) (node (lf 3408201) (lf 1062950678135504932) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764803079) (lf 810737553325326360) (lf 1099008063799459896) (lf 4764803079)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 747682760227078164) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1044912086343942156) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 900827138461597726) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 7896071241543333707806) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 2097179) (lf 15101206729) (lf 15101206729)) (node (lf 2056435) (lf 8560027923010472411158) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 954862087988478004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675349635222) (lf 9371846803936382615596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056413) (lf 1130537659237564472) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 17181474884) (lf 3408159) (lf 3408159))) (node (node (lf 990878240020267148) (lf 6641539518842936737816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 738675560167014408) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315)) (node (lf 3277145) (lf 1153052357497307172) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 1143997876692082712) (lf 140753327652932) (lf 13356032135)) (node (lf 11068316686594672508964) (lf 8264952078723155656732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99135754527527676485877828) (lf 10066550806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1657385142991847472) (lf 936826793724870670) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14026924173) (lf 98966985670696) (lf 14026924173) (lf 14026924173)) (node (lf 1466419) (lf 954857684640038952) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 138004548321316) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445881521099733975230) (lf 101166076067876) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893319) (lf 963875879145439267) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 7896107279136445759534) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130517868967493702) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 16509747288) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140077751713934) (lf 7084324427007554584600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 1044920334828765192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 6494001586253917896712) (lf 16443613413) (lf 16443613413)) (node (lf 3162467) (lf 891803991590617126) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p34274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e0478001012148263109180a40f1d4c3af520584ea0eca8c2c4c7022d1aae8c287a88d4f07640af45c18d5617043535203806614ca900c2050c3e08d28ffc2050c4208d28fec2b3046547ee39b91f98f361eec8cb51f7883a187428d8442a3eb0b1c89c51f387f2167c0fd51f18d061aa23b7c76f103947be88287b2a3db1fbc3bb51eb8bba19ba8f4c63d23cf45d440251e5856a08ca299c41b0be213dc21745318a62158c29951e389d214ba8f0c4f9085d477e20d806908b614848ee91df02dd433621190cca3bf1d243db51dd8c3a148422151d9a37a017c404808d0e6b1fbc39a436180de02821afc35f073e0d828b5c20322d5207610291d88ee71dcc39fc81d0e7d476e0078192a3b3185403382348e9320343a4433d89c645b219cc33d072e0ce28ebc1c70b060f9437890b503dd47562ca84470a55474e2bb858d0b6547460a4857b0a21442e1fb910aa39f0ef41e38b46a39b157c2ac83f30dfd472e8e58e97034a3d128e5c1a303523a7237ec6b70df947268e491cb1e12096c7a351cb84be099c77f51c99bce377c12e8dd8a38f082c0258222a38b0f742c2915ca387470c74e8f4503323b2a8e1d1c31d2e068474551c3834e066c76251c1823e055a32ec5770b65196632e85cd0cb146fe419877f902a1dfa8dec6130c7946ee304822aa373191c33751b781de00a28dac3ef06b146ce08f8192a363172c2e6866ea35f1c2c2dc51a98ace132a863d0c70579202e3cd880a8efb46a43be51ad8c0243ca388c61500d618f43888804a35716542ba51a9905e20f28acc3e922b116ee2ac85baa34f163c2d985bb8aba132221dc4230aee10ea2dcc5bb0ab216e28d2c57922d91e661c987a50f31468e2118605087615ec285840683fb0fd40fe41e38392078a8d0c3e90cdd467e2c985b289d713ac344519d841e09bc014519b8dee19ba8c0c05f230146661f4840e8f631cb4388c7110f6211028cbc6210883107422046f985921be43375195883a01ac2214817901a205a8c9c303076546461cd83ad0545463e106862f0bcd4636864872ca317163c26551898c5e01c411f518781161da63b4918590521cba8c1d0c91009460620e8441011645fe3d888270e5945f613682d2a2f7357c18b8c7aa2f313fc412c8310fa320943e8482d87b60ffa391c82d0e461fcc2d35177877a1b928bac8270f6145ce8b991751e3e0904784517584b2093477d51739dfa3ccc1238f148433080c10c517180da01cc265516f87861b92343c6df0d0d45b62c785b28d0f1a1c2ba516b862e17bc01d821a8f1f17b4238863c8edf0dbc3b788270f1d45a608f8158a19f0fc4867515da2ba169a8b3c6dd0b2e1afc37f516587da1b7435687070dfd458e1ed87dea2c30f1c374515f8b524576201915b8ff21fec3d041fb839607ea8aac59122a9456613682f505b1455e2a185a2a2ab1b7438481d587da1c020b0c1c50b4e13ec0ea415b82b6004c0b0441984160114303832b0451105e20c8395082d1c5602884348e27003438a8712a2a716a48a8c6f3229f42cc3f8514d85ea43b23a7c8250e9d452e1fb8702a29317ec21951478bfa190a8a2d11d0e65450e2f78218a283083411f513f841a18d411f46fd87e61bf289ec35d0a5e0c0c274815ea277141c2848574a2730834314823ea26f0c2c1d951358d3e1b62899c4250912189c229513186060d6a3efc3bd08051e4689087908e371c6c3ef854ca237072488d47038dba1c0a3c9c80d0f2544be211843aa25b108c1058053005144ae27a854ca253180421951278c0210ea40cd1270c791c7638e881898a331446278574a24f448440351258c12014c21b51238fde1eb2890c8290ed11db6027833102b91c86390876c815f073c057511f85860afc1d9511d901a1f7a88dc575073a079288cc4bb09720b62395c7650b521cac3fe511387320b623aed1130eb9445e32f82d88eb315e43ac511587aa0782889c83b0fe144460a981410051053609e814d0051443e69a84bb1a6507862bd81e0a21b43f42d441fd8b3a072c07c81fca2171b742cd866d0e0144261e78414a1f7072487d51078f561d1640687448f1b1cac3c6510590521ea2881c7f10fab20ec3ea51018ea61fca87fc82f0ef943f685d87f28fb31f5441d882a8e4b1c943ec50fb879e078a87cc7ad0fde1daa87bc54d0f5220a43ee46fd8dba1bf287ac7a91052201a879c6470ca919f6407867c8f171e2c4128830907309b416a48138e5220d2407c8391076203a393c727102543c61e286e8a1df42cc41550ed879a103a875c37d215d43a610782110765439e13682a8a1cb435c20050e38f3e1d4e4178752a1c3435c1ff50df884e10a42ba481190221a0286ec30321b709b41e883b2a1b307140ea50d7a1761e7a86ac3d3028e101a869c1e303be0f4c0ae50d1829e0702867c1cb02f607ea866c6050871432e3b390c9904e1dba3d1c72b0f451ffe38887ff0b91431e37988410f0f20543c3478390761e0a862c11f0051430e0e581fca18313a428850bf8cfa42f63748811902242ee417882ca1731e7485bc83b0eb942d642187638ff61d8a859c83b107142c61cb835aa15f0f2c20750ad87a20a92855c403107220ec3ce475987aa078a394c7290eb107860e4814903c1101e0e481e0880b101c1c28404a15307141dd81d4a14f071c2c283dd03dd) (ReplayFast.packedGroup 6 0x114c2e58047086d4b06039882ea5574b0403992ab1e094b362cf81fea5834b0441785fb25971fbc26652c999ea33dc2ba52c1a5823c12962c59d03f139b673692c4a58f17dc32150d380de434a736c0991cd94b160378e6d0026434a961c0630566185411952758c5a114a736ce6d00de49d477f52c19e1211dc78352b5a1621042736c06f1e0a02840d78e6d105e133494292ab255e188c3218e911e0e0d942fd85f91e02143c19c8f0f09f20c6c5cc4e6d9e0e3c1478492b5099a3c0c73691dd257f19dc77e4e6d8c2611dc7368efb08824896128922522ea3c4440287fb1e261b0c787432f865e143295ece6d1cde3ec49528fa2a57701949524fb39f66465a95cc601086d4ade01a8712a56b114c3168f09256719c478652b1823e434a957c5630ad6132a956c3ef06b54aae783845f1e054aa605e8028a54f1c2c20b52a5a32e18841598fb2a54720f4950d0bb21e14a1e2c990c2a50715e41e981e2a4bf1c142dc477381aa1dcc119525ba50a108c01484a5086e10d426586050ac61442914d1970c420acc1248fb38f761de41194f9d9f3a3ecc1248fa49f3b09441318f9ca3fb45b42c7928ea3db13348eec2c71f9b18bc8a04fc59f8a3f3422b8fc69f8b11ac22f8fc49f5f3ebc33b8fcea3b316741fc90c2a2871d1400650d383260fc42ce90c2907718d4229482f8c4e114a414d16d0b1e4a0a413c19b2451207e23491d8902b0724869480d80d647b2401c3c705051fee232925a8ff3016492f47ef8c46190a3f6c05d23f91fae20e91dc8fd3080c8a141eb838e07aa0f8c1c703e1085e10182168437080c10d41d7838a075a0e9c1c503a507ce0e381f283df071c0f741ed838e07b211bc205046d08be102822e888710742214233840a08ca118c2050461111620e84448f4b11c494347658f4a1d923adc7a50eb51e263fd87888f931fec3fc479b8ff61f2238fc79b0e3d1cde3cd87368f731fbc3dc47c7902a1f1a38cc82f0e310e4e41783928f8720bc3e1479790761e5a180c80d06011f9e406881e8e7320a439c470f904e1c3a2e4c8030b91155e3f685568fcb1f9c2ab47e38fd2155a3cbc7e30aad1e263f585568e331f942ab43938f2e0e4a180c7890601003638c800c8e2f1c5c006470f8e1e003238fc71f001948be0e4922ea437019490d529f8af2467a8ffc06b23fd484e2339212a377082c8dd5189841a4622275c6df09d5465e0359196a2d709748b5471588461c528a6c3e92299075636e81d4a253108c89451278846449a8a4c42322914a7631491468eb307243ac4125839a0492344c6df0d1109de10782768df71b7437d46ff8dba1bfa380c6dd0e0107760e481dc83bf07240ef41e583920792115c20b045508a61058228844b082c11242278416089a21ac42308691946370865088a7109422942238416088a0fcc1cb03f107fe0e581fe83ef072c0fb529b87921b9a21bc423086d10ce2118432a4a7166c92952498c624922910c07724414a661f99166a24b108c8924e6d80ca01ac7365297874e0e841ad423f8052176411f529589d214aa949c173005149e62389278a52301bc93ac1b3014108d630a820524ea08d2156c071041a0b1411f42a7854e0e64156528f8aba133a946c1270375478623891e0a5171af42975289808e121c0505287807a4782942c5592507157426552818c02489a86ec3ef21b949fe106918905960b3c93d527d861e05723bcc79b0ef1499e1289266a4f70cfc1d951df823a477a8a5c597229549e601e878f21ea478293bc071014149d68c1863ca4e715ac29a5271855e0352937c20d047e0cfc88f47cf905e1f3a8f0c41b0bda4782936c51b1655202e02e863d1016498a930c41d24c149ae2cd8574885f106c2175269840a08d2933c2050c2a08d23d8c6130f6149963098440a4c700bc0d2808ca4c3147422151e5840a479292fc61523f949760548574a4b717ac8de52598c9215d292bc5ff24ab191c329480b90161cda929c66d22954946355808ca49f04740cd816ea46b06d491a524da31a021a925c7790b921e6c40144c5898a15d2924c42500fa14a4229515380120352268c58322a51336266856509a11a4e2f884fd0d251cee413873aa48f028c06a479590761e541c95245823a066c27c803d026d490e0d284fb0a9949061e8833aa3fb081412591fca47f47e404451ed8a3a47b23a5c79b0e9548f62fb90f2a3f31cdc3cd87bb087f107421f51ed883a093c31091ed23fd16fe20d81a70b7d1f8620d85be8fbb01ac8fc91fe8f531af41af4517835e0282289c5130ab6145a2dfc4f9007a15343ee87e110521fbc3d48821085e16fc354523b8d62179a912c06b244947e68fc8778a4731c743495237879a0a8a91ac043014148ce35e85308873108c21c51eda3da110a918c0d50e7e1ed2917c57b03bd48b62b585650a55482e3d4882900d6482a915c39905a548a601e84f9023a10bc0b787a70e8f209c3a352278846013421b47ad8f721eb43545225a3ee47b490051fb80be47ec0465223865a056a910c2c52271487e2ec85db005147b68f687b8a43b10942fb804d090a10da90dc619088148660c181bea42f017c22052158d5a179a909c05f23ed48462de9180a41f12143214801905220042e447ad8fde208238ec71d0f59206e413881aa41b1aac044520b8f66465a048d1fb0111)) (q (ReplayFast.packedGroup 6 0x4c862419226a63f17d4969531d8bf6123c913531b80a64af2866c05121994c663e387e2898b17ec97f44c3898613128f2c61b23c94c5e2fe9315865208a2988c31926214c4e41b86eaa62317cc10d530f891e190a986c6270c854c2e181835c8f231e441b753098c3608ca983cedd0e594c1630d805d0572022c8c68232a60701ec95e5301a60249bc2e58229044e0c8c143834307654c06148832704454bfe2428436a5fb00b497dc05924364be68bf80889db3018c76c52f7806e09f410c52f5807a4bce18b821aa5e3019c9344ed9814a3b62977c7d10fc94bb63038228a5b300fc22d92d904354bae18183ef06b94ba62ac852ea5cf0f4487352e582ee0492971c04500e24af296dc5fd044d4b668908807237946ae27491aaa5af158c2d952d5807e17d496983170f5e1c8410d52d389f210ba968c69f0a254afe12c84710bea086487c842ea57b18a42fe92b7a28208a486e8226a567182411452ab879a103c952c3a1055149f63048226a4cf066c930cf0d0a3a1c6e38d87b6a4b701141114819a2d617bc40c524f807a106c08e9143248948ee2ca852a9c9718547255225807e10bc10d84f524f947c630a825304653ece310806b056a3eca8f6c63501d645028efc11f236e46ca7e7c2d11f993c3603492609e071a0c29986a90fce1eaa732c377081d000e0018e649e03169c38c87f29d83019490d82b724610366181833281af18cc8a0400581b2001406b4a21824a00a22a7c69f0d3a44ba2a5c5690ae6132a001c0031e0d046e2fb925481a701c48f640098a1644ba001c0d300ca3c1421e8003001211542a7842b092e046c1a483471e224b4c8fb84db0f6e44742a584f71f9d046e004800301a610f478280710a9e10ac24b86292282019410684551dfe136c08d8f1106ae3b0404f81a11e01046e77f811b032a068451092b11d813c0626688290cd221e4320923a8a9f153c0048f0109263c222a7cf050a9e000a756c43d0999153e33b86710a9d1ed62ea86528a9f01c478691dd1df9034e069854f1e05034e78286771dfa002406987b48a9f153c00447b59e06153e2468f0881a7000c03891dd25663c12001ce651df6034c2a7800908aa3ab42498efd1e023c1c032919705661ed439f80d500061ecc88285332576092477f8fcf8da23c3a756c00908aa153c75692bb049a3c22756c0d31df9153e004854f1d593b6e2bb916c9d5b3ab4069c0d31e0a00248ef84931e01153e2468f0283670fcc1d940d39e0e034c732411ba3ee146c2a740d39df63f3c76d9225001211540d980d30012115478192d3232e3c4c3db87e7023539363a990a882371b243678f1123e23c3a069c06f020e3c0c20e91970f661ed439f8063040a393405280d303ce064c8d9811b256e3a423a4c39903c506ce00481b3036a018c22a8f031d224b4c76091970f6e1d2492752259e123f3c00484551e063bfc9129196a453019c9334fcf9e0a3f3c8efc10723bd47a6196850ca3bf12ac7264fcf8012121c7804fc58536196276ed175232d39b630984410bda47a2725c5ed0c792ebe2f6823494433a4477f81a71e0d00260048071175e0284020883b25a908de2f5863c8013002473241718be210ba004cefb1cda3f1400492c11e06019431091970f761de426686230fde173411b82af0cde166c35b83f30dfe1b4c1af40099cca39b47e291df00123b745d791732451002677d8e6d175e3f148ef925b2452041c7818a2100c2465c3da87b70e7e1d247e792a501a600240528e4b02e14a967e28f05232e1edc3f387b31db6107473681671c9a4b5c25580431e0243347878f130d9247c47884a2194421474783525b9cda3b028efcbaf1e0a01cc05080470082477a914d2c51fa9477e96c8e4c9fab27cc5958167154d3f3e78492d11dfd3f1e15982329f5f1e4c00647178e2e035276fc04725b93b6e30a86211f9d3b6615987729daf01cc0504ead9e0a4afc7844eab879e101a5d7ce65175e3aac31486430bee3c2a755ceab1cda3f149558107175e3ab40da8f031d823c1c28e928525b62f043688e9109f63c3a756cf031d5a3eec7d18fb104924af2756cf031d5a14745958efb1dfe092477e4ead80ca3b6c76b92291db12ebe7328edf1cda3f1495580711d56041c7d78349036a08340208195255e0cfc1bb8ec1024a018492d8f03175e3ab47e88fd523be3f1a7d7ceff1d823c0c783851d16563c241318efc9dbf3b7c732454f8f6e44742a74edfa5563f147558e6d1e0a041c76f8fae9dbb3b7476b4edf9df63b7476f8fd11f62093495e4edf8a3a45cc5954edd80c63b7476f8ed9049a4a92955c07324ea20bc75581071e123c343398efc9f8b3c149558fc4a5c3083401492df8612049296ec5fb086d4b6e95786d10a213e767ce8fbd1f3e09347d64eab9c9a3c1475592d989563c02968c2511df53f167e28073105e3c042368f088e2f1cfc38b52cf8aca16ca965c2c723113aae73292cf0bf64b049654e55886e10d430285109c97392c28e8e54975f1474595843f175e1edc1798749249e3aaa967d2cf25a206d49558e6d0126045426692d923ba3bea96ccf03083a465c3d992d780c608147488e4d1d82047401a80a50e254b4696792d100e24b568f68114a5a73c0c783851d1d814b4696792ab1df63bfc96882511e114b463ee8f02a19b142c86652cf80e6) (ReplayFast.packedGroup 6 0x91c67454bb89c20462a5cc1cd0ac215bc0e78d2f23d2318c28784f9033621c44368028a3d307340e485610ade05648f48156a96f17b42f78d2f00a633a2a5ac6110c7952ce02e805b1a160d1c64554b184ce097c695931519d152b602f825b295952be12794ad8352023290fc1cd039e487aa55c5730ad2188c31384c8a953175432d54a784ca521aa52ccbf08b6332aa51c47b098e36126bdc6cd1af5528668486cd1a09527e0228ca6a93b5274029804717bd52765f7804519e1526e25d8d9ca9331614a34423f841a08faa4bd497056e0acc69054978ae615a42b0856f187a0ad462854959a260acc6215491839a073ca485493a31a022aa48c22704161744014548f87ba1002a46d4890926522ea45824104ae2f8aa45cce504962f7aa44d48904b20934672548999fa090468e54878c264602a42c16703d91c6e28d871b23ed4ce631a807f2671520e1958224a90302e40eb547f8c0217fc286547da1ca1ba2a3dc5990d7a063c29754798dc219342ba418d841e083416940ad8af602b40538575073a078a0c3c187031a00a2115c331045551de1f88599031e07eaa3ac5810b062ef2a39c3f102f607daa38c59902fa07e2a37c59902fa07eaa36c3f1031607daa35c56b0aca14baa34c1f1050b1d742d34281850a0e1c1405467a16642dc1f2943103e2197c06684d2a4e7165493984d2a8cb1a940b191d6a8c7160c2c28ae2a8c31a44375882528bf139c29d8502a8bb1adc1f9945b8b361bfaa26c3b905c65132a2cc5ff0caa17762ee86a28457181c11542db87ee459a16bc2db07420b5aa2bc59502ee14baa2ac149245d50a61e99428a8a71ad49295451a7664582a27c2e1289b09ac141544b816204429efd3df0dd150ce35f9432a89305242875447830206faa22c7a30aad510e2bc90d4907f20fc378544187da1c24a1c543f87d20b52a1ec4f1024950ee1c1943aa8230e0ca08543b8e16104aa1cc3cb06fa104aa1bc2e504d602e41415401a80220c2a1ac663286150ce0c1835ca8630f942c586f2a85f16442da542d894a02baa15c3e905f2103aa14c14703b9509e3018226a81b503c37453c3824e4f0a9c5c3e928194c4e1e2938b0d221d6c98951eb8bae47aaa12c57906794d261359348a8470b9433e54218796104a88bc0cd222d507e3ca877b04fd50761bf84129f6f3edc823941b8c060892a0cc6b70dfd505e1e793a0a82b0f2c9b4538f8aee4e3aa09c707221550461e78412a81f09ac41588330f061dfc39382bb04fe091c33d540d85f243aaa05c26b05ca0a0aa04c5910e0a16d2a03c3ff280b1e7ca01d0bb22c150063e88502a7c712949f153ff847246d29fec68b25354fee1ef86f09ccb0f9c73253f981d60b4a953c383254d4fde1e186910dcd4fd633190bea7e70f5406381dd027205149bf855d012600a48ce93cd020202ba9f8c16325194f9e06293e6a7df09b417b80eb0cda0fdc16c53ed86ce0bcc1ff53eb81d647f29f4c6630de54f9e05f8028a7cb1c149de53e381be02ba9f0c303066d4f7e3c48834a7bb438437353db8d4a058c1af53d987fe4f5e86b86e8a7ab4e04256480f901e19e218fc3c3063e1b9a9e8c605086d1f4e1ea93d08f1b13b409243218fa61e3419053d38eb61f4a9e8c57926fd4f3606381dd279a0aa29dac57927694f3e40886e2a79b0a8c0a293cb8c0608a29e4c3c90dd14f1e0a38336a78b13a429653c38d160cda9e0c0c703b94efe1c18416a77b138c2dc53bb824e0ce29dcc14f066d4de62bb833c8cfb198c33e45cf8b9e4de29dbc5790e164ed62c785b4a76720d43e485a2a7631c2c9d7c37f082d4eb60759158a7570fb49d4c707082919f633e86f2a74f164c86753a5a1e24e8e8df827ea7430f9c1bc8412a70f0fd49c3539f87ca1bc485a81f08f1704b486c431f8f160c7a9cec3a705494e6e1f68709082912c62a984b0a733055420353978f12210a9cac7d109fd4e4e17c83e908294e461f482d88e9b1c2c3a6538f8b1a16d29c6d31909594e2e1df80b9271304d40e9538781ce4a1a3a6c5770b6906ae3a681aaa70b12c43e38756a707011405053818f3620d29bfc0c703c51d363a9874ca6fb0a8c9bdc2710ca54de62ee8652a15f0f9c1b890aea6ef013c111537587ca07cc378937382c61a941ae53718bfa08929b7c57921f54db611282230b96003c8a0536b8af2078a9b4c3e706ee104a9b3c3ef24f60b729b2c5f525ed4d8e0d791b2a1ef069c27c803d21ee10ba9b0c5fd008a089a9afd2c1091a060c05052c1891a4b029aed31106321e429adc059010d4d660d192f50ed2023a87cc03f262243e429950c580ea43129abc62104654d568c392f6a6a71cb48649268a6a300c48c39330a69f06a404752698c2a01749345251806606a49288532a69b00bc93186ab23c105c627e81709f9f01dc7e7534b8c2a18f2353c0490d4e057c87492a8a6931e543bd8282a68f00bc23992d2a68b012c11353438f2a20ac37253418c0e089299fc317042d483e2fd920e8873182421c533d84ae17cc18e808726771da410d5317809e4c5a912c5f524491a9e02486a6a673182402992b6a66f013c303833104514cd63eb8522a667013421a53318bde4bda997c60900a644ba996c3e721d5193e3278276a65700cc0465329805a4c9e02c808aa64b0cac114443980a610e2991c2b923e1))) (q (q (ReplayFast.packedGroup 6 0xa8c1968ccf0ae607342b481cf242200a4a71948929cb48f426754e381362c2aa70c3ad073644b41518cc3195e333c2b98569099e48f4a6fc6771851524621e839b075a44b41518cc3065a32bc66794df1b425304a489489008e329c13e88f8a983333c323839b075a44b415194c0a9bf10f42b985690cee537c614512d998630540e781cd225a52462558cb8a423109465f48f9839a073c47b88f900514826022949097ef10f46d045bf84964822196cccf195e0cb42df8bf7242217dc92a8da0a9bf48f426454db9a02356c98b8c76a9b30d1c64e521198522ffc6cc8d8500be118c01681cd039e12ac6b6912d19fa095c908935497ef0cb46658ccf02362fdaa45c20d26612fde5fb83ad0746488e89f91ed05b1487e90f8d6908de365290fc47308f235926c5c2a30cb1300e35e835c97ef53642df921f17ee2f4c0e681cf29b6333c6c58c030c8e17dc1d6839b2445300e90f8be30b7e2f4c6c58caf075a07341cd83a3039e0b5460182b5291644b424282a317be09f459e548b97ee522c5e954dba25a522e2558beea66317dc1d4856f0c8e179c36886cb0d11487e2df8caf039a073c90f824b2916306468b912d2989487e6578d8b199e17dc90f8c1900ba536c998921701161cb486491e524aa30b2a6ec08b231a4792a6dd21f0b7e30942379331183d487e90f94d99b16534e313845529a5535e33a8d64a49b017492691e4a9a74b1c667521f995e16fc6c58ccf0bee4cc492a802d243e0174045872d219247946ce84ab1ae153162558d12a663483c6c5521f9a2e19d4690520f8c4e483a6c5c5bf065a32bc6cc86751b1636e266bc2611aad16fe1968ccb266232bc66783ad073617dca6282a319ae2f4c90f94d317e6300c30c81cf039a44b45f7803917f616fc60594d58d8e30322dfc64308aa146c7818c070da24cdc5f585bf17ad487e60181cf039a44b41d683a30c52189c312921f17c60b5402782b517ae302c5f98bef0ad215842b78bfb0a56143c27c851b1705335e66b93310ae615a4a6a862709a5535666b9331199e17dca6994ca987b30646908d151b1e30f2a69c4890c85335e6678cd729a31154a67c5f70f6a190a90bc02d0066307a66bc4bb039e07341cd83ad298a0a8c8969331195e32e465f803300be485c3d987bb220a1cdc045826119661b4498b94c919ad485e66984bb197e186490b471b89f21c6aa66ccb908ba32faa65c5730ad2134aa64c171240631c2a63c25704c233b2a62c659199d530e16c9140a94f0e6c1d493712922013c19b5331999e191c99894a7298317dc32a54bf806200b460b54a7865a332a115c04f04554cc6667864707360eb41518fcd8c06194a196cccf075a07341cd81cf065a3f34998934f225a0a8c8d6534f89724d3c23a84691a454d3e5f9845b17dd4cc66678fcd0c8e0cb41d681cd0736073c8e08601225a488e151865aa383470423a847b1ac947065fb846d17dd3f361968caf238211f47e651c1995e19cc6014dc78ce635c2196cdc7195e0cb47e6c6731b593b063398d889b8f2f6c65791c11d82488c1328dc7097e12e462280a500b24ca439690c90e761fe406a8d15055e3f326e3cbdb195e47047608dc72447073c0e6912d195e307c998922318594cc63398caea44700cc9114ec1a38232bc5ed86731d82305c6168031244712e4a538c209d8332bc33991c117b609940168ec10972334a8e0ccaf0cee330a760d48704ca15cc2b485610ade4b249a8867300ba01646c48d151f9e31126e3c02d294d3706045805f197d36862b985690991363e0528ec09b17131c0894c4f84b24cc2196ccaf039a073c1968c4f17a62fbc8968bdf04b24cc433991211806201c0e781cd225a2f7c12c85ef237a3682627cc4f1971348e25c8d60989f32bc1328ccf075a07341cd81c9039e44b41518c4f182e17bc0188d23100e202489087350436023c1878195033e06946098c1100a24702691c1cf039a44b460b85ef0ce646f433b8c2d184212e46124c4f8c02313c0e781cd225a180433990f31a01313e132933126a219cc3b5805f0e6a19dc32b8c4f0c8e3622196ccaf065a333a221c05f08850cb66e38265065a1cbc39a91051012362c3c7432d9b8e09946e085ed065a441440386730f1e52d48de86770c2a348c6278d8f06923452627cc4f184a367499484c7188d313e25c84bb185a4ca46274d239ab6353425c8d4e865b099401985ed0f4a10bc29984f51966023c0458195065a01740e48d232446317a196c1c9011e06540cf934f068e056c1968ca0a69f0d1c62a4dc79b822f4c5f580391b8e09641268bdf17c64d3c3d2853317ae4cdc603534f8692302c30887a722ea19cc33b8c0317ee0d1c5ec8f0d09722fca6e3cdc70c221854605834917c5371e01c85ed039a072431e9279100e2f5c8829121085e14cc9b284f5180e2f7c196804f02bd37062f681cd0392098c6e0863d24f2201c404910522421cd49a78bd317ae00e49b2842f0a662f7c27a8c07009e0cc40af4dc184c6183c3098dc70e5e37049a78da197e619dc6d04dc7a20a362a6e0d34f1805362e30a86130c22183c33b94bf1b16300c5f98da189722fda6c5d2031b16371c6e084b91b41371e2ff8dc724aa370a6e3c5ff0d0a1b0c6e38d291b27191c8c74d8b9b1e362c6c954bf884a2fcc6c78d932406362e3618d8aa97b) (ReplayFast.packedGroup 6 0x4b2403d8613190a067c28e8f0d0f6e4474895912e98cf097c6534c418a2a31046338c812919319e5f58cb317fd310628a8d0f284e013c025800f0056014c8ee9489020a2f6c28a8d0f1882542c02c8c671b4a355c6148d6d08e606a4052808925f61cb46c2873b24e349c489f4c6780b253b41338c671a92354c0d2920d0f495226687800f23ba5222687cd0f17fe2f8c1288beaaa17356c1338db8988331341338c4099cb33945ef8be304862faaa84c2950cb1541e0758110a91315a42b994f5099d45c6a44917117fd538e02481108e3b1c7434954e1989a097c61d54bd9936097c64252098a2a2f6a896c2950ca9343e896920899cb343c12d824f19c9343e687824519d952366ab825f19d932061338c80a913522468e824519f95226129825f19c948266ab82531a1d45c65f1824717bd44b6133824f1a3932ce12e826717bd32065ff825b19f9289e0c181ba8fc318a496346178c060a7c1134515a25a523428a806f039a072c659820d06ae18a496594e319b64b1c6698cb90c2e11542469171198e32fc0c993630a3606543f08c568a2b52348968a270a2a3204659ccb319553206a5c8043039a0e6c0e483a30ac20ea42b7820d00e2538c1ae86c5066a14340af4a278a2a52346408cb319560834038862929c64b1c24681bb144d44b66598cab00e21454657832d241244b2659c515196609241219488a91b14546598ccb04ba098ca44cca7297232ba28ac37b0a29317e07d8101065914562b985690a2a317ca44806d00e201cc0378c8919160934a46548998be14540e681cb065a01040509209291232040c9834b22e15226a448347190a322c12c8c9aa4130a7c904548d9936527c2694c5fa97214540e681cb190201bc0c9834b068e329ca468c5ea9730114a13548d8ad215bc8b88d4f0a5545c62b4856f091a14aa28ac515001e011c020832d182a32e408684ab1985353e2fb930c944f15a42b781630a5a15842878cbf144e331a28ac51511f2194c0e681cf1a9d23e60e681cf0bbe1784014451580e623e408085150a95317e6558247199523e628a9171291a538428a81630ad215bc05088f901f652f4a44848d0a5a47a462f8003048252e469c54bd8ae607342b481cf041a5302a46d4e10a2a45c405094e3041a52328b8c5730ad245c2a44d48929795236249948d297b34f4a5e8d0aa9c314542b985690c06509c113829f22e20cb228ac109021a0cb404a807129c2180c11483290a2953868c894e12a0b17dca5486428a2b0424086832d00e601c40818af70ac215bc301841904521454196805702c615a42b7852d18be0814663830f144e31146b08c6f184202949274a2798ae289c65c5427852a509a62fc56f0ac2143c2b481630a5a346468a8d1318be289e28e84f90336289a355c6ab24c54c963039324aa07092c159819d26b654068c6822ea9ff117422054fd8ae615a491091f509a553ee0e681cf041a01fc01451878bea00fc8c38218a9eb0b1403b91dd29e953e6122808a8ee70ae430d8772a9ef162c0f854a388c6528aa7ac5730ad244fc26454f39a6a36748f28d16a9e342e420054ef9a7a11a469954ed88ea11f46b4513f80fe44faa74c79f07f953866578ccb049a32aaa6fd4df1a16099468e54df8496094c69e54ab8ae615a426754a584c2343aa4fc01d003e188c99851438bee1fba09bd143026d4786323862f07460ea42fb948b231e1ac41ae49078d6a14aa406c46710190cb6667832d11f22bdc4834d4f8ba2174c0144c178c2a3b6257bc601008e124421b4907920e23e41968caf075a0e6c57b820b041a0a8ca4488f7182e09f4081820d18320e8c0c68c0f056623ea60bc1c91112082c05c8c1695ef0cb46a7804300562bdc657949f182a32e462b8c4f0ed6448c8f08cc69a9f073c0e6802915ff2bfc6674c25a94a32e257fc5df0ba2194a57bcccb120f23e41968ccf0ae615a42fb84950c86188c313810309a523e666794ab29be23e408d8d9891f30cb457b820d29c6537c6b28caf199e07340e7863711f2180c0228229005210946be845b120e098c1ba8d4e920f109424b890691f3537c6578af729560cb410694e31aca333c3238561075a0e6c2b782a3184a3c1412c88f90086026c57e842d0cae2bfc2ff8514a9bf32bc33b8ccf15ee0cb410694e32956046ca6f84ab1ad9537ea558ccf29ae046c61454d78cee32baa60c029084a132aa55d4ab195e53046ce86731b315306657832d15ee52ac10694e329be12aca6b8d70a9572bdc1d683a30c52450407582d8984b309413e8f04a92b0deca30c183180548460989460a25b329c12a8cb295ef0cb46578ccf075a0e6c1d1912d0546530490882d51b422bdca4485f729565246246864295ef2bdc0e48a4901723052908d21129225252a60d2112922330c65794e92982538465754e9a92a53a4a75cd1d0ce63482a74c2b50cee36e2a70ccab056a334aa4ac4c7197d48461cd83ad225a0a8c661832d195e333ca709211292e48f4a4494e704fa53a42559494a9d3011c47c54e799ca0acc61d5211875a0e6c89682a3199e48442e985e10cad53966729489258633f2908ccc3195e53841d183ad05a60e6c89682a3065a333ca71921129ca522457b827d19e211b467e54e58ae615a4a7254e3839a073c21180470051484665783a3075a0b4ca48839b225a)) (q (ReplayFast.packedGroup 6 0xbc5e9850b09aa07240e780cb053e33c424e92808a1706c466781c9039e22bc065829f19e2316c300912f0a1633e43db8d0529ca460c3fd49a1934206c45ef872f1b812f7e0d88ccf0ae607242b485610ade073c89080cb04f20a7c3f48bdf259126866678647018a012c024804d03622684397808b00be017402d8d6118de33d468a8c930bda4d641a38d4c934306c46679121134231ac67885ef0436195c18e85ff1ae926868828bdf18de1e946c048178362333c0e481cf1a66017c40b808b0e5e1cd489088091342032ca5b91bc934306c46678279053e1fa467448178392073c40b47ab83861eac4d08ec117bf06c4a434bd984f2032a457c1c9039e22bc06580ff17ab0a7c78249a1999e00ac018867313412f4e2b981c90ad215842b781cf06564b224d0c1c9039e0cac68048af8392073c1958c3a8f57070c0d88ccf0392073c3d58817805600c4674832b853e032a0e1c32d038601dc5e9832b29d6342a195c1b1065a070c03b8bd3199e0cac40b88af134200b460d86731859268630a832d00ae06c4045872d219247c44d082b5230234ca4d0c1b10c2a46046c448af865a015c69e8c291a3a36e401694dc902f22bc4d088171b09268623489a097a7070c25f832d038601dc1958bd317aa34f46c28c291a3a00b42df4bd583620cac0e18bd3199e191c5ea86132302485c5ebc6010ca52f561958d330cee35f25e9d4a31b3211a46be49a188aa11d48928d609257180c92a48e58c8e466a457d19129de205c6c284751ac246b4760481788d2119c6d247ff9876486c68047aba9de34cc69e8d410c1e46023a2cd3d08ea34ba3a1c61b23ca08cc15c8c3e8e3b120c892471b988e345c38d82b32a011c6e9948c148e1f44343744693a1fa1ba2322cd170566311a195c32d00f2070e041810e8363333c0d881c32412537c322829b065a01fc0e192090c8a0a6c19694df00ee0caa322c6451a7a097c674464584ca095c67e432ba41215cc2b484d30c8e070c1d4856f29be19141a3869304ca095c67e860305360cb400f800f231e08a419583490d111a4e0e1864529de322c6998d3d2966097c3098ce90882180c14d87bb065a306c39b800f005a0224a58819718c51916322826704ca34aa322ccd71a79070e2fb925503860a6c196851517b61a4c322807700fe532a349c6cb0d2614540e1829b17b60cb403d8645293e0cb403e85730ad201d426946c5987a342a349c1c305360cb400785f704520dd41d183a906b9191632294a51a151916125824f1a55185e22584988537012c30b41c38a2a070c5f38bdf0a2a09543878bea8387070c67494c70da634220e1c25b04ae34ac3698d448363333c0e181b105365424653824519550a6e2b98569190a1f843a286450e860a6a322c7450e3a06c435286cb0d8a1914a138295001e529a14dc71d0e8a362428a87e1053636b42b98c850ac215a42b78c5108aa06c434994bf1a021c6c12d819f29b2356a3a2d1dd003e01ec8f0471b80b2370c97c91f68d2717dc3f08455190a15cc2b485610ade509c14a804f0d26003c11291f506ea31446d68d891b8631dc6b88d5b00b206a438d471d8ad2197c3f08c850ae61c743a1c489099d1c76642871c853707240e7829b0216126402680ca8e3b15cc2b4865f09a519166808dc304b61b2c6ad41b18a2a1c3c0d887e10a2a32142b7864517b201ec1ab91d523ea53f42b985692266133a322c51502c60e8c1d494d506b906c61d183a903620d641d183a90d960d8a0d8c51517c619140d88ce503d3013ca1341b18a2a2fec0e681cb0d964c5c0d88c0b17be187c38e8bef23d207a401f800f032614643688f03180d1c760e681c900a20dd40ab46458a2a19143498ce50e1f1b4c606469380a6509a322c51517de191436886c507460ea41ad464583d214545fd8bd7007a106c5f182050bee301c2f885330f4e1eac40b870f0d96302c30f86830d261ffc18e8645225a2f7a387c51507360ea46728337052a4dc20f4c51517f6115422c8d4f17e5070e6678515188232041098603284e0a5402794830056089418781c303d252745ff8bfb17ae301c2f6847125a61eac3a28817248a1a4c5ec86830696302a0f4cccb04a632aa0e1cccf1902180c14a8225061e3104a41942700a6013c289802b0096084c16f85150ad215bc1a38c85069214bc387871d038631346248c3518a6310ca7681e924051c7664d8c8f18aa325c6518ca10bda4d1c27c86832471070e02c81c31b4a35a46388db129da065c90694c88387070c28f8dbb1af231f42f6934703d3441c92241c3838607240e5871d040e082449588af11ca0f140f4941e8e3b1c7463e874318611c7638e8c7318f231aca7686111e051c763a18c29185e307ca7692030d061c723a1c19f00b202949278d6d1aea53b4921914501111c3e2b4856f0a5e00aca4e8bfb17ae2f4c5ec8bd51816106c92284f9023a0294030851f0e8626843874c8199024822642c10529e93206620851522e20d1ca5e8c671b4a320403f8d850a3a119c67e8031033e016c91f4c81988214548b88347297a319c67e80311b4a067c02d85690ade0d246dd852f19021cb4044845508ce20ec6c24c818a3e067c02d91750e761d1c9098d85227e0abc16294e122a605ba3dbc601084633e423e820d0ae607342b485610ade073c02894fb0052) (q (ReplayFast.packedGroup 6 0xf449ce83348d6719ac35986fa8e8b1d6c3a1c8370dd11cae35a86fa8e371614389c72b03e11b1633285e68d5b0f240eb46458d66485230cc3f9259915ce2ff8d92888700cc2f6881f0c2617b48de8033100e20148829175085e14ec221438987121f8a2b7c0310bde207a1d4c05d23e10e8e301829d044d0cb688291212449002602880088657123476f41c3807e17d421740f784a22eba02bc31d043500ae0158bdb00ae01b462f4057999e0ea422a832b00e6015c21580f71849015e66783a9065601cc2b9856900ae35a457b84ca80af333c1d4832b00e201bc039805715ee142a02bc5690ade14b41d183ad05a611540d88ccf0c324a0402b8d7d0386325428e8b0e80af015c22a81b1199e117c23b8c45184234546c280a522861dcc6c4432b88aa0cac0e685690ac2073c1968109250216cc30c842529f600a46618cb907460eb4169846b1a72312468c82b309ba252230cc6191b0235f42358d608c3318646b4845f1ac9186622c84571b29142e65c8cc708b232fa1d4c1b107520cb4084832b0ae607342b481cf29820e8c106818d11f632ac61c82b3195d0ea61d68569074615bc0e58073012a01c4037809305a614b45858fd5191632241598c3681ef450c03980f68657003c020832c845f03ec26541c38c8a34d207fc03f0bea086207bc5730ad201b4269402b999e070c07b84550bee1fbc07f8da1199e00ac07b80ff0386142ca6640ff8e8a03de657802b199e070c0d883ad039a0e8c0e780ff065603dc21294fb091212ec16984b9292e24fc014805700fa0e8ca4b83a901161cb4864822f0e8634a43698358845f08bc69040ff81fe03de07b8cbe81ff00ac07f88f90386333c2e2c5f70ca503fe2e281c3199e4874212802b29f632bc0d883ad0746015c03c82d301fe0a6c30c40ff803a189c21285f701fd186630c86751aca53cc01994928c3307240e78d011ae22f648c345c58b8a06c465780f7065a015c66781c30bee3084016808b0e5a43242a580771a2a479492a8d888b8b06c40158caf01ee0cb42e28057003e333c0e185f70c4e53ec03e807925fe485c36286191832304c607950318391866a6286ad0c3212ac64746c5865a007400f8ccf266252aa356c4ab1a911866a8184ab1885171602b801f1afa53ec03c871a81ff191c33786ad0bcd03de07f85c5242e52fc99781c30b8a03fc016802f1822309c02f81b1297e4c5c60e81a9011e1cb48ba91f718621894399911d2192333c015832b065a10f465784f50a9a14746098c3300ea01ec07b86c48b8b03fc0188ca70536333a195c031006607240e7850b242e0cac67840ff80be00ac0e181b1199e07240e785c50ff2186428580ff019609e414f808b0e5a45d43ff91871886486c6b846198ff22fda2e2cccf0386046c02f81b101161ccc3c9872d22ea4324397832d083a32bc0158ccf038617dc2b985690ac215bc3db86c500f646042de85c50c3230b46288c9d26aa02943ff87130452047418794db033a0dba362c43d0d8a525c9ab47b780be022c39690c9065a01dc66991e519551ab62b483a3075215bc35686ff0d9a1a2207bc5730ad2239407b84ca8a17123c95c402b995e003c0e183ad074600ac31487f92986003c196850b0f6e1fe6667811b038500ae3fc850b199e070c0d8811b001e0cb40268d131a2a11740158d210c3246023fcc50b199e070c0d894d1023600ac02e808b0e5a43248ba91e5232e36223dbc0ff1b41142e007832d0386333c3db87ab00ba189c0258049009a00ac00a8017199e17dc0d8921f0a161fe462d808b230e1cb413c90c923ca48f463b47f9809a487c02e804b005606c4667808b0e5e1cb488290c923ca1fe49a38cf91b5a461c13c923c8ff3012c66785f502363402285d21f00ba06c46678c6b19e235a42859263249a4cf43968d711aea432432385e70d0a35e430f87ed098e310a3dbc1c3001e0cb402587451956013401581b10f6e1fe445781a5011e1cbc88291211342352498f8cec9343003c196804d009600ac4d08cf102e252824d0c1b10ff64c446bd8d74915f35a467c8d53102f17d49ac47fb8bea4bd23fcc00f0c4e005c66783ad0746522c91147b7801e0cb40248c568f57189c24492c68e8b534c0e1450b834a35a20e1c083199e070c285845525021d14665847523824d3c6e3450b9996070c66781c9039e142ca6b87b7005600cc01887ab01961fec5ea47b7a9ae142c0e187b70ff2205c212843d29f601346918d648ff3070c28587b7084a1fe4a7d804d1b8e34ba3fcc1c30a16535c3db81b1199e1fe43fd8d9d0ce634d23fccd2f1a2622bc02e87f901151fee30093208ff334bca4b89a08f6f535c28581c30362333c0e481cf0ff61edc007805700f21fe425c80cb04f20a7c045918719d2539c4d047f99a6a1fe468b47b78ff6535c28587b7102f12e468b805d102e06c425c84c70ff3311ca4987f88f6f1feca6b850b084a070c0d887b71a1601745e9804918c64d3469c4bd3836207340e481cf0052032c1058279230e33a23dbc8af292e1edc02c808b13431cb486491f129d522be06687b78ce61eda3fdc50b29ae020c3fd84c70972045a40bc4b91a691fee1d683a30ff60b6489f47fb887a03343db8673221d1ede2b985690ac215bca4d8c508f570a6c678450b8386020c66787ab102e268401580330062) (ReplayFast.packedGroup 6 0x4d5e16386fca6ab15045dd53518d164eea883c4470b2a441a9a7c07b05ad37066e086f285971bdc165534d84e650b2902c7270cf5181e2cb8702844f0ccc30382268d2f0c0c34e869704753766370920485970b2c1ad418b83160614014464f9bce376c1238dd8815702ac327534589e215d299fc3b908051d3e1de8cd6835b1d3c0d6510d87e24432987c69f0af64c3a99ec607268a0cca8f8cda523e14cc63cd875e9b4b162c1f290b721663692994c3f32831181e1998607066d4c8e32c8f34a6431a9429a46eb878e0a0c8df86ea995f0c0c657531f866a0ecc109826904fd4c3e0aa90c0a5ff151c21684ff0aaa12b297ccd5705054bd61ef8402a5b31c1c89652c3819a4b0a969c3ed0e0e50e2966d0d725354b0e89f84cca57f167486752938e52210a946c25d1fcd49f61f083e315e937be7008def04ba381a931d211249f035c1ae51e9a3d2377c78b82531e8d49368718400a48b0eec921c12f21b148e61238f16a44b05fc9ff515387a208748a9522387d6104a90fc62f0cdd36c62c583e506060d6c90886a502c636c290ec26104ca092c7f840f581ea4b12224c4490999348e27786af0d2e348a90bc66d05b936b61f2858b1b5a50c290ac3c9251a4362899c3e5226548461818358a41b07ec03a90c2a4130f440a880c903b9399e78a8e6705723cda901c5590aba134a8f8c82b0dd1391e2238d858b2a1322380c3a705451b167238e0c8c6718cc6c246b38b361acc3628700a3db47b412d824f1df547b66ed82431bb147a68f48251049e379a8f4cf1f04ce376a0d5c3c9035643628dbc17b236e1eda8f0c127037947067fb8e0d04b63eaa8ddc25d1df546de1ae8633228201dc0fb51918de22ffc41e505987a208740a883329def416477b819d1c85460e18191718d6e0d6a8acc3c90f35454e02082a2a2971a9437a50dd805643728a2c07b23b944ce13682d31072033432f913329ed1dce10f8772a16b42d462d5133a16a50c2896c6b70fc544ae27d86e6a22f161c62d510f87ea436a886c6bd031e0d7267ac57b19e9441e957852c9c8f37f41238e469dbf0c0c6bd90dd0dbe3b7a7eac3bb19653f1e35f87029e07058c6474edf860643741f786e104753b062ca883a9cdb1a7c0a7833884eb09d43284dc7888e12626e1c4030f3e42ec3734dc1998e21126ddc447099936e621684b49b63301c6d6d0b503dd3696603937303dd36861088d169b3b50c488b94f69b33204c3564d1d8cda34726cac3bd1b130f7c6594d8580ee45026c0c35f227e48ca6bec6e104e20eca6bdc3d1043e1a7419a4d7982f24a4a6bac26b04fd35c63a990d89adb0ef46594d699a8a43626b2c21f0d3a0ce26b0c1730f1903d607a91b69ab713a48e840f38792356c86c40ed81e603b26adc8132535355e3bf87569aa7167c8674d4d827e05440144d498ab207926a2d0e30805350619c8d3d983e144a69cc3db07ba2b2a69ac62f1a6701ec8a04d2f874e0e6419a40ed81da00a2694c13b0051348e18386889a430cd419b804f044d24be49789330bcd34761fb8cf904da03e45f7835705b9346635a914a8ca3128c3284d17860a00a268ac69d0da9344e7b78f05048e3c6a687c04b25b5342e8718404993b327419d4d09876643a413885e69a0b42e41fe4d0186460eca67ed3d7080933e62cf83f90e0533d60aa81e499e30ca41534ced880a33a63cf8ce5a176325a607c57b181d335e9eb916299a71adc9294cc78f461002661c58903e132fe3868f9099674f5c2014caf87e20eca655c163037530b61e98c2c994f20443744ca3829e144a650c36d08091e6e85d86e88477179c3cd823b06b532761d382aa99370c941554c97877a1ba23cdc6b10d76179a3c0c79b0f0132561e98406992716542674c8f888e14c2645c3e3284532261e493a4990b2f8c9f94c8180764cf2221c45b088502b60e480ac98fb0ef4a3e4c7980ba52ba63bc467295931ce12c935098e311c49a64c6f807e4afa635c5f525b103de23880f698c7116c7364c5f8c0a10ca62dc3e327d12f9e2bd8be6927f0fac49f40578be6015a62bc05f29fd31561f9943298a70f0c9084c5189e2515a626c4e9289131262c49484988f162c9cf4c4587a64f1a3c5c3c10f15310e01d933e988317ec9874c3f80fe47b261ec05d264530ee01e92d29873018c7e3430184120c0261bc3c52901301e2c58c068d67166c3594c3588e6480a0b8c03d02e130ce037936298630f1c3754c2f87aa4dfa616c57b273130a612692c28fd701a43f54c2787d64a1a612c3cf03c12fbe2ce8bee801318140044c21884a53ea60fc05324f930762498ede907701fc41d4c1b80a646ea60ac3e5216e42cc60a4c1987d651ba60ac58b180e07bc35281630a5d304e26d85a89823449494082a2981f101c0f180a7222130360a981e49817162c4158837216e42cc3d181f128620adc8b14c0787ca1bc25ffc3c90ea642ec86c93c325352fee0978bf7879243625f9c59107e61bfa5f7c3f501f207fa5f5c5830b4d2f9e0aa869f0a212f8e063942897bf1fc42d34bd98d6e0d725eac5810b4d2f4e0c792c4975f0f4c0f04137814a00d409b4b0f8b12059c0f749a181d2044249fc2fb082923e62c285a909a21fc432f90b722b2239606681f0915f16743ffc0e921851fe68a786f08fc7167c1fc86fe8f6f05ec1f883588ee7))))) (q (q (q (ReplayFast.packedGroup 6 0x377479982531e290c1e18384eaaa3f11d48364caf839632baa8ec3d105260cc40ee4e019a9a101a293ce010a4d546e10782a4aa33492436c52f5877a4bd2a8bc54915b5318e02f8c62860b13c41825515986e1d6c41b9160aa27449421987150c0a0ce2a88c5f90bfa0cd2a87ce0708695436a868a190a7e2ed2a86c5450a6e286a90ec3df1b8538762c183df077a457264ec0531939381e1e98151009a0772700d21d1c0e09341318e009c0f487470382491c39542e0ac82269b430f4c6d08337066a082c6a65509877a523aa54c16305094b961f08284a4732ad461b8a3a860b0c1497246998b9652a2275c69909d537fe03b8dfe9fcf48e477f4fbd8b3633e41fc924903f534261e88d089f4b010408a4e11a102423c2348e3a9bff166c06b83f30e0534a60218d29014137de0a58054850b161414281ee9a030c9c68041b38dba0c0c0d94df180ce08d26f7cdf71bfe37c4123825f1bdd37fe6fb826704a237ba6f8cdf104a63e7a6fbcdf71bfe090c12d8dee9bff3fc41228e1c9bef3ef47d2824f1bed32761e8804d00a23272293c5271fc23f9c1338dfe8a4f149c70882511c1d149e129824f202d130e29384c2aa03180432d54f784863bf2a69c3d30392345e8748d1707653c8e15b82b31e45534686b84049b870ef46e147138b0a0f7438954cd8b0a07b2a34c58507ba51a2291c5810a4552061e38b3a9b3b42cc85b826d05ee0fbc6ce54718af630ba9e1c0e928e11a5634a93c2a74b30dc871933e8ef71deca05484587b6162c17883b704d6316c41e884521fe53443d193a506220ffaa0fc3f1115d505e1ef83dd15e9503607491d8a4fb02e4a40520587c22c3a208d45d082145be902884084ff09fc8b7941e8ef7527c3bd4411a82e10427dbc2a9009e4f2a208c41117562c7453f8fb7163a49f41e68390a4fb2d341778fc38cb2411a7dbc7ff15ae0f9416f82fb05f22d345b88d578cc60f14a06441187ce1ffca708d5706ca10449b48417076a0f3416f82f91f6e49f454f8a4314ca29cc1f2858b1f8549f67db94cd16d22e3410a826b24fa35d4a7b916f8efe0c4c419916ea99b3edca84858b0f3654045a14fc38cc60d9410a826b04fe507c87f94d29f6f2cdc5568b0316220f942c594cd107a316a409c14d038110466ab836507ce3f0c20883cd10260dac7db8a029f870b7c17d82f910260daca8689d49027204c52a4fb7842a0bbc7db4d579aae53ea409c3c1160627dc096881321b1355e6ab83771e9d355e17c82fb05be3f0c5c68b37153e2da451883c1042a04b46ba8d5721b13f0e17d950b14aa3f0c532550b85f20bec16f950b13ee543650195031419542e3ff82df05f60be4a84858b078204b486c87510eb642cc41b8c5b21e22d0aa84caad157a2b2ca81c21504d63222a80c21529ff43c4419877f29fb02e41404fc3842a0de47e154fb86f2105aa7bc3c10f2a507c415831922dd1e6e3cd8c5aa9eb198c76847ff8b3a0fac3ff4813902643c2a79d3c721e117762ff85dd0ca553be8e3937703b90d3e1a7911e989b15ec62654ed8af6143a911c0c9028a07721a5c7e3079e488c1fc859f069607eaa55c3ed29552e8e0978ba2a9d7131c25f8496a9cf0844012801d03260d8a0eac59b0972075228ac51505554e261e09388a9cb085459254e1838a071c52154df8bfe1a8aa6ec69f277130362bd83d50192303254bc12d152d506e1f79484a68708547894fc3a0c2506c7e1427b877e09ec18c83112685536e0fe8abca9b31af40c9524b842a3bf21c8c3e7072108c62ca8c14840b08149258230a9af114404046af8d5e13bc29554d58262517aa69c83d0f0a1bd435282fea9a309ac1df83928dcb42ec37290ff07260c5413f54cd84d60f1c87f8393062235d2685c3691a161e2aa65ceff2833506486c492b92560a8aa63c3f30b36531c3328702a9931adc38154c78b36179c322866b0e05531635f91e2a98745643cf54c1872e0aa2a41c2f507d2520a899c3ef22654a3e2ac928e9b830f7c6e044f389e61a22a5fccc70de552f685b90b31b390c7e3488131063d52de223849c952f04c454b5433a5361a94a1954b387861ba2a58d3f310264fda663c3c9198d52761b4924d0f15331e41e8845059a331a1c8c37908210bfe1c882ff293952be2e5866ea95b0c241ae54ab879a1052a52d0b721664e64a1880cd2949529e2c48bd0a94b197c16e54a387e63f1aa50c39706b9527e8598c5aa903502c6ab948085970e9c165545b87e61adc38386fea56b0f9c38386b72569508e1f986b70e0e516a0d6c1ad0ea90b361e4942281570b34055549d86b608b415d43fd87ba0ff2a4dc3dd0805525e15194938c06521aa46c04b291717f41145489857e4a5aa43c0450451521685b90b31b4a0e9c6ce548384da456441e875f1b39515e0f7851f0de1360635e81831b0150e62fe82a6a8671a2c36b542d830616548f154238ea642ec86c831b2535506618e929aa7ff1a6c36d53f3878204d486c4d9d87ca3672758c31d1d614ace02992b2a7d30d9c80d53c7906a1ca43c553c38d36179a9ddc58b03dd48e691c8f46a74b0ee413f428387720a0a9cfc00f02b14e762c583e503dd4e661f294f6a67b0f4c99e5381844e01141994c0382c6300a99ec147267a50a29bfc4b5270245829b9d4310f371e6c41e53638cb23e429acc1a91c91) (ReplayFast.packedGroup 6 0x3d54ae5845b1ef1572e2128f62888b187422249078b2e241aaa7c4250852553a8d2c6531f1932e627c8ea09823177c2ac85d9084a009c00f8423085213842dd9285207603ac24c84970cde027c37b8fcf0a561b4c0c9835e95ff0fd486145adaad2177c2e88425084616b457f8c110ca612647ac8f710956394407d9284982316b48b64aff8a16469445345ad89be142cab48aff114e15e421384290b5a163c2ba45ad8bbe17443298cd08a1710942118cb91822142c2d64c11884a330422d95c9199916b6ae585ad084a572460845ad884e10a42d685af0ae9572e65c8f6b884a3dac22c8f80997332e421284231ea2117c7aa5569aad2109421195c92b963d447ab84651ea9572eab495cb08b65736ae485df0ba2194c7c155cbaad21094ae48f6508e23d8aae4c4550bb2174432155c7ab6e2fda1c9c20704120e4aae2c2eb22c557069ea93c8ab770be48575569ab7655a42ef85d109c2194c7b84907884a10a4483503b89c2570265cd5c52076108c2d685af197632e486f55c588463d4aae0c425084e1674ae055c38eaa1f4428055c181d2132a20ac3cb082956fe1ef8400ab77177c2e886532b7a108c7ac4875a2b21fca438c871134e151404f887490e314dc29f809f10e155a6ab4899b079256ecabf55bd89563662addc5850b06237ca06899eaad355a44c985df0ba2108c3298f7b24f63d62ab4c423085215dcab4850f2b731a2c09380f2aad3108c2149568ab6f1d6c41b93c89b3336649e4527b89ee13e4079503b88463d7a772d03b0a423b921a1c34324f556d6098812d14a156ce58c8a4b025e27baad8c071246956be02c847b011556b602d8031033a096c04650579d72068c82b55ab87de44e292cc3cf181d30466088f791eda11847b14ec7a4b23b1c28f8f68a4b3147428d8ed29eb73d6c74c84f71d453d6e27d84f91eb53d1e28793d10a2130466088f6f08ca3d82608c47708be3d92284c5091e660974795450984b209547a345078bfe10cc284850724b2194c32c85ad0c96166c38682fb079a3042a57c647295e194a33ec2e90cf956a601f842e9843014c7e68c212671569e1e490e5279144d61ba9134ab4b16cc38650f5890e44927e6cfcd19a10b1616295368a6714cc87a878eab4709346565119875e0e9488c913ea35315c48d455a180ca4992acfccad04a232d2930c1a124c156761c286e898af184c62b559b80be00bc0d1808ca417482c0b8559996521a4458b521f8dc21b74163921e9f9b1b847e65315809e4c52acbcb2f0cc62c2aacac109020602ba6d3cd831b4e1184ac0559380b6067499555318dc21b7c2129530ab232fe423b8bfca65711d4995558f9b4e11a45fe558dab1a35ac2368d96ab1b11c423b8d66ab171ae42955589ab12116c2328d6aab13360c2388d62ab0f2bdc6df5585a32e36426bfcd8715ee35faac1cd5915ee3542ac0cdab15ee365a865c621048230e486580feaaff136c387557d879e0772222c0690a421112abdc64f04be094c77d54e38086538a15ec3db05d6100c1c382bcaaf3198c26851c187ba16148af508b878e1c3a83cc5850e1d41ae3cf87a102c31d4c85d87c902c24a6a721c12f17ee4404ab54e398b260fac0fd451780de010c28b4e2f9c5e390c71c47698ed24c42312d5630c4a190a6fed1c1049e090c6fe4e43a0d611cc8454e2f9c5e390c22e90789c5f11642338e2eaaef115421b535d84864d72a7cc03129f155d60cf851d0a9955ce02e824b0115343e1498d0ea32b18848ca55718d8e1b2c7a7556f9dfe3c5c1228dde9f83096c7244fb99f823ee427b8fbaaadb456441e4d69877a35a2ab5c53717a938863a98bf69c2f385c27b8e20aad315dc286514f8b0a16a48a78c06aacf559c6fc8e1f04863822ab3d56704b6093c7d355679f7e09147f9556584c2096c7da47f98b061fe2ab1c6c70bee3e42ab0c0712281557e0868416aabb1af441d539f80364e7aaadc3e706f2103aaacc577218151fe008800f013a204a92cd47f0ca61b8492c520797ee481c0f755578f16481c587555589be45b2a97c2f1267d4ee61818373277151261de82f127ae4cfaa00d3f70d2250029a6c077227107ce1f281f2a30754bc2664d6186ea460a63bc57b289115be12f856e927f00c463b4669827a358202bc03b00ad13ce1e6893e81e303c49a6430d861a13ca13ac66904e949a61299268a6a7094c9a948f987ca23e29bac58b26e9503e174940eaaa70ef49ef54678b16519a9e6c3d52799477e03a91de904f106c4135551aaa22eb42a28a16aaa315242a18a18aa870eecaa1500384b209048014a53938e14fc52947738bf21dcaaa7c6bd0a55302e1ed8c0aa2a3160c8a885a6aa9b38a42368e3eaa97133c25280caaa93060c9194d3d829e1a7c69e8e6caa8f160c2c28aae8d271a4c2d35545aa8a265c29b89929bef08746fb4e6d870239b200cc019001e032aaa2c53d0a86269aaa1d24d03ad0c1609d8304aa83160c2c2858115e554fe302912eaa7b0f74587553b80f646caa9cc59509a554de2b38571099d54d62ca852caa6701f422955318c6a179aa97cc9308a5327664e8434a9d31ba485d83df29d154b62c1915eaa57172c2295529878a43623fcc7f90b51549e1cf8395066954960a381c0aa4704840ac551b8416546aa90c5670ae213228ccc3cb233133d61e98cf489d7)) (q (ReplayFast.packedGroup 6 0x177c747866f01d616b41178425002e109c01184e10996159c2b4859523da0454065826d116a45f48a683cd068547b62ec85df1d1e19bc075842509c216b411784270996165417c88b4a1730f3c2074e8f8b5a108c117493d83463a3a211d40d0845241e07391d891d733943f948d38f421f24609442388465172428d53d2172523a211c90723da076ca118cd30846214446688d311b223ac93583c307b6160429f915c8847334c0ed8027003e241c0c986b7127a5724211886b02ce265a211c027003e005c01184230da608fc1af493d8b0a508c669893d216e4ade3f88c12927b161485381ef07c224f2935c8cd05d623628f6c1db004e007c1ba8bd9120e064a608cc1121bd108e212842309c2125a8d2c58522b70ef4abf50e3a172458a870c3bd20f1415e1dd91c09ed7108c7b58f5e916b55a4ae588b51f330ef4ae94ca38e46325a4e1c3ed13853226ab4889897cf55a444349c38e0e50424dbc7c70fed1d7629f875d2a7926b68ad840093374a843f9475d8eba16921c8c3f306f21adca50839093130f84aab496b9f9a4ada4a6c69f194524be31d868091774fcc9e985028bc71a447514337804e005c1ea80c728e205740ee422f845e177c2ec85d10bc655a445d8337077a0f0c1e3898912d624bc06382fb0ca63a8443cccf125550cde2ef85d90ba20cdc3298f910e0e270c43c82f9129a19bc3318f8a90f355a445d8871879e556a19bc989066e266c438887906d24f5cab488bb0bbe17642e885e3080a0bc4a38892e93370c3c2ef85d10bc626b4351869123490cde374896b2ad222ec19b8c2d13590cde4b5899b10f20c0c1ba88310fa255a445d833712d6266c2ef85d10ca632fc1ba801f17b2241ca0f91b2866f0f4c11785df0ba20cdc329868b1d7a517c3868907136d266eab488bb045e177c2e8814717c6195475048a39eb63a7227ed3c921de50c2214c26b05ca3222117c22f114622ea117c4fd0852049c0ed8879135a04c44b583d3084a109c64a81dd0ab204241174429824e10a227ec1db10f2049c21284232b92266c24d88a3117610a44d6813112d613f42ef85d10846194c71684f91c8110a6211842929d913f60ed8879034a228c45d842917ce26b47cc85df0ba2108c329909f09fa41da7ccc1db10f2069409385df0ba21b4432990569147076c43c81270846228c09685130d3e25aa4bec3cb12f93df61fc946e9e971ba441987c709692f6618183f317b13c9622e8de69e1f0ef49ee4cb9878643849fb4c77a1c643624bec30306e20cda4aec30306e224ce1f38358922b0faca0e490f86fe5082453d1010b55228e4d6812f10f1224e1f19150911b37b41228f2883b717442f18423085221c4453830f111a076cab488a318ee25f435186911f31076e43885ad111a076cab488a30392109c214870d0dba49aa446c8a7061e16b42ec85d1003e005c2f1842308520e0c114888d122a55a445d8c77135a1a8c3488f4b1e1e095412182151e723c9449982f5228122364538383121e0fb4383941108260f342e88017061e08a4ab48f13111a0854449490f921e229c1e1895d1366160c38784250846135404f8498936755a4460495d8ba2005c453830f04520e0c21285e3084610a463b86a312ba32e44d985372a9226f265cc8a7188b0f0c4d3c5832afd25767be8f4506323c1a487c8a7061e16b4ae485d1084a178c4cd890f184a264c35186911efa5524aa2490fab92409a453d5c9114e409cae48871114e25dc4ae8c25028e264c2ef85d10846194c7ac8cb91ef5229e4389569114e55a41c1890f0bbe1744329896589b613847b84959813e0702487c5ad12d6575c45d490ba3da55ba453c1db12b243544514871914e0ef42d6887112d6553cae9896490e321c41de9569134e22341b38401291e0f7c4438d53118123be3f990bb27ed21c61de88a7134e23bcaa78423085231dc622890f121616049fb90fd10e131161b382f3080923be2d6896b122a0d9c200948f07be23bc6a989c2934f229c2d6842308521e7c85d8c45134e25ac63b93f71359269e62287a10f921e7c85d88a72a9e10a48bb868b23a221c42c089a727ee2592438d5c92a4a109421185a70b5213544388498988b1e843e4954f2ad216b445d88b5115b160460948a7aa9e55a42d68423188a22ec45a8581114e1e7c3d090bb0f9245dc2d3868b0a6e328c4564c45870257543458303188921c64389544abaf16b4ae490a1133557568bb88370f46229aa92c9972a8a2f52453c3812ad2229c97a952505e62232a92c303002e0f4c0a38be3044d229e18195692b9217642e8801f002e5494453899f03920f4c0a386dd1ac24adc1995525aa9e0ef4ab485ad013e549445d95d3116935861f98d60aba71604abf554f884a55229fdc3812143027ca924eb98e1a1b5a6d4c58327f5076e2d68989084610a40ed8da9130614dc29f897d10ce31dcae54da98ab2553a0edd5d30b5a26242ef85d10846194c83b8da921421c3448389830b02168c3f887f321761b8c9e488a30af625f427384fd0f2e3ae425481db1cc1574e2d684db1311573625f85b8a04f55a4453500984b209048044ee59dca409aae5d569114545f61f4917cab93572cae484652b99572621195c9084a3d42ae4d5cb08b211c421295c91ec957462bc85b4ab9f1c347c055cb8ba211542ec86430846) (q (ReplayFast.packedGroup 6 0x14ac7e6898f100e2014890897719ee313c0848c2292ef49b476e8d1a8c17182c5fa926d17f924167e68ca919ba330466485ef2426479ca5a42198406338c02b82190c161b2416f911917ba20042b3856d0a562cac6648cc10a3614741a38ca48c2318445fa480188fa11a46c1461188ca2ff2305cfcd04b209945f042198d923f34ad88219195233746648c591976096430892788407080c6584219802e56c4038820d075e15c41d5856d008e0d1caca8a208407338c02b88f90c16080c4008219021a241210cc24708fa11a40188d83097236bc10c8c3d0976312a10cc7712242086413c86591b5524163708bfd08e22fc45eb8c009003091c30a863d10121cd4482860d80ba53e2101cce30dba015c36486cf11f2080c30588f50c1a32b466e8cd9243e1a0c66a880104be24160868bdc90031844a5a8905165e2004403460d8ace15b44bb8d1b021a563c3068d8292ef159c2b6846508fa25dc086860d17e925de0868be48c171b3c4c9405799c623d4305897700ad207647a8ccc900319844004057932e34fc69b805708ee34ea02bc9971a7e3f3467585ef1a1a091c30a86cf0c7a350c40388052242432402b881d18ca323428b8805219234fc686926917d1265e2b3855f0dba1034ad249939f9a17bc2f58d06931f4d2c31e86111a4d260eac8847b08fa365a4bbc60b12ee487c65849778c1632c4a9082c5858a44fa306c3470c1925c666a86731999251e2af856d1ca91836297883a8c1723d4305860d1b6e183433b8d9a8c1b0b7c30686e12a0118367e683af073a0a8c94082a48c1723d4666860b05be3f3433b8f0504b218343398d9e8c1b359c3068bf9128e254613c8658928f3f34782803f0dc21fa43b58653224617fc6d18c351b2d183630689249287174c32949259f9a0ebc1ce8d8a8c1b0ebc2b383a50ada183407d91a905a620ec1a483470a5d23e67e68ca88c1b1b74a57460b9ade23d46718fcd1b3633fc6db825908da1b3c00b8db71f9a1b8436f860b1b7e23e430686150bce083468f48f99f9a33fc01f85331b5523d63698ce291bf0c6458b48d9874a0eac352835a919b0da442848c1874e0e641994899aac6190a443c2150501220600b80c3255121ae7628ddf032e3a5a433c01729c600a405e815690bb56d4ad945d9aa1a176241cc0170c06364a3aec01323b5177e8488e61095641da2eccbb7177614ec50e45d189c2127a275c4eb0ba2379c1258f1e8ba309941268dda8b5b0d9c17684048a170dcc97544bd876e4fb2213c0e728e5076e3e887c4802f076c00b44258f3a523a211ce4d0fe508be13682f705b1009e1db83690801007ea3491c5056e454200bc027045e108c00f80170e1a3daa013c50b003f53b400b801f12ee40ec00b8423131e23641f28867097a109421384e11c8e13344c180cd0a7e526200fc423084a109c2d685d90ba221ac4cf88df003e1354609875d0fe2265c2ca9466803f237c43584bd084a009c00f8427099213342ca80eb0326265c4a1816729e9174625e84250ba213842dd45d1884616842ef8c2f0ba1177e21284bd09c2133407580cd0bb226ca2d6c59d0b5917462ef85d10cb6005c65f45ad8396108c25e8aff2076267c4a183df204e198c66a915121be15ec4c94337877656fa00bc92505f616b411784bd0ffe3a3c2ec8337002e20e442e8e6713652176492833705f6177c2e880c70ca60e0c9554337924a0bec1e685df0ba221740638653254a0cda42ec88717ce16b411787ff1d1e17642d487f12166249425e885d11ea316c9d688cc90bb2f9c2d6822f0ffe3a3c2ec85a90fe242cc85b84bd084a109c44c885d07c2316c0f781f11102059c0669539137922665f385ad045e1ffc74785d90b521fcc3a9892505f623e4440878b215e25c242ed0b7084a109c4a8885d07ca519c5878595128d221e5f385ad045e1ffc74785d90b521fc485989251182221c62d88f911310cde49282fb0bbe174406390b9066e55f43298cf097cf249425e84d5084a16ec6178425097a135426680eb019a109c264859b0afe1ffc4d9cbe71366322485a9398a01f0f9c807541186e244c211fc58318b5008e1f19578802f24949e98027003e005c011823e90730fa417a88389e473c9c7c982b91cd1399e06684bd19123c8c733528d818e0a8a8bec3c52485264eae48992a01f0dc49854e139c263ed47df82611bf1384e7098e1f04ae4062709d56504aa384a492c5ad045e108ca9284d5097a1094213900f0ffe249426980eb22f92496117857f1249403e2709524924b16a43f990bb2b9224927f8c6c5048a097c807488d911a3c4a7cecf9d251a095412c82411fe14a36a088243251945f6ae4917d133e198c4a14dfd9bfa3d3aaa7c0eb05ad24968b08924aa8b03ac26655258bbe174432b8f710b5a136c11742a5875e0a92a76c5ad045d50861f881faa8233f841239016a7bb14dc2d149939326151443553d386ee4532682cd052a794e6e3488ebea4fb229c3c54aff81ce2bfa728c4ab1ca116de38285b6a4d70f74a9751ed85f60f349cd42a59f9a0a92608c09f022d22d61e2927c8bb3160c2c288f4897b3a3c2d6822f0cbe177c2ec866f116a47b426d81c90ba2194c7b88f9119a212f460851ed83fa45f245ac5df0bb23a3c33781fd0cbe22d48bec5ad045e57244cf88df07ca136c26848b58bb2) (ReplayFast.packedGroup 6 0x23d600b8d1691bf005ca6948d9802e34a23f0c0171a991a5600b86948317005c0c54791802e35e23c7c017298d03d600b80f48d2f005c34b46b3802e1aca076c01701d91cae00b8ede8d57005c6074645802e1912353c0171b2515ce00b85728477005c11d4187802e061a0a6c01702991a4e00b91108c67005c3534611802e4f9a302c017190917a600b91de8bcf005c97045c5802e46722b8c017231d15b600b85e68053005c0144507a6a61832269c5970e5513260238487086d110e1ba91308757013c95e42d58d564d1a10dc5830d2503de273940080cf011c21a405781ee019c2e2863700ae338c10d86d92aba15c41ce8567074a1b741d58fcf0996487c16a43ab8ae2159c26980eb0c65086e00b820d0dc215c436f839d0ace0e9436e86052a62463c26984c9020a0b52101c03100b6023207bc3ab00ce08342e280571f9a110c67d8d551ad6141ca9880f70e5e201c10d9249193256b45fe82031a7619cc6d784b90cee365a10dcfcd19f6355412e85ef296a36d207bcfcd19f600fc6aa825d0bde448410d80f70fc1141e7e68cfb1aaa09742f786df1b0631ac8de830f0fc2201c88295a909ea03dc35144438756171402b8ce30a0e23e42f784431a96358c12e8613237a201c4028809224245d439a916b1e1a24fc6368c910a2e2fc2221ccb50bde097487c856d0c22110c6c685e9007e17bc36f9105224256a410d84f5061e1a8c2ff8d868c2317bc36f8bf5181231ac8de830f100e4414ad484f50d4617fc600456d8ada33022f4c807296a1b0c6c8456d84ba4b5487c85ef0c2631ac8de830f100e201488291752b523c3427a856d065a320a2b6c6df18f61a8c2ff8c74865b047c0d780430659141e47c8067041a54c41d585c500ae141c101856d243e32ec12e85e90c2203fc3b591210e6a201c3c794b50c1e30146e295932492327a308c2790cb233422b6cd4b17da00fc12f921f1aba183c2998d590bfe357a283c0670b8a015c2838d2d223219dc6a84507802e019c41d8635075608342e2863700ae1b842b383a50dba15b412e913f165e51ec35e8aa70db2305434b869510562c5c9fb8b288757019c2e283ab2b1a562425c850708fa11c45f882030c2234c2283d5892b1a12e46b5847517fa080c3c843ab8b8a019c10683ab0a0e54c43008daa8a0f18dc6c18da72b1d0eae23e846508ee0eac6bf8bf487570834a98860108fa30044b891190407043410140f78bfe36aa033c5c500ae338c1d8806701ee260c46c88df075623d45fe8c0908e22fc42838c0091eb0ec423e84751b6635ac2838daa91bf355423e8bec91b32f9423e8d1a87570eac1d288d917fa119447a8bf524920d6246ccfcd2b3e11f42348cfb1b0600c498888f50ece49248649229193120762c1882b106a42cc3e486f30ce216a23c9d0ef180d03de2e280571f9a019c6718cb50f262ff467d88df11b203da3c9cfcd2b3e2f7465481a90ade23642f78cc119ba49243c947918c2234ea16ac40f09c61c32033c5c500ae0b5465a80670a2e23e4664881d18b21dd68b581a7062e1e423b7caf71f1d03de3618db480cf33246568cb51906019c07b8cbb008e43344a342d58b8a015c7e689930eea33bc67d8ce704a21dbc16a8517190e019c07b823519e611dc7828af719fd1dbe7e68cef19ce094467d8905190e06843b749059f9a341c67d83ab073a0cd431b85710ace157c2b685170a22317427d8b9908ca1b6492492c88eeb015c2e286370eea25dc28b82d5120a1b64924898f1a4a13ec63049058abe15b41d585170a220b547e6839d066a18dc5cc95191209263e2e280570eea20744c989052696201c890821b000208d2482c9052b1125de40e86370fc21b649248d8318d635ac482c04706c206bc4a3477580ae17143ba881d13261e4e6568df119051dd64bb84d5199211c43ba95831a951dd640e8cad190618540d092f10eea1e4c1b789050632561a4bbd58d008e563495c89719b5611dc6cd481d84ba091c688460b8c1623e23f0cd55063236ca305c60b196917161d58ccd19c620742e286c7074a015c366835b1f9a0eac1ce8335075e15c42b383a50abe15b431481070fc2190c155835d0bf6145c28682d5223635bc61589711b5613dc6df4971969202e453d45c5999a015c2e2862511ea1f8460048f5874a0eac1ad45c5999a338c02b85c491bf3f341d5839d066a35546d9825b11bd17167e68ca90c4a17142fd864307560e94314835a8b8b1b844b885c511e925c612d8cb491eb15b4366855f0a1a3f341d5839d066a23d466c83a507560c64acc8b191b5606a429c89ef28c22c6a482cd4b063235da47ac56d0abe14346af95991aaa352c2398bec903b338c02b83a5073a103c36e870d0abe0cf2400c6e10b89182e18c8cd885ab3f3416a8cef1a0e0c6c62e42d5a2f60c6418e8c68858b2a4c5cf94b117890866a588ae484074b2c1624057903a080c3058057043211f440084b90ce636ba10ccce30d9e264c36482190406182cad18057131e202439a82d50972241216ac2df1f9a0ebc1d286dd05aa565c656860d1a05182e101805711ea182c25c89708c2319cc6d78dbd08e22bdc6b9460b80ae182c308958909aa2bdc6c384652b025622305c2030432015c67195a30d9e1b244c9898f100a45d430595851a4d182e2b685670a56568c305856d0ace)))) (q (q (ReplayFast.packedGroup 6 0x178c6438e6d111e22a21acc20d06f6322445882110f6e220c2c483dd077a082c64888a91cda226c1ac816319590d66106821106b246d41f98895117a302c64b4cad87ba32b462e4c918b120834108820b0a6e169c14287f302c642ec1ac86e727ee0e5434583351135321e106837b191222c410887b71106162410585e307a235847368333066a22f445481270d16139c373882b106242dc85987d1180e140c28f81ee911f223c106821106f61edc441858907ba0ef464388b70a6e45741768888990f0834108837b0f6e220c1fd85e31ac222f4643882b2166301c35288db18b62252643c20d07f6178c6b088bd111e08441bd87b71106082c618868b2a4e36c218fcc8707160c7a637c27d18dd3236966840092db0eec92692448573058c29242b785720adc7f143f5841a083c1fa896c989715142d348c9989623244364c4b991a32ec4af49af8b0a267e1e3957e9237267c48d82f11271267e17282eb123d25e61e1879a92670f9c49985e10ba6195466841b5802a00940da8156926700ac49990e892db039c16949379f4609347e84933926617842e9893712da195479a496d8bc2174c10682410caa3c8249bc20b0bc2174c32a8f0a926723dc1e795151111232642f81351091228e2c7874c90c713948d7465b804a232400a85e3126e0f3c0ab88630e1617842e985e51266164c625874d0b6a10ec32d88a310be212443681351d41228e451895f115204b475049338bc623241bc8932926f178c38593a090c7178c1e685e10ba60bec47345e3919224dc9bc886312aa174c00a80250bca1a8c0ae85e312f124dea1288c90ba6005401285e502ae4de43518c91135e226c4af812f248a267c3a99387196a1e7c49b896d05d64bd24d7c9af026232ee09688a8935f3a8c34893e5135d0a0e41988370efe1e8c141838d07fd32d6382912c8bc704c42f14cb18af25552451cc8d114532464648c9110d932a6a5989548c9f55ec3278f1f048a3c2263bc75321760b34a6549738bc2174c1ea88e78ca6546a46dc20d04224ab2464c9731192239c46d8383120525ce47388c912061c2c1c1955f235d239e46485d3002a32a41c1897311ce13942dc86d318ee127a473c8c919520e0c2ed85d311cd25ce2ed85d3013e239e32189730c76138c4b985d3002a239a654c5db0ba6083400a820b11b6027c3218f9d021a46bc4b9863b11cf163c32e843712f21364216906e91b7070419e8015004a15dc2bc815e919332a49d388cf19620ef42ed85d3041a007410588c306ce0dec6448cb51192236c22986430c7637bc8269055021a117c82848c9841a0dec64488e706ce084410584e5013e16e46f787052ae2327c478835b27da161c1f7879d293e232265ac5db0ba608341058f9d1f5a3f843218245013e383a658c2f3118532b61b38888995333a41ee83bd291e100c65482f311fd32a616f820d06ce4f9448b926b05d623dc89988fa98ef10ec19e4933841a0074012821107ce31dc4994ca5800606f2499c20d042224ca4d7c8a917ba26ba64fc3dd07be23c20c7c20d04220fc40c786bd06c532661ef8c87990a4fda4cfc20d1922267c3828c8729622554467896d07ba162c5f6920706ca058c0b387a912c1321e44d889f110622f49fb83dd0d224874a2482eb1056223c6ce8894933f32442e985e509ea1a8c012801502ae267c9cd889a933f32644aa88cf248a1d443a990b70f3e54f44b083dd133e321c4b68365066d326634885d30bca13d43518ebe9923217ca588848991b04bc098889a9913060c3d44c87841a267c3d4896d02c64eea2d8c58f09be16c2642c8370f46009a641c5972989056600a80250422082c19a83330d3e0562636c20d04221af41ad49bf91e2429c4df4c6b98d631b263dd4a50f3931dea6c835a98eb3c2c13e8f3498db08341058eff1e2e09047954c6b841a082ca7b8f1485b30fbc13682d903920f541d98309061620e406080c9005103b607691d898d301d403e928498cb1614abf46a785b21a9c1694c618606437436f8fcd054a15cc19a41ad835a2fda62ed4f103dd31664a691251cd9312e3a686a297e70f6c17193a48df71c142c886b50df650242dc855b17e530f60b3853f050930ae07492c49847197c2664c0f87ba35b20f5c16303d516de2c885b69813500c3f94c01879e15e49b58c01080d16762ce86aba18648343554c058a7e2f52600ce39002e309a5fec4472a6920e6136883897f309b411782f710730b4c873883905452fd61c081ba97e712e42954bf18b221c241f686fe97db0eec63b833697d3049c7104be7885a12b25f2d0b7214d2f8627491d48df7165c37d4bdd87be2f5e1db949c90033f3465882a51952200412c8ccc9733137c2dc48bb8af250ba335c13511750a7633586650ad90a36146829d07652cbe98886830ece206c3544b298b36459204bc09d012e00a257bd2af23a9288612591e4937b00e42174017814e012400b49b3a186175e1ca81e2847717541ba83030bae172c11d499f8d6e2fca4cbc6470c5a15b2343c68722761a8a016c059005a021a4c9c3bd05e6526a4c7c82b106a42dc39481f1026f2fdc09b86ac9307139c2c085248fd7163494a47ad8b36128c33284ce8a431fac29087ac802f005c8624977802e49624b8c01728fd251e00b8e00920b005c6d048f9802e3422409c0171025) (ReplayFast.packedGroup 6 0x260a146cfcd051923361db88cc97b33f3499c43ab9f9a0eaa48ac3cb12292bde0e5910e87231c1c1c84a218306531248fc2e5123d26fe7e6931a93733f3498149ad9f9a4af24d4c05d1441268e1bd8c88931f0f9ca08496786ea2f624b0c4612b4107ce2c581f292bf3f3497149558bfa521a152c39d05490e2e7e68cfe85ff0e2c17f4845838e21124a4c2e51aad251e1e094188d2f0fbc34b4943a252327249ac3d3128d247e1e38d748e570dd4395481784b6205a488cfcd260123c6616950e8ee717dc3b948b79f9a3402454c38129b9214e1bc92b48d130c2c3444849a8361e721acc79d004d0c4e1f6870722cd0ac64d685a6835b0c240ba91b482b323c41ac8158831f083c10886dd07da0eca0acc15911e2083c10582df0402546c15390ad076a0f540c782df1151063e0d680b11092063c1ed9543038a02c4106820b0d5a1d443ad883725360c4c18c879505623bea0c7c0cb031e25220acc8f105be056442982011153082c1078909113e0a9c85680b10d5a1d6c41b8ca890a723c41acc2df079a22a20acc8f106b2083c10582df1212212416f83bb02b20bcc48f83f51185056616f820b041e2424179885306d2056447f435991e20b7c45b820b041e24241ac48b785be082c107890905e608348ac88a9116e1d7c1ca82d3019a0b7c1fa820d04220dec8da88c31222058ca66491fa986523a484c3d5251923c616f8933123e0bcc47b48e7877a0bac66b48e184023e42467c2eb1ad922f61f691a0916319547c848a98bc2174c473489b841a082c369917291070dd419a487d87be54b2436c75310bf1fcc6094857888e2bda3a2c5e10bb61be4204839505be083c105874504020aac0638107021647f442b85e30f6f240c46188890f6e244242bc3f90e1921361bd8d80908f198c6d647b789b6415a3a2c39501fa083c10582010555178e106820b0bc51d0e8b794308bc7193c369890a840317844a141ad840225520d5c12d06d606aa0acc3d106ea05620c7c8490402083400a80250416063c0d68195025a2f5c68581571d223a4c1ee8241118506b60c78201063a21241dd820d0416178c3a18c9f0e8a322443e8c770f3e06b23a2cc9f09d20eec00a802506ca0dec2008c8d02ae213443e879d0d1643042ac8c148e87320c1f98163030631b4426836507ba220a2f1c18f041a08442f186b707e6539c1bd835a8bc7063c424820101960eec64f85e310fa0dec3a1840106ce245a3a1c8f12a82327c1dd820b0f3a1e7c3d090b70ea642ec3e489bf03e242a4a0c85a902c6033409384d51949178e1008849031e327c1dd93d7035b331c6d486a5077608342008365059a0d9c1af875f02c6429c461418f840221241dd87b707e2063c2f193d7035a1a943a1887d07be331c6d4474397ba1e2c4dc86a38ea61fcc60241ad841a08441ad836306ca058c19b887d137204b429f81ac8bc71edc1f8820110920eec10682110d6e0d6c1b287430f461d6c202878b05e6214a100c31d019621244b3887507761d1427a90a92792211c1068201105642dc2f1819506f61edc64488cf12c20f742c281f1214e01840b4898e8bc720ac85b883710be30144b0818f119e2fa40cc90a6863b174c2f286a31092178c012801502be0c744af88571192217c8548e430ea625843f98c4b0b0a063c467485790ae1edc46748578776083410583dd0b0a41ac200840311fe092412a8fa91d5213ec651431d804a00540af94b1063a215a3dbc20d04220dec3db4857919221b48548bd70ea60f743f988e1180a063c4d1431da9620dec484836710ae3a5c1b3820b1dfe0d9c18e824129a245da42bc20d04163e7c7588ff48bc7174c2f286a3004a00540af80cb10920834105896713521a4409a8eaf1d663afc4888367048e3adc3698eba8197212442b83fb0bc6324445b815907a20e5418780cb041622a48b388bd126a226c1b688b0917b545442448a987f6178c38288bd1152063c64f485787f6178c64888b702b20f44424951510ad32461fd83750bc5321e87882f129a122de10680cb07f6178c1c08c889153082c45488b6916323fc47b83d1116131d61ee944897d30eec3d1875b291e2fdc426812d119d246e108820b2481032e9f280ca917b083410782df27f2246a454d21d25ea1a2c3cf8be90671032e0658849115222f245bd449116d22f61b283fb0bc617842ed91590f3e22f463a88f0917b49ac45bc8b7116122a642480cb06ca22a445e4c75a70e19bc605c0e9118b138c8fe48bd87f6178c10588bd0d160ce409395c6917b0fec2f188b107a2487494d88350e521ab416f85e10ba6082c32a891b270e31d446248a986ca0fec45485e29163084410583352b720cca454c58b07be0eec10682111b6222a41ca86a5232122a61068211041622a2065c8491162032a45bc3d1126922c61fd85e307020eec10593a7193e226c4dc88f10b1222c40b18c5c9163082c1fd85e307020eec10692112a4e1a2c64648a986be0d6c0b1839503de0ccc3af81271ae1032e1fd85e310920dd40ac83d1115224d405c80ca91530fec2f188490416226a065c15907a2005401080cb1c9d226e1ef83bb191a4d445f6488f8d4a4752424c88f06b20ef467e884906da222244ac6b517c1223e17988889107161462e4359877a0fec106821104160dec64487b71162220c1ee8359116e)) (q (ReplayFast.packedGroup 6 0x2060368deb005a3e1c7938c290eee1ee487a8f6912c23dd4248912480db1824029802d1f0e3a9403681a3032e3d3476983471e4e30a43bb87352aee55ca036d12500da3da4241823280db449422a826526b61cb48ba805924c900b6752806d1cd2020479d80871ed200b4793803701771dac788402d865637ac02c84c50ed601347888e5304ae09f40529271014a00bc39e873f0e72448439880bb042e04b4016408781023cec75284411eea4c742478e53183a44946f58f11010e3dfa220c06d1cd201940408f3b0bf63a943b387ef087a336c22a84931bd63dfc01785bf034a3c9c044872f0e5a44848ba8441087e16f4763807b068e26fc7a68f1104aa4bca3b3c06d09aa3ab2040c081183a37aa040cf7f00da3a9401781a50102024673485fb01224c7424787ef241e394c7c98f6908ce4bf2048ce691eea11e43b3805901121cb48ba919725f63c9c8fa8f9281033a947bf81a5005e01b4734805901023b4c03e807b1ed23c9c233809081033a947bf81a5005e01b404181630372020c7bf81031e220ea47938081048a189c24289f3188211e47ba43a99cd2016403f8f691d8e119c91f4103801e020c68784c5010218a4620811080db3a94081807500da01e403b8ed31bd63da47938197005e3dfc47e84670ee245fc8ca41039efe336c1d48f110ed63da44df8f271d4a040c6f5802f034a119c983877180ba02223b5c0530989040e66d89bf1e4e014c1958493020202844aa81031ed23cec7ba845f07020cac7b484930bf63d341248fb30fde3e4a043c27d0076095c0d2805f1902021c7cb872f2242310c3688f4c87533a941d48f2701d64d321d4c3a90ecf3da424285079a9e3e3a1d4c0371e7604046f5803b0752324412291fa875306947bf408b88c64602031c0631bd611ec2834063806e040479d4037806e3da40458deb00c63d74195876b1f0d08ce33b8f7481ab19cc7c9406380c603547ba406380c639a401b8f690cea131c7c940d580c639a401b84bb1ed1018e0458deb0466394c0208063056600dc7b4807304820ea47ba86771f0e1eac3b880ff0ece1cec06a80a31f1e3e6c0ac85f70d9a265c18680288f573dd433a8f928753022c6f582330212394a119c063006e3da412093650ece432425591e50465022e01b8f690062022c7ae87ab08de3dd425d83a91cd11eae3b58f8701163d7402e82411806461c7c9877184f248f47c7476b806e3da430dc6730cee08ce64e8f928117017401b8f69048208cc7c3808b23ca30a47c984c71cd1022e3b890c92242022c62784551ca64a047c742338062017401b8f690482121430d876b1cd20acc993872f0e5a448486482331f1e16f494092f71ca51dae01b8f69098e300c7c9461b9efe11e430d8f7487530acc01b8f6904821dac07f8f8f04f20ea47c3923d0f563e4c7ba846f18050ea602e824108ea0ea4864808a8f5700dc3d58f688ed701743b3876b21921cd48f293271f2611bc64ec4b91ee9186e01b8f69097639a4120931d1ca6186c388c4b91f25186e30d8ed8806f00dc3888deb1923119c7bf4711806e1c447ae84591efd1c4660e8710987312fc7c94037992237ac61c80371ee9324601885be92a325447c747119f0e1c442328f7e811700c4396808a8e2317bc1208710987330e433b8f869873090495d8e69187203ec7294c3984823ecc7c984ab1eba124c8a18f8e806f188412081090206394c734827d006e30e486587711eba448460e87e91f0d31862988ec71655300e306918d13512fe61338dea963718dc58d810d092d294e7a6825d14a52f4e1a38ed29637122c7ba89071e4e091c529cf1113df52e47c74907a59624063388f9291fb01d403c8ec69003558c9ff45d783f207dc2ac85d68deb11cc92846a3808a49da305c347067e04921b7c3c705e233f216cc3cd272506361f782f7031a09b416982390ae60b641178c61191a197c01583b3079a0dbc9c38bd30c1651cc3b188010d4627c44f786f513ed20065268a5507be294c8a846a38d462c5458e8b1b07be14fc8a846a397ba1e2c59286a316451d8e58f8a57166e2cd44fc86a30f151bd61ef8583297d182e483836f87de0bdc0c6826d05a608e4646857300560ecc1e682d9045e318432f836f154a2c5452693ef164e36b4593860b13e20f942c5816306ba1a9437a883d0ea64852305c3e50b1604b4aab920718062c8a1b7c60b27de0fbc17b818d04da0b4c11c8c8d0ae600ac1d983b505b20dbc8f88a5686df0bdc1f7818d04da0b4c1178c610472323432f880107ba36b4a188da51086331c3a8879d0ec623f448086ad17ee0cdc9cc80a5023a00d40cc836f00c23eba400c3dd07de0bdc0c6826d05a608e4646822f18c22c7c5eb89f9292a2cd42c483dd07de0bdc0c6826d05a608e4646857300560ecc1da8c6d10024fc40f74801ab6e4362305c3ef05ee063413682d3047215cc16c822f18c228cc17b826d15460fbc0c682d304723234117865f27de2abc1ef8bdd198e276437994950b0e2aaa2b9c2f7073a20041ce83ef0dbe2fe405882f7054a08bc13682d30ae63f344848c610c1636645254c8d87de0e5c184830b0c222fe2630c3d118c128862cb8a2099131af4a164c6d99ca1d7a602c3bb0f3a1e7c85b8753214e066c86c494987c62522165c3f305951a5e1ba869697d32f8c9e649838a6e) (q (ReplayFast.packedGroup 6 0x146404880651bd601c402192c11efe44e41f78ec7023e06bc619834d005217a486182730ac615642b283b3015e0764433832f22d101960488f75005a3d740328f110956085a032c0651da602447ba808d0147028c7a6408d805a3d7423780330206023a032c0911eea18a4106802d1eba047c1a3807b1a663d3415780651efe06a40468e69002e018a046c02d1eba11bc019805909560234729872d00921cec9238028812300bc314802d1eba034c6f5809109123dfc7b48ec700be0d1c6998f4d00ca1bd40474103ab5a096c3b440d3805e146424a92c11efe145c76340bb805a3d743688f7f186a3e5a053c6d11f2d00be01780a38da63e6a017c02f012318a4018d2c71f1d00be0178deb1e9a336c22a80311ed201fc89f8f7f07560194788802d1eba43e4047cf9700d31b347cd406599b6337412d82611e223cec02792db29160b0c19290da806300bc6f5805f08aa3d340168f5d1efe10fc3d987bb220a1cdc61a893f1f2e4cdc788402f841a01c40219139055e00bc28b811f08aa123401480dd1ed2028c7348065006100be0389139055e0fbc021820d005a3d7476992eb06ba0c2401480a3005e115424a848d1eea3da403480311cd2029c031c4ab1ca500c6918843e805f010c1068071061200a41d3913907de336c4af8f111efe00b47ae8cdd01420374646802f1ed24b04a16863327c500be21e84590a622cac5cd821516b500b60168deb005e30747c3402f805a37ac0a784911eea00c403186771e7600bc0698f26805f053c04787b9101200bc78885ef08aa091c9a54063805e3c440168deb029e12447ba86771e76018c4838f26811f00b46f5814f09223dd40188f6912c239a40808234811746f47b4402f829e00b46f584911eea19dc0174031805a37ac1958487029e3e1a016c1e91f0e00c4788802d0ed63da2016c02d03d23e1c0188f11262e3d3466d805101163b4c4dc8f27049e3dfc0d48467011e1cb486491fe811700b40f48f871efe00c478893171e9a06a40418cdb02c606fc0458f690a623b1c4068f27075601dc08189f504c23cea045c1e91f0e02ec018c031005a07a47c385fb00a2131421b8f69091e3dd40488f27048a18840454091805a07a47c38f7f00a213147b480091f2e08dc7a685fb086e115401883471da63b1c0cf820304ae3cec91083a90121080e0cf805f23f2080a11bc5f3006224fc18c825b267507a611b8f2708823da47bf81e91e2215bc0d4819f08732f4c7a641e9805a053c7bf82371e4e11047b4861308aa18240f49315265e01ec7a684f524c23b4a11bc2370e6a2024129814f08aa00b40048f970bd64d2a11bc14f08aa08dc3068f10846f08dc21c802c846f094c0a78f4d046e115404781a91efd08de30a814f08aa08dc016448398f23dfa220c07f0881021e0438f1083d307a479d8441005a182498a8f4d04ca3dfc7b48613029e115401681a9011e08de39a8009101208dc7cb41e9805a014466d81e904ce097c7a689111e2107a62208f690c26053c22a802d00a2336c7bf81e91e9a244478883471da6067c786917f040507a601681a90ade3c440f48f8e8883053c2418f751202053c2418f7523ba08d633b8f3a829f053c1b28637005a433436c414f805a3d340a784391e21053e7a682351e4e11046f5837b029e3dfc2df8bd2846b11046f5805d029e00b48668f970bd63dfc23e82348b7f11f40cf89f28883053c01695b1246a3c9c03980371ed23cec0868f7508c21f720a7c02d029e3d3421c8f1104be091c6f595b11e4d10e63049314829f00b4028826704ba09446f58f111e4e1a8c3048439029e08a2029cf930077043439c402f9e76014ca138f8e805b00ec79d802d1f0e3a9466d8f7f088237ac23e802f1ed216fc7a6871d0e7a3c44029932517b23e5c79385eb04a6202a39ec02d1f0e00ec79d802f1ed21c747bf84411bd611f475285ef04be1cf44058f268e7b00b47c384411bd6097c01d8f3b005e3da42df8f4d1d4a3dfc0d2847d068e01fc0dc91dd13e63e4c24187398ce23dd238ec6150c1e3c9c7c9807f23b916fe0168f871efe11046f58ea504ce16fc3ba8f108b7f00b47c3802f1ed200ec79d8f8f052a1c747ba8671235a3e4a017cea51efe11046f5802d1f0e11f402f802f1e9a099c3d8959a805f00b47c386131d4a3dfc2208deb034a11f4017803b1e76336c2df8f1100a64c947cb85eb09f6207c93382531da63c9c03d89108b7f06942b744419efe110478887391ed200b47c386130b7e17bc01d8f3b1d4a1cf47a6873f0f72202431e82471e4e4b2c7c986710ede3dd239fc02d1f0e184c023803b1e763c347699291092204047ba89611cd11cf612e88188e733dfc2208f111d4a00b47c380470b7e121c39c8f4d04ba0c5c58b86d90d3a132239cc0730e630dec05045bf80763cec0168f8708ee04347ba4441807603564f78f3a8103465c793403b807639a40168f8700db19dc7ba8673187100ee0168f87010200ec6f58491046500ee040845500da3c440168f8704b23a9401d93270e5e3e3c89086010fd209e487980d4810301b4788802d1f0e02046f580591f1e4a047298c730cee19cc2348f751f2612e47b44081808e4ae47c7406d9d4a01b401a821680db18240298cdb00da37ac0408071184225ac7b4862f1f26449422a8d8f042f394c043c29b1f1d) (ReplayFast.packedGroup 6 0x3e1c3398f93005e00b40198031093e12e424d403380663cec018802f1f0e00dc3098f69091608ca01bc0331e7600440168f5d005e3e1c2f680370ce619dc7c98f750972022c0168f5d005e3e1c2f68807220a10bc27a880522ea0044018848b1efe3da42998c3b1e1a3e5c7528ed3035e0cb408f876d1e2100de0168f5d0072394c01f808680673e3ca5c8f1100663e4c9658f27005e3e1c30a802d1eba00fc00892571f2e14cc7bf4033805e00ec7c34011806200bc7c3802d1f1e00cc7c980111bd619cc58d8f3a802300dc793802f1f0e336c66e826504ce097c79d8f4d00223c4201bc02f1f0e094c123824d1bd63c44a5c8f3a806700bc7c380371e7600cc7938253048e37aca5c8f10806700dc79d802f1f0e336c66e803300224b2c788825f1bd500de0178f8719b63374132824d04b2098c6f58f271e223d3402283a324fd00ce0178f871e9a294c5fc4031806237ac0198cdd19b600bc7c382651e76099c7a682531e4e097c7888f8f0023180c14a9427044a00440078327064649bc88f85d504ee0d0a019c02d1eba00bc7c385ed00d23da4019863d00be1c7401b403380d23da40168f5d006237ac019802f1f0e202439a805d00c63dd202ec02d1eba00c46f5803310121cd4034805d1ed101a60168f5d006237ac0178c631f0d01966318f6880c756bc73484c71201017e0168f5d005e3e1c2f691bd00a718f40298f6880bb12ec9938e6880a700bc7c3860f0e2100c67bf8031005e3e1c02e8f690c2600b47ae8c610a2e49e475240319efe00c4793802f1f0e014c788825d1e9a56c475282591e764b2c7c9805d1ed200b47ae87a50f4e45d490d81011cd1014e02e80311e4e00bc7c3802d008a014c79d82631e9a3dfc20c92912b623b1c2898f5b0a622f02029c02f1f0e4b2c029405d80ba3cec7bf805f00623c9c41d85191d8201c4106802d1eba00bc7c385ed19b6337489f83ef0142060ca16850b01d63b4c2978e6900c213c441380291d4a18cc078405f805e3e1c0168f5d0082010c0228e531d4a3c4427c8c6e80bb00c4793883b0a3218d47608071041a00b47ae802f1f0e17b408382ad227e39a40788f7f007a3a943d287af0e4201740228f1122d63d341a38ed300c2209a02ec071041a49dc014818300b70c24a1e403d8086145c01481210a5d00c60178f8700623c4401e824d01a900f60188f111f1e52e479d803d1ed2016c95d8e6880b73e3c0178f8700623c44a5c806d1e7500f60188f111f1e52e479d802f0c363e1a01bc2351ee900c60178f87048e00dc4038030806f00b47ae803f005e3e1c123912112a21fa2018c02d1c963d72017c02d1eba00bc79380311bd600f478880371e7604347ba84ab020e394a01ecf7f006237ac0258f6926c2082c01e802f1e4e00b47ae805d1d4a4c5c99b805b1f2e146429885f109ee4654037811f0f661844882806280bb01a401e802d1eba01747a68f970be243dc28c805e80bb00c46f5804b1ed200f40178f27005a3d7420c805c80c726f4729405f806237ac0178f2700963da401e802d1eba016c752806900bb482c7cb405b9e9a00bc79380311bd6012c7b4862126c225541e8803d005a3d7466e93371f2e13dc9308ed318664a5c657404b8bfa189ca48403d805a3d747bf84591ed211542834031814600bc793802d1eba00cc018803d0eee1cd4241403180623c440168f5d08aa11747b48627228d00f60178f27005a3d74019803d00961eba01ec02f1e4e0174127802d1eba00f402d8e6900623c447bf8c351f2e4cdc75282d50b7a1fb47c78f3b052a48f201ec03d1ed200c4788802f1e4e00b47ae84bb098e3dd47c989a900c63cea01ec02f1e4e00b47ae8033007a1eec025c737090500f60178080806300bc793824f00ba00b47ae8033006200f4397872d224245d407f931104f2012c7ba805f0976465c7b4405f9f2e17e413c90c9005e016c8798f8e80b73c9c7c98f232611012e0168f5d005e3c9c01b8f3b006612ac7298f8f247a03f47c993051cd100f60178f27005a3d740188033090500c601680771eb900be0258065006237ac0168f5d005e3a9401e862900b64884734805900be1cbc39991052242447405d8f4d01123c448a3845509123dfc7b484f92aea4bec76991451f25022612d87fa80bf00b40448f5c80b701940188deb005a3d740178ea5007a016c734805900be1ebc39b8089811201de2398f7e80bf016c0188deb005e3a94314802d1eba3e3c96380bb08aa3d3440b8f110536043a02dc04b00ca00c46f5802d1eba00bc752803d09763da422e805f01121cbc8828171011d012e0188deb005a3d740178ea519b63dd4237805b1e9a205c788808d012201dc4d6804b023102460188117011b00bc752802d1eba00c46f58f7508de016c7a688171e22018e687806280b700c46f583471da6016c0168f5d08de01940178ea5007a0224397910502e2029a032c0311bd600bc75281a3032e10e2018c02d1eba18a40328e53006212ac7ba4031892a00c2032c10901f639a40208071005e3dd4032808d1ed21234050837b037502367698061005a3d7466d895f1e2217d40178ea5087a115c7bf8ec7104d0196020802d1eba336c4af8f110bea01c40178ea5068e3d349af8f6908ae3dfc61d92d50f4e09548ba8f3b24364b2c7c9402f841a00b466d8cdd005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c8d7898c8833137c384841913010e2e1c58b988817027c0dc43a98b8e170c41e86a9180d0e2e1c581c707521c1420595550ab610be35e91d48833391c37b91d4875355542bc858f09be19740e38421083e16243cb8751105645dc1d48705136222fc27d8bf68753107c0e384210b121c643af883d07ba515a1c5c38b07510eae04f81108753137c1d483ab235e26021d5c447083a3d8a1d4c41d07520eaa205c9bb07eb162c1cd43ab838e108420f8f810e0a26ec2c595528753111c7b143a3838e0e6e210841f2aa50e2e1c58589038e108420f93e510fe0f942ab87890eca210ca18865f09be23948fe438b8b12071c210841d083e1f94392852502c6027c1bd81be86a74e543f2434d884210740b38524865f16649e2432d8796464a195c349058e1c0a193d009126d0c961759056802b00e42bd81c9088e0052191c0390b2a15ec0e484e90a56475400ac45100ae46ac25184a500290c7620f84210e310b861e4870e85ab15149fb9401106a15443e48c4a858701e441742ad836a1d2405742ab827206d214ec2432401070e039848d246901ae035845923ee47bc0e142778b06161457742659a8a075a131cbfb0a8a229a12cc3b910f9095e70a824f1fd5093667c83f30c0e1d7211dc105240508de13980ae846b08d470d82451f7508d6121824f1be908ce1ea81e2844b0ef41798d88842f160c1de870e8423136c408403398da07c200ac015006500f600a803c841f00542ce4017802a005a04bc015012d083600a89968417005414e40ed802a03b2101c0150475080600a86aa83d3005460041b5802a22020c7c01512ed062e00a8970830f005449a4171802a204a0acc01511b1053e00a87e0829b005434a4121802a062a081c0150f2103fe00a878e81eb005407a40f1802a1a5a06ac0150d65034e00a872a8197005432240bb802a061a053c0150299029600a869281470054308408b802a1812044c0150bd100a600a856c804300a400ac021002a238444d80150042022c0448c6a8117236c00a820d0042082c7ce86c711c1022600a8159011209e4499408981160222048c1dd03be0e54047c55903f5022e01082ed02b10226010893905c20562043c3b710f901b61f190c680c71374845402180da240c010801507ea23ec1ed806d1206008404380631ad9009626d95788043230c00a8021004a240a010c3dd0041021e13c81591ad900861de80150416512447b815912e63bf4201888900421e7a036c015004b24cc012897301623664444406391ee240c00a82e307ea23ea012c015041e082c91b8932804342ec3a990f117ee251c94d88f7024e23fc345891a802b0084012801500c6240a032c0e91365018e2f085d311ce23ec17b88b0804b00842f085d305f622c2010c015040200843ff82f905f6102c47b88c311f60f1c3748ccf1056063c8599435122d0086010808b0dba00943a28086804b0084045802505f9008600a802101d2240c06591d90e19008600a82df0041009607580888043240c06587b6802b17842e9820d004a018c00a82fb0816102432a8ccf00da43a200ac08f020e008405380148043009404780630122005200ecf711ca23d6200ac08f02020bf4044802500ca018c08685e10bb6174c10686550e1a196c03680150df247f200ac20d002a083c00e802105ba237c32f80cb11aa227c27e898a8123040408685e10bb6174c2f282110e8a0bdc048866f0e1a54dc47c865a81231d14106821122e1018e04781070202043401285db0ba6083400a85e50422082c20686d30122028c36e808900c60bf405388f9036a1b3c32d8d13014a132494292af0a2244ba052c513063a0292053c20f04160e6c28a40a3804a023c0808091081a1b4c086820d0416028c68940a589b62612051c5e10ba6005438680cb067a227c329843b2b7a3d62048c40d01161b740448063010e0bf2031c40900c5023e2f1802481175094386406583fa22bc031c74505f90096106820b00c6024401240638bb6174c106820b021a1384321808a804b17842e98653041a082c01280a3183a0292012c08f00c6082c10782ab07a20194106820b02020094052c0a71e2500962ed85d3002a0094321809f091a055c94292af1d4e143c464408f8bc2176c2e980a3021a041c04786430926195c84c8e63095641fa047c08f0149029e7c482471e51023e2f085d30cae023a052c20b1e25028e105820d11190246083888c811f023c12390a4811f0834808408d878e4e8c8b0408b9fe21b147d582531fb10226106820f07ee485a043c1c907aa43a202ed0b3216e162c02e81ee81034ecc9fb407782c64c82036c38b1a3e090c6ac4069877a4f62032c20d0416178c4464063841e082c1ea82aa80bf42dc859939d00bb4f6c6034059834206746f240338d2a00ca029c6bd23c500ee60f804f0a2500e62748595089e562a01bc4eb0da63cf46f6824b1e5100ce2bd8693218100c61a9834d076500be2f58df0805b01840528716802300b47ae802f1f0e00442388f7e802300b47ae80371e7600447ba84ab1f1e3f147294011806637ac008802d1eba00bc7c385ed00621cb439a91751012315c0294031806637ac0088031005e3e1c0168f5d007212ec223844b1efe39a402c8c7126563a940ca819f25623b4a01cc02d1eba00cc6f58011005e01947c34037805e) (ReplayFast.packedGroup 6 0x71424844558b120714032834d17e110de082838b0a724f944ce41e983a217d4032838b03d2267446e91552b9a309a0f4c1050a7207a40e88065274e4b64082848910fd07a60e8806511e61644a2d41d180ca041420d842108aa07a40e284fb0f9a074421b85390be2140427f8163024e04d43458e3912fa234221bc065020a0e2c46e8e3902c617c429d93a710d1074622a8587020a07a40e2831d0ebe13ec3a885f500ca0e2c1f28b0f03a221a49f9941512b507460f483e508aa161c08281c5063a1d7c58784fb0f9a1ef40e885e900ca106c210841d0a7212042f884bf0a02020c0b186a5024e10dc1c181b683d311542c38065020a0e2c20d84210bde071c2fc87c10f8a1f543e885fd0af207a475588dd024e14e428045fd80ca04141c58421083a22944428539057238e22fcc5e90836107c25645ef88aa161c2f7445580ca17ac2fe88b30bf217ac03281e911d2071c9b780b10bd2106c210841f08a917f62fe81c50bdf17a42f745fd8bd601942c587ff11d117d638580648bd317a4032443780ca04144258135201e21821a6c6a5097d0196032834d10ca10dc9d388d6886f019421b898d038e17ac4c08587069a2194082838b12ea14e4210841f0e3216f42f884bf107a255c0b186a518b6142c49d434d80ca17ac4c0834d114204141c589750a72122227dc421083e161c3cb434d820a17ac0328981071625d429c841b084217f41a684830fad0d362f58065130213ec4c68587020a0e2c4ba8539084210741a6852511ae058c2c9942089f717f408285eb00ca26041c589750a72106c21085f511ae47cc8ec84fb12420f1c28087d110621ba22fec579020a01940938131192a255a2fac1050bd6019421e8980820b17d445181048adf059c24844bf884210742b74105820a26c49db88ab22aa07142f589a5235e13542f7858911c612fc6134105820a01942fe897b1142019430288d70b1e071c2f580651302161c32e860789aa17ba302d29f09aa164c03283f103f64a1c27d85e3124117f638593b5020a228c45545f98bd6161c2c588b303d223a2082c5eb0bea04142bf85870e9a2692082c1050bea17e41c188a311c60f9438581c50842107c38c8789107a20d4a1986f0820b17d461385f9235e041495345f98bea07142f5838b114626944c8886f0b7e161c2fc88e31c72058c24845f98b0e0e8e1f283a3161d17d6032937912f517c62c384908bdb0bec85744af895e076c28045eb8bd601942f688d7071625d426c833d09c64f0c2bb8f6d10ca151c4bd45ed8bda01941c585eb12ea071c2c584d90bdf106c210841f271917b603285eb131a17ac21bc065071625d4a048579086e22822f5c58d0bd61c2cae845eb88360e2c2f5870b1f023d7c9c79149086a3e24023847d1bd917ae2f4838b0ada22922f4c4d5235d17963e5875b186d178e20d841f27aa45822f0c8a10bb71ffc44244918842107424845d5a3b2131c7de45d38882171e28f8c068b871af419145bf8b7e151c2a089a48b7f21bc29c88728b7b106c21093f70b3b1a448bc456f863a4cd2283c58b0f2d10ce21a8433001e54aa1fac1c70842107ca22950880cb01940e383f50a0e131620d841f0989141e283806507ba0e2c26c87d32892248a283c38b00ca141c45f856f05d60bc444b93ef112115be60780658b3a164c2b7838b0836107c1de86e910661f1c25684b309b202c4452857900c916761c5841b083e237426c84c48adf0eec1c5856f0ada136446e899d07be4e1c4a082eb196515be2b6838b09b2503446e456d8836107cae0450787ba51240e38421083e554c6b6858b05d6141c21bc41b083e10da283c941133a4fbc491443789b257021c5c421083e0e2c21b84e50a2a141c47985b9077a1ba441a87290b1e0cf432e855b0af2238c4429245038a213caa9809f0b0e23a42abc44723aa1b1c24e45078a0e164c57f8515086e22bc1ec8c0b0cbe155c467894e8aaf161c379853399ca20f2283c59315fe145421b853309ca03a428345339376251428bc3df119d1456272925e8a0f111c41444c5877a131227dc57907aa1d6400b840689d70c0c88644c5a7aa1ba224dc30306e6315221bc863086d124618e87d70a49123e8b0848b90661f1c25944378716235c2728437253e228221bc38b11ae10dc9d38864886f0744272838b11ae164c32e897b270e24ec245898d07c6123c29d919f1302156c21b882b0cc642cc44786ee891f13941c588d70b2619744bd812f03a2106c21085010fa220c421b448b8716503446b44898836108409795c317f5120e3e7850088ab4c64257443d8b12071c210841f0a761c6421e4441838e108420f85570eca07ba1c5c38b173110fe223922d1c8d0e8e3b0872506990e2e385838b0e0a0e8c2c58589137632c445f8447131a0f7421f89b112da0db448c443f93761af43f543a38e160e2c38283a3087e32c4450443f838e108420f83c90f2e1c643a8879d10561d7c5fb92430f161b9c093868b087e11040b38199291e25ecaac898088834e740f783dd131910fe093843f273a25f44b7443f883610740cd81971eaa3d8c2438de4887b1f5c1a6443b8af216ca20cc6b523a90e2e1c5858f083110e63cb87c1096510662728419038e108420f85b30af21e5c41591af086f4f24450441989ca16e42bf85890b66156c2ae841909ca)) (q (ReplayFast.packedGroup 6 0x1a6c1ca839d08621a1c0fd80a9017502b62cc84e90282054c0fc80ad01760084226832e83f31664274857b039207e486189b301760e9492e40f989b603e42f1885881f3023c26d85830836107c61794710ab621bc2a1886901f205ee3e084ac81f3108420f90b30f2e0e3c44786f0811f05ec07c808e83ab0f549e041d1878655fa07cc5830675023e0bd80f9011e0742048c0b10121074603289b503aa0d94376841b083a074443b834b135616f44b4830517c650a432c81b51eb23d9c22695128697019461295ce83a301940e889690b7a170c4d541d183aa01941e9930f135607444c3836d122507461b280652856252c1f187ff11da071c2c584410332074215ec06506d2433c43b41d580ca51dc476858b03aa0fd44c341d580ca51dc476858b038e106c210841f03aa1204abe41d580ca51dc476812703aa26ac2bd815512d20d34617893118363c1c10a891283ab162c0e381d18842107c977841b084214020bdc0f9011e01940ea82bd02f626d4189898682f707444c0870702f60d2c47441d18626108420f940d03a2235a15ec065083610740ed89b5098a135426c89990832111c2b584ef1b0a419c84486010415076e26d84c483ab023c4dd8065138205eca3b88f283a3071c2c28f0081f3019445c80f90b06108420f81d103aa10f444241d583ce17820e8c065117203e42c18455110a023c45981d506ca4f0c42581db09d6227207cc8bf01f2221403288b902f7161422a40f980ca22e426d817b11420fe404788b30b2e019445c85ab0fe21ff43c187a323b2033407c8897057a197c7e3417b83ce176a047c08f02f6221495f81d082f7023c03288b90b02071c0bd88bf09f62f7a0bdc08f02f622841f681c700ca22e42c081d10716058c1bb84bf0d4a0d741cb870726d10e2e047806511721604248417b811e019445c858108aa019404788b9110a503445f817b0f421f245f5417b811e221403288b903a222fc1ef83a30d4a05ec1bd83f1261622741db840106ce222a048c41b083e122c64b408f83a2023c0f09455072e0e5406180bd012202c4032841b0842107c1c588ed038e162421c438b8b021154247435382ea05fc0da40918cd2036c08181f6811f07441a9808f02720514093841b0842024428087cd0faa123c0a380650716051c09c8145024e10744c18163086e11fe06d85d6812311fc471408f80ca108420e808f1356238c2c0848f03ba02441ea8163125214943ec9160811f019425788ed09fe030c05e84b3011e261a27fc06508361084a1481dd12d20f54348893109fe209461844b380ca106c20f80b1018602f4063810312622fbc4a584b30f025132257c58108421074247942903ba0f5425787d70a4a058c04885bd11a112be20d84210f9e42ec27f869122c22472247c0b1018602f40638483020630aa244c41b083e123a241c41b083e123c463408f8206023a1a9c1d10b12071c20d8421083e0d4ca148481816210e21a9c589038e115403289ab06a625a223fd47301b7038406d8020886f1084471940111a10d4e20d8421083e1a441a941d183a2212c03288770b02108420e84370d4a148c39287f500ca169c43b443780ca21dc2c0841b0842107421b886f0b7a21841e9837508fe058c4c187d70f9e140427f81270d164f8223fc30300ca21dc1ae83f108aa213a21bc06510ee16046168861086e21940ea836710a9029607083f10af607dc86181850aca06d415680a481c30384a3644558842107c21ec1c71e0110de0328877185a21841e185810842107c1f38437109e071c9ef4437879e083a1d1c5810842107429184bf0e4a0e3c41f41d5877a07520e8c1d10b020cee210841f198a3c020edc3b706d20756210841f05620e3c78041d183a2019445c89ab03b627040ea88ed038e16242b741d580ca167c1fc820107aa24c4616896903aa261c15cc36906dd0296052922e83b7161c03281db074623b20edc065185a25a41e1858728e224c40ed898707be0da4872916083b715ec20d8421083a107c87d8eab07d602c405e84b3014a1f0407087d5057207da0eac3cf07d608020e8c065087a07440ea88b911da0d3403281db0ab2157c19d838b8b7a25a219dc4f5265e106c21083d31c0e468c1c587cd0a02049c19d81dd073e0e9c05e920d11bd0e2e66284fa83b7019420d8421083e314c4b483d3192a078c09380b10a02076c259434d88363d520eac1d1198a13ec3f88bd4811f0fac0478eaa83a310f40e888f300ca27042c08421083a16f40ea8bd512de1a943f887d50a4a058c1f881e986ea4c2a0e8c06508421074a0688ed0b0216f45ea81d111a10756210841d0a46440c5ea41d18fe21f54292810582c6259a032c34d03d207442f48065020a075445f857926de3aac05881270836108420f84ae83ab01941a685f5083a16e40ea8f62869b07a40e885f5020a0e2c1a68539133a22ec452434d83d207442fa85eb137622ec45941e983a2019408284f50bd60e2c0f4899513760fb41a685bf288250ec4b183cd262624b21a6c1e903a217ac4dd8437020a106c2108483069910de03281050bd604bc09a88732882258a1a6c1e90bd60e2c4ca85e9083610743df847f0c7624320f4c1d103d2162421b845509020d340b3887e869b01940e881e9086e162424083e702c607142fa837726d20e5c1a6835c8903) (q (ReplayFast.packedGroup 6 0x1bfa047c68900510196032808f138202ec4c383df012235b2077c4e9046102ee032808f138203bc43b80f5183223b42c58007038a108420f80ba81eb01940778877011e270400381c50842107c4da8587017702ec3c4882b1086316c878894b27a624c2077c065011e27043ff88ed0b160f9407789b502ce1102077c00700ca1ffc476808f13820f942c580bb08821d440b1878b12d21af480740bb80ca023c4e080bb0ffe23b2048c06505e6244a047c091000e0194047894b1a3a5454498408f80ca023c473898681230194476808f130e0f74048858901ea26d2048c00700ca023c4c3841f084207143cb875117ee0f74220816310561e741e49177291e0c6c4b38968811f0194383801587da243c0aa400780ca001c45c808f0842107c00a89ab012223b40e380ef136a14e429d8589133221dc3cb882b27ee4fec4b440ef80ca001c04888ed01de2704189898707ba03d603289871ada0baca29894a81df001c032808f002a26ac07788770a8e266404888ed038e108420f858b07ca1c6441e860703f103be0328007002a26ac04888ed117203bc4e080bb10564fdc0b6896881df01940038015135602444768313130e0f741de80ef12d24fdc41b87a327da244a077c065000e05b445c40bb838e108420f8506812301940038015135622e404880ef130e02ec0ef81dd0ab20f541e9893112d20af457f894b07b60b8c65c40bb80ca001c45c8091002a26ac047812701f20e541d081e30aba05bc4b48147027e054443b80f50a7607d44da80af017503e60938065000e00544d588b9012205bc4b483d3027e05440f1855901b6430a077c00700ca22e4048801513560facabe90fb0ab2430c906812700ca001c45c816f12d203bc0a74091800e019445c80b10912031c498401580ca001c45c857b002a3aac4c3809103bd03b61ea80c703c900560328007117203b40ec801511da0fc41074015800e019400a80f913810556383841081f3166c0328007117205544b4814910ee1adca2d8987064623344da4015800e01942c583e50882058c45c808f01f226d400a923281db019400388b90af603b487d898681db019400388b902a605040ed83df07ba0f6c4e088ed01da252a0edc065000e22e40aa8969029221dc6428c96800f001c0ed88bf281a22142c281c7063a161442f41db800e076ca0f888483b7001c04781db1166160c07c41db8b06001c0ed8421083e4f0c44281c70e32217a0edc0071096001c0478545115614fc45984e90a9210bc452417ba8d6324a054c4512a69002e191801528ca54d2003c08f000e002c054817b03b6151429f89b1062626920edc87f10de0c4c29b887282f702a40bd81db10c905ee2a2817a815302a41e782010a7e07842e189ba84030f3c43f81e18e0e4e82054c421083e078415c887f10ca167c1fc80a9040221cc1ea858110b251241c79552857330b42a4853f065e167c1fc820107aa02a44c08963057224b2054c59f01521ad427485d50a550cbe4ce80a9137507866168421083e0784479887f131a25bc0e3858507ba1e5c1ac41e1985a0784210841f0676071c2c28797063a1e743af832f10ca21cc853851f0d6e004219dc84f0a7e23a2197c53f1302258c1b4950883c31ad4191400b800e002c0f0868b065e106c20f9115184a5154058848b22ee30c449041e1865e30940f08d5b076a076cae98980865f26c44e1817b83b625ea005c08f000e13d40ed800b02f60cec197898d12de30641e18c6511e50cee27a81471eb64cbc1c0833882f7023c00384f503b6002c0bd816d065e26341c18a26865f3df44e1895711ae05f61e18c6482f71a2c20d8421083e049c0a380090a0a32dc3e687d10f2e20c42c293f711a23df44b7416f8836108434880ada7ee2094282400b8016270c4dd85371361001e04780070b0605bc0be80ad03c20ed4abf40ad8b0605bc07c817d0a7a14dc4c880ad02f6135404f8c2b134205e40b981b482fb14fc29b886f185a311443040f98842107c0e3939701f105ee20d8421083e12b43e3883307121ba20b7c5830842107c0b788e9038e1e5c38c87f1105620f43af85a928624e6426a865f019a4a3c8b08c2f125905be0b787ff130105be1fd85830dda0e6c032870d19bd03e61f285d2815b23a429b88e28017260429b897a800f03e42c18421083e001c0f0911528aa356c1ca83b501621a2ca3786e710561e5c0e38482800f03e4047800728ee150c2c1816d015a136c00540ad883610740b781c7197a32dc056848711b905be2c18421083e1e5c41593f70736255a0b6c147060a50a40da8181012606e2056c41b0842071c46893f70d2220c43e88505024e0dec0e0400b8842107c1e7800b21661e5c0e383832856316c465400b8836107c0bd400781f2160c210841f015a001c4bd8c1911c6071c3cb87f109ae16a2003c1950a32160c005800707be51dc4718441065e208c3a5816e815b03e40ca8519011e15343ed8747103626440ca85190b06002c00380ad12f60cbc471816d02fa31fc1cd432f8842107c0e38719075102b62c18421083e306405640f98b06023c210841f01f215242a285c3132251dc056c8e3038e0f943cb87f10b06108420f85a909aa02b438c883d03f31bc437986a50cbe10fa056c41d088e32f2054c599185a13a42bd81c9015a4304203850f03be) (ReplayFast.packedGroup 6 0x28aa347ca4524fa2b62296c52d0a551a1e03b87f08cfb2afc61b8a4480ef42cc85b859528ce4e74603856b00ed19e62c180231562076c51b44c58b0a076a211c4e11ed90ace81a900705663a021fbc199084503062e280c086570fdc195431f86d20c7a106d1eb04190e261e884c4865b0f9c196402f84a200ba17ac3cb0711080e1f782028547453413683e905ea00ac1e682a28cd30f2463b428387720a0a32dc3dd18b9195e1f1867c8c930f248354639832a21722aac0e90a9511561ed83df07ba2b320bdc83d0ebe301ca18939d27321a9432f8163019a05ea10bc3e5042d034626d80d0842f111c2ca90b7216607c40f780cd02c636ec957865f229614d2068d47701a211542aa821721c22b341ef8583077a16a43fe87a308020db45504217842e283a30ec2f31941155622a80d128ee2df4a318ac30b521fcc85d93c914d61554a598b6a8aab422c59d80c707ca16a43f890b703de058c3f990bb0ff21a94268865f0e3603341ba8303261641641d086e324e64f8c345845112091156473845489430eec8548199291d1156011947701a2518c2d487f1216e2b8c1f081ef02c61af464786bd0b521fcc85d85a10e1a55fc0e886e3076a1874345837506061b543d4929d06690eb60638cf481a3034487083ac8837047400343ad81a251dc1d689dd077a0fe637488350f9216ac2a48545158a225456343ad91ce0346a3b80d1158616142d487f1216e1614abf81d1070a2dac082c10503dd0346a3b83ad07c2161438d85a901a2033c3f890b703de058c64186bf191e55444b385850b2e528c32f864502ca09842d487f70e4e1fcc85d87cf0f860744371867912a62e44346868f0c7210b422a84ad0aaa128428083f9006a106a322c1d114210eb62cb94a30cbe1afc36e89e10c8a183c51d8ab503920f54191854d06060dd469181b31af60eb2322c26327922b7441a84e90f924754a8b85aa8c7b13846dd4635a11627fa310c70d26c518760118b968c374f244e5461385ce3282308c12f1721183e1e382e5217d18361e4879a8a97152c35c88568c130f4c0a881dc8b7f348c34e8028841b46c41064261975a0b545c742578d9214c2022c045008623048a9424b84ae406c7fb824b1c45095e12b82610b7d181e89f8349068e14c2301c6031e0918168d882288b87198c44944a79afa0c24253454b888e152c22385951b76128c95785c28c07400c7f1824720610a8e45b82a28bfb067477943a78bee50e2092c3a7024a17122fcc597294517d67e78dfe8be319cc7b945ef84de02ba2e4c06f00e64f12296c3570a59128e223928480b7062402d43278b2a1334265922d094618ac8cd4245864e3ec47f28247206d08d611a82450b9217bc1218e0309ee382a2f7cdfb09ee37ca122c25b049e3ea47d184f71f4108d67dc85ef046a091470b45ef9fea3fbc27b8fec8bd71ae444c45e99fce17a412891ba8bd33c241218f1e8bc7472c6e58ddf034e37922e5c5cb0f6917868d887ee8bb740cc84986732129175e0ae81be8bab4df415345d38c92324a2e4c2351c09129e1388021094e03022e1d4790cdd16fe1248e0c8b7b0aa430182a2819313a406445a5847206443d4459f83a22852060c021018202ba2cccacd188a2b022c8c27703a22db22b8d13f0c5234cc91944b588fa11c47134161879220f40b08842875b0e841d68271096a15c494b456f89d214ac03e91e28a431874290456d914e4fca2a6cacf15ba0b544f0446988d2153422d8f248a9b3d9423a8de288d33d447ab84691bc114960e693448a4701440af450b8382002436c450782ba2ff2282c49d093213fe2fd912e81eb111c7238dc701ea12721b1cfcf06c513ee2c1915a89d713ac62644ef8ab64ba2275d3d11ab513161d38c9a86c70c0c1b144bf87be009a25ac3030d8223e2259cc5f128512be6bd88f8891f18fc3208028889b113c35c8530880f15242a28bc485ab04c416a41818306142a0aec181091d0306060844c801713a400540c987aa156c2788233080e03240ae449189ae455a247c1770041025e0108097288d122e26d93f489130a8c15385f726f5120e2a894008903006c007815c88ab150c21685a5136e12d2132c3bb04c91136064802088830eec1db8a7c887f0dd4975443d8dae189436d43a387be0e8a21cc3d5244510de56a869115d510868df8802883f0a1c14883b2883b1b7c89b402d87be0f745794007800e00b209bc007026d08160038204801b001c006441b800e1c7a1fcc0070b910fd61ee83db15910fae0cf8ed487534244894906c874b0f6ca2443a387b62e2a1cdc5a90fe61d4c0118a710f162dba1c7c37922990e2e17a83cf27550e261f6870728390c2e1818bfe83eb0dc40fa428da1ce0a8c41c830b051907960f287f086ef403ca9d898e86b342f433d434d879e4ea21a5c707277d0cee1bf90b8865f0f7c17590ab18b500961f18024863b42f440e867a86370bac1ed915e85c70b7c6b642bd87ba233a15cc3c92afd08c6382910a841f0b8c8b14201a86a500c41e41f587960c0c5ff80f88077088c9a0803a83cb0de4a0d41e1878e1ba485d80f883b7266c609416f85ea0dfc8cc4155872a369207cc75f107a301c9ce86a502c6403a032c3bd05d642fa003c065000e136c2b640f58bf6082a06ac6750de502ee34f897c8123166c59480d51002)))) (q (q (ReplayFast.packedGroup 6 0x79415c8a4083cb0e6c17c81e518250e6e1cd82fb09b6304c01187f314e24a845a0439ba15e136c1cd41f78a7e13e42d187f3217607dc17c90af00ee1ba20fbc5990bda19e20efc65f251d02961f890c303ee156407080a5030a06d440a810f0086077a31ec0e5012a044a31ac407084512fe07284be8c1f458452e45c1aa2a2d4a2cfca8b150e28ec27cc3e518791286a8a8b66880f0f8461e43b181a60ec486e43f789ba16aa158c3bb0b0a0f7435f85a705620fdc142414d89aa05ea099c2ef249500e6178803880a74f2453b400580a607f4250800480730ee49d2838d080d00160028133007227ac27d89e080730c4c099800500a60be41f485c113b6196401c89c5079e42e41bf89df13b253bc2cf4039a2c220d439484db13d6160ca2883c701724dfc0e9842b024e13e44f282750a2600e40a645c1871e014a2cfc2ef042a3ed225fc095022d04ce00281330626136c25f813327de014a099c1330b0a00142cf915b143d167e26d80050a8a1fc48598c070d4a50c432f90b7273a058c3fe87a30fee1c9c1f2813300a6167c21f85c12a5e27c431e82ef125e285a2e0c9ff13da12f44fe459f8a8a1fc46ce8052826700142c2813309b6167c2ded08b1409167e2c2813300a605bc2cf413389b615143f880530fe642ec2de412b826604ac00345bd87d20be4a5e826d0b0a16f41bc90b88b7b422c34945458b0a304a25fc5850b5223ac31a44a1a8a6014a16dc3df2a5d0b2e1f79192856f0f5413680c70b79002e1368908800b0014029800b0d7a514c1918c1304ee15140a9c4db0b55002e3f990bb192e1fcc85d800b000a0724307805322c21ba455a83c301a62b3a0a0c15302820a3606e80e30041002e2c28c1300160f742c2800500a61fc43fe90b70f46429c0f8802702c603340d986bd087e54bc30e8af883670fbc0e483d504da031c17b828d045d02de44380b7000d002e2c280050c1e014c0058c130fe642ec26d85850392422c25082b716ae0f4c1ba81b305b60b2c68c44a187de07241ea826d018e0bdc20e90e70b7a1a9c37480cd070a1c6a130c3d504da031c17b8c0d12124f2c873400b8b0a0014307805318261af42c287f1216e36749ce81630016323c21f826109ae0ade84581e983a22d1a002c60f00a600140f482b711d6514c60984a10b062912250cc130aa6160c55f867d0172136c9c242b7a472440425f41e98b0a0adc60983dd0fe21fcc3fe90b70ea61e8c853802702c6128435586bd03d24baa15bc5851826161443a899f14b907a61b28375291e0ee452d40058c1e014c0f482b728a603ac15785190b421af4008870d1cd600143a087e70b82160c60944bf9826514ca3142b780a6514c36281e900a60bdc30787fd0f461fcc85d85a10e1a0adc8ac8ce3097e437451c46c58fe607a430786c083d3183c02994530b0a07a460946bf87761afc602948f0ea206845f241e98d7a07a2360d15914751afe85483bb180a069ca4741e987de1fc43f987fd216e36743a987a30d660f74853802702c612840f48a808d67456454546ab87ba009c9358a5a8d47514455a469780820282307c05305f221c430742b585f20ad234ac2ef1e690ad613682b48d1f197c31ec0eb0c790a8e06382a28c37197caa7460f80a60c4c17c860f0c3629142c184db2afe422c03b816f1469186e18985850c364adc1bc941b133e299a30dc58506260fa4136816f0c360744540461b8b0a52f495b460f862654542c8860f157e160c15c460f8b220c4c0b782b90b061a1c9e38ad88b230f24632454989b6514224bc4db1915111626d86630c1d101e61b80b925f10fe60b19206856b0f3c06389091f6e55f20c8c3cd031f0becaad405389b6014a068d161157d014e06880530322063c15a831309c21ffc7b689dd0b3215149878ac6856b063c0c880d10ffe277451b83c905c20fe42c18acc831f03443ff80d1056a014c189819109c2152c7b680e5031e008c4f5854515dd0ad606883130322014c3ff82b50b5216ac2a98583148a0adc4f58263106620d422384e104ee1f1c39484ad09d22fdc21591d5034e55c424b42b58fe21fcc85990bb056e160c1f184448323014c06885850b521fc43f990b721760ad4189840705f6108c9cc81912739108e8b08b44880f014c15a85850b521fcc3f884070845111627081f8880f034418990bb03ce0f9c35e83792172186c2a2840717c21642211c42300a5101e1818da522b229d215ac5850b521fc485b805307c21c6c0f78191819a058c02ec4e1220d014e02e80d100a60c4c3ff8acd0b06166484585ed156101762c285a90fe642ec0688053062601748b081d1168a17b45b9405d8b0a16a43f883e501a20de402e405381a20c4c0c8805300461ffc15a40538b0a0f842d487f1216e07bc0b18023080e165402942b593d61524574423b8d1e27aa0c8c0d10d7a51dc1bc83e70b561fcc3a98313088a1a541e5898f261606440c490af05f6196415a913f23ba23c40da801d0476078a34ac5ab0fe642ec0118687a9662b62222c0d10d7a0de42d5851925ca058c3d4869505f6196489f80110d0e170441087b9088a3d9a34ac0d107ce1af41bc92e502c60d741cb955a80ef0f2434a405d80ba44fc03b42b7a792291215ac6790cf90ace15982b71cea0ad47384695878628e2349d3c91391101e2038a250a86) (ReplayFast.packedGroup 6 0x27a200ad36307160b5417d801504e652ac50683630cc628c200ac38b05aa13cc4f489d5002a28c41a6d483069900561c5801505a90e2e16a82d985b219643858f9086c73e44a578f9485b31c2c16c434d8b160f249e48d990f3620ac41a80b510b642dc394939d2732106c5fb42d985f647b416c8f3d1f2252bc7ca86750ce63ddc7c484e5299d0b561a6836307160b5441b87a32b8a334c506439b823a04da1c5d3e506990d8e1a693e514390d361a683631462287c1de86e9106e1e8cae28a0f07160f749c389ea871751243e98a0486c70d341b1942514390d8e1a683bd07be1ba4a248d6d105620dc16f82eb0f4610041b28363283e506c4f487d313b50d8e50687d313f50d361a68a31143e275c9e488370f465714507938713d6264c4fc434d869a28744e693c92a2a20ac4ff90b306c627849c394771412445c50d4363a1663674a1a8a08869b0ef41ef86e91ada20ac41a883705be0bac17987290f4610041b2941f138e366486c80b5216e0d34a0d89d8869b277442d939d08364e62199c2f707610b5664b8a1c8597182406d42b18cc6503a139c3cf2725098e37e8d611a6a259a130c3cb274108f61f686b727420de4a5040538d225352011c05319d2008ca0680050046014c11e82b12b8a334c1fa859e847b008ca0680530046001415893ef19d223ac60985852b8a2b22119c3b909b60bc48e041ff85e22ac20fbc4db0962076a0e5d16114b104861b880d880a7008ca06812103fe014c011800503960f4c181837512ce07dc6b0421f8c1606d20e5c1cb0b0214fc2d387f30ea6166491c4121824207fe011940d0466014c10f802319a607fa119c053043e00145c9817d15bd087e01186590e0e3e420e5c5c1150d048617a802281a30bec1a640538046014c06886dd05ee4372068c05301a2008c1f986dd07a20c0c0e483b304de04841ba89671ac20ccc699823d029d048606383f30dba0f4418181c9076609bc6be821f01960dd498591311a6608f4317814f1a921c0a068c0d100a6001411980230a7e16042d387f321760c0c1e881cb02421b8c345888283974f2413041218dba0f44657826f07e60c0c0e58d7d043e0874065812119f20d8c30c426194d6101c51d4233950e136c9e483c904c620d4abf8bb50e52154c5fb95c1024e10ac96840d18bda014e01180d100a60e2c11985810a7e169c3f890b70366098406680e718921532119c0051726098416a8bb481a3008c002823301a2503401140d181a207fe165839a81a3061c139405381a2160429f85a70fe642ec119805281a3008c00280d103fd0e6e567840716d50b2e2c0853f0b4e1fcc156d0bb296509ce5c9817d281a2b7a119d4230045014ea59805281a31ffc5c985a301a107fe0ff8c130afe1614a2d8ade83ff1fcc3a980d1030f0f3417d93aa81a32a1c3c58b92814b09cc16540279626083c582402383fe13ec01180050466009c05282ad0b0214fc2d387f10fe642dc85d953d030e0342156cb670ae6061c1cd87a10f9230b46258bcc830f039c57f80e117de15642b28185055a061a1cdc02d267e0bb459a40a5846602942c0853f0b4e1fcc3fe90bb0f46108c1078613160902961d18b66804f001401184fb03fe08cc01385810a7e169c3f887f30ffa42dc85d87a32a7a128406880e7014a0b7c202836d07351286a0f8abf041e2b32013c23316ce2ea4013941f0059009ea02802687470e945c542338746160429f85a70fe21ff485b87a32a7a12840e4823301a619e2119c0c707aa482411981dd01c2157c09f85c5195d19e65668613155d12861d185810a7e169c3f890b72a7a1fcc85d84a10366039c34344a18746160429f85a70fe242dca9e87fd0f46128401383db28e20c7c5c344a1a83e2b621d1c0c70ae60e8c2508ba919ea2f3462587fd0f46187459a43a3874600b407381b28ae7507caa044a191a6009a0ffc4fb004600140ff84a10562008a250c4a1153907fe33c81ff0563160429f8ca283ff0c0c54e82b115e60fc433e8b8b04da2bdc17b80e705a6159c2b9834703fd19f618183d106ea2ffc3cf8613166919e633c85810a7e169c3fe87a30b4218743b1467997522a7431ac78b0b471d6c41b94b28b3f54bc5a044fb89f6008a27cc3d106170dd4185443f8cb23dea1cdc1d1163d0ad62c081d0844f160484541f78eba01ec8d9822683cb403c4c7807b0325059603d91388047507c00281e500460594a3a8bbd0b3e2b8a0b2c7ff000a0f3c0c7839b2a82136c0b2853f0b461fcc85d863501a1059626d954121162d9a011c1f703ca0014a0f858309b6008c29f84f90b461fc4859823f158603ac0d986a2816f0bbc443402389b6160c56f897f07ca453c60980230e361a943f887f316f242dc87f8d9d273a2d4c0b1816516460bbc21f80b7172507de0f287ff03ed08ee15182b483ef0f3c002839b0b06136c011818f03ee13e48458ab083ef160c26d802321162d020c7c3cf031d0796a0f80052a8207940fb853f0b4e08ec35987f28477550429f85a70fe61d4c2cf867d09b60bec857823a8b3f14fc2d387f30b3342ecace8c3c83ef55045de8a9d1826076c3f98b670ea60bec3c590af17510796002954103ca14fc27c81f70b4e1b043f941f789b6008c0fb439b85f2556a0f2d54103ca167c56f81db09b6304c0118b530fe236745bc41e5aa82)) (q (ReplayFast.packedGroup 6 0x3efc7eb82671bf1003e0bc800f020e02c416f829503b20a2417b8659043e3d2432c82950da61b4436593290dfa4a648e685630c46199c344848f00520a2c2fd80850a1a02547204289801e07646878179052a065408386dd05be0bf41ed80c7052e031414482912272006c03d815710d61b4c1a1856926510a46148890a83b305e414a800f020e02c436e82df05320bdc32c91c7199e087c32781d91e91087e5818b25163a0a0ca5941d985ee03f436e82bf058e08e419593670ac60f5c0ec821e853305e408382df05fa0a5c144829307b6193c14c834323910a666658c6717b501ae03584b505a901ae235847708f238aa001c101021a000a007c00f00d60a46369945c850f3dec6f481a51d4101ae035800f82f20a540078f4884af416c70f82531fe5091e74e8e8b033e372a110ce3d1c22119471840ffaa9a38ea04ac5470a822f2a035c29902f20fcc17b800f0dba0b7c1ed806b021a333c6f48f8304a6097c7908f0b067e107a035c06b001e0b7c14c817905ee0f6c7c180ff1e16091c7909189012903fe00792b3003901ae007829902f21adc7c782df05ee0f6c14a80ff227e0d1c11086cf04ae12740358e411dea422484f80850d061482110c6fd1f9e044207fc2df053205e417b83db001e333c1f982950dba193c148828725660ecc20e83090682127c13780ff0442008415680e529ae01aa156ce412136094c805429999a60bf214ac7090d822c92145cb5d06de2ec2126c07d0325025689f85f5099901c6135808c801f1b7416f800f0cb20bdc14c828b052a05e41ed81b107e60d0c1d9830928ba1b4c137836505be193c0868d1300e233b426c8bb080e3026c04a802080d71bfc03583bd0cf901ae20282ad0f3d003e32c8299052a172c2f492c70bee194c32386fd02f20bdc0ca806b2272006c00780710bc61204a38815680d71b1c0bc82df05ee0f6c384824d121613d460e848d1e2e3cfc77f8f451e8201ac008424d8d8e05e416f82f707b61c240d88195094e040404a824d03ba1b12126c24d02b5129e0bc82df05ee242c1ed424d87e60d7c12684a68bd30b7c32c82f70b9605e42f483da8e130dac1b68b948bd30bdc14a85e9228201c48e445e9852a17a21edcb25163a2c441ed83bd06d24f6237fd35517611be61798b368deb13ec5bd82e916491bbe00781568a9713842a546c5832a056c3628e97174629fa376c17f02ea028a29ac59502ba14d2373c09f29751b6e17d8e648207026408146d5861204f43c646c582b62a5c74b46c186d22c72359d1c724b6043a036c26b05ca01b40668c8b0d661dea35fc4d502211ace26a944a8d570dec90c46a7878a50da351c2e526911a4e80b93711f591a1e00d800f2a1519f656b8851174d0ffe1ff882d07be2e3233cc58b294d19ae26c8be68cb7136497f411d82e6026408e462f813e06fa2f6c0090ba1168e42484008b330bdc1368be88a170dcc2d14179802a142c0bc85ed0c5e2b842cc879b084e2dea317c50b02f200542f6858b26e61e6c32f8b7b01d618bc1f7822e8c5f18bc28545ed87860f241e38b9515122f8c5aa41798a161bb438680150cb617b41ef817905ee109c64b88370f462ab417984bd1a8e437456b417987be19641de8c97106620dc3bf87a302f24f640fe8365208e2af455684bd15ae168c52180b91cc60a040838fc082f30bc4a6d40c1818e036c23f81790181196e28585ed0c5e325c6ce882a8c5f1bb431045ed8bda142a30cc0e5004117b61ef85ec8c27024c0df460989c2045a2ccc58727862eea19bc4e1182105ce4578c2b074205cc0bc810301464f8a05ac1c70169047661580e902e605e4051810e816b0eec1ef83370f3e0e4c2c583bb07be0cdcaa1865b17da1e7405a811d216e001c0f8450b8b3200543048bbf27de2dec2cd8b2505d21adc1bd85c503d6197c5ca83c3296642fc41984d509b21c9c5d8867b013e18dc285849e8c1703f4085928e8c132efc669860886a751540a48353037518265aa8b7b04d60b941e383f31aa62b840e383e10b361adc1bd85c50cbe1ba441586058f060bfe17f87948b3300542cc86050c12182c2138af48c170ef437488370f46264c59b4609877a1ba441b87a32b8a2e32302d3ef0c0a0ef437488370f46354c1bd86b715962ab41ed84bd0b3607ac56b460587ba17b627d8d6c8b8b0fcca6445998cb2166465f45c1812600822ccccd30b31168e181933c8b3f02c4a1445998cb20bf427d8f348aff166c0f5457385d62d0a2b2c09f21a112fe27084be83d70fcc898930b1a6a1c0a0dcc0cd03d606e22a6c4d91b7104ee09d814b00410eae27083aa8a23058c8f044fb85e60bac588426f84de4f8a104cb5501722a22103c20704121e52279c663101d087610e80208603197c9b9400d86020032258cc2b01d231a49479275250903fe35b80fe8943162c3cd44238aee1442203c6910cd50e8e1e98c95027e06d40f1438ba27e033461143638cea3e121a6cf311e6611c479642d5a0de423c2398e3c8477273450c81351421005616a838b002a08ec32c8a03078e45843838a31069a3cd417c8a0d13ee0ac61f182b0869b0bbc4fb423b869a0b541e6838b05f6031c11d81dd141a0e8c518866306c652bc79b82e913ed0d8e15388791f16013c302434d85aa0e2c4ea83a314620d341b143a385aa1c1c00a43638ffe) (q (ReplayFast.packedGroup 6 0x458455c428ba5260e6a0dbc0c304fe507c01188e70b0206dc15c89cc836f27841f085190b4230b42ec82850b86058c4b38a1e82db138431e40d1933e27fa061c27f283e05b406181b70516034417d90eb07da2f8c2c28c13004a1fcc8ac8a9c81a306dc2c2802309b6009451782e107da03444e9428b84fe507c0b680c3036e1614145865909b6009460987f32176267c5b393c907da3dc453190eb021650a2145c5850046267c50041b788a206dc55d82fb17c643ac52083ed05162bca0dbc1b7116a29020a3c77f0d4d030e13f842102da00141e5849b0db600141be80c3028d141e26a90bb02f5051e1f0858509b60094609871b0fe21fcc06690b7217607bc0b1805d2792051a24dc31302d910860b6800506fa0f2c13f941f08420c4c24d82fb21d60e7c4548025148a2bbc5ff87f31b3209e405886e715d1126e012849a888b28d42228a44884305b4002837d018506de2cf8420828f299c0318a9281870c140a39429017a030c0da815d012606da27bc66309f9132e4089160896b02642e044a7802e06fa210c26b05ca10848b044a5874a28d224dcabf2a2a2912206cab90a862ada0b6c16d04fe507c24d83e1081a233c2c282b9150d10361f08585119e103426d8be328522ebc5a980b1176a09ac17283c728a23d2c27b86ea8937239c56f44518046279a20eccab214d05b613f88e702d906f68b08a3482db09fca0f841d000a16140b681bd004a0ae4545444d89b61c6a0dec00507020c141f085850d6a136c2d487f10fee42dc39381ef02c6113429884510936028c137813b004202640de449b8d6a0e0432c849b0cbe19942df86d90c6e19fc17482e515f5126e35a85950702348c381839f072a0e8432885bf0052544436c44818cc61d0a22ac82b106a42dc39481ef0a222fda07ac41909c215ac07a441d883a28ec1e4800509b655fc9e48553106a57043e4842b0b56253493d8adc883b05b4002440d8046286a202c4e90b2a111c270809f093210c428384a507b7037c265436f85d60b9455a427f829a09fc1b783db16d60fe61e686da87b7507c0a691a515810dbe0a68b39283e26bc560421b8c9e1b4c44641df8a8610120a6c27f283e05341b7819103bd085e18580f883bf0f6c2c881de83f3256404f812707f206fa0efc58503be34f44cf8b3e83bf16141c0821721aa051c0b6821b07ca103426a895903f252648a880cd03bd086e4cf8b44842f161452c8a7500c60f1c845916114da086c26a882b042e14dc538440d8b0a16a43f890b7273a058c5fa43db95622b341e389a683f314dc2a18b7e829b09fca0f814d06de0f6c8d2836f283e09fc0a683d1159a07e42c18be3146e0ab429b884d15910f6ea318be3057229aa1b7c27f067f0e0435b857e83f3097c563414d84fe34f4206827f283e0f6c0a683dd093607e425388eb2ad507e61ee849b077a16140b681f902c219242018c75168a0b8433a9430829b2df42408b3b0b0a0dbc19f8537211642ec0a68b78881b507c13f83db15861154561944915610f6e69e840d083a0f7424d83db094e14dca548966894f51245a043db883a05b435a83da8937512459f43db87ba51241ed8c6d0a86429c7818b3c890334f45bb441d8b0a5204abf440d95862ac42068ac71cda2ebc1098a3703fe53fa206cab122c220d43e4956b09362b2207ac09f01e90ac627f849c83f30f742c28a5914de0afc1588a75077247148e0879d0a86135485981f914d910168b084dd27650ffe2c282ac873701841cd90d887b716142d387f3217645848ac8a5884ff0f6c13f43f785e62c1a1edc3db283e008c4ee858506fe304c3f883e70606369417a8a0e87b7008ca0f89dd0b0a456c504436f8e460cfe8b08b3a8657493c4ae431187720bc48e242bf85e22962158d26b14b10ab639193c885333e7492d8526852f29745428a8722c243f4ab541eb86ea07aa14ac663078e503c8b042918a6e2742145c3c90b061e6a144c53f0a6e28aa13fc023140d075653e853714f503060ea8c2f087204e42ae80c0820722bc1d08c2b13424f8c081427b87e20c0c1b991b684f3150c1fb425f8d3e4ee20f5c6b703d509761ee8d0484af1a4c7d6863724b64db4293425387861b9210fc3f30d6e0dec0bcc175295903fea619162801f09ac13f831104f61a8a001c00f000603fc17d82f916062c745888b37077e1e6c2c587ff155903fe0018b1d001e05e400182df01fe0bdc5818b25166e0a541df94e881ff05e400182df07b5000e007800301fe0bec17c8b4d16862da41e1879b0b161ffc55e40ff801e0b7c0bc829501fe2e545d583bd29d103fe0bc82950006003c16f80ff05ee2da45aa83c329d103fe00782df02f20a54a0f83c30dd220ac41b90b30f460ffc5bd8bbf286a2b82001c00f05be09e432c80ff05f2094c0018b7117560f1c158916080070be413c865905be08547ee821f081a0dac00a80030d9a3f6c046869122c209ac5c28833184a1dfca7e8a7280070214426800284a7496c9b6841126e210340ec421f9fba10347df40ff84f219640bc870d052a418407f8fdd042a2e545d591cf29d103fe9bb937124b63af48528e49032e094c77c83472021025603580fe801f503400787070129076612b81d904a2099c70441d9a01a093c7224085810a076412d825d1c89076670f825f20b50256208800e810b) (ReplayFast.packedGroup 6 0x21c95f8033007203ac0de8585019a04ac1f0844c8257076c59d4039a57e00cc51d858514ba021c06680eb14d60f840f894030ebd00ce04380390b0a03341ee80328073021c95f80eb03fe08cc01c812a82a705d436a412b810e0334095858507ba07c43af90b721761e740758153076e523c1b38a47041e072a095d2bf010e03ac0954153801a054c52d412b894a28da043c1f502561614043800d098a07a20fbc1750041001e1f28207000d07d6006808714ee29741df8c650257021c95f8a3b156a17940fb4087a34a04ac95f808703fe4afc0fa803904671d3c55841f5801a4afc0fa83b7146e136c222831b0b0228845204087a57e00340fa808700724afc0e885830b02115455f4087a57e00340fa8a3505e2136c0438cd31489085e568853d15a906f651d8ab5116a2b0a095c12b257e06f456e8a85098a2d420dec00d042e06f43ab87530f8e1fcc2a281f7956a02e40fb4217801a29dc0ebc17d147506f661b821682c342dc85985c72739054e107827e8257054c0b081bd03ae0eec2c28233124e304c26d87f10fe61c4c19290b70ea604ac85342338b0a21b49f941d782a600e40b041bd8776003426d81bd238105862c281d7076e304c26d87fd23821e8c179816083af00341198a5a81ff0bac07f412ba1b204ac0eb41bd85e20bcc57c4153a57e00340a981f5037a4afc51a8a3f0a6e150c17884db148228f412c84e1148a1ad442b41f5956600e451c4153a57e07d40a981bda96200e455c4153837a054a0ffc36f03fd085e9f98b4684232acca8a8a3883eb00340fa8039156506f695f87f3217606f20fac00d14b60c4451c416985da2a8a0b0c3dd2a5e291a02ac4310a264d0402a414d829215ec8e8850f0d36489a07bc8ef2ad5035e29b80f6819f0bac15f409d81d6043a030c14b013a0702013c3ff263d007e10893c8801b003418780d107020184061941f029a009c067801f0a7a14dc0b08ae52142035a0b0c30f00c2033c0a6802704d60034a0f80d11cda084c1b7808c81af2b745f98a3e803f0c3c0308027003e030a067c027001a0c3c03080c3283e053406882f51a7a007c29b8aef06fa0b9433183e3078e0c72013c00d061e01840618581283e009c17a915b1569009e006941f157e003418780610186507c0a680d11a7a2ae429b85c2801b0344285800c803f16042a4400d861e01840a683e101a2030c00f800d004e14dc0678d3d28922a12006c0d125a6007c1878061029a030c068819501ae003429b80cf074a034469e8a84819f0c3c03080c30a6e05341f0858101a206541e4845122c100362c085a70fe61ff485d87a3041e183c2c085a70fe642ec3a987f107c20a140b49499019e09ac1e486ad05c202cc94d868d0019035e00f830f00c2030c06b853d0a6e0f2c18780d1060622a4030814d07c2058454c829514a1058618780d107960c0c4548061029a0f841c080c30b0207d40fc8bc481af0c3c0a683e101a20e041428163201e257430980d6804f0c3c03080c30b02169c3f990bb22c2007e1878061029a0f8406880c30b02146400f896702c60a140f790b70f3a055401383bd05d6100a0aac70704c5007e1878061029a0f8406883810186160428c849b003e14f429b8155077a34f40ca85a1052e2d6453089270726085a0aac30f00c2030c00f849b01a21464013cd3d02c1007e24d830f00c205341f080d10702030c2c085a70ffa1e8c0aa83bd22ba007c173802682ab1fcc3f8830314ba2d5c0aa830a89370c0c18780d1070201840618519079622a424d8bd52ad60a5c0fa8a6089370f9c1e583030fe21fcc6d2830b14cd0b861e482e088a320ac41a90b70e520e6e0f782e1a16e071c0f88207073501860688d3d00c2142c068429796c614dc5b3416196a214dc5a940d58a862b6a030c1fd00c20a5c55c81fd01a24e2c55a8a3508a22afc2c183df05c236540b080d488a307f4228858108ab514c55d445183fa0ae451a43938d4a0a2a14bc58500c203442c8938b22b62972148c3c90ea642ec89590d880c307f40688297052254549c58a3b19a6291470e82ed146500362c285a70fe61fc40e3828529320e4c3ca806100190a5e0fe80d10522545451f853703022902148c0d1052254549c58c75052e141c5454291aa2a504c63a9453052d0a2e04f8eb908aa4ff210bd1d7188e0a2c60341e1a6ae35820c0c6bd0301001e9ce80072731073e1819225014a04ea03ac075269d02960e780a482df3ba481e851f20910346068830f01f216840b5c16f01a60ec42b48ce10e1a358416385c481a305ac0f0802308a216048ad80d083c30bd40f08c2d02d611442c08217061e03e41f4837f0046126c1818da5256d085e011899f13b507860b5802305ea0014aa0821703c2136c1484217938a076c4ed41e18796078410b89c88a0f16148b0850721151146011800508a226bc50043ff9f9a0cd2148c0230b790a262319086836f5444690418fa0724274339909a82d70c3c0fe80f8826f053c0ee40f9a83e09fc06181b700460bd41bf858107ce0c0c0c780f909ea05ac1f08137115903e628883cb051203e42e1830b05210a264eb828907fd14462c089eb138a27940b09116831f30b40c78025093716041448549140905ae01289ea826f1fc43f990b71b4a1d4c0f78cc310f6275c0b58169026d108649e8dd486fb))))) (q (q (q (ReplayFast.packedGroup 6 0x161453b81bd18261fc485b957f070a04120dec00d031629dc1e881b51476161454581bd182636743f841bd951629dc13f80330b8614dc12f8a84836b062c0da940d151506d60c58427004a29aa0c5c1bd02fa062c0da940d11ce28da0dad41f146e145c522418b801a109c0da8427031506f68d2941f147206f47cc8032837b00341de957f0b0606d69f78a448317089451940d7958e035c3558ac882d31b9c25f80a282cb0dcc0e7414d9f9a107a07cc707047903ce5f1850a8187109c13d40bf8b0a19e2040c2f7056d002e17b800a80c709fc5b84055861e03e2019c30f0185008e05f826e801f0654011400d801e00cc040800d00aa4afc019800f184a03cc2c2814d07ca304c01284db0fe6134438d90bb0cbe033403193c914b105360e88b4e81e72acc51a8abf0782269a02ac9af00a9018e1f482f9222605a202ac03300c6003c95f800d029a027c02a8c2507061c1c10889591e9e3c4c10a8127063203cc519414d80c600cc95f800d07060c4c3838f81028a085c789814d042a14f455540558446471c9bb805480c700cc0078c25257e00341c1814500c6027c0c58959037e04f40ea8211077e06d42c181bd121605948e441d585f20a34304406383aa076c09982f9036a160c0318a3d12922b120edd54700c62a9a0eacad915a2160c03141bd80da2a820daca45159a2abc048c2e52a0502061f683830e0e0242007c081001e4afc55c8585001a07445a44177a962299a040c00f036a161404081d1001a00cc4e18b4f079e0e0c2c2942b04fe136c32b8af88103003c0da81bd296200cc0bb8313001e06d40de83830b0a00340ea8a630102035c26e812712b2297a0bbc033001e06d40de83830b0a52c453393f7105642cc62d943102ee29620b0c161285506f62c2800d0572296a0dac00f036a4afc01983cf001a2acc1c189c328562afc558858312f106d60078033257e00345598a35026a035c0e58aba82f7120c0404145a6ee496c0e04097894e070202dc09f094e2562007d2bf0066016c4e1809704ee0e0c0bd809f037e058c4ac8139079e50ac0ed83bf03be003c8b093731056197c85b81f309c203341d584cd089606d2007c1c7077e19640078b86812f10fc02d803302f614dc4e183cf070650ac4ac8139028a025c04f86590d22136c270909721321b34a9f849e801f136c17283e1001e1384829409780660e0c04f81bf02c64afc006827f037a211c5d4809701be152a0dec27f05ca2b641e3848a82f74afc019805b1386003421f83cf070650ac0bd82770cb2076c1df81bd03be07a40f683cf070650ac42641ed8a7a08045c141e9838e13741df8b8722c209ac17283e1106e1e64265800f011a0c54238905f18be412a0efc27715de1e6c56341db801a2e9424b827e82f7150c0bd81bd82fa2ba40128ac482f709fc0128b9e82ef0be4a15865f02c30e640de414da6862a9a02dc05b039600ca02dc05b029a0efc21f8033001a05eca58858502ee05840318bc082c314f48b0882b02c2508c162417b8706075454a853d22c22a34415809f12b242dc0df816302ea057c024817b28462a620eac3830a8614dc9fb8a8f1056027c4ac90b7037e058c0ba815f0092508c54e817b83e603341d54177813e16141c18959037e049c0b1817502be012486c87510ea642dc3f981ed0b52033435f405b829a10fc01992bf02ee016c38393bf05be0be40bd85371552540c563417b9556540c564405ba57e053421f9161105642cc0198383001a05ec5758aef0a7a445c02d8ac7013e256417c937715521964709417ba62605de5208537147d053621f8033257e00340bb81d50626053418983830b0a45848458063106a42ec26a87292a52049c4ac817b058905361e385851502053410093730d1e09fa0eac00d257e00cc21f817703aa16141c181db0e0e4efc17c827f07c207e421e94591f21076e0ed8ba1174a45840b0882a83b716142a1853717362ea41f281f882ef28e456983c50706150c29b8ad115aa027c4ac862f062605dc56c815f0b060124036827f05f21b9a0e5c3830d56060c35e89a32a920f9c513809f013205e4760913c837b03ac9c84169870650aa036c66300d9053653d81df14f1016e10c8a3c8067016c01992bf156a161400681e8829355fc043c5810b0a2b7a019c03300b64afc32c814903ea136c7b883c722c241e441a87c909c2021a0a4c05b257e072c4d78ade80b70ef463292bf00b6053455d81490cb225920a4d2bf001a2acc0198ab70292103426b8ab911de16aa0a6d2bf001a2acc1db95d281eb165c22386af01e90176a0d882a80b700cc02d83dd0b0a458460781bd211620ac63e82df09aa42dc1b290a703e2058c06681bf022a024c155405b83b64afc006814d02d245841d288370f4616b455080eb06f6169402e805b154d05a60c181da829b45841d2883704fe1e8ca298ad902d24bd202dc1db00660534155805b0369053601983b9257e51540a6820f15520bb410a93d9071a0232107c367155105362168543181212442a8859d22c105260a484e9029a48ba0ffc4d7085a12442a984ac83eb0524626922f009a02f4275815d081506f61ee81bc83b731d495f800d03962b548b088370f4616b455541cb89b6089a0ded161105631f485b8365083904ae1bd8352810f2b7413c8ada80732ee4a588b968067) (ReplayFast.packedGroup 6 0x3fc5a693ef00c503e600280d1029200cc6698d3902ca29cc17580f900d105960028cd31a72569c1b382cd0f3e57145884149a81a034600280330e1a0ef4068814917562e9c56b858718ea0cbc5a680631b3a2c743ce899282930014019870d01a2000c0029417077a1c341bd814915362a7c5218587065e29cc07585a328360d9c3ce818d2a5e29920a4c00506f6505c1de8cc72892052407583ef02ca05dc5b4818d0df24fa20bbc0050b460d9c0c68b0282cb00145788af5157a161c379865f045d05260029417026a02fc0a480ff1719052600286f10d4a1b5c34584fb1b8504d60028af115ea445c56540f986ce2952068c005000604740fe8659208e0bc42b940b5800a2a44a588bc280674f94019405f8c764f3a019c03300be02d406890f110661dfc0a48ad9270e1a9c5b940d198ea00ca05ac03300be02d463a90f110661dfc0a48ad5270e1a9c5b740b5816a161c1ef90f1105642cc88b86f30cbe302c46280eb02922b0205ad26b0f3a42dc85993992862033432f88c480bf02d402f8a7d01a24afc52040d1877221140bd8a70816b0ee454086e9106e1e8c9d38a4507ba12f452b405f8772161c02f92bf0315017e271858702fa017c07591fd0cbe14cca18405f85e20f7c1dc820127b20d9c524403381a200cc02f8ba90b1e138c32e94b11799017e1ef805f016a4afc55d40b58b1e138c32e8095086e2b5494d88370f4612f4555405f8b1e138c32e83df0776162c197805f01d6073c8fe82f70cbe2c045a583671b81017e5c194b1036900ee08494968067034402f803300764afc55f403b816a05dc5b18b0506f600ec4c986690f3d00ce068805f03a202d42c784e30cba03fc01940b5969e02d404a8ad8816b2d3c1dd819507ba162407f8b73163e0bdc4c982f31e621e743cf8291216e1d4c1cd405f81a2017c9c380e909c6025419e84b1015b0bf419b405f8b0e0f7c1dd80ad00be1e6c9e48ab102ca20aa02fc3df0776017c27180eb037a47f416f82c905820b1c07c405f86f64f24271805f105502b60e883bb0b0e02d40ea93790b0e0eec0e2879b27922b1c41a813509ce1ca40e980ad2aa507563cd81d1158102d62c381d526f207441dd832f016a0d9ca588b0c83ab161c1dd832f07be06d40e8c2f7039f138c0dec33d01d64a148fe8337022e024c93a41b587ee35b2068d2bf01a211045208a9d0b16138c3cd937314e206ce32f93ea81a303445228a39076e161c0c5c3df192e1e6c4158a3702cb42cc0b286f281a316240be80d1076e0f7464b88370f4612f427180eb23fa0c0452b40d18b1205f41ee80d1192e20dc3d184bd149103461db858907ba1e6c17580d127b105f654083bd0f3629a40bdd37302cb197c27193ea829320d439488330efe0bc41dc80b929fa074c18b8282827304d427393f7105620d43cb8729015a4e2204ac4e301ed01ae04a806b02720b542379074827311eca8f4103800a2d54a728b94805f3cac78a8ec31e660d340178f3881f331ec20140ad8d2212a405640f5800a1042003d0b7000d03461b38a56814b0f441b980a502ca0c0c06c9225043903060768141036501be037819280ab08ec3088025825a04c4542400f89ce101a006c17525bd001600680c1000a1614609957f0fe20e1485b81ef02c603e2006c00d01a2003c06080050b0a009417c83e900aa285460987f106f25212012c00d01a2003c02a8a15004a09fa060c00f001a0304002858501a21912060d1a5000901560be8005801a0344002800f01ea07f4a06800d001e015400282b5018228ba07ac9e7056a277a060c005001e0094505405580aa507c4ef405b837606fc04980a6803f0cdc02d86e6801b007c1fc800c810f56dc0e9405fa16e42cc02f9399071650c200fc0c10b22007a019d4b1170d007e060800d02060bdca0f813902f6007c56e80870a3203d40198adb159e13742a1856c810f04e4a0f801f15ba03040438adf0a6e0ab200fc0c1283e04e41e48103154a0b7c00f863b15b610140a4417ba83e04e4a31800d02060bdc5618ae30c1a030209cd41f001a040c17b82df018221341dd8fd52ba60fd2081c10301d60cdc0bd800d02064fbc08e81390aa6160c13b8ae904f21fcc3e1866a82f7003408193ef023a04e4644954082730ae40604103801a047406081031586136c9e4882b106620d485987c70f9208fc571813915ba07fc56d80f515be021c9ee41398206003408e8ac301824f2441590b3047e2b8c41a87c909b60f24abf85ab010e03d42cd811d00462b6c29e8adf19061ad40ae9295018a026408784bb0231040e006811d0182040c09c94b1031504e64738ac682070304006811d22b2136c3cf87f30b5216042c1813909ea57140814139ab8a2b32082c2f31551040e5648a21158d03de0b980c50205035e62c84b281ab043c09c80230c31030600683f9001a041404580c1018e30bc5f1859907aa077488a84390ab6049c09c80d701aa16140e88585001a008c26d8c1300421fdc0728727021e0eac16f8b8f0d0218ec58a40d5959e2b0c56e802501ee136c5718adf02f6106406a40d7820a003406383d503ba04e421c808b01ae0ef4011802101ca043c08882df09aa470206bc105001a031c1ea81dd024e1664060808b0316239c006911501ad062e473827e820b04140c581b503ad04160c581b51476)) (q (ReplayFast.packedGroup 6 0x1972056c4e301ee03a43ff9387015900d60e2803480cb08440d98a350b26019452e81391392033c3a6870b14c216d4629855b28f6298a09cc1b3146a4e9c10840cf83e22974032c3bd0a6607bc53381b3146a07f452c80cf0cc6445c5318065027213542aa8a5e83e3296c0d98a3504221c2c48a409781f6025a0d9c21103e21c14533858b0e1629741de84e30f364dcc0d98a5883e34ef410841efa7ca084205ec2f901790766363835e83771c1c0f941ad839a06b41a78178836317fc19a40bf86fe03d205ec0bd0ffe0bb205ec0bd03b60bec17f800321e220ac85980bf0cbe50c417a81ce817f02f40ed82fb05fe06c4878882b216642dc20480bf00060bd400182df039e06ec09284d50b160f9437886a506064dd496184428377162c1f286f10d4a088c31d818b09c20c0c9ba844306ba03342248d328363098400140bf86fe000a05ec00306fe000c1e580bd03ba049c0f1855f0ab2156c11182fb05fe19640dd82e7185a0b040d882df065a09a48b0808d1062084c3e88d2f0d16017ca2f818b03ae02fc0868101094502feab3913f0a5902f6111800305f60bfc32c81bb05ce30b416081b1078e0f2c16f80b1020e042c07e80bd017e053c1f3830322c220cc3bf87c71006009c2a682690456062c1d995670896487c26641bb85f6142a0d1d56725b60762092c8112791047648591392391043e08784210352069c6e4410f9ba23bb40d28e8c81f31c1c07a40bf9e9237a40d18ea0816b085c178821c8117233c0ed407580a244ba01ac3c92792571c6cc882b006a42dc10381ef083607c2017c3f906f6008c017808b024a047405a810f01a203fc146820f055a09e49f780bf0792074407c9373058e197c0b88075037d043e092808b06f606ec08786ed037d06ee01180e5027607020bac097023105ce1bd802302e50496045837b0046000c09281738aca13844ac813b0296112c1588616824b000c1fc812505ee057638681598b3607aa092c00301160dec06b81250279054e10b821903d20f74132413d9f123d3c6f68f5f04ce11d40ef4125a99e3e4206ac0c51bed022e01184b5013205cc0458093013e00bc1fc837b043e05d40a980d501a20a3410782ad04f20b1c05f80f881ab05640dd405f89b2017a017c37b004616540c1862f0d56026425a830509e2000c017844f0d7214d205ac4390116031c1ea80d503b9016e2ed86750cee428a01ed3c9052900ee05a818c805f008c04c815d0116016c2be802f004612d4278809902ba54d425b8525073a0ebc01d82a4805f008c04c815d096a13c4a9a852f2aba008c04c815d00b610d425a84f10a5e0494a9a81bb011615f40c7809300563e747e682290aea00f42e684c105ae00ba092c22503be07b426c842d0d2241c4839868529bd00be14e8023096a063c09280fb005e3e740ef8223027a136418c83370565063e2f58c50827b1364797402f804612d4278809902ba00ac0458fcd291a524c95992ed061250f409e857d2a6a15d426085db005e0d340c7867508d641f21a6c18b05d2077a092c023096a13c404c815d012600ac0458115069a3f34a49803d287a0494a60403d89e200f21a6c023096a13c404c815d012600ac04582a7064a50f4492803d827a00f42be84c32a690cde1e688bd081d0c961cb8700863b12840e8429d81264502000c683165e1aa400088230ef20a72002c0051a710c6e00286fe8633001437a4317800a1be2001c005000500560028014841300141044315800a505a188c00529c10c2e00289e88603001450142ff800a2d0a176c00515950b9e0028a0c85c300145e542d5800a2bb2164c00514510b1e0028bb6858300145c242bf800a2f3a15cc00516c90ade0028bc6856b001457842ad800a2eea155c00517a10a5e0028ae6852b00145214291800a2b5a146c00515c10a2e0028a1c850b00145d84283800a2d3213fc005142509ee0028ba684f300145ca4277800a2eaa137c0051459098e0028a3084bf00144ea4259800a288a11fc005157908f60028b54847700145b04233800a27da113c005166508960028b1c84470014588421d800a2c0a10cc0051559085e0028b2484230014532420f800a2a220ffc005153d07e60028a9083eb001453f41f3800a2cda0f6c005166107a60028a5483bf001459641db800a29ca0ebc005171107560028b7a83a300145df41cf800a2e320dec00516d106d60028bc8831b00145ce418b800a2e020bec00516b905ee6f683eb1f0105de136892b21cd05a636f86e1005105961de82e706da0ff2073c00502ca039c369816907ba0f7c55687e30df105a61b28c7c81cf00141fd816505e22c0c27d82df02ee2cdc1ef80e702d216642138a55155a162c14540e7800a0bc45818ce901cd05de002816524a613ea073c0052a122ab4073818c82cb001427d82f116060b7c352957102d2059435b86f882d300144fb836907622c720b2c0050b32109c52a8aad2ada301a0a4c579192903fe00280d1283e2b845ca8a8916f603fc0a4800516aa09ac1f083c1038a1adc1f9837b0b36171432f82e521e2094c415878505fd05260028003172a00142cd83c1043e171432f816917621bd409cc4d9217d03fe00280d1283e2b845bd8bbb0b122a245ca83c10f362efa07cc1c5027101a6175806881a300140a480d1006603e453f8ad718ea) (q (ReplayFast.packedGroup 6 0x2a9a0ecd0f121ae0b6c0ebd3e515d106e600a8ce50ebe1e7ca9e8993165501560dc82e7061e015416083fb025632240684055800a0fec1e1830f27ee20dc3d18055080106e6176800517ae23340ed81d7063e1af419182c0834b20aca59419b86060f9c19541218796048204bc4e5012d051614a808b041d03561079515047902a61de83c70479029e0a2801480eb01d405480a701aa38ca0b0c0eb033505160ad85e281d30be40a2805c812f03a404f8097022d051638594fa80bb0be4438838f28260584352805d03d207cc1e487ff0dd21e4c10c405d86f201740b095bb05f255c414c835717de0be4add805d06f20584ab8814528261a940dc81a4828b05142848efe83730be4add816100ba0de4ab8829906ae142477f9377238506960ec830a80bb017421382f907d20d948a690b902c21a94add86b7028a06940f581b9043204cc11f41eb828a07cc09981bc8373301c41e90bb059a458403241a583ea0a4414181b904ed01761b282f9229a0fa485c81610d4a56ec35b81590ffe06940ec836b03ea017413b41d984be0c0413181b98f2643c20d2c29104320dac185419b89c604520cbcf2904823c4a0b0c37905f2065c0b0405d80ba4f220cbc2f9082e1c2ca1583b50cbe065c3ff82190cda4dcc0f9419785f250ac1e686592b760fbc1cb835b05a21acc7858f3504aa3d220b9c21d2a2a07a20acc21d046607a4a79822480ab088c031836703a9009602a802514ed054e5418a8d19322a4a0a7cee9207a066c75a40018c3e00020a6c3191e7904f61de86e9106e1e8cae2861d0445049613f83670465047601c90ec81d3027c272811881b30f2425080358b1600d206bceeb1c32067c82740d58152118471f40a980ea029c23b845f1c69029e23d84790511022e1de81b880ef358438640758442384423e8467210501662ad92d6809f180403a40398072013c0868101118a041c17b88290b721c14a5791b10992007201cd41f05f60bdc16f8077007201640ea407785f60bdc16f821700b300146b6403980720bec027810d020e0404001807700b20bdc045820f051a0f241f093c9063a571c415859b0f5a049c09790b7058e2c3c15685c9014e3e4400e9289064d029e32986a10c02144a045c04f021a041c080800300ee016417b800506da569c045407787a2008c61781dd029e01cc942405980720052027c039002a029c27185b90e0a029c19e84e30b72013c03b82f700b21b4c2f094cf0b76081c986405985ee029c271833d01aa016401c858f0cba4e7c054855b00ee013c259812705f60b7c03580d701b2302c07491e90652193a074ca4f154e2c841ee8d6881b300e432e939f098e49d408880c522d24a2a06bc4e3067a20a42dd80fd295e0072054d13f23ba16ea053c04f01aa0bec17b803900ee01641ba81590e1a10f434e869f066243349cf813d2272190c31380a880b30354027807705f61f4c02c951d0652029c386843c814f013c617855905ee07aa02ccc2f0ab2156c02780d5027e008c0a780c7241201dc47887d307a20bdc17d80a700b201ec03e81eb01531c346fe8e2f03bd016616f847f01520c0c0f583350e1a1a2c77b8ed5063601640028f0e81ab178c053c375009f01dc01c80030fa6163c271833d0b7219742b0815b0bc6013c36986cf06820d141a3814d012a18e47518e9f1d36372c23d959880ef00e4270807700061f4c2c785b90cba00540ad85e30da6507c2e894b7009e1d74893828680ef138401c83d100ee1f4c2c795550b7219742ad8561002a0c0c1ba941f0bc64e7c21791b3014e0cd4997814d093e56ac0ec40a78d9a17b204ac21b121501de1e8803905ee0bec16f80770162031c149941f02a60c0c1ba80d9066a047434f939e80ef1384088805f06ea35843868ded1f023ca47a781a9049e08ca027c247009e065c0d28eca809f37940cd8dce8073029c01c817305f600bc01c87d3014e0354068809509ca16e410882f705be497c1bd81c1037e047c376815f02220144027805f093e18dc36680d700ee2c2411a8b7681af2c9c11a8bb880ef198c3a1867b00ee42f206ad5550ab613942ab85b880bf44fc9a6849c807300bc10880a705ee0bec16f87d301d24ef42718023043e099401c8a85149a10b402f84d907521a4429c8a77150e0e0425980d50bad00e69e4882b2166049431b863b00d62c2406b94350e0a00e2132c21f09c603a410880a705be0f741de84d90dd24f6441983650e4e070434087150c6e01aa10fc0e90fa6507c17d82df043e0994519863b077a1364653426585be0beca0f87d301d24ef410f82f707761364092863b0e0a2abc9fa8aa0843f2a9451d863b024903a63e980a705ee0bec16f80e883734f5c4c940e9a83e138c0748adb0e9e2b12074cc0f16ea2a0c07483e11056571c6cc90b70162049c0dc8110812b0254017412589b20492108c2110aee00ba108c33d005d029e0178101020e043404f8099012608ac2f784b50422029c2bb84ed1e8d0846080810d005e084417b821f0132027c0838435021a0072115c55d259d08a6277916c843f52bc8fe4211805e043492f4207a36235946bd87730c160e220f8d443002902d605a82f305de08f20f7c0a3074d07160e2823d05d60bfa0e2c2e505e207520d9c2e905ca087209cc0af096903dea24817c81d34f2454140cf89c6) (ReplayFast.packedGroup 6 0xc0c1ba941f00720b7c02880e107de061411e82c7055a0a3410790f11a7a20ac1458da501ee07840e8418583f634f4065818507ba086411f830b06da321a0fdc23b18ea0b520c2c3bd08061e7c3a9869f06ea2fdc0938d4081c3000c01c82df185a03cc07082c703da0b24054836d058e0b5412e82e081c30fc407083a30ab207ec861818501fa0b2a11ac3ef088508c611881e903de3db2118cf55028a3d4a112c0c91edd08867c08f5f03de3e2210fd55509be128a10dc58f07b5084693a80df1189082e1e882a8840f0914301814501923fec81082411f9100ce239803283f318ec01941ef88e200ca0f5c46f006507a6236803283cf11e401941e38a8200ca0efc46700650766232803283af118c01941c988c200ca0dcc45f0065066e22e80328313116c019416588b200ca0a9c4570065051623b803281b31c1c06c40358ffe00d209ec371033500061218000826f00e40f7410387a604da068c3fb01a103062bd80c081af00e4484402b807200aa00dc01b0ddd0326235803280e31bec038408785220c2c5eb829480e3514c038802f010e04f400a408780e2021c001859706261ad413c802f051617e406b82c70d224fdc4188833106a1f443e387290f16083c32d80330192475206bd1e309d215bc0c4852b0146131c25c811480e3213404383130632051406b836502a6075411e810300e1054ea0f8005062602a49ec4145842e088c1d2821c81af0c4c18c80870006035c1458103014a095a06bc313283e02a418c85f90cbe0fcc04386b5000a015406b8291050609fc0e3816504d618143ce40d7810e0c4c18c800306ce3caa02ac05500c5021e1ba8086819705140f44087a8a6021a056c217043231d410e409782a6035a047cf0b1e4200047c64087810e1bec189815c810f348c35a84d322ce0e7c1ca820b2a223452028c03905f90086431863f0c8213942dc86c70d9a1b4c04b80390cb20bf4272805904ea023a004c4e5013e06fc4ac811f024e08ac28a8075093e01f499780510012008436c858f01be5094056835706a2133c088815f1bde0cd432f80b1076a021c52b93731465018600193fb0072027c32c817300c2021499785d080c300e400193fb02e6196417e809f01963924830825b00c23f72065c6410072032c38640618072018496d41b59dca147428d8ee683333b8c772851f2055016e02d903f0bb619c4821418d802e178a0bec1c10bc60052087c86b0332043a009c0130036028202ec17d031a01720a9c153035217f2035c06b093e00ca0cec4d9006506660cc81a1033a37320c6c6770be1062e79a8f710cee3e0a0becf3306c63dba0a9ce3b0342374a065d2530cb209d4065412b83022132092c70d06324fbc05a40f786ea1c344b38519283e01dc03d91b302ce03dc092803924a60bf2092ce951e56069c79840f781ee197c3158dad024a1bdc3864125a83e338476a8ce306ea1adc1aa86b1060607442578315289206f207bc0f706ea1adc1aa86b106061aec3868ce119c612bc31040f79daa3b4436386c91d963b3476281a90ce619c46e78ec3021a3b2206cc0e90dfa214c69a8390804b065401240d3842e07cc0b981e917ba034c11240ab86ea03c419c408d814a04941454075893a01d4019408b88d200ca01dc42d006500d601a82ed017a0fa419d403586060dc411f826b05ca30b416a83cf0392142c185808d22c2084c418883302420cd43e8877f0f8e049c345865b1006517c01980b1056a138422381e30abe16ec25180ab065900ce01a803b00662ecc9f2828480bb3cbc3388f36806700d401d8033283e2b6a019c1e7011600cc01d803515b60f9406c403b80761c2c9de803b811600cca0f82970076096402e818b07c213dc0da80f725320adcaab8261031903de0458033283e0a5c02e818b09ee04aa01dc2d9283e0a5c07b803b277e02f40a9800282571c1c0da40f7805e05f201dc70b01ee0f9c045949519120c0c01d40f78e1600bc0be808b00660adc38381b521e220ac859911700ba062a045c035284a0a143ff829701ee04ac0c5808b007205f40a9c20105ea06d2045d425011504aea128035050a03dc15182f902fa196434a81de81ef5094001808b806a21c41424035a83e00d464b88370f465714562808b161500d601a83dd289204aa01ac03502a608c407b412b806a04ac5af80f70fa600d41999379058904ae0fe93ef02562ada01ac1b90776075c2c5832f07be00d20ebc3df283e35b41798aa6837303dca12803281ef507c14b83dd037200bc07b41b984b20ef4a0f829703ae0adc0dc885083af075c0da825928a604f20ebc3df077a51f412c81b986da077a0a9d41f15d10296052836d06d609e2052c21706d20892019c03315060b640fc403382a607e4a0f80330149054e0dc8a9303f21634a3b8a3d02a613a460a879d1326293a0a9c1b9152651dc1de8a3d0b160cbc53681d7139e0f7c1fd815314f251241998a5e83af07e49d38a3d0116293a0dcd3e503f10296052812b98ea303c1798afc806702940dc805707f61f4c019803921ba303c17582f31615029609587d3025606e41fd8a3d01a2015c1de837306060f445ff8aa70f3e0bccae28403158a0f6486e81ad014904ae0dc8ab702562adc28581d9147904ae0dc83fb05e22b44019812b15ca1a4490e81d6837306e44f18ce90c3a)))) (q (q (ReplayFast.packedGroup 6 0x41c2db8ae30b0e1e6c56183750472068c5524049801e05cc001837506064f940248a4507be0b8a024c00902e6000c616814907a64a0c01a81270216041c29d84e7192e20c43e885030a021a2c21583351a1e01aa007c00f2b8e0dd400481730072049c09780350d3e3502010c6591de9003e0b9800d006a002429d817300720084922875b106e003c8788ab2804300240b980bd18a62b3a006c1db0005002600180150012138c001822b001a063405e803906f601441eb80210092040406e80e302e20602024c3ef022208dc04f84b500ae06b2010c003020e3b6c0c0400d831a000c0b980bd00720b7c31b937102ba16e402883ef001a03f408393e506f61b1c3559489037e05f40bc83d70cb20344024815f0cba333c2b3803105ba242c32f8aa50e862c9a006c0bd02ba01441f78003045616e41bd86c7291205e4a8381010271002600a8009012604340838101000600e402c822b004212d409d800c80430dcc18180af046e0e841cc9381035e498a004c01506e6000c0f881bf02fa43440c1817f027600248ee8061004230fc8fe4021829600e403a8659039213fc010406182fa00e400184e5042219640e4400986e6000c0df817f02fa04ec0c190d1017a002427295130422022c312823500a100261b98003037e05fc0be813b0456086c1b98003037e05f40a5818321a2018401084850011008600180210ba1018641d800300720184229858f017618c406f81f706bd018603c806083c34de421941db8aee0cf400141d38da601aa0e4c715039238dc72081651c5907260e4907703be41a20e4c033033642220c6d42500050616096907a8177044405d954a830306fc0be806b023e148a0b9c0bd03fa01420aec4e3000505567af8f81006637b2033d33300ce04620a3c0fb031904fe05e932c818708842d78231018503ce079813f1eae054c7b2413f83d207247a841318cb2071482340ff81f203fc669833e81ff1adc07c807124a603fa07cccd302620234a0f80f9019601c409f828d000a021a09fc13f057a015209fc28b03aa09e44c482ac81f3032c038941f01f20a2c0ea82ad051a48143af90bb21e213e411e40f98792001464384010f3e13e40e2823f0602097415c40cba83e03e4065413182ba517207cc0f901d2076a07cc003026204f4032941f01f104f61e680032ab503e613582e5052a0f84188830f04a620f4a1a80f903fd04c685781f4825b07bc0b2908c8243031c2444105a04a40b40cd8e1481e73d847a981891edd03c61ca922a81df395c72e81ef1cb50356363807481873d5c1128f78817b0b6400140bb8c5a131c22980618032044201ec3c7042a0dac09886910642014a01ac03d15a600d455c83bf00c22bbc05d8add15520bbc05e80e9158e198c1ac40bd81762b7416a886303f100d616a93e505aa1f4c51f8039007a2b4c577803515ba03a45638aa905d21c2c95389e502b604b475a403d80c2030c51f82d5017a2b74577803d15722aa44a48ac705f24ec2061c2d5017a2b74554803d15720bbc9b78579074602c41e3916110661dfc393944f01de2b1c17c84be817b00d4577403d807a2b7405dc03515de01869f282d4807b00e49d882d4806b04146ca4027a10a059483840038006009c1b980f3006a0fec18180bb09ea00e416f803d244a080c0c08c9702e6018441981f908a61c9c340867b09aa197caa2403d806a000c01380c3000a0b8a013c0bb006a00f401c80150cb2325ca0f8ccf106620d43bf8729248a009c055c0052891009e0018375006a00f41dc83fb06060b7c1f780cb07a63764013403d806a00e416f941f181e08fa01ac003060600e416f8659283e00d411e823f05f20f2c05e837102aa0f8410e81bd0cc650d42508481107a21041c390bb0f0e1b8c15d868b04a234848d8905c806b00e4a0f8003078e1ba4419877f006a03cc05582af2816082401e820102aa1a9c0ff40ab800600d40798039078e1ba441a872910661dfc32c82df017a0754104820f03a60a040938213010b09d40554035807202ec1e386e9106a1ca4419877f0cb2333c001830305be00d405e81d501aa0fbc1e98dd906ea009e0788026806b00e405d83c70dd220cc3bf941f00060c0c27a82af123e502c109803504120f2c1b8803d024205cc34383e1281e04f40c2865f0bf246ca01ad41f000600e404280350519021600183d3007202ec1e386e910661dfca0580b1123e084c157801510621f4441590b3283e1964181820100a20dc41f3812108260cd40938151027e43ec345945f0ab615640a380710d861b3407b852f23aa0d84042414783ca1adc15540ef833a03ba01ec035007a0a5411f81471065061641a8729105642cc07b940f0cc607fc921826281ef0864a1a81f281df07e434040d5841e490c14540bb800600e405d807101aa0f2c1bf80bd01ee1a7c18186bd036e44d2070c3c9078e019206ac0bb000600e416f80e128ee000c6168071007203540de951503fd03560018c2d0072035411f9515052903560018c2d00720b7c1f280ef0f3a1f7c06a40e1825601c4163823b03da0afc16480a907be0db4a0340bba83e000c01c80e101d202f40aa80f7185a02ea07bd41f04760b5410082be81770f2c18183750d3e34f405d833506ee084c35b80f700ca0a540ff891f0efa50d207bc429037a13dc11f40e18006) (ReplayFast.packedGroup 6 0x1b4c320816906860f5407c807902f63b540088f8101a60bcc246851f24660ab201fc0090c52000c18c86430bf60412010c37b001218a4010829d0c5234cc0df402181d2000c0178cd300b5002603680088017000c8574009804200240058955000601dc1d8814c8017008401f806d01fe1c3403c8197001501b609e8020807f000c1ea8120806f000c11382b9026609ea019c0ff0e190086001803f013a0084ab8803300da1b4c383803707ce42c47324037800634b4695800926c23bf4065808301d24a5c1af832d02c6056402481ab006d01b60018033004200fc1bc901a806700fc001809d10a606cc065803305de03a417f4033a83e00ca010c09d019600fc004941f015a06cc057870700420954019c2190066088a010c0cb00124d84058809f2a0a507c010806d043200ce0f9803309f902c60d980cb00124d84a0f8003016217dc34c923d0caa190c3258495287e3c1417681cf0cea13f2058c0cb00423f4c11981a72b8d02be1b293612abe02bc78286751fba48f47ef40af84aa087413e8d98815b1964004936100063bf404e80cb007e507c8238fe90d9a1b1c3838243208a3e3c10e821903e617cc341861f07924dcc10086610409027601f8095800621c2036c1b30042088a01fc00926c2000c05a8efd0cb2016c60e90471fd2358481186d30d9a00fc80c9045014a4d72005c0ff0196507c00180ad03e6002c8998218806f507c1488277108e018a005d41f0432088c27b81f28013002400586d3017d002e005800900061b4c098800900160d94a0f803700da032c9e4882b216602540ea828d286a03fc0e84095a83e0014ad3406d8bee0f540638095262e077201bc6d31f21002e001954f0cda507c01b821900120d9431b81f3006650c441e90bb0da61d0c9e480cb04e6002a019c0030c35002601980370c6e507c001806d0536046426a809d0012453408e822307da03dc27981f2813b507c10c821707ba533c0738d6c80db00cc2fb803700da1964a0f8219042e0f740018095019636646b680b1013a0c6204ac65304e2035a036c1910013000c20b8037001100ce01b80030066105c04a8009843a06eca0f82190b16000c1e3806d04460024a15409580064aac05880c71b32032a01bc095000600dc12580af0d8e04944c7819126e102be78a8f2b049e3772047c003022d00d6a0f803480a30a2c02882ac811715ec117814101d900d6148831f00690226386831700f1021638680788017000c38680b507aa031c005817720c5020605a807980063cf2026c02f0c41011e0018047009901d6a0f831480cb0da4a0f829080c34cbc153860124a9016e38680b51f85015e0f381b901923892026c04d0231002e06383d50016020498a81dc807700ec0f6405380a603240f7903080a740740a2902080a30b1c6298278809308cc13f8215060100e601c86c9007900e680980391dc100f60da81988073147480a400f801e009c03984c700720104398800f004e012c7bd8049098e00e402080732582188c667805100a6015c366803d22820b3c05085eb144e04ac64481790c65014e0078f7b2132032483f4051a0a6032482540499f960324782403d807a40140648ffc807b146412186c7011e3e3a01cc0030229009e01c8027019206e48344039a12241dc0a990888043092412a8fa6801f00840018109092a188c8a382a709c612e400780b5092a000c07480d90bc100ce0018f35024a3e42010c4e109720082016c4c700b50096001811880430084096818503b241a2010d0772136062484440199cee39c474180011d09003e811902902ca40e2006c00d20da389c0ef9064801b0034019819b2101003671881651c75002607580f08007000c2c784e30cba003400c800f017a00e4004818d16a62ed4543917d0eb620dc0068039001e02f48788b528033000c9f2800f02e6003401682e2801f000c19e80390cb2000c271800f0ab600640ce8f708033000c271821f23aa111c08080d4801f00e49b1400d803200e432c8f7b001a00e432c8009001e059c28c81731d9e0dd46198f49034e3a8200cc0090032000c01284e5001a003c0b980bd007219640b385190042375c0d483751ddd008632c81950eba0dd4010807d049a46cc091803d00d6153c19c8423265d00f696d808500a100860ca830306ea1d7432c849900ea17ec96d912f00a21a7c1f78339236601ec1ad86c726b2418200cc003004a139401c800d0012003c0b38519032a05cc00c80210eba0dd401e849900ea17ec96d912f0d3e0ce40448110807b14640b9800d001e00240b3803d004300e40104019801205cc00c8ecb007b06541ba807d2366178a00cc00309ca16e4004819502e600e424c80750bf6013496d86cd0da644bc19c8c2d02863b2c00c8192804b1464004800f02ce078c01e815d0072196402480251c81012601c8659212100f600184e3007a01ac31395331de23bcc0f58dd4807b0784001402583ae4222006c18d05be00e405e8009001e03840068061004a019453b8a4d007a2a12012c0bd001200940b385890006481c5fb83e50eaa01243e8805327ca2ee2030d53d04ba1d7c1b683690ea6292c5fd8b18809302f400193e5172d003e024800f001205cc001818d1472314c9bc80348093003c0b980bd0072000c0248ab5147615e41d1814902a24a0c1e386590216)) (q (ReplayFast.packedGroup 6 0x3c14008804f003100ae005805a804f002c010801d002a006c02b8025028e025a00ec0050016000c03b80570da605d200dc0c903ce010c6f040118016008407d801100390016002803a801f006c029800b001e03cc03980772705006e0058027045a003c001820700a603cc039801b00ee033434b802a801f014c06680490236003a036c00b0041014e0668056803703340058003022e010c00d806d00ee005403781a70016014c7a1406f80163a6a01cc00b007101b6021806d00163d4a036c00b008607bc7b7404380da006e021800b0035010e02180771dad01b60a280c91eae01dc00a806d0192069c74c406d81923cfc029c00b00f5009e0668027009e014c0648f1880a7002c78d404f80ae01dc00580031f4a49da013c02700163db2013c05303d23de401380cd00ae002c3138077009e3c7202bc00b011d014e01380cd0016000c7fc811700fe000c80f80530cee41d2029c077000649dc89c804100d9009e00580f300a63fe431492c7004d014e02b800b001a01dc079815300a63ffa02bc00b001a01dc079900100a718a4027d277258e01042ef40459cf639f40a98e7e8057002c001807900ae011401581e901050116005800300a607a480f402b810241d2009d0d301b601ba008c00b010a004401980870076001402a86c70a5e01d2008c02b0b96021404395330076001436985f7002203ac02740118b96000c01d820d251e196401980112a66004c00a852900fa051c08c80450bba533c36c4085810e02140794087808e4ae2042c11b00d1011602280a0810302047fc4083895641d2040c1e90c2a3b6473d407981de423c8178e7f182e400202bce5903d2397a027c65324aa174a006c00d00ae00340278e2902a638ca03ac00325820b0c08b405b803601d2027c00d03ae07ac83340398d8e0082009c03900f2013c01a805b002601aa02dc0210d8e016c03c81af0072013c6e394ce80f301e401a801280f300e403c9129296e070403dc6d3004101e60e081d3004101de019801280eb3d547b181531ed9014e0299036800b030c002407188460012036c161000901a68d3800480cb462c0024063a4be001202dc2290009016621d800480ab01640024051a84a0012026c515000901264628004807f1f4c002403d9052001201dc33d000900e68e98004806f197400240358b1a0012019c58f000900be2bb800480571c1400240218b720012009c0050026027c00180211ec6002c32e8f6d00ce054c7aa4021800a004c04f84e3000a000c32e80670037006c7b081651ea5006e0dc80c91ea1004e002801309c608ac960809f0c4e026496e8093031e4b1c25a80df001e460a009c005013e000c005865d0b66019c0614011819e0012005c4e3000900262d88004800f5554002c007027a00140048007283e002c14681d104f200446ce81a48023001400581d1283e0a3400482790786162c3cd81d480170014004941f00ea002c46780548017001403a8009000e00440ca941f001600d40608086801700141de8011011200240038d9d014a1092002c007030e03fc0048011283e002c1468065006a030402a800500d1002e003818700e2004400583c30026006c15693312409006e1f0800b00220da403440138016001c0c380ff018e0f5403883f300120044a0f80030036233418f805500260b8200dc007030e03fc06383d500e20fcc0048011032a000c0ea8051002705dc045400b80e2001c0c38009002209e413d83bd014a2142004c0090036259c03d8d608013006c003802b075a0dd40638021265e002c00983190012000c3869041204a05b40fc803a8037001c01580c70036040a015c00b0066002c009831900f1008600383d100060a9c19281b10ba9006e0118006802705ac003c0130c4203a4003401399a6001e00d8013000e07540108013283e0a342cd83e101521ba42e2865f281e085a010c1c50109001e00d941f00420bb401581cf000e02540654007878e071c00890f11b32571c41580b30252001a015c01100060fb43839109082a032c31a80628043006c17280032645006e17f80030cb206cc79a4013802601c400d941f004202aa00dd41f0042001400d8011047e0bfc15c90e3161d0086669801280370fec05a401387f602d41fd808480230054017865900063cd405a8011002a0f3c0018e648023005400880ff00990046065800301d2072c1a5802f027e004413b81cf037a02440f94011805e000c1a580e9283e004409a92a3047d00460018e65076a04fc01780e909420bfc03190f110661dfc05c80b70445002601080090c52000c00883e701d20de48a08d33217200ac00d80f50c5234ccab08013002900ae9d786c7201d004e369810e80230084009808d00223d3c0108013011a55c401592530e1900ae0108013011a004400486290006558489f8d330632383c770901b0ae200e40159014802700243148003002655848a0913f1a66259c38684bf007d004e0b580130d9a0044181803307a606da009c16b010100461ba80090c520d1c369802100060d2400980112ac244fc18c86071c2a00f4774903d0057067c1374013804200241a483470da6000c05a93711dfa3ba481e816f0092067c01b814f1c2a070c9194011801208e436980110042002431486430bf604dc00981548023008400a8009005609b41a48629068e) (q (ReplayFast.packedGroup 4 0x44243803d00d203ac8d840118016011c0008033006e44bc2fd8003022e00b4282400f8016000c0c5400d8016000c08b8147023100261bd8003003e0002002c051001248f401c800f002a001400580211ef61b4c7a481a10352069c7678de91d42047c246809b0026003491d400f800a002c001807b003d0026002800b0006002400791850031003e08d8005009a002c001848d0136003c07d803c801f188c153801712aa00443374009800a002c017801b0012124c28686cd00410026002800b0c46046c00d8009093210c4320800300da1b1c36686d300e2007c00e8307028600a43268271001e028c00580e500c90076038802f007e055c0e6830d005200cca3c4009805e0014242850d0d9a002200dc00b00a9003e0058003001e0a9c10584c72566126200cc00b0006126428280c500c1005e15392e729150046138820a801f000c0894001806600040058003006e019a002c005183a0002006c4e92a450016000800b004a00ec01793328003002c001800500420154000800d022e009403a80350d8e1b4c297801702f9000600880770016008400c8005001e000c022811500ea012c02086cd0a3239bc93b86c70da63a1c7398e89000239e200cc0050032189c01540198016008400e801503c6006c002800f0d9a1b1c3698027228e) (ReplayFast.packedGroup 3 0x58033006e00340008047224d000600080050016000c003811529d60172003c0330016003432c802300020014035809b0b96001c2b0855f00b201540318037000612fc00480fb05420a3c02491b9001e056c1f782d30062179a007c00d0016001403580fb0092018c2e591b906661962002c0330016003432c80230b9e000400385610abe01640108037000612fc00486cd0da6001424785bb0c96123408c80a7053e0a84062952711e90036000800b0042002400a80030022003c08b85d101d6017c36386d3001a0d7a007c013000a003a009c00b0002001c2dd848d001d00460058063000200cc01b8047225e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34274 : (runProg 6 (evenMask 217) (s34274,get4 s34274 0) p34274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h72 h80 h84 h91 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R Z7605 u108 108),(R u1 Z3 1)⟩,⟨Z830,Z4960,Z830,Z830⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6012 u54 54),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6807,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z139,Z4120,(R Z7769 u108 108),Z139⟩,⟨(R Z1118 u54 54),Z5126,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1840,(R (R Z6234 u16 16) u80 80),Z1840,Z1840⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z7148,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4263 u84 84),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1278 u27 27),(R Z5321 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2158 u46 46),Z6386,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3261,(R (R Z7401 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z547,Z4531,Z547,Z547⟩,⟨(R u124 Z1455 124),Z5546,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),(R Z6574 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3533,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3856,Z7646,(R u65 Z29 65)⟩,⟨Z928,Z5015,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6836,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4147,(R (R (R Z7826 u54 54) u64 64) u108 108),(R Z191 u84 84)⟩,⟨Z1141,(R Z5194 u84 84),Z1141,Z1141⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6282,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2992,(R (R (R Z7197 u16 16) u54 54) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z4327,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,(R Z5363 u84 84),Z1333,Z1333⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨Z3328,(R (R (R Z7418 u16 16) u54 54) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z575,Z4649,Z575,Z575⟩,⟨(R u93 Z1490 93),Z5632,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,⟨Z3618,Z7491,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7677 u64 64),(R u65 Z62 65)⟩,⟨Z990,Z5067,Z990,Z990⟩,⟨(R Z1788 u39 39),Z6126,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2668 124),(R (R Z6864 u54 54) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z281,Z4188,Z281,Z281⟩,⟨Z1178,Z5222,Z1178,Z1178⟩,⟨(R u103 Z2015 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u91 Z3045 91),(R (R Z7293 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z492,Z4383,Z492,Z492⟩,⟨(R u91 Z1389 91),Z5425,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2251,Z6478,Z2251,Z2251⟩,⟨Z3386,(R (R Z7435 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4707,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z5768,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6690,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3671,Z7519,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4071,(R (R Z7726 u54 54) u64 64),(R u1 Z99 1)⟩,⟨Z1006,Z5095,Z1006,Z1006⟩,⟨Z1824,Z6184,Z1824,Z1824⟩,⟨(R u56 Z2789 56),(R (R Z7017 u54 54) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u72 Z331 72),Z4226,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1202,Z5263,Z1202,Z1202⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7332,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z511,Z4446,Z511,Z511⟩,⟨(R u91 Z1411 91),Z5489,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2317 109),Z6534,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R (R Z7453 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z720 u80 80),Z4926,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5976,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3730,Z7567,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7612 u108 108),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4968,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1641,Z6020,Z1641,Z1641⟩,⟨(R u113 Z2558 113),(R Z6813 u54 54),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4126 u84 84),(R (R Z7777 u54 54) u108 108),(R Z163 u8 8)⟩,⟨Z1124,Z5143,Z1124,Z1124⟩,⟨Z1850,Z6242,Z1850,Z1850⟩,⟨Z2942,(R Z7156 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z392 72),(R Z4286 u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5329 u84 84),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2179,(R Z6398 u64 64),Z2179,Z2179⟩,⟨Z3300,(R (R Z7405 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z554 91),Z4536,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1471 29),Z5572,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),Z6586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3559,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7655 u54 54),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),Z5037,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6841 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R Z5201 u84 84),Z1145,Z1145⟩,⟨(R u38 Z1931 38),(R (R Z6296 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7202,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z460,Z4343,Z460,Z460⟩,⟨Z1347,(R Z5375 u84 84),Z1347,Z1347⟩,⟨Z2235,(R Z6446 u64 64),Z2235,Z2235⟩,⟨Z3337,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z585,Z4654,Z585,Z585⟩,⟨(R u93 Z1494 93),Z5642,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6633 u54 54) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3633,Z7498,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R Z7687 u64 64),(R u65 Z66 65)⟩,⟨Z994,(R Z5074 u84 84),Z994,Z994⟩,⟨(R u103 Z1797 103),(R Z6142 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2713 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z4198,Z290,Z290⟩,⟨Z1183,Z5229,Z1183,Z1183⟩,⟨(R u103 Z2024 103),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3085 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z498,Z4402,Z498,Z498⟩,⟨(R u91 Z1395 91),Z5436,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2260,Z6494,Z2260,Z2260⟩,⟨Z3427,(R (R (R Z7439 u16 16) u54 54) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4906,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5782,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6748,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,Z7525,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R Z7736 u54 54),(R u1 Z103 1)⟩,⟨Z1042,Z5102,Z1042,Z1042⟩,⟨Z1828,Z6192,Z1828,Z1828⟩,⟨(R u103 Z2829 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4231,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u56 Z1208 56),Z5276,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2110 109),Z6354,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R Z7342 u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z525,Z4451,Z525,Z525⟩,⟨Z1425,Z5502,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6542 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R Z7459 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z741,Z4932,Z741,Z741⟩,⟨(R u93 Z1581 93),Z5984,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R (R (R Z6788 u16 16) u54 54) u80 80),Z2522,Z2522⟩,⟨Z3738,(R Z7573 u54 54),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R (R Z7626 u54 54) u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,Z6034,Z1654,Z1654⟩,⟨(R u49 Z2577 49),Z6823,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z167 u8 8),Z4131,(R (R Z7798 u54 54) u108 108),(R Z167 u8 8)⟩,⟨Z1132,Z5152,Z1132,Z1132⟩,⟨Z1857,Z6256,Z1857,Z1857⟩,⟨(R u62 Z2965 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4294 u84 84),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1309,(R Z5335 u84 84),Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z6408,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u91 Z558 91),Z4563,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1477 29),Z5601,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3582,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7661,(R u1 Z38 1)⟩,⟨(R Z958 u27 27),Z5050,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1753,Z6094,Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z4166,Z247,Z247⟩,⟨Z1149,Z5208,Z1149,Z1149⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z6304 u16 16) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7216,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z475,Z4351,Z475,Z475⟩,⟨Z1353,(R Z5398 u84 84),Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6456,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3353,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z594,Z4671,Z594,Z594⟩,⟨(R u93 Z1498 93),Z5712,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u108 108),(R Z6642 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3642,(R Z7505 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,Z7706,(R u65 Z70 65)⟩,⟨Z998,(R Z5081 u84 84),Z998,Z998⟩,⟨(R u103 Z1809 103),Z6156,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,(R (R (R Z6941 u16 16) u54 54) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z317,Z4203,Z317,Z317⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨(R u103 Z2028 103),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3093 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z502,Z4420,Z502,Z502⟩,⟨(R u91 Z1402 91),Z5457,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 Z2302 45),Z6504,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,(R (R Z7444 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z671,Z4914,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5856,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6768,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3710,(R Z7546 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R Z7743 u54 54),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z6206 u108 108),Z1832,Z1832⟩,⟨(R u56 Z2846 56),Z7099,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4250,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 Z1216 56),Z5298,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7355 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z538 u27 27),Z4468,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1440 91),Z5516,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2325 109),Z6554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R (R (R Z7463 u16 16) u54 54) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z748 u16 16),(R Z4941 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5992,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2530 49),Z6795,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3758,Z7582,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7638 u54 54),(R u65 Z24 65)⟩,⟨Z906,Z5005,Z906,Z906⟩,⟨(R Z1658 u80 80),Z6050,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),Z6831,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4136,(R (R Z7811 u54 54) u64 64),(R u72 Z178 72)⟩,⟨Z1136,Z5177,Z1136,Z1136⟩,⟨(R Z1866 u108 108),(R Z6268 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2982,(R (R Z7192 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z4311 u84 84),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1322,(R Z5345 u84 84),Z1322,Z1322⟩,⟨Z2189,(R Z6422 u108 108),Z2189,Z2189⟩,⟨Z3323,(R (R Z7413 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z568,Z4571,Z568,Z568⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6606,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7668 u54 54) u108 108),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z5060,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,(R (R Z6110 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u56 Z2634 56),(R Z6855 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u38 Z267 38),Z4171,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1167,Z5215,Z1167,Z1167⟩,⟨(R u103 Z2009 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3033 124),(R (R Z7273 u54 54) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4378,Z486,Z486⟩,⟨Z1357,Z5418,Z1357,Z1357⟩,⟨Z2244,(R Z6466 u108 108),Z2244,Z2244⟩,⟨Z3373,(R (R Z7431 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4690,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5737,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6658,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3649,Z7512,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4063,(R (R Z7717 u64 64) u108 108),(R u1 Z89 1)⟩,⟨Z1002,Z5088,Z1002,Z1002⟩,⟨Z1820,(R (R Z6176 u16 16) u80 80),Z1820,Z1820⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6994 u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4212,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1198,Z5246,Z1198,Z1198⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R Z6340 u16 16) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7308,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z507,Z4428,Z507,Z507⟩,⟨(R u91 Z1407 91),Z5466,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2313 109),(R Z6516 u54 54),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z714,(R Z4921 u84 84),Z714,Z714⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3719,(R Z7556 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R (R Z7753 u64 64) u108 108),(R u65 Z127 65)⟩,⟨Z1095,Z5117,Z1095,Z1095⟩,⟨Z1836,Z6222,Z1836,Z1836⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z7121 u108 108),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4256 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u72 Z1235 72),(R Z5314 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2151,(R Z6374 u108 108),Z2151,Z2151⟩,⟨Z3246,(R (R Z7391 u54 54) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z543,Z4526,Z543,Z543⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5536,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2359 109),Z6562,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z772 u80 80),(R Z4951 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z6000,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z6801 u54 54),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3762,(R Z7590 u108 108),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z7606,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6014,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6808,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z4122,Z7770,Z141⟩,⟨(R Z1119 u54 54),Z5138,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1845,(R (R Z6236 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2895 49),Z7149,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4270 u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5322 u84 84),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2159 u46 46),Z6388,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3263,(R (R Z7402 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u124 Z1458 124),Z5566,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2385 45),(R Z6576 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3536,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R Z7647 u54 54),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),Z5016,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6068,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6838 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z4148,(R Z7833 u54 54),Z194⟩,⟨Z1142,(R Z5195 u84 84),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6286,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2997 u126 126),(R (R Z7199 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R Z5367 u84 84),Z1335,Z1335⟩,⟨Z2210,Z6438,Z2210,Z2210⟩,⟨Z3331,(R (R Z7419 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z579,Z4650,Z579,Z579⟩,⟨(R u93 Z1491 93),Z5633,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6620,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3619,(R Z7494 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7678 u54 54),(R u65 Z63 65)⟩,⟨Z991,Z5068,Z991,Z991⟩,⟨Z1789,Z6130,Z1789,Z1789⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6868 u64 64) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4190 u84 84),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1179,Z5224,Z1179,Z1179⟩,⟨(R u103 Z2016 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3079 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z495,Z4384,Z495,Z495⟩,⟨(R u91 Z1391 91),Z5426,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2253,Z6484,Z2253,Z2253⟩,⟨Z3412,(R (R Z7436 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5769,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),Z6694,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3672,(R Z7521 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R Z7729 u64 64),(R u1 Z100 1)⟩,⟨Z1007,Z5096,Z1007,Z1007⟩,⟨Z1825,Z6186,Z1825,Z1825⟩,⟨(R u56 Z2796 56),(R (R Z7030 u54 54) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4227,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1203,Z5267,Z1203,Z1203⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z7334,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨(R u91 Z1412 91),Z5493,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2318 109),Z6536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z721 u80 80),Z4927,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z5978,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3733,Z7570,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R (R Z7613 u54 54) u108 108),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4973,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1647,Z6022,Z1647,Z1647⟩,⟨Z2574,Z6815,Z2574,Z2574⟩⟩,⟨⟨(R Z164 u8 8),(R Z4127 u84 84),(R (R Z7781 u64 64) u108 108),(R Z164 u8 8)⟩,⟨Z1125,Z5147,Z1125,Z1125⟩,⟨Z1851,Z6246,Z1851,Z1851⟩,⟨Z2946,(R (R Z7173 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z395 72),(R Z4288 u84 84),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5330 u84 84),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2182,Z6402,Z2182,Z2182⟩,⟨(R u124 Z3309 124),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4550,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1473 29),Z5576,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6590,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3566,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7658,Z35⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨Z1712,(R Z6084 u54 54),Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z5202 u84 84),Z1146,Z1146⟩,⟨(R u38 Z1937 38),(R (R Z6298 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7203,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z465,Z4345,Z465,Z465⟩,⟨Z1348,(R Z5376 u84 84),Z1348,Z1348⟩,⟨(R Z2236 u108 108),Z6450,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3339,(R (R Z7423 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z586 u16 16),Z4655,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1495 93),Z5646,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6636 u54 54) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3637,(R Z7500 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R Z7692 u54 54),(R u65 Z67 65)⟩,⟨Z995,(R Z5075 u84 84),Z995,Z995⟩,⟨(R u103 Z1798 103),(R Z6144 u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),Z6918,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4199,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1187,Z5230,Z1187,Z1187⟩,⟨(R u103 Z2025 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3087 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z499,Z4403,Z499,Z499⟩,⟨(R u91 Z1396 91),Z5437,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2263 u60 60),Z6496,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3430,(R (R Z7441 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4907,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5838,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3679,(R Z7526 u54 54),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R Z7740 u64 64),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5104,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z6194,Z1829,Z1829⟩,⟨(R u103 Z2830 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4232,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u56 Z1210 56),Z5292,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2115 109),Z6356,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),Z7345,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z530,Z4452,Z530,Z530⟩,⟨Z1427,Z5510,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R Z6544 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z745 u16 16),Z4936,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z5986,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3739,(R Z7577 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7634,(R u65 Z21 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨(R Z1655 u80 80),Z6038,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),(R Z6824 u54 54),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4132,(R Z7803 u54 54),(R u72 Z172 72)⟩,⟨Z1133,Z5156,Z1133,Z1133⟩,⟨Z1860,Z6258,Z1860,Z1860⟩,⟨(R Z2970 u60 60),(R (R Z7189 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4295 u84 84),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1311,(R Z5339 u84 84),Z1311,Z1311⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z560,Z4564,Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z5602,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),(R Z6598 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3585,(R (R Z7484 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R Z7662 u54 54),(R u1 Z39 1)⟩,⟨Z959,(R Z5057 u84 84),Z959,Z959⟩,⟨(R Z1759 u102 102),(R Z6098 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2616 113),(R Z6849 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z264,Z4167,Z264,Z264⟩,⟨Z1154,Z5209,Z1154,Z1154⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R Z6306 u16 16) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z3030 124),Z7224,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z476,Z4352,Z476,Z476⟩,⟨Z1354,(R Z5403 u84 84),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6458,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3355,(R (R Z7428 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R u93 Z1499 93),Z5716,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6644 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3644,Z7506,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u84 84),(R Z7707 u54 54),(R u65 Z71 65)⟩,⟨Z999,(R Z5082 u84 84),Z999,Z999⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6944 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4204,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1195,Z5240,Z1195,Z1195⟩,⟨(R u103 Z2029 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3096 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z503,Z4425,Z503,Z503⟩,⟨(R u91 Z1403 91),Z5458,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2303 45),(R Z6506 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3452,(R (R Z7445 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z692 u16 16),Z4915,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5954,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6771,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3715,(R (R Z7547 u54 54) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,Z7745,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z6210,Z1833,Z1833⟩,⟨(R u56 Z2847 56),(R Z7100 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z343,Z4251,Z343,Z343⟩,⟨(R u56 Z1219 56),Z5302,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2128 109),Z6364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7370 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z539,Z4514,Z539,Z539⟩,⟨(R u91 Z1442 91),Z5520,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,(R (R Z7464 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z750,(R Z4942 u84 84),Z750,Z750⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5994,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2531 49),Z6796,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3759,(R Z7583 u54 54),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R Z7642 u64 64),(R u65 Z25 65)⟩,⟨Z907,Z5006,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6832 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z180 72),Z4138,(R (R Z7818 u54 54) u108 108),(R u72 Z180 72)⟩,⟨Z1137,Z5178,Z1137,Z1137⟩,⟨(R Z1868 u108 108),Z6270,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1323,(R Z5346 u84 84),Z1323,Z1323⟩,⟨Z2197,(R Z6424 u108 108),Z2197,Z2197⟩,⟨Z3324,(R (R Z7415 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z569,Z4572,Z569,Z569⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6612 u54 54),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3613,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7671 u108 108),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z5062,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z6114,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2647 56),(R Z6856 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4172,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1170,Z5216,Z1170,Z1170⟩,⟨(R u103 Z2010 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7280,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z488,Z4379,Z488,Z488⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨Z2246,(R Z6468 u108 108),Z2246,Z2246⟩,⟨Z3382,(R (R Z7432 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4691,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5738,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6666,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3651,(R Z7515 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4065,(R Z7718 u54 54),(R u1 Z90 1)⟩,⟨Z1003,Z5089,Z1003,Z1003⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7009 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u72 Z328 72),Z4214,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1199,Z5258,Z1199,Z1199⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z6342 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7309,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z508,Z4431,Z508,Z508⟩,⟨(R u91 Z1408 91),Z5467,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2314 109),Z6518,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R (R Z7450 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z715,Z4922,Z715,Z715⟩,⟨(R u29 Z1555 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3725,(R Z7558 u54 54),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R Z7754 u54 54),(R u65 Z128 65)⟩,⟨Z1101,Z5120,Z1101,Z1101⟩,⟨Z1837,Z6224,Z1837,Z1837⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R Z7130 u108 108),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4258 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1241 72),(R Z5316 u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2152,(R Z6376 u108 108),Z2152,Z2152⟩,⟨Z3258,(R (R Z7398 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z544 91),Z4527,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5537,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2362 109),(R Z6566 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3527,(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R Z773 u80 80),Z4952,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z6002 u108 108),Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6803,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3763,Z7591,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7607 u54 54),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4965,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6016,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6811 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z161,Z4123,(R Z7771 u54 54),Z161⟩,⟨(R Z1121 u54 54),Z5141,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1847,Z6238,Z1847,Z1847⟩,⟨(R u113 Z2921 113),Z7150,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4275 u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1286 93),(R Z5326 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2161 u46 46),Z6390,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3296 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u91 Z550 91),Z4534,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1468 29),Z5567,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6578,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3538,(R (R Z7475 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7651 u64 64),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z5020,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6070,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6839,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4151,(R (R Z7836 u54 54) u64 64),(R u1 Z195 1)⟩,⟨Z1143,(R Z5197 u84 84),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6288,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4332,Z455,Z455⟩,⟨Z1341,(R Z5368 u84 84),Z1341,Z1341⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨Z3333,(R (R Z7420 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z580,Z4651,Z580,Z580⟩,⟨(R u93 Z1492 93),Z5637,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6630 u108 108),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7679 u54 54),(R u65 Z64 65)⟩,⟨Z992,Z5072,Z992,Z992⟩,⟨(R Z1791 u39 39),Z6134,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,(R Z6869 u54 54),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z285 72),Z4194,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1180,Z5225,Z1180,Z1180⟩,⟨(R u103 Z2021 103),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3080 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z496,Z4399,Z496,Z496⟩,⟨(R u91 Z1392 91),Z5430,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2255,(R Z6490 u64 64),Z2255,Z2255⟩,⟨Z3417,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4904,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5773,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z6696,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3674,Z7522,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4079,Z7733,(R u1 Z101 1)⟩,⟨Z1008,Z5097,Z1008,Z1008⟩,⟨Z1826,Z6188,Z1826,Z1826⟩,⟨(R u103 Z2827 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4229,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u56 Z1205 56),Z5270,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u72 Z2074 72),Z6350,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7336 u108 108),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,Z4448,Z513,Z513⟩,⟨Z1413,Z5494,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6538,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R Z7455 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z722,Z4930,Z722,Z722⟩,⟨(R u29 Z1569 29),Z5980,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3735,(R Z7571 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7618 u54 54),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1650,(R Z6026 u64 64),Z1650,Z1650⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z165,(R Z4128 u84 84),(R Z7782 u54 54),Z165⟩,⟨Z1128,Z5150,Z1128,Z1128⟩,⟨Z1854,Z6248,Z1854,Z1854⟩,⟨(R u62 Z2952 62),Z7177,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4291 u84 84),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1299 93),(R Z5333 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),Z6404,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7407 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z556,Z4551,Z556,Z556⟩,⟨(R u29 Z1474 29),Z5580,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3570,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R Z7659 u64 64),(R u1 Z36 1)⟩,⟨Z936,Z5042,Z936,Z936⟩,⟨(R u38 Z1723 38),Z6086,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2613 113),(R Z6843 u54 54),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4164,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,(R Z5203 u84 84),Z1147,Z1147⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z6300 u16 16) u80 80),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u124 Z3026 124),(R Z7208 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z471,Z4347,Z471,Z471⟩,⟨Z1349,(R Z5377 u84 84),Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6452,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3351,(R (R Z7424 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u16 16),Z4656,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),Z5710,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,(R Z6638 u108 108),Z2469,Z2469⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,Z7699,(R u65 Z68 65)⟩,⟨Z996,(R Z5077 u84 84),Z996,Z996⟩,⟨Z1800,Z6146,Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4200,Z300,Z300⟩,⟨Z1190,Z5234,Z1190,Z1190⟩,⟨(R u103 Z2026 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3089 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z500,Z4404,Z500,Z500⟩,⟨(R u91 Z1400 91),Z5438,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2266 u60 60),Z6498,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3433,(R (R Z7442 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4910,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5842,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z6757 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3707,(R Z7532 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R Z7741 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5105,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6196,Z1830,Z1830⟩,⟨(R u103 Z2833 103),Z7082,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z340,Z4235,Z340,Z340⟩,⟨Z1212,Z5293,Z1212,Z1212⟩,⟨(R u109 Z2116 109),Z6358,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,(R Z7346 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z534,Z4466,Z534,Z534⟩,⟨Z1430,Z5514,Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z746 u16 16),(R Z4937 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),Z5988,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3741,Z7578,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7636 u108 108),(R u65 Z22 65)⟩,⟨Z894,Z4990,Z894,Z894⟩,⟨(R Z1656 u80 80),(R (R Z6042 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2579 49),(R Z6828 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4134,(R Z7808 u54 54),(R u72 Z174 72)⟩,⟨Z1134,Z5172,Z1134,Z1134⟩,⟨Z1863,Z6262,Z1863,Z1863⟩,⟨(R u124 Z2975 124),(R (R Z7190 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z4296 u84 84),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1316,(R Z5341 u84 84),Z1316,Z1316⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨Z3320,(R (R Z7411 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4567,Z565,Z565⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6602 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3589,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7663,(R u1 Z40 1)⟩,⟨(R Z960 u27 27),Z5058,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1760 u102 102),Z6102,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4168,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1155,Z5211,Z1155,Z1155⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R Z6308 u16 16) u80 80),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z3031 124),(R Z7237 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z478,Z4366,Z478,Z478⟩,⟨Z1355,(R Z5407 u84 84),Z1355,Z1355⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨Z3357,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z605,Z4675,Z605,Z605⟩,⟨Z1500,Z5732,Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6648 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3645,(R Z7507 u54 54),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,(R Z4059 u84 84),(R Z7712 u108 108),Z87⟩,⟨Z1000,(R Z5083 u84 84),Z1000,Z1000⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6952 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4210,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨Z2030,(R (R Z6336 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z3100 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z504,Z4426,Z504,Z504⟩,⟨(R u91 Z1405 91),Z5459,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u45 Z2306 45),(R Z6508 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4916,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5958,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6772 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3716,(R Z7550 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R Z7748 u108 108),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5114,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6216 u54 54),Z1834,Z1834⟩,⟨(R u56 Z2850 56),Z7110,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4252,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1229,Z5306,Z1229,Z1229⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨(R Z3237 u61 61),(R (R Z7378 u54 54) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u91 Z541 91),Z4515,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5532,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2328 109),Z6558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3503,(R (R Z7466 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z767,(R Z4946 u84 84),Z767,Z767⟩,⟨(R u93 Z1593 93),Z5996,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6799 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3760,Z7585,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7644,(R u65 Z26 65)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6058,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6833,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z182,Z4139,(R (R Z7823 u54 54) u108 108),Z182⟩,⟨Z1139,Z5182,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z6278,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2987 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4319,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R Z5347 u84 84),Z1327,Z1327⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨Z3326,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z573,Z4587,Z573,Z573⟩,⟨(R u93 Z1488 93),Z5612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6614,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3614,Z7489,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R (R Z7672 u64 64) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),Z5063,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R Z2652 u60 60),Z6857,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z275 72),Z4186,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1172,Z5217,Z1172,Z1172⟩,⟨(R u103 Z2011 103),(R (R Z6313 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7286 u54 54) u64 64),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨Z1359,Z5421,Z1359,Z1359⟩,⟨Z2247,Z6470,Z2247,Z2247⟩,⟨Z3384,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z615 u108 108),Z4692,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5742,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2490 49),(R Z6676 u54 54),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3652,Z7516,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4068,(R Z7723 u54 54),(R u1 Z91 1)⟩,⟨Z1004,Z5091,Z1004,Z1004⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7010,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z329 72),Z4215,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1200,Z5261,Z1200,Z1200⟩,⟨(R u56 Z2047 56),(R (R Z6344 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7311,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z509,Z4432,Z509,Z509⟩,⟨(R u91 Z1409 91),Z5468,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2315 109),Z6520,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R (R Z7451 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z718 u80 80),Z4923,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3726,(R (R Z7560 u54 54) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R Z7759 u54 54),(R u65 Z129 65)⟩,⟨Z1107,Z5121,Z1107,Z1107⟩,⟨Z1838,Z6226,Z1838,Z1838⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z7138 u108 108),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4261 u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5317 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨Z3259,(R (R Z7399 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z545,Z4528,Z545,Z545⟩,⟨Z1451,Z5541,Z1451,Z1451⟩,⟨(R (R Z2381 u102 102) u126 126),Z6570,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3528,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z774 u80 80),Z4953,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6004 u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),(R Z6805 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3764,(R Z7592 u54 54),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,Z7608,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4966,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6018,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z162 u8 8),Z4124,(R Z7776 u108 108),(R Z162 u8 8)⟩,⟨Z1122,Z5142,Z1122,Z1122⟩,⟨Z1848,Z6240,Z1848,Z1848⟩,⟨(R u113 Z2927 113),(R Z7155 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4276 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1287 93),(R Z5327 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6392,Z2170,Z2170⟩,⟨(R u124 Z3297 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z551,Z4535,Z551,Z551⟩,⟨(R u29 Z1470 29),Z5571,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R Z6584 u54 54),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3540,(R (R Z7477 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7653 u108 108),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z5036,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6074 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6840,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z5198 u84 84),Z1144,Z1144⟩,⟨(R u109 Z1917 109),(R (R Z6294 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z3022 u27 27) u60 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z459,Z4341,Z459,Z459⟩,⟨Z1344,(R Z5372 u84 84),Z1344,Z1344⟩,⟨Z2229,Z6444,Z2229,Z2229⟩,⟨Z3335,(R (R Z7421 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z581,Z4652,Z581,Z581⟩,⟨(R u93 Z1493 93),Z5638,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6632 u108 108),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3632,(R Z7496 u54 54),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R (R Z7681 u54 54) u64 64),(R u65 Z65 65)⟩,⟨Z993,(R Z5073 u84 84),Z993,Z993⟩,⟨(R u103 Z1796 103),Z6138,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),(R Z6873 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4195,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1181,Z5228,Z1181,Z1181⟩,⟨(R u103 Z2022 103),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3083 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z497,Z4400,Z497,Z497⟩,⟨(R u91 Z1394 91),Z5432,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2257,(R Z6492 u64 64),Z2257,Z2257⟩,⟨Z3422,(R (R Z7438 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4905 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5774,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),(R Z6698 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3675,(R Z7524 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R Z7734 u108 108),(R u1 Z102 1)⟩,⟨Z1009,Z5101,Z1009,Z1009⟩,⟨Z1827,Z6190,Z1827,Z1827⟩,⟨Z2828,(R (R Z7070 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z334 72),Z4230,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1206,Z5272,Z1206,Z1206⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7341,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,Z4450,Z519,Z519⟩,⟨Z1424,Z5498,Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z6540,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5982,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2521 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3737,Z7572,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7622 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4978,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),Z6030,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z6818,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z166 u8 8),Z4130,(R Z7797 u108 108),(R Z166 u8 8)⟩,⟨Z1131,Z5151,Z1131,Z1131⟩,⟨Z1856,Z6254,Z1856,Z1856⟩,⟨(R u62 Z2963 62),(R Z7181 u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4292 u84 84),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1307,(R Z5334 u84 84),Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6406,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z557 91),Z4552,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1475 29),Z5598,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6594,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3581,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7660 u108 108),(R u1 Z37 1)⟩,⟨(R Z957 u27 27),Z5046,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1736,Z6090,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z4165,Z244,Z244⟩,⟨Z1148,(R Z5207 u84 84),Z1148,Z1148⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6302 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u124 Z3028 124),Z7212,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨Z1352,(R Z5381 u84 84),Z1352,Z1352⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,(R (R Z7426 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z593,Z4670,Z593,Z593⟩,⟨(R u93 Z1497 93),Z5711,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,(R Z6640 u108 108),Z2475,Z2475⟩,⟨Z3641,Z7503,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R Z7705 u108 108),(R u65 Z69 65)⟩,⟨Z997,(R Z5078 u84 84),Z997,Z997⟩,⟨(R u103 Z1808 103),Z6154,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z4202,Z314,Z314⟩,⟨Z1192,Z5236,Z1192,Z1192⟩,⟨(R u103 Z2027 103),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3091 124),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z501,Z4419,Z501,Z501⟩,⟨(R u91 Z1401 91),Z5442,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R Z2267 u60 60),Z6502,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3434,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4911,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5846,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3708,Z7533,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,Z7742,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z6198,Z1831,Z1831⟩,⟨(R Z2835 u120 120),(R Z7088 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4236,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 Z1214 56),Z5297,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2121 109),Z6360,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7348 u54 54),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),Z4467,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5515,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6552 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R (R Z7462 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z747 u16 16),(R Z4939 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5990,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3756,(R Z7581 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,Z7637,(R u65 Z23 65)⟩,⟨Z904,Z5002,Z904,Z904⟩,⟨(R Z1657 u80 80),Z6046,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2586 49),Z6829,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z176,Z4135,(R Z7809 u54 54),Z176⟩,⟨Z1135,Z5173,Z1135,Z1135⟩,⟨(R Z1865 u108 108),(R Z6266 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4310 u84 84),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1321,(R Z5342 u84 84),Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z6418,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R (R Z7412 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R u93 Z1485 93),Z5607,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z6604 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3591,(R (R Z7486 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7667 u108 108),(R u1 Z41 1)⟩,⟨(R Z962 u27 27),Z5059,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1761 u102 102),Z6106,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,(R Z6851 u54 54),Z2628,Z2628⟩⟩,⟨⟨(R u38 Z266 38),Z4170,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1158,Z5212,Z1158,Z1158⟩,⟨(R u103 Z2004 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7245,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z483,Z4370,Z483,Z483⟩,⟨Z1356,(R Z5411 u84 84),Z1356,Z1356⟩,⟨Z2243,Z6464,Z2243,Z2243⟩,⟨Z3359,(R (R Z7430 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z612 u80 80),Z4676,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5733,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2485 u80 80),(R Z6656 u54 54),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3647,(R Z7511 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z4062,(R (R Z7713 u54 54) u108 108),Z88⟩,⟨Z1001,(R Z5087 u84 84),Z1001,Z1001⟩,⟨Z1819,(R (R Z6174 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R Z2783 u102 102) u120 120),Z6993,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4211,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1197,Z5242,Z1197,Z1197⟩,⟨(R u38 Z2041 38),(R (R Z6338 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7307,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z506,Z4427,Z506,Z506⟩,⟨(R u91 Z1406 91),Z5463,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6510,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3455,(R (R Z7447 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4920,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1552 u126 126),Z5962,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2512 113),(R Z6774 u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3718,(R Z7552 u54 54),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R (R Z7749 u54 54) u108 108),(R u65 Z126 65)⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1835,Z6218,Z1835,Z1835⟩,⟨(R u56 Z2859 56),Z7120,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4254 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u72 Z1230 72),(R Z5313 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2150,Z6368,Z2150,Z2150⟩,⟨Z3242,(R (R Z7382 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z542,Z4516,Z542,Z542⟩,⟨(R u91 Z1445 91),Z5535,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2356 109),Z6560,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z771 u80 80),(R Z4947 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),Z5998,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6800,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3761,(R Z7587 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R Z7645 u108 108),(R u65 Z27 65)⟩,⟨Z927,Z5011,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6834 u54 54),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4146,(R (R Z7824 u54 54) u108 108),(R u72 Z185 72)⟩,⟨Z1140,Z5186,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6280,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z5351 u84 84),Z1330,Z1330⟩,⟨Z2199,(R Z6432 u54 54),Z2199,Z2199⟩,⟨Z3327,(R (R Z7417 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z574,Z4588,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6616,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7673 u54 54),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),Z5066,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z6122,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2662 124),(R Z6863 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4187,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1175,Z5221,Z1175,Z1175⟩,⟨(R u103 Z2013 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u91 Z3044 91),(R Z7291 u64 64),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨(R u91 Z1388 91),Z5424,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6472,Z2249,Z2249⟩,⟨Z3385,(R (R Z7434 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4706,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5746,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z6680 u54 54),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3653,(R Z7517 u54 54),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R Z7724 u54 54),(R u1 Z92 1)⟩,⟨Z1005,Z5092,Z1005,Z1005⟩,⟨Z1823,Z6182,Z1823,Z1823⟩,⟨Z2787,(R Z7016 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4216,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1201,Z5262,Z1201,Z1201⟩,⟨(R u103 Z2061 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7314,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,Z4442,Z510,Z510⟩,⟨(R u91 Z1410 91),Z5472,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2316 109),Z6524,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z719 u80 80),Z4924,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5974,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3729,(R Z7563 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R (R Z7762 u54 54) u64 64),(R u65 Z130 65)⟩,⟨(R Z1117 u54 54),Z5122,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1839,(R (R Z6233 u16 16) u80 80),Z1839,Z1839⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7145 u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4262 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1254,(R Z5320 u84 84),Z1254,Z1254⟩,⟨(R Z2157 u46 46),(R Z6384 u54 54),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3260,(R (R Z7400 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z546 91),Z4529,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u124 Z1452 124),Z5545,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z6572,Z2382,Z2382⟩,⟨Z3531,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨(R Z1628 u64 64),Z6006,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),Z6806,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3765,(R Z7598 u108 108),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34274 ok34274)
