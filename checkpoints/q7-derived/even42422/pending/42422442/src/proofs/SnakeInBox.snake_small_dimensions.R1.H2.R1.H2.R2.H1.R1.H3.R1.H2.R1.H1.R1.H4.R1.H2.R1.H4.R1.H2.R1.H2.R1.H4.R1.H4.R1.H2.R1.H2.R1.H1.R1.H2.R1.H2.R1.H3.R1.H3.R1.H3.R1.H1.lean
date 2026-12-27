import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s32692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1693418338862825528) (lf 135255903092846) (lf 57349)) (node (lf 303139) (lf 810740302842593320) (lf 303139) (lf 303139)) (node (lf 101717107875993) (lf 7527136360068471586846) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 828759097586679816) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1677795335) (lf 3326245) (lf 1044936280431722552) (lf 1677795335)) (node (lf 101716705222823) (lf 12885450816) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564831) (lf 8264952087519248678956) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348696) (lf 1044931879969292300) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5435940873) (lf 3539287) (lf 8560262135479863541828) (lf 5435940873)) (node (lf 11142328842320922066958) (lf 94568200896536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933703852101) (lf 112162266251316) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 134150351650836) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 864774695835664408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 8264925057125391384604) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 13154607172) (lf 5436448841) (lf 5436448841)) (node (lf 17248936169) (lf 118758396592166) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 1597579) (lf 135255903944894) (lf 882802294994272292) (lf 1597579)) (node (lf 99517145063557) (lf 864785690951942188) (lf 99517145063557) (lf 99517145063557)) (node (lf 516139) (lf 6715389554328785485864) (lf 516139) (lf 516139)) (node (lf 1008925627905540248) (lf 1153022668803866632) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 900803497552822404) (lf 3457327) (lf 972891880533196880) (lf 900803497552822404)) (node (lf 8560118009301034123428) (lf 13691805772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151800) (lf 7896125292435443646508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214430691536) (lf 6789077437138304417806) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 29139004465171) (lf 3309923) (lf 8781695128555888640080) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 8264961083723387158552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 112162400469046) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 8560172037099036901396) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573028832560988180) (lf 756694358065217564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 101166882185272) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153052362330144976) (lf 2097328) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 7969876235535350530084) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 13087653934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 7896017203845363302440) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 8707908112678497615880) (lf 1728667) (lf 1728667))) (node (node (lf 1946263563) (lf 3408193) (lf 8560172056890246201400) (lf 1946263563)) (node (lf 8633859947400709554314) (lf 15033983072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 819750795330633774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 6198817663272125448220) (lf 3691421747) (lf 3691421747)) (node (lf 7969930299079227113608) (lf 12885590080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 7969822186296669536392) (lf 107212853379100) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 92369580261406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 1152999579059339272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 134153572876356) (lf 958565) (lf 958565)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 936845490657034278) (lf 2617368583)) (node (lf 57727112241189) (lf 1008905283517022260) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 117659019165736) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 107761535320076) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891447050372) (lf 3342663) (lf 8707908139066776682552) (lf 918828891447050372)) (node (lf 97318390243469) (lf 6420178589958019465240) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 1008901980485746734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 140749300678670) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301523) (lf 89620398759960) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987297813) (lf 7895963154052764991516) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947084) (lf 14362001492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 201218077835366) (lf 11812503588) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 990878240020267148) (lf 864777994370547742) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655833) (lf 783713202218582046) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 135249057988616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 17181573200) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 208914994790492) (lf 17181884534) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 900812295390167080) (lf 1351843) (lf 1351843)) (node (lf 106115288604825) (lf 109961766567966) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 972874285662797832) (lf 6510288969) (lf 6510288969))) (node (node (lf 2751668233) (lf 3309863) (lf 1107986675215024184) (lf 2751668233)) (node (lf 128105521160359) (lf 963875879145463872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 819749695819005996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123710025179345) (lf 140749300662284) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 149538950201352) (lf 3440987) (lf 1153049061109858372) (lf 149538950201352)) (node (lf 97318524510351) (lf 7527055291976643887128) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166948361) (lf 12080283700) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 7305649324896429572116) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 918817891968114712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6936804533563976614036) (lf 810733700471226396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 14496235547) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936113) (lf 135251071254566) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 1089541) (lf 17248821441) (lf 1098975077108449316) (lf 1089541)) (node (lf 125906229502117) (lf 94568939421740) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 8264916056523206393896) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 8560172030501967134728) (lf 761883) (lf 761883))) (node (node (lf 900812294652502148) (lf 3424565) (lf 140751448440912) (lf 900812294652502148)) (node (lf 8560118009301034107016) (lf 963882476215304259) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 11812323342) (lf 1892581) (lf 1892581))) (node (node (lf 29139004465157) (lf 3309929) (lf 9003056061838852423768) (lf 29139004465157)) (node (lf 97318524526761) (lf 8265006119719660945432) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595147913) (lf 117659958689846) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 8560226080294565445652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094462613) (lf 819744752848519196) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 7896125283639350624284) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 6789032397843495747592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153051262549885104) (lf 118759604551736) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 100616656707719) (lf 819754099167117364) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074909) (lf 8264961092519480180776) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 792711609138135052) (lf 6510321749) (lf 6510321749))) (node (node (lf 5167620109) (lf 3522881) (lf 7969885253729721565240) (lf 5167620109)) (node (lf 59927477723173) (lf 123151745450051) (lf 59927477723173) (lf 59927477723173)) (node (lf 125907571875973) (lf 105564793733166) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 7969732108252646506510) (lf 7315726437) (lf 7315726437))) (node (node (lf 810731505810817156) (lf 3506553) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 7084261378811794538524) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 1008911876090396736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693613) (lf 6789140491931134230550) (lf 7315693613) (lf 7315693613))) (node (node (lf 253979) (lf 1008892084880957468) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 6641602572536254922782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1153003977105915912) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 118760544075846) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 7231952430489609371686) (lf 4765048839)) (node (lf 31338833158153) (lf 918834390481076278) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309039) (lf 8265105207707556298792) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 127552744914956) (lf 6510338079) (lf 6510338079))) (node (node (lf 3154239499) (lf 3391821) (lf 9003083065844430651448) (lf 3154239499)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 819754093865517108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1153022669206519822) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 734173610880778264) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 6715389547731715719196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510062301381) (lf 10402988040) (lf 121510062301381) (lf 121510062301381)) (node (lf 201218077802542) (lf 114360215797796) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 1302559) (lf 918821190502998046) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 7379508364282998194206) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 7969732104954111623176) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 134154915053656) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 1711431637323710524) (lf 7305658340891777351716) (lf 1335429)) (node (lf 1351717) (lf 13087604776) (lf 1351717) (lf 1351717)) (node (lf 833265998702641304) (lf 918821191039942686) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622509769) (lf 1098975075229401096) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 92919001325703) (lf 3326251) (lf 972885283463430212) (lf 92919001325703)) (node (lf 101716168319113) (lf 918844280247222339) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691389105) (lf 7527136367765052981292) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345474265) (lf 8707691942095406694412) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10134659219) (lf 3375457) (lf 1153035867104346182) (lf 10134659219)) (node (lf 131403519221903) (lf 6715425574329711493144) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 1008905279020630068) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7231952420594004721684) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 13087473688) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857884217955877012) (lf 100066027552796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 16375513115) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906709681) (lf 13288996934) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 7969822192339821985828) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 1008900885470511148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564851) (lf 783718699776720936) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 8560181037701221892104) (lf 1827037) (lf 1827037))) (node (node (lf 9597722763) (lf 3473719) (lf 1108004267401068632) (lf 9597722763)) (node (lf 7181033515) (lf 1008918479804039244) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 114358739402766) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 3342701) (lf 1153055659521900632) (lf 83418980840614172431630340)) (node (lf 11879702697) (lf 112160387203096) (lf 11879702697) (lf 11879702697)) (node (lf 128107668906181) (lf 7527172407557188288576) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 91269531746326) (lf 7449976939) (lf 7449976939))) (node (node (lf 119309428007063) (lf 900809546141335580) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505339063) (lf 123155772080156) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 8559919828922833928200) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 134152767569976) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 8707836070477622345764) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 918833290969448500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 499741) (lf 8265006128515753967656) (lf 499741) (lf 499741)) (node (lf 6241820749) (lf 6789068428839538032652) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3227973) (lf 8707800052675719594040) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 6198808653873847435288) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8412634141899923931268) (lf 900815588623450158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 8560036925811680657422) (lf 7852630117) (lf 7852630117))) (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 711654508668895260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1053954476615417994) (lf 117661166649416) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726061) (lf 8781388851895389683734) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 774708756708950046) (lf 1269899) (lf 1269899)) (node (lf 31339772813353) (lf 94568603549726) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 101164197019656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443654324) (lf 135253218738246) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 1153022670817132582) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 963870381587324982) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 135249326424076) (lf 15101321375) (lf 15101321375))) (node (node (lf 783713206178758790) (lf 3391829) (lf 7674737355146901635140) (lf 783713206178758790)) (node (lf 8707709976289488486540) (lf 6641584554839210524696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 774702703288090648) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322573477) (lf 94568469331996) (lf 134702322573477) (lf 134702322573477)) (node (lf 130305886822541) (lf 10403102742) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 130852890460196) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551960982613777399822) (lf 13087522846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543145) (lf 7896017198347805163550) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 1153011673687425032) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913337) (lf 134155988795496) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335431) (lf 140753999085790) (lf 9002758795676143108132) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 7674674271766769500168) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 110511187370117) (lf 3457325) (lf 936857585956028486) (lf 110511187370117)) (node (lf 128105521225897) (lf 109956800512067) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728433) (lf 7527172396562072010796) (lf 141300197728433) (lf 141300197728433)) (node (lf 1013431976714764496) (lf 9003056020057410568204) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161207443) (lf 3490145) (lf 9003056051943247773766) (lf 14161207443)) (node (lf 131404458746023) (lf 8264952076524132401176) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125765) (lf 864791189650931766) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 8707691946493453205524) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 963853888912908312) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 2097179) (lf 16309182611) (lf 16309182611)) (node (lf 17248886993) (lf 15839133804) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 9002839860469435924516) (lf 2483200005)) (node (lf 1368103) (lf 878301994572759086) (lf 1368103) (lf 1368103)) (node (lf 1400987) (lf 7379508369780556333096) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 8781587002582412951560) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3473723) (lf 140753059053672) (lf 13624270987)) (node (lf 15772000427) (lf 14362632278) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 810743596075876398) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 130851414065166) (lf 1892515) (lf 1892515))) (node (node (lf 99516339626131) (lf 3285391) (lf 1153056760107286632) (lf 99516339626131)) (node (lf 12953460909) (lf 123155503644696) (lf 12953460909) (lf 12953460909)) (node (lf 119311039013001) (lf 112163071557696) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 114359276273686) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007049) (lf 10469531676) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418983) (lf 6420223629252828135454) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 6124958618387998687240) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 3375385) (lf 8707908128071660404772) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 98966985932852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058221) (lf 8265042157312772997160) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 90169349013516) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3211591) (lf 8560262128882793775160) (lf 112711552835717)) (node (lf 130304007577771) (lf 702645110390882328) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736542807803314182) (lf 11677630510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 891809492772634638) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836371463) (lf 3473789) (lf 47830836371463) (lf 47830836371463)) (node (lf 29140480991253) (lf 7379454319987958022172) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1153022669743390742) (lf 15906480301) (lf 15906480301))) (node (node (lf 85837127663780156267462668) (lf 819744752982736926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 6715398556030482104350) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 118756383326216) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 97318121824421) (lf 900825483422752832) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292319) (lf 7379508371979579588652) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 882802293383659532) (lf 1843297) (lf 1843297))) (node (node (lf 95668115988614) (lf 3359063) (lf 1153030369411907652) (lf 95668115988614)) (node (lf 61026049810471) (lf 8264898033328603856920) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 109963242962996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 108861583835156) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985488007) (lf 810731500307120152) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859493557) (lf 7084333436405832597532) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898132620) (lf 1441947) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 11812519974) (lf 16040960233) (lf 16040960233))) (node (node (lf 999903581552459926) (lf 1008893184392585246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107974313) (lf 100066161770526) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106505241) (lf 8560036922513145774088) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852597337) (lf 134156257230956) (lf 7852597337) (lf 7852597337)))))) (node (node (node (node (node (lf 155653) (lf 1693418338862694456) (lf 17181818990) (lf 155653)) (node (lf 319523) (lf 819747502097350696) (lf 319523) (lf 319523)) (node (lf 106115288703145) (lf 105563719991326) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 882802293115224072) (lf 5973385289) (lf 5973385289))) (node (node (lf 2751537159) (lf 3162407) (lf 1062950678941237304) (lf 2751537159)) (node (lf 97318121824393) (lf 13087801408) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1062946278478807052) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5435924489) (lf 3211609) (lf 9076770969544670511172) (lf 5435924489)) (node (lf 11142328850567594852366) (lf 8264916047727113371672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874309) (lf 918833285667848244) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 135249863294996) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 900809545872900120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223437) (lf 13288128539) (lf 6510223437) (lf 6510223437)) (node (lf 16040927441) (lf 127554489745446) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1335443) (lf 2105569) (lf 891809494249029668) (lf 1335443)) (node (lf 125906229469349) (lf 900814488306475052) (lf 125906229469349) (lf 125906229469349)) (node (lf 516123) (lf 7084324435803647606824) (lf 516123) (lf 516123)) (node (lf 123159866572952) (lf 7305793433487435923464) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 900812293645844612) (lf 3506479) (lf 1062963873080770640) (lf 900812293645844612)) (node (lf 8560081976655523119240) (lf 112161125466188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231151792) (lf 8265060173910305767468) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 1153003977508569102) (lf 876645) (lf 876645))) (node (node (lf 29139004497941) (lf 3342691) (lf 9003056057440805912656) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 7527136356769936703512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 7896125297933001785398) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 7674737328758622568468) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988168) (lf 783715955829489692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 109961632350236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 127555161251944) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362330144944) (lf 107764488110136) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 8560172045895129923620) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 95663149309998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 8264952085320225423400) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 9003056017858387312648) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3440961) (lf 8707746009480191049784) (lf 24740957888523)) (node (lf 1417261) (lf 117658683621460) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 792723703900438542) (lf 1990819) (lf 1990819))) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7717953587) (lf 6346391615862070296604) (lf 7717953587) (lf 7717953587)) (node (lf 8560226109437932765320) (lf 117660629778496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742797) (lf 17181098006) (lf 7315742797) (lf 7315742797))) (node (node (lf 972878684850667656) (lf 963859940924637212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 756691604454309918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 81372987424776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958549) (lf 135253084520516) (lf 958549) (lf 958549)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 972874287676063782) (lf 4764852231)) (node (lf 31338833174537) (lf 1008905279020490804) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 123156577386536) (lf 4362592311) (lf 4362592311)) (node (lf 123160135041180) (lf 108861046964236) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 918828892453707914) (lf 3408201) (lf 9003056044246666379320) (lf 918828892453707914)) (node (lf 130304007577765) (lf 6641539518842936737816) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 8265105211006091182126) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 7674674275065304383502) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834835) (lf 89620801413150) (lf 100615582834835) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 8264898035527627112476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724082885) (lf 15033172052) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 101166076067876) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 990895282651873428) (lf 900809546275553310) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953542185) (lf 7895990176750040891422) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 17180983304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 127557845188696) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 208914994790460) (lf 792724804888477732) (lf 1106053)) (node (lf 1368227) (lf 900812289283219496) (lf 1368227) (lf 1368227)) (node (lf 7084382990303170461848) (lf 900806792530427934) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510288921) (lf 1044931879700856840) (lf 6510288921) (lf 6510288921))) (node (node (lf 4899151881) (lf 3326247) (lf 140749837828152) (lf 4899151881)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028284) (lf 7896026213243641315372) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345490649) (lf 7231952416195958210572) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 149538950184968) (lf 3490139) (lf 7969930297422576746566) (lf 149538950184968)) (node (lf 105015240155303) (lf 95667712540696) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8560027921910960783380) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 918841536568459288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 14496784472) (lf 14027432137) (lf 14027432137)) (node (lf 16040730801) (lf 17181229094) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 872488965) (lf 3195139) (lf 1107982276363206692) (lf 872488965)) (node (lf 125905692565637) (lf 94563637682220) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548467) (lf 6715398561528040243240) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1153029265873731592) (lf 778323) (lf 778323))) (node (node (lf 1138699) (lf 3359031) (lf 1044953872617767000) (lf 1138699)) (node (lf 1400875) (lf 963882483530252364) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 963864884029325356) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 101164599672846) (lf 1925349) (lf 1925349))) (node (node (lf 46732801187861) (lf 3342697) (lf 9076843038133824847960) (lf 46732801187861)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311039013061) (lf 123157516910646) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638012073) (lf 1153035863748902932) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307280507029) (lf 819740898585133084) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669491) (lf 8265060165114212745244) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 7231754255613330292744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 127555697705016) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 127005875314855) (lf 864790095440904244) (lf 127005875314855) (lf 127005875314855)) (node (lf 499765) (lf 7379562412976084877352) (lf 499765) (lf 499765)) (node (lf 6510321741) (lf 6789041407241773760524) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167751181) (lf 3547567) (lf 8560181064089500958776) (lf 5167751181)) (node (lf 59926403915789) (lf 123158389325908) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840311429) (lf 864786791604420654) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 8560027918612425900046) (lf 7852597349) (lf 7852597349))) (node (node (lf 810733704834072708) (lf 3539321) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16308936883) (lf 7379409283991684235292) (lf 16308936883) (lf 16308936883)) (node (lf 15772262603) (lf 112163608428616) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 7231862349700968775702) (lf 7315497005) (lf 7315497005))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 6715389548831227346974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 90169080578056) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 7674674288259443916838) (lf 9597689991)) (node (lf 57728185999397) (lf 13087719478) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 129751768203276) (lf 6376054815) (lf 6376054815))) (node (node (lf 3154370575) (lf 3457357) (lf 9076897063737167347768) (lf 3154370575)) (node (lf 6936768500368374268044) (lf 711652309645639704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1153055654555844622) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 711652308504789016) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 7084324429206577840156) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323589) (lf 96767426232328) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958123) (lf 118758262374436) (lf 1958123) (lf 1958123))) (node (node (lf 10551816850382935736334) (lf 918841536971112478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825639465) (lf 7527082316872943042590) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603593) (lf 8560027915313891016712) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 135254426697816) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1597573) (lf 17249001711) (lf 7969741127546529169444) (lf 1597573)) (node (lf 29140078370853) (lf 963862690173468712) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845495894168) (lf 7896125284738862252062) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622509721) (lf 140749300629512) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370119) (lf 3375405) (lf 1044942877501489220) (lf 110511187370119)) (node (lf 128105521160357) (lf 13422362691) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 105564659515436) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474257) (lf 9002839847275296391180) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 12013707411) (lf 3408225) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 7305739396888977145876) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 89620398899224) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424645268) (lf 7896026204447548293148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 16375832692) (lf 5839167571) (lf 5839167571)) (node (lf 17248919761) (lf 13960085584) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 8560118002699601379364) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 1008913530458210348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564843) (lf 8264925063722461151272) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1153030365385375752) (lf 1810643) (lf 1810643))) (node (node (lf 11476770955) (lf 3359035) (lf 140751985311832) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 688163) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 7379508373079091216430) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 118756785979406) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840616371656237060) (lf 3162479) (lf 1153056759033544792) (lf 83418980840616371656237060)) (node (lf 12953460911) (lf 918817892505059352) (lf 12953460911) (lf 12953460911)) (node (lf 119310502109321) (lf 109964048269376) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 11812388886) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 900805692213452828) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1008892084881096732) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 9002641686692668473352) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 135252279214136) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 8781623046772594769956) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 12080930868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559221) (lf 109962437656616) (lf 12953559221) (lf 12953559221)) (node (lf 761941) (lf 7231790286609372577804) (lf 761941) (lf 761941))) (node (node (lf 112711552835723) (lf 3260741) (lf 9002947957855609290808) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 6346382606463792283672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1026930679425286276) (lf 8265042160611307880494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1153012773601722382) (lf 7315693637) (lf 7315693637))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9076536757075279380502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 783715955963707422) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 774706002963824670) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 107761266884616) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615604) (lf 17181491270) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 8560226090190170095654) (lf 10134610055)) (node (lf 10920940896786378440740) (lf 1008906383028650038) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 17181016076) (lf 1827031) (lf 1827031))) (node (node (lf 86871016292486) (lf 3424597) (lf 7969885260326791331908) (lf 86871016292486)) (node (lf 8707709974640019669132) (lf 7084306412609045069848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 864790090139303988) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 11812372500) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985488019) (lf 783715955561054232) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573461) (lf 774704903452196892) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132676) (lf 11007123492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958063) (lf 134151425392676) (lf 1958063) (lf 1958063))) (node (node (lf 86441664369572064459407374) (lf 89620801552414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543129) (lf 8264952079822667284510) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 792724803009429512) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 135255500439656) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1597575) (lf 140753999085758) (lf 9076545771971115532324) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 1008925627905540248) (lf 7969822176946659196936) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110512261111941) (lf 3506477) (lf 972886382975057990) (lf 110512261111941)) (node (lf 128104984289417) (lf 1008916274136809539) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 8265042159511796252716) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942040) (lf 1153055654421626892) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1153049061244076102) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 1153022669609173012) (lf 7047274537) (lf 7047274537))) (node (node (lf 48929945329673) (lf 1008913529116033048) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771729391762) (lf 2097307) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248886961) (lf 15973351534) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 9076626836764408348708) (lf 4630683653)) (node (lf 30239724216359) (lf 864786796906020910) (lf 30239724216359) (lf 30239724216359)) (node (lf 855787295240175770) (lf 7527082322370501181480) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 1153035862943596552) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3506491) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 11745452171) (lf 14362001475) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 8264952088618760306734) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 134149948997646) (lf 1990891) (lf 1990891))) (node (node (lf 86321931657349) (lf 3309935) (lf 1153056760912593012) (lf 86321931657349)) (node (lf 12953460905) (lf 963853888913047576) (lf 12953460905) (lf 12953460905)) (node (lf 128107132035209) (lf 918839882737614912) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 118757322850326) (lf 16040943819) (lf 16040943819))) (node (node (lf 828746454143238280) (lf 13087506460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418967) (lf 6715371534432717832222) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 792711608869699592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958579) (lf 118760409858116) (lf 958579) (lf 958579)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 9003056033251550101540) (lf 2617319431)) (node (lf 1384489) (lf 98961684193332) (lf 1384489) (lf 1384489)) (node (lf 12685058205) (lf 112161460944936) (lf 12685058205) (lf 12685058205)) (node (lf 761885) (lf 91268860657676) (lf 761885) (lf 761885))) (node (node (lf 112711552966797) (lf 3227975) (lf 9002983986652628320312) (lf 112711552966797)) (node (lf 95119232770189) (lf 8264843990133075312664) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 936845489046421518) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 7527028272577902870556) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 9002983967960930648086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 103914386137229) (lf 819741998096760862) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543159) (lf 7084333437505344225310) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 127552476479496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896983) (lf 130855843250256) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 1153049059096592422) (lf 13355901063)) (node (lf 101716168335525) (lf 918839888039215168) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564855) (lf 7527082324569524437036) (lf 1564855) (lf 1564855)) (node (lf 53332690018385) (lf 891809492638416908) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 783713206178758790) (lf 3408215) (lf 7969930296323065118788) (lf 783713206178758790)) (node (lf 61026049777679) (lf 6420241640352802766872) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745223) (lf 900818887158333492) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 819744752580083736) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973625493) (lf 7527055294175667142684) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854107422429315212) (lf 12348489755) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936173) (lf 101166210285606) (lf 17248936173) (lf 17248936173))) (node (node (lf 999903581552459918) (lf 1008913529518686238) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107974297) (lf 819741999237611550) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 8707610875103090622472) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 135255768875116) (lf 7852597305) (lf 7852597305)))))) (node (node (node (node (node (lf 286725) (lf 1693418338057388088) (lf 135256305746036) (lf 286725)) (node (lf 352291) (lf 878301994170105896) (lf 352291) (lf 352291)) (node (lf 106115288703129) (lf 864777995511398430) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 891809492369981448) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 4899020807) (lf 3211559) (lf 1071957878195994680) (lf 4899020807)) (node (lf 128104984289447) (lf 105564055699520) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702584) (lf 7527091331768779194412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1071953477733564428) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 149534520999944) (lf 3359067) (lf 1153040265016705092) (lf 149534520999944)) (node (lf 11142328850567594819598) (lf 6715398552731947221016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535120437257) (lf 7896125296833490157620) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 17181081620) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 900803493190197272) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702859460757) (lf 7527082315773431414812) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 13288824902) (lf 6510223433) (lf 6510223433)) (node (lf 16040927409) (lf 129753513033766) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1597587) (lf 2105537) (lf 972874287541846052) (lf 1597587)) (node (lf 125905424130181) (lf 11544059948) (lf 125905424130181) (lf 125905424130181)) (node (lf 417835) (lf 7379472340983537303592) (lf 417835) (lf 417835)) (node (lf 778333) (lf 7674728314962298044424) (lf 778333) (lf 778333))) (node (node (lf 7379454317793297612932) (lf 3309875) (lf 1071971072335528016) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 112155823800387) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231119024) (lf 11543412780) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876647) (lf 90169483231246) (lf 876647) (lf 876647))) (node (node (lf 46731190542357) (lf 3178857) (lf 1153051260938453072) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 105563317338136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 7969885233938512265236) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560971784) (lf 810737553593761820) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 112160655638556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 76974940848136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1071986469257216176) (lf 108863999754296) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 9002893903664964468772) (lf 13221568645)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 100617059377319) (lf 100617059377319)) (node (lf 532541) (lf 7084369471799921393704) (lf 532541) (lf 532541)) (node (lf 999920077649821850) (lf 1153049057083326472) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3020005381) (lf 3473729) (lf 9002893914660080746552) (lf 3020005381)) (node (lf 59926403964965) (lf 117653516222531) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 8264961095818015064110) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 6789140487533087719438) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702645114753925252) (lf 3424633) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 92487031301390908245950482) (lf 6641539521041959993372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262138234951729288) (lf 123158187999296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742765) (lf 6125057705276382412822) (lf 7315742765) (lf 7315742765))) (node (node (lf 972878684850651272) (lf 963856087936163868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 8264898036627138740254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1153002877594271752) (lf 119311441748167) (lf 119311441748167)) (node (lf 958517) (lf 17181474884) (lf 958517) (lf 958517)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 1098975077242667046) (lf 2617434119)) (node (lf 57728185999399) (lf 1008913530995081268) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 963862685006069800) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707908) (lf 3457353) (lf 9076843020541638803512) (lf 918828892453707908)) (node (lf 103915728511117) (lf 6715326495137909162008) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035937878814244998) (lf 7084369478396991160372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 7969822180245194080270) (lf 15906676933) (lf 15906676933))) (node (node (lf 118207768879251) (lf 734172511369134104) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 6420241642551826022428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724082829) (lf 123159664394326) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627318318) (lf 107763145932836) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 990895282651873420) (lf 900806791725080606) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953542169) (lf 8264925058224903012382) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 129756868477016) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 208914994659388) (lf 6789149506826970382372) (lf 1138821)) (node (lf 1400995) (lf 918826693899681832) (lf 1400995) (lf 1400995)) (node (lf 864792845495992488) (lf 8265042151815214858270) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973286937) (lf 1062946278210371592) (lf 5973286937) (lf 5973286937))) (node (node (lf 4899282953) (lf 3375401) (lf 891820490170613828) (lf 4899282953)) (node (lf 101716705222821) (lf 1008911876090257472) (lf 101716705222821) (lf 101716705222821)) (node (lf 175926223028280) (lf 8264961094718503436332) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345490641) (lf 7674674273965792755724) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1204243) (lf 3539291) (lf 8560226107782356140102) (lf 1204243)) (node (lf 97318524477583) (lf 783709903683698712) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333810761) (lf 123157382692916) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 828759098391986196) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 10939990040) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 15570526312) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 12349472824) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 140749300858916) (lf 1409359877)) (node (lf 125906229436549) (lf 963864889196724268) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 7527055300772736909352) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 7674737322161552801800) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3408183) (lf 1062968271127281752) (lf 1006739467)) (node (lf 3154485291) (lf 1008918473160097827) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 1008900880974118956) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 107761669537806) (lf 1990885) (lf 1990885))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 1153049062452035672) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 900803493995544600) (lf 11879702701) (lf 11879702701)) (node (lf 128107132035269) (lf 1008906378532257846) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 9076770943156391444500) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094462601) (lf 864780749122306076) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 10469670940) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 7305541231908302716936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 129754720993336) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 1153030367264423972) (lf 11074183301)) (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 105564391079976) (lf 4094009373) (lf 4094009373)) (node (lf 794717) (lf 1152999579327774732) (lf 794717) (lf 794717))) (node (node (lf 42334217805837) (lf 3178821) (lf 9002902921859335503928) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 1008923970718318659) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1026932878649893058) (lf 8265006131814288850990) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 9002749776382260445198) (lf 7047258181) (lf 7047258181))) (node (node (lf 810733705035423876) (lf 3187075) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388627) (lf 7526983236581629083676) (lf 12282388627) (lf 12282388627)) (node (lf 13758980235) (lf 918844280784126024) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 7305649325995941199894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302683) (lf 756694358199435294) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 7084324430306089467934) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 91268592222216) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443654372) (lf 129755660517446) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 7969822193439333613606) (lf 10134560903)) (node (lf 57727112224777) (lf 100066497560630) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 130851279847436) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911371) (lf 3293521) (lf 1153055657374416952) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 8264852997332330070040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 8264961099116549947444) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 756694357796782104) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973740181) (lf 7379472334386467536924) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 127554355527716) (lf 16040943791) (lf 16040943791))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825639449) (lf 98966650126366) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 8707601867903835865096) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 17181638744) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1138823) (lf 17249001663) (lf 8560036937906308562980) (lf 1138823)) (node (lf 55528894341157) (lf 1008898686447255592) (lf 55528894341157) (lf 55528894341157)) (node (lf 864792845361676440) (lf 8265060166213724373022) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311441666201) (lf 7231952413996934955016) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261111943) (lf 3391789) (lf 1098986073030033476) (lf 110512261111943)) (node (lf 128104447385737) (lf 13423370312) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 864785692092792876) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 8560226075896518934540) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14161191059) (lf 3440993) (lf 9002983994349209714758) (lf 14161191059)) (node (lf 131403384971431) (lf 98966247473176) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 7527136373262611120182) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 7969822183543728963604) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 83568521404440) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 16509747227) (lf 16309215443) (lf 16309215443)) (node (lf 17248919729) (lf 14496956504) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8707691955289546227748) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 810743601377476654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564827) (lf 6715425583125804515368) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 7969930263337716285448) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3391803) (lf 1099005864239333480) (lf 13624254603)) (node (lf 11745468587) (lf 688195) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 7527082325669036064814) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 127552879132686) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657363) (lf 3211631) (lf 9076897090125446414440) (lf 86321931657363)) (node (lf 106114751766697) (lf 10201235480) (lf 106114751766697) (lf 106114751766697)) (node (lf 128106595131529) (lf 900825484228100160) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 101165136543766) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280490633) (lf 918823944650850332) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 78074452492296) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 17181376568) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3211543) (lf 9076770951952484466724) (lf 1105927)) (node (lf 8486285992611741450374) (lf 12080144436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559213) (lf 900812290088566824) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 6051207673089068548108) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3293509) (lf 9076734934150581715000) (lf 95118293049477)) (node (lf 97318390292645) (lf 6420169582758764707864) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026932878448541828) (lf 112161863598126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 828759097989333006) (lf 7315693605) (lf 7315693605))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 8264852999531353325596) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928551710789) (lf 1008916274136907848) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 1153011674626949142) (lf 15906676941) (lf 15906676941))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 7895981169550786134046) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 108860778528776) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615604) (lf 118761215164496) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 8560262118987189125158) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 1008913531129298998) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1581247) (lf 6715425585324827770924) (lf 1581247) (lf 1581247)) (node (lf 14967038111) (lf 7674593209172499939340) (lf 14967038111) (lf 14967038111))) (node (node (lf 95667109314694) (lf 3473749) (lf 8560181070686570725444) (lf 95667109314694)) (node (lf 8707709976289488437388) (lf 7379454317788934766616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852103) (lf 8265006135112823734324) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 101165002326036) (lf 7986815079) (lf 7986815079))) (node (node (lf 118208171532435) (lf 783709902542848024) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 7895981168451274506268) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117504253868195217548) (lf 11140382747) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 135250937036836) (lf 16040943791) (lf 16040943791))) (node (node (lf 855771350710796430) (lf 86867056287774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825541145) (lf 7084369466302363254814) (lf 3825541145) (lf 3825541145)) (node (lf 53332287348761) (lf 6789149491433807593480) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986815033) (lf 17181769832) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1204363) (lf 140753998954686) (lf 1153012775078117412) (lf 1204363)) (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 499739) (lf 963857187447930910) (lf 499739) (lf 499739)) (node (lf 123159866687640) (lf 8560117987306438590472) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 110512261243017) (lf 3359023) (lf 1044943977013116998) (lf 110512261243017)) (node (lf 128105521160329) (lf 1008916280780783688) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 112161729380396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 82472901722126) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1220629) (lf 3539297) (lf 8560262142076933308496) (lf 1220629)) (node (lf 7010555477762724118670) (lf 100065759117336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 7305793440084505690132) (lf 7047028777) (lf 7047028777))) (node (node (lf 48932092846101) (lf 734173611149213724) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424767508503) (lf 864776895999770652) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1098968476816801819) (lf 64327403610181) (lf 64327403610181)) (node (lf 15638077617) (lf 16376004724) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1153022670682914852) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 918829992434565166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548349) (lf 98967321215016) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 8560262102494514708488) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7674728341350577111096) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 14362894422) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 7084369475098456277038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 135249460641806) (lf 1925315) (lf 1925315))) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544936) (lf 1008889885857841176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668906121) (lf 7896125303430559924288) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 127553416003606) (lf 16040943787) (lf 16040943787))) (node (node (lf 972861642219094152) (lf 89620667334684) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 7084306415907579953182) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 6789041405042750504968) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 127556503011396) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 9076843009546522525732) (lf 4764803079)) (node (lf 31338833174565) (lf 963869287243235380) (lf 31338833174565) (lf 31338833174565)) (node (lf 12684992669) (lf 8265060171711282511912) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 11812306956) (lf 15101305037) (lf 15101305037))) (node (node (lf 774704907278172292) (lf 3260743) (lf 9076770962947600744504) (lf 774704907278172292)) (node (lf 130303739125901) (lf 6198817661073102192664) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504384708614) (lf 123156980039726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 972874286065451022) (lf 16443580645) (lf 16443580645))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64325255864357) (lf 92369446043676) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928551661581) (lf 963882476215369804) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1153040261929697302) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 121506572181645) (lf 878301993499017246) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772715033) (lf 7379481342685233922078) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 129751499767816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 134154378182736) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 936849889374634040) (lf 13356032135)) (node (lf 92919941079177) (lf 918839882200670272) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 936845488912203788) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739465) (lf 3424599) (lf 8560226106682844512324) (lf 1006739465)) (node (lf 11142112669538808283150) (lf 6715389545532692463640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166964745) (lf 7896107282434980642868) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 127553281785876) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 819738699561877528) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898083468) (lf 12349300792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 108862791794726) (lf 16040960209) (lf 16040960209))) (node (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719529) (lf 7896026205547059920926) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 9002758780282980319240) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852466233) (lf 17181802604) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 286739) (lf 1693417238545760312) (lf 17181868148) (lf 286739)) (node (lf 417827) (lf 864783498371137576) (lf 417827) (lf 417827)) (node (lf 101716973658265) (lf 8265006123018195828766) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 936845488643768328) (lf 5973385241) (lf 5973385241))) (node (node (lf 1677795333) (lf 3227943) (lf 1098979475960266808) (lf 1677795333)) (node (lf 101716168335497) (lf 105558753960000) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702584) (lf 100067101294636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1098975075497836556) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 149538950201356) (lf 3391835) (lf 9003056050843736145988) (lf 149538950201356)) (node (lf 97318524510375) (lf 7084333434206809341976) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 8265060178308352278580) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 792723704303091732) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 918823944382414872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060552) (lf 13959913552) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248936145) (lf 134151559610406) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 1071953479344177188) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 13087637548) (lf 99517413499013) (lf 99517413499013)) (node (lf 11584834534455200006170) (lf 7527046293573482151976) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 7969876220142187741192) (lf 761939) (lf 761939))) (node (node (lf 900812294652502150) (lf 3391797) (lf 1098992670099800144) (lf 900812294652502150)) (node (lf 8560118009301034123400) (lf 112163272949836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620096901296) (lf 117659287601196) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 91268994875406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 3211625) (lf 1153055658985029712) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 864774696976515096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 12214501430) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241449) (lf 8560181044298291658772) (lf 15638241449) (lf 15638241449))) (node (node (lf 84122774184073) (lf 810733699330375708) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 918820091528314908) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 792710509358055432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153052362061512880) (lf 114361557975096) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 9076680879959936892964) (lf 10000375941)) (node (lf 127005338443943) (lf 1008913530592428078) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 78074720927756) (lf 1810525) (lf 1810525))) (node (node (lf 3020136461) (lf 3506497) (lf 9076680890955053170744) (lf 3020136461)) (node (lf 59926403964941) (lf 123156241842260) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 7527136368864564609070) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7305649321597894688782) (lf 1876069) (lf 1876069))) (node (node (lf 810733705035423890) (lf 3449251) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282405043) (lf 6715326497336932417564) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 963875879145603136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693645) (lf 792723704437309462) (lf 7315693645) (lf 7315693645))) (node (node (lf 237595) (lf 1008895937198424092) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 6420241643651337650206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 82472499068936) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852564533) (lf 114362497499206) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 140749300875302) (lf 4764917767)) (node (lf 57727112241161) (lf 864791194952532022) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 1008898681950863400) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 118756651761676) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 3539273) (lf 1153049060304551992) (lf 1171471)) (node (lf 130304007577741) (lf 7084261376612771282968) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 100067638165556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 9002839848374808018958) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 702645109250031640) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 6641602571436743295004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 112713566560397) (lf 1008923970718318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 201218077835310) (lf 108862657576996) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 6789140484234552836104) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 130856380121176) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 208914457788476) (lf 7231871364596804927524) (lf 1204357)) (node (lf 1466531) (lf 11275624488) (lf 1466531) (lf 1466531)) (node (lf 864792845495992472) (lf 112160789856286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103971162662587912732344344) (lf 1071953477465128968) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 79791760605869319544422404) (lf 3457321) (lf 936856486444400708) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223011896) (lf 7379562415175108132908) (lf 175926223011896) (lf 175926223011896)) (node (lf 123709890961617) (lf 7969822179145682452492) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 3318163) (lf 9002947965552190685254) (lf 1543675923)) (node (lf 131403519221927) (lf 8264925054926368129048) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852041) (lf 963869282075836468) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 972874286468104212) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 10201096216) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 7527091322972686172188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 15838961772) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 13154779204) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 7305739405685070168100) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 963864884029186092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548443) (lf 95668786282536) (lf 1548443) (lf 1548443)) (node (lf 12765570287955020955674) (lf 7969885227341442498568) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 2885787659) (lf 3424567) (lf 1071975470382039128) (lf 2885787659)) (node (lf 3154468875) (lf 1008918473160097859) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 8265105209906579554348) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 108861181181966) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 9076897081329353392216) (lf 83418980840616371656237074)) (node (lf 106114751783081) (lf 8265042148516679974936) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 90170020102166) (lf 1925227) (lf 1925227))) (node (node (lf 119307280507017) (lf 864776894858919964) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091735) (lf 117658213859356) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 7969624018563054534664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 130854232637496) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 8560262117887677497380) (lf 13221666949)) (node (lf 127005875364007) (lf 900818892459933748) (lf 127005875364007) (lf 127005875364007)) (node (lf 499757) (lf 864783493069537320) (lf 499757) (lf 499757)) (node (lf 6510321693) (lf 792714907673067532) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3195205) (lf 8560226100085774745656) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 1008923977362178134) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 918844288368394372) (lf 109962840309806) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 9076536752677232869390) (lf 7047258149) (lf 7047258149))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 16308953267) (lf 86871887822876) (lf 16308953267) (lf 16308953267)) (node (lf 15772246155) (lf 13422461000) (lf 15772246155) (lf 15772246155)) (node (lf 15906726093) (lf 8560027923010472411158) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269907) (lf 878294296917508126) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 7527046288075924013086) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 11812274184) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 134153707094086) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8560118003799113007142) (lf 11208302727)) (node (lf 57728185999369) (lf 100061195821110) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575607) (lf 7527055302971760164908) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911367) (lf 3375445) (lf 1153056756886061112) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 6420223625954293252120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 7527136372163099492404) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 1153003977911222292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879239) (lf 774708756306296856) (lf 118207768879239) (lf 118207768879239)) (node (lf 99517816152213) (lf 7527046286976412385308) (lf 99517816152213) (lf 99517816152213)) (node (lf 121509793800333) (lf 10403037198) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 129753378816036) (lf 1958119) (lf 1958119))) (node (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953443865) (lf 810734799982854174) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603545) (lf 9002749773083725561864) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913369) (lf 129757942218856) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1204359) (lf 16577847487) (lf 8707610890496253411364) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516157) (lf 10603888670) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 7305739390291907379208) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 92919001325701) (lf 3440941) (lf 140750643134532) (lf 92919001325701)) (node (lf 101716705222793) (lf 109962102210632) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005191888) (lf 9002983962463372509196) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 12013723795) (lf 3473761) (lf 1153040265150922822) (lf 12013723795)) (node (lf 131403384971407) (lf 810731501447970840) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614661) (lf 105565330604086) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8560117993903508357140) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346057) (lf 963859940656201752) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 16510050422) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 15570698344) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 8781478931584518651940) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 819750800632234030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 7084360464600666636328) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 8560226073697495678984) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3440955) (lf 1108013063494090856) (lf 11476787339)) (node (lf 11611234443) (lf 1597524) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 129751902421006) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190675) (lf 3244399) (lf 1153055660595642472) (lf 99516071190675)) (node (lf 11879686313) (lf 117657945423896) (lf 11879686313) (lf 11879686313)) (node (lf 128107668971721) (lf 8265042170506912530496) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007061) (lf 10940022812) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669463) (lf 6346436652957855711262) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 6051171642093026263048) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019665060905138) (lf 108864805060676) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 1153040262869221412) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 13087703092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559197) (lf 7896107275837910876200) (lf 12953559197) (lf 12953559197)) (node (lf 761933) (lf 6789077436038792790028) (lf 761933) (lf 761933))) (node (node (lf 112710479093893) (lf 3162439) (lf 1153035866164822072) (lf 112710479093893)) (node (lf 97318390292621) (lf 85772107743256) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 8265060175009817395246) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 882802293517877262) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836371475) (lf 3441021) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638579221) (lf 6346436651858344083484) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162629) (lf 13690896460) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 7674674279463350894614) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164998020038606860) (lf 810734798842003486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953558569) (lf 8264916051025648255006) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 114358336749576) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443539636) (lf 127557308317776) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 10920940896786378424328) (lf 900825489529700416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 828759097855115276) (lf 1826975) (lf 1826975))) (node (node (lf 95668115988618) (lf 3539285) (lf 9002902928456405270596) (lf 95668115988618)) (node (lf 1433647) (lf 756688305919426584) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 7527172400960118521908) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145171) (lf 810737553325326360) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 6715398554930970476572) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707800064226900869260) (lf 1441819) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 17181212708) (lf 16040911023) (lf 16040911023))) (node (node (lf 999886538786652302) (lf 963857187447791646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719541) (lf 7527091324072197799966) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 7969741112153366380552) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 130857722298476) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1335435) (lf 140753462083774) (lf 828759099465728036) (lf 1335435)) (node (lf 125905692598437) (lf 864785697394393132) (lf 125905692598437) (lf 125905692598437)) (node (lf 516147) (lf 1008893184392724510) (lf 516147) (lf 516147)) (node (lf 119311374549144) (lf 9002839845076273135624) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 756688309476966532) (lf 3408175) (lf 140750777352262) (lf 756688309476966532)) (node (lf 6789194545579406164104) (lf 13690830915) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 918828887621337132) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 6051207674188580175886) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 15944596496403) (lf 3195235) (lf 1153040265822011472) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 819738700702728216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013063) (lf 8265042165009354391606) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 7674728321559367811092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846089) (lf 711654507528044572) (lf 48932092846089) (lf 48932092846089)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 101166881374235) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248690353) (lf 16510222454) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 11678277678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 810740297540993064) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1153040260990173192) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3375425) (lf 7969876246530466807864) (lf 1155085)) (node (lf 15771984011) (lf 15033172035) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986469458493610) (lf 134150485868566) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 972878684850667668) (lf 85767544659996) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 7527028273677414498334) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 8559928836122088685576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679253) (lf 129755526299716) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 828759099599945766) (lf 1543626759)) (node (lf 22542605918217) (lf 963869282075697204) (lf 22542605918217) (lf 22542605918217)) (node (lf 864795044384964764) (lf 11274977320) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 101164465455116) (lf 15101304989) (lf 15101304989))) (node (node (lf 918820095354028164) (lf 3293511) (lf 1153040264211398712) (lf 918820095354028164)) (node (lf 103915728511141) (lf 6346391613663047041048) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497927) (lf 963865983540953134) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1098975075632054286) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 756690504942682140) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344237589254090412032012) (lf 1008918473160163404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 846763051944411276) (lf 864780749256523806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825655849) (lf 95668115193886) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 134149546344456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 135253889826896) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1122313) (lf 3309861) (lf 972878686393663544) (lf 1122313)) (node (lf 128104447402149) (lf 12886237248) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564847) (lf 810742496564248620) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 972874285931233292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5435940877) (lf 3490135) (lf 9002947964452679057476) (lf 5435940877)) (node (lf 11142328850567594852390) (lf 7084324427007554584600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 129752305074196) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 864780748853870616) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702591025301) (lf 783712102706954268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 13153894427) (lf 1712209) (lf 1712209)) (node (lf 16040960177) (lf 114360350015526) (lf 16040960177) (lf 16040960177))) (node (node (lf 1335331) (lf 783718705078321192) (lf 1335331) (lf 1335331)) (node (lf 106115288719513) (lf 8264961087021922041886) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 1153012773199069192) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 134156391448686) (lf 7047159865) (lf 7047159865)))))))
set_option maxRecDepth 524288 in
private def p32692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c607a82b701620bca937c45524db11d4251526b885a10cc350c33509451a7e35086310d3d22be4a388aea4d312c437484d483cb072c0f252678ce21a62932c0b101bd35c605880f289c7138c6b85263841a0adc01352618736090292fc4710939497600c86c4a1d71c0c26cc4ab09b1437687587fb0ff24372875d0eb0ffe44ba92dc4ab00d2136a92cc3470875495e3f887ef21b1495610587110d89494e08c85c90b354946143871100de095243dc87b249f253c420524da2ba2492476c90f11d9235e46b894d107d492e00b801d01e549263e18ebaa48f1694922c95711e7251c47952438fda3e7a920c4b10a660114269523f840200d4367821aa47b109c45f895f116548ee2328486928b255c4018837906e251291cc445101512fe25484be9ca700d401e8e52a46f253446b52359ec23e5c1308f78a467080410b523180da0282917c44b101548b625486cd0a0612fa915c7b10c8948a61ad86cf00720862913c2b5016e03c2912c1110289488e0b5867503f9039633b8481103d038e071800d01c948862c18106a2c711e48b1520ba4161a0290fc6730fd2207290ec81b076a0c9290dc1c908d605440f7520588ca481290cc44f0e96203a90bc4450c9a199c908c6832417122c900c9191236231a0fcc1cd03f147fe337882723df11d440f50b78cd607240a981ed216316fc253c8fd10e105360e386810b4207520a3c147001e0532252c20900861bac1be8291046902a625384290949029e054800b014d41fe03680a6905b013c267482b801220b44154f318e761542274c07b09d1216e4a3885a89d312cc2ec871309d135c685590810fee42da271c4e320fe1fd485844e38ffe1fcc844428588fe208207cc6df0999020610583b30512095a02ac05900b6017402b805501023abc79b8f911efa0c3410592111f9603e438a8fd10fea3e9414083b304a103e69088fcb0416480412c8fa5077e1fd47e840858d9e085a040c05900b6015c02a84b3010235c474e8f311e660c3438b80f909d2473c33a847903f10206081805b00ae01540408f931d623dfc18687172422473c9008fd7077e3e9c3fa8fde8103020c040808500b6015c02a91ff09c61c5c8f79201050a4864908920b1d690a1638b920123de0c34142920b9d661ffc75552018416485a8f7c4b323dd47fe2598f790e2e47fa142c20b0e2e0c3475a8521050a48049055219a39e1c5c25980f902fa13a290bc2810766095a900d20104ad485623d881aa427173c273521184161c2c1428254862702dc18980f0a41f1c4c3d783b70fd548361a7843aa41712cc290870909cd48261a383c2a40f013c0a45205888a122a901c111030d48060b88af489c7015427192011f01138e25984e2a40301548f98f830966480c27487132401480e02a91f31f061764900c7f31f1147fe8f991eb09d23e5c28f85d91f2a1fcc7cf51fd896208240288026909f253c42751fb924a24ce4a68932a3f31bb402884d091ab243c46a51f7929e21ea8fac7af0fd5138e2e8851f09c547ce29091f18e1247aa8f7c5d10a3e139a440c113087520d641a8880817b074405e430b86160c1c21d51ed8966138a8f5c4b309c947963878717063d476e25991e4907b21dc341883d123921b68ed886ca3d30c3415251e784b21c4438a8820a3cb1c5c27251e38e2a095a8f0c20b04b1477e0888180a3bb162434c51db92be24428ecc2b50645475e38991d5896613a28e9d1c10d054746259871709d146fe0e591bea39f082c38b8258a37b072c8de51cd8262234c428c93910a124be4a0892ea3971ebc3e651c9929e233a8e3c71704ad4716497894111a123e64af88f8a387218c489489592aa22528e0c953122523fe48d88fe91fb20dc47e51bf8cc246f622b81e4a3772354487887ea37311548cb4903919e253c48151498cc245228dbc8a9128e21928dac8cf129e249a8d9c1cd03a203ca8d8c7c5089620328cfc32f233d46be454894712ad46b615a831ea35746ac3fc87fb1f5146ae7d587fd1fc546a67d88fe90ffe3fc28d3c3eb04263d8a8d2c83b12b5468e05f8741232d46864a99191889246428cfc40909394676202914ca337035c0f25199841a083c21d5197856a0bc28cac7ef0fda3f8a8c9c2611ee9464632d87c5101945a62319168907320e44258106a31f2304431c95510c546368b88486a317103c7c65189843a1164175518781de07ea8c2c8c1114f25544535183896a12dc32251818b2616fa8bfc0d9044e0bca8bec3df1f5145ee1b59176a2f30d1c8bbc2b508b210ea8bac1c70cb607528b9c3e70f8a121c405917192a623028b7c45b22db04f40f1516b83ca078422d8148a2d30d041d251678cb620328b2c3f30bf63ea28b1c1cd02d207e28b0c6e909a5457e43c915d929a220a8adc0eb1d5103de07b801501f1232641e88c8914324fc450489d92be22728acc111004d455e0e681faa2ab0884152495392aa254a8a9c8bf22a3257c4364875923621d28a7c403229b114c24e514b88b20bb28a4c1cb01b611740f2514788ca21a622181c70916031c46381d7107720ec4345145838e031c0eb9143820e212643189551091123e35d86b3039a07e40b581690fd5078e0e581e2891b123c20b848ca283071c327844303a944fe0e4866908ce07ba343c54b0ae51a1634386250d0944f61ec84630919) (ReplayFast.packedGroup 6 0x12f625484bc898712a42614909879e45a20f9c1c903e507be0e481ee83db07240f642438406090a26dc4ab09b508fe101823e847b080c11e490788fa461a26ec4ab09b9232e283933290ef232c43b486b919621aa42fc8cb10bd2136465884c916f246c45b48bd9236246242ec91b10b90ace45e82b2906722f44194831921e20c246fc90f11bd23ae49f88ea91cb24fc472488f927e223a425c93f109522a64a388a8916b255445a482f92aa20ba474c95511d122e64af88b89157257c45546a792461a9a482c9210d4d18be486862e9177242431748b9920a18ba45bc90b0c5d22d6483862e884f22ec21348a5916e109a448c8b9084d20be45a8426868b22941a242b391220aca004c82f001120c64188008906720cc004530180c64c029a0c65f24cd4abe0dc92aea5b701a496d439389660e4a12cc20b04b14a461049290842f1b5410b5253896e494a875c06921d5394e01c8e52a44707349114f31896a3cc2914c26b245120b6258882c81f312c407c431380ea0c4a08dc1cf02350b0610682c084ab082c12a42538416094a2a8c4b50aa1077e0e581de83c3072c0f041e78396079a11bc209046d08d61048234846308241184233841208ca128c20b04a1133e25884ce89ab12c426a44e78966139a1a8c20f06a1166e25b859a845f082411741f7839a07da0fec1cd03f907d60e681f4a2cf11448b344d189621342266c4b10999478e03c91e2a61f1c4c987408180f2020290fc47b243d473e03e91cea3f312c48fc533f80c601a4760533d8ada134299dc43708660f0a83fc28320fd4ce60b0802686e70dcc21d42f582224b1a177c2ef085a0bd299bc297013d4cd603891d4a577141c95d533380764aea977c07124a31c3c8f552138a4e476e03891daa2f34b2426c43198dca484a18ac47722f1095e143806f0416494438883150632095a24bc49725dd4cc603782872501222e45e888aa5e30994978532f8c66176a12bc257074f0e9c21d532da49a1c7a995c09f2653003407a51e384160efc8f152c1a5821c7a993c82b11b14c96105825704aa0e9c185529b8cc24a6a940c20b25014aa638992a891e3255447853238d921c7a95dc4a90d9a4aea990c28112994c7e8c78484a38f12ac8e3522ba456191408c859aa63b01f48e8531b822a191298cc20305f608fa260c4a9098109061018240a5e3080c37c92f0a62f1b3438f531585020ecc20952d584064c0417d92d4a4e701e410583bf24e54c4e37191ca8d471a8c38f494d8416253296ec02d0336023a8e3c5b509b525361d991c6927301dc8ea4883929a220c49c52618f5e1ba493052818e2a4b72422d28110894c46087819302bd4c2e0d9930aa61f12cc03d85d909cd4c3638484e5896601c427249418e621d9249bc941126d4c2e02080a4927b1d9444588bd1279493e36f924ea613208c983c66f0d3922ce4af88b3084d49de23a9276a60b11641c8530384060e541d583f704860bdc19e53018df6136297fc1b50082028297ec4b30e1214a427252fb8416471a97cc1a70149134e25884d2a5ef1b1415e876d06454bd641280a8a5c71c2c145853525c54bce01d859f021e13040af88cd10a7253442952f187320902909c4b10096484a977c37708294bb61bb836d08750ec6398874c87570eac1d892caa5d71e6c3c280e4a5d3043c0af52e785ee03d2421c4ab0742210c96d92c5a58a237a909c57109a115be2b785670c89149625987070a4a484a4a7c673103d0ef60d4841087730ee41de843a923f253c48f86a6a5cb082c12b451b8e12146c971c6df0e594b8605981db087549861bf87d28e03080c02d870124c14b7e23f843aa5bb0ed412b52d7895200c426052038352480a927c4b125ad233e92788cea5af013c96b52db84061c0c12040818e16020296cc4810cee207296bc53109a54b5646f92c5047d4b4e0dc92d1852e029a967c481259b19dc0fc51618016006c8b0492b908a22f4495871ea5970b9416b843aa593472446c52c786fe0522962c90f11114b0e31d85728b9b0b9c2b880e08b9317342e48644a58348dc49245e38d761f322f0c5e10c72178a95fc07d23b54af63d786e90d894aee2cf84c0a4831ba492052b9896245820aec4ab09b6057442b88dc90871bfc2dc84da8793243c42143c7878e10c41e452b7807e49e295ac6dd0e5948a61009228a5671f341a587d09273080c49c52b18016060a49cc6f900ca0902270c4b309c1215e49c8856a55f0a7429e80a6872701dc272438f872610ac1c752ad8cda1a628e3c07d238d4aae0b586750bbd4aa62e784e098ef11142278c76a54f11ec40e4189807e027c00a80e0830b062400b8184a54b4a949538f6d04d23eaa953c26d04de3d8a952cddb1ba209ac6e552a3a00e3ddc1b08f04a543370c6ef83611b954a7e1048049045d4a76233866924151f5e1fa83f116251f463eb86ad0fa14a6e00e80d122d54a662c4865d0af94a5e32b80cb24321d2c168929592b2226649f8898a5270ab418152918dda08da947c3bf076e0a82946c0b101b94a2e3d787ce83f710bc214867103f54a261d883ab0875096623c847d04b14a1e23b83c0a50b04440c1528390461a7a940c8bd1255085e10080350596085a93fc11102911cd639a875ca4fb02c407a527b816203c293cc0b101c149de41284a2a4eb082c939c71504b1)) (q (ReplayFast.packedGroup 6 0x3da40368ec909d606bc0d6904f20264d5481886f900c21fd482b90551026414c8b482fb209208fc28e915d1aa241020aec0e902ba3a7c7638f690eca179c25c853f00e23b22763cf5f1eda1be43f98ec31eea3ddc0d988131de23dc446582fb26d223320aecec71ebe1d942f384d70a7e13ac7b68f2f1d861fcc3fc8f751ee649840ae81931de1057687588db126e135c9b285e71eda1fcc79793571de23dd47bb810f102605747b880eb0ed13b1e0748ec71ed201b4764c39b26953b1e0d68ec39eda1ffc7b14e9f8bce1d9474f853f208601c43f991d7208d3a7e3b2851d1ecd220e7b782e70311210e2099303082920ae23d843a87530ea40c346f180ca4bc2351c49b1eed0e6e01f809e821b1c3c8ea40e98eca1cac7b680e91d861d94074810d0d46402c3b2825b00be13ac811884322d240ac1cd90268d4713ac293851d2016409412d87f30ff21be4810902b20524c5c38991f5124a0e54441410d81d23b0c3b280e90542043480584eb0d461be412d9023204a43ac29992371aa24082351c25b0fe640ac0309023205a45a44099026821b025412d84eb0a4e1474351810d1d3e3b243f987f91d9e483c76646a39e8a404c3f987f92036483c80c410da04a1be403087f30ff20434366871f124e24948e4915d1196090478392031e8d0e6e409902c821b3d2c823920f208903a63b2809504b613ac14b80e9021a405481993672096149c415904e821b03a414b825b0eca13ac1cd8ec11d8a0e6499e810d1d8d0e6e0748765012a0e6c35186f10dee475480846a3852e4034351900f0d9a017c12d84eb0ffe404c29390111e174b0426c46a38a664b521cdc05f052e096c275839b0d463c2c817884322d240ec81b881320793c2e04a8527206220ae8eb905c8d471be402f825b09d64bc41cc888922ba237c49290eb0ffe1a8c293903e8d473d44820439b80be0a5c12d84eb0a3a14cc1cd902f2062210c8b4933d207640dc1ca870d0ff247d481c439b80be4bc444488df21d64a5a074c2970eca027412d84eb01d23a7c7608ecb1d8a0434763933326790436293936a81d30a5c12d876509d603a47a78f451e921be40868f4d267a1a8c1cd88131ea9043614b809523ae3d4a074c765012a027412d84eb249a40d4828904b202a410c255806321d6080c9b2933d11b223841ca888b030e08fc08681111e1600ec074882aa0a3096c8289011201e018c37b933709b141469b29050a66f48dc6a8505180c2096c828824126670e540c2932589024c8e33b9156a0a322248ae88df124a43ac81fd317207d40d6926934d0eca3db414b8095013a026c12d84eb20a240bc80686f721d64cf491b8395124a061c00e85cd264640d2828c53320a24b563ff9012a0a314cc04a809d0136096c27593650ffe4124875933d246e0e544928187003a17349919050a49b0a5c3b28527249a40c4274905ca49b3db43ff87f509d241527a8c6f9249a09026a8c925262d30260ce8f6a8ecb3a943b2934326ee3da499b934325aa1d946048d509cab00dc9994d5180de479c6a880a5008a00fc72a4d5185063d1a604cb2b1aa205540a98d1d264a3022443c15509b51d969a180a71ec24d4c96a9337052e096c7978f671ebe4d9c7b146a39e9e3d147a8806105f608fc443915d126e24943518764a6ef0a2c053537588520f2a9b9c04526e31b7c268536992661da29b2c6f90e06412a9adc7070e594d0e752935b26a64b549a6803f266e4da40dc93651ece018c7978f631ebe0e64875870311c2222c7b0934304854da601f936900de028c1418f60a6d306e49b4536f88ae078a9b6c47303e94d6e9a992d5266e4d6a9b5c7ff1d914da67978f631ebe0e647b18f6d1ebe099437c80610482222446f90eb1ecd4d9e1cc933ca6c30d2408d52d59ed24b549b05365851601bc05152d5a69a00fc96a86df09a54d8e33081e0a6c34d4c7b384ed1ec94d7e33b81f6a2f30a0c037922a9cab39547a78f4d1e961bdc031803722f24cca7a9cf4f1e921fd47a9535d8ce207da9add3571aa14d6603082031de23964797810f006602b441553579ece3dac2da8f2ea6ab40c4827826520254d4e03891eca0bb417481d87f320654c9623c81f4a5ab3da4992807125a94d462a680bc87370e641cd8f52a69f156425f534da6963da299bcf69266e00fc9a5cea501fe39629a4c927262d46d68da9316a49b493498b533780da4cdc9a480a089834c5c366803b124e47242605349835a3d8a992d3251ed1480e1ca9202a68f45440f753458dee136299ed0eb258b4b1496d5337a66e01b499e80a2a6870bec3c28f70a67b0a6c7b0533780da4bcc0d780a0a66715649165325a3da4b5282ec7f720b94bce7b587ff1ed94b567b684f71ecd41763ff905ca58f19c48ab52bd904e02a294bc7ff2091495e32f81e0a4570c3c90ec71104a900264288008927b1cc449e51e78e2e139a8d5c19325e50536327814ca353460c915519b85024c920aec06702b9461e23d921ca2d7072c8b55145889a45128b4c6fb25a9257e37d894092ab113c94b49478416479a49fd1ab2351248e258933c924300fc99b491b80d64cda48cc1b7258d243e25892bc908701a4421490d8fda495a042c201010907560e381d483d707240f541f1839207c2485c6612335086e100821a8433080410c41d7838e075a0ecc1c703b1) (ReplayFast.packedGroup 6 0x50de19f843aa33f11c48cf53d58cbe115c0f18475104e19bc9ea84a0a86b114c20284a0a86701d412853f1a7e2255aa18c171078950be337869aa85b22a41b2542b8ce647baa14c44704260fac1b45427817e0b32a12c13d03bd508e3738232a77704749dd5421822a507e3d9859aa83b0ecc03c91dea837114c25054198cbe115c8ff92770f164c22983c827260d505e4518302a82b1b9c11848a390ea228aa09c23b05f950468d78364a81f163432e9308a81b209440e540b884a0d92a04c11d03bd48be3e2922ea80f0cec05454058c9217fc33e540388e20ccc25154018c0e200a9ffc5ff0b514ff63a5865710214fee32b9218a7f322a444b53f78bda1f0c40153f58b2617b42df53f3a73a23029f8c8f30b514fbe1269286a7db1f8c3f393eb8eae1d4436253e987c648ea3b2c46f0ec94f9e4ae9396a7cb0ce49f1c47509394f8610e8388a7bf0d1c1c653dd8dca134a9edd18d1019092612483c0a7b31f2c9e153878ca6200c9c3880ca7af45c440753d5836e1a6a9e1c44b278507ce235866b02b61f7c0f983a527a722bc43853d18c261a7a9e7c71104a54f363b9847f063e01d419153cb90d623da9e4c8c912954f1e4a9880ca78b1b9c11a53c386ce22a44ab880ca783115419c84a2a77f04f41c653bd843a0e2a9ddc7b907194ee611d83a2a76f04740f153b58cda184c34d53b380ea009a9d8c7c30f8a33ea9d7c455275b0ce493b53ab92b622f433e53a98ca646c29d3c37f0fa14e963389162a74717cc34253a18e2613829cfc12303a94e764a991b0a7370e4421b82eca733194c3e1880ca72f1f0c8b3539588ea12829c9c8f30b494e4632f936ea71f0b14417538d82aa0e929c5c34111654e169c2855ea71304ac0ec5387906e255a9c2c8eb10cd4e0e38984e4a7031bac118537f92ae20dc403537d8aa219122b0c95911d615828a6c46f07ee45329bdc04d045d4de632f91bca6ef197c0f2536b80f647b29b4c46f07fe1282910c0cb01d607c49109367909621ca9b2c1a725094d660218232a2b301cc8ac535782260d429aac055011d4d3e37c805b1d8609041a0846911230c0c4508890a69b1b3c38f52dd8cde207295dc07724a1233e01692dd119e4aea48cc07512314d0e1a98218a66f012411952c9a59243aa916c6ed24594cce3768051204d4cc612a831525c94c9e02686eb070e08d2981c8fb0b754bf602584cea5ef1bb402884d4a5e302d479852e79182122296ac2c108751cf616a873d05814a5e018808ea4c3125421d524d8ba214648f35231851a0df411a522d80a2134a2e5c5630ad217162e585c50c894876186927c9e171bcc785452d8dbe14b4491502b809e4ae2491c04b124509fe13f902aa3af0dec11a476986ba475a3b3c9330d4b1d9c3528768a41f01ec8f852038db612fa290c7090a41475e36c8218a3a31b6c9a751c78a961cfa8dac347078941763848392a0af01f48cd45218a420e4a82ac2df23361aa411a823306d60b54185843b075a094216fc2df06ea08ba829c71704a9414616a843a814b01bc052504b835e48c27aacf55097d257e03580b112bd411e01d835b0431411603283990481410e3758234a0830d1c23b83c4a07f18c42ef503b8d5247aa81bc6a9046540d622c91968237059408d502f8dc208ca816c6390d313d568e48f54a0571c2c3709027a5ca095411a83150465408e21982f0a0431bb4119501b85c208ca808c06d035a027a807c4ab264e220a805c043045d3d968fb8f55924e1c7a7a9d1f707aa08627a8c06f0506027a7a7d1f7043114a6038852901453d3603892fc9e97011429a80a29e9304f47a3c45b1e8b19840f14f07807a1b3c38f8927239247dc25f92330aa60b0c95b4ecf862249f2761c6f904ce08fa6a8c841107e47dc8ae8219246608fc120844706b20ab4234882f115a0e922bec05b04ce4b722bbc5770c6a15f24afc70300d24574973823e926f1c448f049198636487246dd1b51ca916662cc87b50235220e03391c681d303a4752476587fe127239cc2dd0e72354237fc899112114f634088b51225125e1a3838884af0af436240e981d201bc3b284eb1ed2246426b80631d860a1c9988d731eea1bfc26c88db11ba24dc42b88830a7a1c2c0408f6b04aa4b949ab8f2f05ee0e549888f771de206cc24b82570f1a3dc44af8f6e9107018c27593311eea1bfc26c88d923920a1c0378f6d11063dac29981b91eca39541cd8e589d87246403184d701d201bc10587651ec63b0c29e828b0e163dac12a92e50ffa1fdc23b8f731eee3dd436e87af23c61e6c97b935715793b0e7b1806f09d63db476186f70fea3dac26c8f751eee14cc46d92370e2a204c7b28937124a3dc4366871f0ed2096c17b82549d8f4b249804e9f8e7a354605982c09107220c7b6491981d23d9c03791d091073b0c3f993311ee9210e23984a281d33d8475280e902bb1e6c7bb40e981d21d940ae8d511d3e3b1c7af8f6b1eda1d9429984eb1ed243ac470888b11b21c0c03184ab01fe4d2c7b28f2f110600fc1cd92f1002e3d8c48c8d731cb23dcc3f68f751eee126c4214883a3924d64778803b245a154c2ab88829d93155c9164ec79ebe018c275870321d6238491b888b124a3dac29981b91eca3db476392f11ec53b1e7a48265262d3a7e3b28e9f0a4e3d9a74fc15d1ed535460ae80e90eca))) (q (q (ReplayFast.packedGroup 6 0x401a99ac549266a14faab0c06f04a1557e07f8e88a2f70ad422c8d7922f60baaaaec0b7058155661b5843aaa9b19dc2408820aa97116433080db03ce0dec177554999ea1114aa5954d19ea55244ae88c9091a0fc41f9955918862c64395809d06620a9aaa4ccf5088a5522aadc7e30d8955661f883db19da09146215557848a027415355298e9654a2aaac2b9238d554e4648488aa9733d41e684452a961232aa8c21922be0902aa7c7730e560cc43d2554d99764814aa5c8c112a655269cc8d10aa8f19ac0f8554588ce07c2aa1c8c110c653baaa0c45d01b60bc2a9fc0eb2a7b05440f547758eea471a4aac44527f625544ae84211192122aa9dc4790875406e024901aaa73056c33581eeaa6f116410e833729f60e42a9ac223055154ce32d946aaa630cc43b687a2aa5f1314377552d8cb64694a35552b886e0bca3dfc7bf123d54a606582d0aa4f0c0ca92c89d117d548619b9520aa47116c0f15521813a547e10e82a88ee311641968229056a0bb23b6c76d0ee21b12910c46d2441415613d9054aa375464a8d54dd89ee5372a5dc6f92975516e25a945aa93b016ca4e4c99806a32629ffc64927fd233e28388cea0af1c5c82b4f0b89ee3c2a94dc00d253551ce3749472aa130cb4a8454ff8cce53faa6fc6d929bd50c623d9430a91f19aca4753bf88b64efa9cfc449273d4d560159354a77b11649de457d8a2615f28e8c03523a10ea608b83a88b9b012c2e64345840e0d12159c2050565033622680cca9ef1144a7b521d80ea4872901c03d24050df6375837ca83b06a4a0e536580da4d929fec44f27f90b7e14682dea49b01ec92652a989664aa2a8ec473258d45ce2229172a1bb43743f687f50fe6436a485c1cb1215241e0e6890685d31b9c17454e38dd2538a810c05120414dce29a9372a3cf01f48f3529180a24a42a8dc67701ca4b648b1870d0fd554662399476a817502c16640cd8cb20332a42c64f0892182c34091c329094eee228865b10c6254c0ea93bb22cd545e329812508a20752a8ac245250d4a9e33792a6aa2719742c68696aa2311042425473899a1984a39550f8caa51aaa77c65929dd5436a8486c5069645daa85c2b508fe1dcc8bb83492765542612387712359541e41291eeaa0b199c3278680a6cf0fcc24650b1a16207ba056c1f126ce0422004c0ad00660022a81c66b02a607baa80c67110521a72a7fc5e9230153f60b48479078153ee21b842b043a0bb29d9c31f064602c49d954f9888a4e62a7bc65b03ad53d603a9274a9e7013c9ee54f18cc20792a77c0c903ad53b623f8773103553ae2128463090a0e5c17e54e980de0a0c05154e780860a3ca6442e980920ba411b54e584f64a0212cc25903f13b0e02d8ec2a9c7013c26a530d8a6a4c32a70cd6d01fa35baa6fc361043152a637294a8a9bb01a478554db801647aa996d32d047d362e6c08d8b09de3612a6cc0a1014606e4150516980d245a2919c03d0db648ca92ec01b24b9411e36d904682bf21e4429815ea9431b3425f4da38a2e52826d0cda304de3682a66c0492999535e02694c8a9ab1fa41e554d39afa09bc6c654d182e206faa67c1a7013d533637382e90465532e31e8820a9930b8ca1154c789d624aa918c6eb2461268e4d180c7143121ee43d9228a95b1ba4a56442f887210bc0e581d101be038ca62c04905d9530e01f80a2a983190c0e5863703a2038c06e804b0ae5236e37e850304c2236aa5fc3b304a152f630b861309c152ee36482670e3d52e632d8451101d52de8a98488a0a701f482954b58cb6203aa59cd7929661e5421ac4350c7a207aa59c77b1b3552c62ae8c6e8013002409854af8a3a4aeaa56c52b099952ae3838820864b013419254a98a5615ac26654a78d761d7226dc05d09b552961c3814aa9431b94a5054a38dca14aca50c56b09a1527e28188daa93b098c0cf808ea9331acc3ae4835906a1a9a64cd499042d2db65b680c91931526e28f9250a93321fc1e4935491bf237c49d54978cd251b2974c5b1072a01640c792e8a92b1c2c12a4845908a4c5aa49c783054552462338488a91f054c0f653338e2e01f4999437d86fa08c2066c0cd03ad52361228401054d522e3a787550d89522625b84b30bb9521e45788c2a90b193c9cf44c78b16131c2a4548382ea05ec0134325870e0c92a40c2bb064551fe25884b50ae551f623c867502fa07e2a3dc5490a821c248ea54798c9e51aa0fac47902d207d2a3bc67502d607e2a3ac64f28d6470c340484d909a2472a39c6e92056134ca38c0d703cd51be31f863b0bbd51b60f882d390da1a02167c2d308360b3aa33c33128cd51ae22680c703ad51a687e8e3709e64432a33c2450641416603783268e6f1cdc2a85017827a0e3a6f6cded20b2099c80b5465915250a2a12c0770bc90c96375823686430c942198320a757116ca1252198c964eac90c5463904651863b99458a8bf208c34d545d8cbe4c22a2dc0270d7e1542a18c7e928614cee122933b063d476e1e391db0bc1516623f881ea8af254c9cb54558cbe45baa29c11d24ad51461918281064d513e33686130d31513623a88272869512e238831e83e70d041ea80eb03e5512644e82fca7f34fe416654478dd608caa22c71504a5510e05f81dea88319348d8543f855a2552a1ec33b2579501e2049406a8771024a1cc33b25e9) (ReplayFast.packedGroup 6 0xe9407380f3029e55fc04981c08eab162c3b9847f05ee1d5412d872b2a9e1d044005581827a32a43b994ed050a18c431d867312aa356c2c58d2b07b656041988795288e15cc1a584c52042564e3e6838eab0342243ef8d64aa5b18c40f352438ee611fc22286772a9a4acc92195212a5a118cabcc3db2b7154b64aa8d25172a162ca9995bd10c61d04460954f091a0fc46245521991a0f6cace5243865a490a959c1cd08b63d2409e93ab22ae51dca90927900920e241c7834b2af24acaa90c32d11bd490e15a91ad0e2a56cc8d9c72b2a41237e8d691770e2a0d2c3f545878b0e569413f8ca92b825654a88427f8ee611fc22c832d056a47648d693cd236635c4079917723120bac00695b306e209fc38a92431f39161e3b9847f05ee13ac33b80e52a9a54b4ac0895522ae07e427495930b0e0cc43ca830d2bba3ebc7d68fa51ef61bf44a088df21d557061f983db1641200622284eb091a421484088c10de6254c40587c10e3e1d9c4924755abba1f64222848d1182230c4a9883710021e943a0875510161ee4ae995d10e2a10dc18f48018e321c9439088010f72574aac9c58b1a4a0f6cad05581aa5a572cace552d865a1dccaa680e50cee073423f8459056a45dc8ec91ad23324f341a583490e2a4cc439594fb0f261d443ab95812b8207e231ed5970c7a55222c3cf9b1f26161c352518faa6645968c7848a938f25545d5952d2bcd1ede23383f3296e540a31ed459088a271c65491650c7a1edcafa9592aaaf1cac19895568f6f1f8c1a3845b277e04f41c486eb0f9918f61a39165088a18f44e39459195225543b9847f050a0f0c31c86310c76082c12782451ab6162ca2395ef0f2a0c1ca3f85730eea131436287b70f7257ccafac95b12ba20ec46495330916119c5aa55f3a2ce56a2af7cf8d07e2318aa23c45b277e04f40f3838901ae511a8b2c445138e45944ae88c90916123423383f315d9459631e89c72bde1fa4a7c861d167a45946b355efa8b232a44aa83470ee611fc14283c3078a18c431d8673049a4a140c18d5b003a003c2c580f32a460374ac395eb8f2a15e2ad8c1f1251f454445f848a938f1dcc33b954d2bd6271c4ad895d10762324a99848d07e20fcc8b1834715b6266c57c95b10e560cc4a8a8223251d271e33b9163138d4cd61f8958e938f18f4af587732a9a1fa433b81cd088a579c2c595ef0f2a1e6c4e3861d127d271e3f187e90fce11fc3dc880d22ce191c8c19335087256c43ba89c72ab54cd62629334abdf3e341f98b38abcf2554af355eb8ee655343f487d90cee516465795eb12ae20dcaf79163160557be1f993f7195951661a3877308fe0cb415a917723b24f348d9463d8ee61114a2c80e50c7a0c54af7895d119232a44aa8d5b0b16122c23395f5091a0cc4af955f58f4e1cac84595f387e22f12af7c77328b218f418a8347088a3e8419895ef2bd625546ad94f92be61d0440595bd0f724efc5d955f38b1653b43f187e70ee65164318847f0f4251fc3928439158e1dd4aad55f1a2a607c2af7cfb52bdb0fc41f98af8abd753e465655e988ca119c5f255e7a9f2357aaf2c3f3161d15362a694e4abc749cc4a395e180ea4d7aaefc94700ea4c8aaeecd2b07ae318aaedc23b07ae417a21cc437085a10e412b55d9886e10b41c555d781da009aaeac223013a0aa2ae9d5b3086e10b4ae8c38b071a573e0268232ab9b28c451986c490bb217446355cb991a0f6458150278cae196c5d5442f856a11648d68323206a0bb410580b100ea10bc10e8227204e45dc35b95c98692009aae3c36f03cd571622c917723320d2c36255c38cae194c6af55c1a4ba1b140c384b10ba614fa99ac61d2669565eacb8d44ab7f0bf41cf81eaab7b113c32d9533234a203aa00c7c3280156ee33081e68a97116c330919923061b141a587b30876152c32255b9890a230443189530c8556de3dc8390aab71f9caad55b58272009a921d2431f2d56ce18f9599064556c622d81cb068e56ba2a5c54b0a9a0b02a60c7130fca56c2321d59d2a6656a231bc6370c8653042bc55b18c3a151aad7c47f0fce1f8c12b55ad9fae3da41308f7eab573a9c75282611d6956a6a7c8bb284af466412b843aab4f0cfc21b83a304720c9aad2c46708c62ffaad1c0e7264655b2ac2c4652b095686ace8955091a357cacfc8c112a653e2acec445191a32b4231918d29f1566e03a9280ab2f0f34acb559980ea4b92acbc48d2b2b23044a99593a9f2358aac8d5332b1f463c246558d84763a9aac5c21d0545562626a8548ab0f39747c980ff1d51489e913927b231156162318cc4ab07040c72e5581896656028ecc47f23b145ee07b847f056a45ec9e68d70ab034fac03b87e123a924ee33b848122ae53948cc8021016e1b14476c34b0875161e2c388ed127555fe4608953117e454430a94f9183e34b46b3957d82b607aaabdc6ad2af31aa43f5552baa560e42abbc0f72ada3afa91fc2c31d723ad47588eb71ade1cc436490511d4a09b4082855b247e1d34abac92f10f955ce21d919905721b12ab8c0f71d5255b6ab68cdcaadf08a4177556d81d6306aab5c2b729cb07e48ab807301e9532e22c847f0ee60cb415a91ad279a0bb41b594e5299645daa9fcc3315f231245e28465296e54fa828c45906d64142ab4c04b09a9559e00e8186aacb01ac9af55638f9a)) (q (ReplayFast.packedGroup 6 0x18f4ab68347286218f4af4844505f22f94671866b2b610be6af4844509160b6645f91512b4e306a060c0c1100255b406082f91a56561422282d9091520e641c887285b355e409e88012b0a111445f88c122a2254c16c8be503e21994312882108622ac49df42d988b60f6c80f81e7017e32a4a7a823b05b155e6abc9585088a46cc24255a7a9823592abcccdd2b0a1f6445f8947027a116c40083db203e079c05f94f5918a212c082807f1182225422280f71952318c7748ed5055a0b643cd82cd0472084415242f981820be46628c8d2b4e2e5217cc0c11002561422282f9091622fc460915110c6254cabc81f10cca20842188429277656a217cccdd2b0a11142459585088a22fc460915110c655e40e481eb07b622ac3ec8eab1f5e53d417c8f7b073e22caabccbd72a662d52400d585088a122c4608863090219dc841880120bf417c64648018cee12048419585088a55e2399c80119510306060956d01821ccc69549479156227411d83d7128d24c60e281bf00da028a399c0f71d563aa41eb87328f83191c312865703ce07c406d8c148eab189432d81f116a9030633b84812a9a578c3ec90832b0a111424588c112a60304407865b17610306ac28445091603046958445091622fc45595af084a0f6c9dc87550e670cdc63140c19182254c431845905862e048b394f729de0e8c3e080c105671ccc15989310e9956be222848b1182254c22c95a90747230445f81c727760cfc45942f9884a0be41d155a188da07c2acecf491a7d56060e7834922ed552632d845104fe0752aa3c0ef2bad54b6113813f071d54863f483c4a70f1f0c3039386a8e30504a384285868e072c22d813d277e0e2437595af04660a14024952ca98303ac236954684ab53f40b495e104a950de23d81cd29fa05a421d935f056e422603a80f48c8700d46a2427fa34a459a01ad5972a9209fc01a80950c8642229c6c89910cd4226ab6908923670f6c695508981ee3aaa840c0f72ada3aaa49dc6470cae079c06d8d5a8c87120433b893b210642043215083a8924eaa840d585088a122c46088632a420f6c82fd5331729190eac28445091623044a988630c86367e80f916e927746cc05d95dd090219dcaa695e30fb25614222848b117e116449d4c67a9f2319a4a3d3b9084a0bf249dc1cd2ad650dc6bd45d7844e499205dc4810cee55ac49d409584fe5524acb8035012a55b407b95c11d55026eac284450912230422c93bb172a2e0411d8b63066e3e3204ac27f2a92565c01a9585088a251c04a95c12b71025624095492b2e09fc01a89470176025433b9580812b120433b954d2bc61f6407281cd2b82407c8c184452b0a121445f88ab08b6466419f834b0692175c39087e51b3e1d5419e879f20be0a9404d8095004e061c9af80b90b36191282fc28f2981367e5878ce3271a33122ebc349069610dc19f81cd2b82407c8c184452b0a121445f845b2332175c3aa833d0f2a1e6c3cf8d9f0d8a088c15295a101360254262802701a215da6cfd5c1238e5682558c7b910191d568428d9f20be0be445945d7ab821114ac284851182254ca7c8ce08177570480f845b090219dc0e6876b156210ec1608015003a02dc05d81fd030e19142e485d70ea9407e33095a095631dbc3b584452b0a570424288bf0902073422d9199067e0d2c558878910261dec3c090811b3e422445995cb2b9a420c80f82c52b39573637587ed210d572eae686c5055a291a558c34b090219dc3b7876b2b82073496c94491562422c3bf878b2b4213142bb4ab188b64664ae6854b0d8a25545585449a2ae02c4a724947890219dc0e69585088a1164ae0915703f255ac49d8073087655344a3833f0fb25122ae3c2f30f2a0baaadec73f05e618d4ae35449891222fc6bdc8ab03f23ebc6bd8f7b029e22cc1d282f9198924ee3b7876b08b2120433b81cd22ae539449d80b1284f11643ab822905e500d601a863d2bd21114ab680f72892509c7558ea9067a122c39588c11d6a254c3fd95f2a84f57a423d8347088a072c22d813d277e10ec1c487b90556084424588c1112a254c406864703ce509c6545449806a18f407b956d1d560fc48d98c62a4874efc1c4821d04521f3435a87e307860f1403c82548c7b19dc8b142d988ca48141569449117d00d6921863d248611ec1a3956d01ee3aac75c9571006a0cf43958eb505b21fa430e87ff1d650b663fa8ebc806b35bc1618459259610ec72382d905aa3adc1c495d91d4a1cc436a8035043621f4497874d0aa61574a718eac938f040c0d1463daa9a1f8c3f487e70cee11ec1a3863d2b02455ca72956b003e008405c80b12b7a271c2c5948b0aee1cfc262955aab7b2c0c65783f30bf618747d455a78cb6451aac0c1cd08b655fe21d956ba2ae02dca72554f8f9a0e32921d2432ada03dcab887891d7d490e3b5847b0cee18f48ab94e5003e008405892431026556c7d08fb51ce61dfc19e83f31ffa088c58182cb1eed490e96c87810f123e5c7c687f51f3d1d5696c87810f12138a31ec677039a11ec1a384592ad610ea2c3c1390282009a217c32d0ee210ba13fc63d088a565caa485872486569413f8ca90eaa122c4608863100354cc5d84755a48632a4ad2877308fe111422d813d2b021f644aa848b117e22ac69583db1ab619840f380d10eaa0cc4a23833f2b4e) (q (ReplayFast.packedGroup 6 0x4b928c0ce7f1c1203f476e517b802a037a49bc06f126d02562418094849305e412447718476384cab0906681371d5c3b8409580060254196918122f6570404d82b52312035410e81cb266a118c222918d256d4cd61968a7514e6542a95bc459256d460600195ed012a026c0e5800323014ade17582ed01b61d04ae1880ea56703541755181865a0c542098f8ca10b11f43b987772b65319e2f791808e8f05f41e2409580060d4c04a87470136319c1fc8459043a0d1c1c4811d088a42144ab895d10b623249028b0f19a6579491fc08b0c1a0692842c3f9068e4ef43dc880d1016195c32987411abe036c41a4c6780060d4c04a80030e8e5614ae08445091223044a98c67066e188c91f860d1f29319ea7c8b3c8e8f000caf6848d1182254c0018353012a029c63387471672022491f92b308f6487c33987e90e3a421441087811c154ace310871d0c1a38f471f879b1c1148fea7c8d5498cf30cc2328003088a57b424288c112a6319a8e3c6570ab6203a558d445239e094403c85e08e8f000c209800306a602540539585088a0f5c24288c112a6374455887470112319a8d9c089011631623a3c0a7161e2c8457c8b2f04761d1c0468df4a2f711dc15a8459043a0fe412282ed235a1de4150517788263ed28b6d17522ce0474adb43d787ae0fbc1ec8c4887af2c841eb8af89563029ca9f8dd1018302240468b2e8137026c558832d1af20cb415a847f0ee6532c060950928a21d643ab87512312571400992649563026c001832d15624386ae08f8ca10319dc24095de9b3f0d2408883888137000c04d83371f42367cab85059888a20326cfc3371af2116433b848122ae367c1fc95df2afe0cdc10e843729f646243ac878d24ca00fc1514d9f890219dc6bc8f8d2b820d1cabf409b8006367caf6809b2102104c23d957118c623144259058a10b1e24339905f8fd2208282cd5770f2a1e7c3cd878906a603dcab6923e8137000c22c81cd0136104c6bdc34720b1026e0e680031b3e11646bd809b20b311e421d8f0d8cee55aa04dc0032b821d1c04d8f7a9b3f123490295e49af722fc001833f08620d1cac295c10e8e19dc7c68fb50f12553422287d91af52b0674480fd1dc1106e20d8484953705ac0df493b8e9e471a41ac21d066e0bba3eed16529dd1eb6110838e8eef11fc3bb831f0eab1c54aa64747890219dc9e795e32a991d0eaa1848c8e6703248a146a588660bca142c76b2ab909de12294fc84eb110ca7740bb8ebe1f64aa6400386a600d400180bb07f60f346cf914907f6101c1e680c1027a116c1a98133091a231444788c112a622fcac282c3088a55b46958c631276356c66e8947101e20343a3874304761eb43f687dd04e609d4100802f011a086c54d88348267120433b90828177000c05d83cd22ed04be0d881f88177000c20380bb01830cb43b980c122f64762060c47d065a0ad43b993cd2a9a4a048d640bb80060fec20383cd088a561424288bf118245444a980bb01ee55b46958c630eaa3afc7548cdd128e20343cd87ed1d6902ee05d80e50cee12040e68445079a0fecac284851182218c22c957f08b210dc1b595c7017e53dc5d840af82de137c2f040038e6602bc0608353006a000c82f8477068e116c0e5877308760aec097951528ce05b4079412f868e4efc22d813d07121bac14280130465000e06080af0e660d4c01a905f027a06341a9827706621dcc17b81d32b4a111424588c112a646cc8428f0d29f21a9449a884f0266000c0974277ab4a111424588c5109622fc22d81cb08fe46643b9813d195225546ad866103ce511c05f80d101ae0cfc21b8349183607244598c631582354c04680272766041407382772bba41647104277811a569424588c5111e577438e82770f2a1e6c16290e0a0bf04f422d847d1e924eac8b694770c62455c95b861903891f06319863f0af51cce06087330f820d1c122951529fa05b43b9824508ee0cc4a33831f057603ca3e0c0c10e6602bc22287c110c621ac460895d091653e42318d2c8f830cc43e0905e8e6702bc63193350e65463e1f8848ca2ef123446088630e6542f63cf8f8ca03f083cae44bff865a0ad423f877329da56cc38a91ac91bf1dcc07247c187b63e32217c55d21790d2e40791a529ed02be06080af08b204f416c847f0ee6516421787410f8256941a547c18ee611fc33b92b32a990d2e196877323b2039c09e8459088a122c45f88c122a2254c1a587c1101d0d2e3b9832d08fe0734aa6947711bd02be0608773065a11fc8d6820b2b020ad48ec845905ee02bc233846315622ffc53a81cd2a9a551c8bb8715044e0d2c9f582ec956335e418a40af888a122c05788c112a656a2400c2b908750e8e0e49151113a56fc459416782ce4ce2159c4452b3e122a057c65b08b20b0c46083a310c6254ca7b94ef22ce203c05786d105650be603580a285b3036cadd40c199ba03043af82f910020d1ca1882d9240920061a394fd02d208e49af80e719ba1194182952524090be606088012b0a0be4060875f088a19dc24090831a562ac4639918f17012ac6222873319522ec44308863055a071c44e88b311820bfc1cb848485f303043af845905f20d1c23d9431286e57a4ab680f719ba35bc21d8c1b0556505cad342f981820be4400c0f72ada46cc77487891da90be605d80c18182) (ReplayFast.packedGroup 6 0x11f418884a28007568c001403588a64382001c0351b3e0db4a3e957906a6000c321862123660cc4aeb431186220392959c45b2bb905e60bc804307110db699c959706d94a16275920286db4ce401a95af08ee0d1c1a995e50ee6190c8d982452a2a0cc41e1831f07520db43f4842d057a060c94280250dd6556a8d9c0a7256646caaf2d3390005577609e854b2755575e7ca95c1ab8218343038d54ab832cf43018b2eab5f367cad1d5972673114c01a90e1866649da6cfd5a32af200d41a986431b3e0cc499c90e11a354ce601a8d9f06623e34ae093389b3f367c05391b3a3663742ad1c0032af300d4abbc47f08a655c6199849c9bff09946ff556d857603449a8480b858a202a99bc6e10dba0e3a35dc6bb0d661faa786c7150fd539f603c832087530834105831e86db09349f78073064109fe339882082f30e24375823282e705e40b9802684ef0d1c13b40c1808e01241c7409584fe53da01ac035012a0fdcacb4095812a4cdc66e409588ea00d42298e7d104a02540e581df06da10ec7869576812b11d441295a3006a100c99a845324ee101404a956d039a19dc07292d91e1a5394ac281f90f161e1421d800d013e13a41b583a90ba6151c63180c11b9b376c6e682611b9555b666e80f71a563a9c234823b2b5d39f601a80951cfa55c419e828105320a5c146825b2bba1e7c3ca95d706a603dcab68ea71d6a36d47528eb12af23adaaeed5d72aed55c6ab895d78cee1204a245249801603d28d9c0c123662be273ec035080a100c23a95a32bba39f46da8b390112318a73ec095006a101420184752bae39f4ad184532491577605895e501ed4926490818900d6358c33081e306fe492273ed5a31cfa57749928db519ba2ce4695808908d256baaeed5dd24f9579633b94e4abaf114c93b5579805e1b3c10c851123ee249ca5d4e7d873600fc00a80dc8007000c6a24e49aaf2392407e81011cf956de3038d66a8e3198422d9470ab6b218ca355521890205f4a9055958b2e19126bdc441091521d622d81cb0cc23d24485929b10e900d66bd8035104a4cde6a29595240935ee04a8035104a31cc666844f0006579424688c112a64e646704875ab6a548a2a5c6eb266e0e221ebc953273100d643a95fd00060254adb845b03960d4cabb86770902039496c876b0ede575c6bd9081006a57fc330854b07ae1c9c11182a52aca51c405043d7867a0f5c7c655ff806a57fa6bdc1cb08b635ea375c3890dd60e32affc5911a56580459c8d5b07b21dfcaff907cac0316446958b391ab60f643a590d12bff16046a955fd90ea3512afdc4790785092623c8248aa770d1ca9d559da52a56728f7c6730ebe47ba43ad5b708b64e52213c875084d57e61c586e72ba157de2279398859f032c3a582ceab97041416688a12b9557d61569294abe701040a255b7ab6e2ec23d6c13f0f5956de32d95b719ba451caeb55b7ab6e3512af7c2ad059957b6035809eabcf11d4af1c825286957868b8848aabbf397c755927ba4f65776005928cabaf025465455d3a2e2459a3a3c3470e8d57362ab9202ab97097c17e55c788e6455aa85c1252a15570e1fa81a2a52b113c9fe92952a5156fe33a817d03f94efe2369151113a07c41818665277d56ee3ef85930bda056c2df55b986764f8aa7dc27f2a6537e69c682cc9beb031ca7d4de59bea37941358df8ab5f30a45b18bc5089e0ab4ad79532ab6f11d4ad8493b8ed624eaad8c453104a12826dec1031b7956be1d18860a997532c6e88f7b04ce3eaaa55c67723051c1638294aaa1631f7c2c9866b216145ee1cd803f22f55426808839b00de0f2a6cfc3d71b3e3142a28c655088604940ea544784c23dea0b6c16d27dd4aceaf68c5107ea2ca2913c459044e4aca8efc4730941367e1ef83f5164116b633a817b03f90256a23847f01290f1622894ee812b511c23a9597012a511c23a8ccd0902301c075847b1a3610c422c8353078a514410e93bd07121ee42d68b2902a2505c8ef80f71d390f1604a944708ea33342408c0701d611ec68d843108b20f1410e93bd07121ee42d68b2902a20cdc10e8459053e489c6cf8e9c8b5b047404a944708ea33342408c0701d61184219845906a6190c09e95af1a6e35245cf886110ca21ac329845122a223cc4ae81f1102218ac3a085ad0b520bcc28480bf29f50f1604a944708ea333423d8d1b18a208ec1a983c50902301c07586431b9a542475355af823a04f45cf958d88a245d2913c06b244d3686075958c9ad736846b555a989e238b2ad3c347078154961fc9080a88f5494a239596aacb01b4ab2516d88a245b21a5c4510cb60d2aacfc23b1be556160fc807322ad55fe22c814101aa077aa23d44708b249da724cdbb1c92040c76d55799b76369c07f8e06aa871f341c54d9f9b3e01b40c05525812a511ca92553f807e0282a92c459093a3512a69d4d31ad1542e228917527cf21ac9f3550980d6028c00680f0a9f753dc4248104a9eb53d413482631ebd53d66e6825d1b95532ea65826504c6376aa65cf8304de3732a23c339288d4cae035932aa8a3314468d956128660f7c6de83c5811a190c69b425582d253f41e2871504a940768388dff04d24072a23c0951a8950de22c822702820e22a0bc07500f23a729dfc75f103d4ece0368186a6730f845945335a79e511440d52b780de))))) (q (q (q (ReplayFast.packedGroup 6 0x540aab4c0eb2b41385e00a800b01b921b643686828ae315c4ab442bf857e1cfa70ace1509e2385a860d0c109e6432ab59d6b318aa17a462b56b38bfa17c46325679acf2133ab58d69b2d3b389cb4e8e3cad5f1a14b56d20109195aae00e800f01c15aa62ae8e64ad4f04540a245d788b20bb42eb82f0ad4b150c25884c50d89497e229925ead4710dc1a395b2ad43022c0d1553b839a54eab4fc44303ad5a6eb4d910109e6444ab4ec4f11c5d5a6e27f850b21e55a6632586491a75030606092788237165c08d55a782e2569ab4bc5850b0617fc6a645e38dc6178c3ae46e18dba1b841c55695a2a635eab3cc0512cf15a4e2f985ff18395a4622d81410096077aa53c6ad294d407e22d901f071a0e2c1048586ad1f1114a48568d8412082c152568384125a0ab45c0c916855a261a3968788f60f0208dc349023552663549498acb7119c24551b3a3663d8a078c00d001603c2ab9c4592ae510be21790d0989f596c62756859fc63e041328fa8ad07082c14f5681a216447427f8e34acff3d8c1658faca73711649cd567d8dca1332ab4c6e52ad159960208390977759941f883db1775585623d87e32c29474e33491d2aab335e432250759d563e9c07f8e5ea09f413c83a95591cc92cee3058b3aaab303f46eb507581fe04046d2506f80e2010c051486d90da07ba827ceb11c8e040c6da4d9f9d52367c7c942d38cd20b4c0f750338196031c5a6501588ce57c259dc5f30bfe2cea17cc04305f1404e1ba9558a01b0d1c4154df7aaf6472a6f5c6670d0137966f5900d1bee09841368de4a01b37ac13782651bc937de6f38267201937ae6f58df704ba09a46f24df7a0de097c70e4deba06640541318dea9bd3413c6f4826104da37da6f4cde904ce404a827d04f1c7a097c83a567b8ba607e2b3cc4590096013ca95567788ca4362b3ac437085a0e42ac1cf932b06373a6a3c5f30bfe351a35ac6b50b3559ce0b586150bb959c6370935aacdf09747b0566d81922daab35c0eb147559a622d81cb2b934664ae4843aa15f0bec85755e18d6a1aa43e6506d8412083c83655438f72436622295e120b141b636186b12a8540c6a7c84452319409673f82cb2049386e83690d904c2099c81880431c35553e305954eaccf11b4a4b5665977a0f7c5fa5663a87e2f32b30c3db179534d630485ff1a694ee623493b8acbf17fc608554f8bfe2c9aa36c66908ce51b2375c38d0f5e1bacaa7565d917a1a12772c60b100916ee33385ba9d1f3b9470d80fd1d1d31b62278c6caacf0054ab3565b889e308ab2cc6c10d6e1faa627d399189d595e00b800b0295585e0e6964d03f952d68109415253e15da421c45110c6254ca7b94b5017e585a1dec3bd1085595694f937b03bd594e1099038a497492cb1b526d88ae49b2b1ec7c52c79594618983b8a72b115c9ca5641ac3a5904362564f8dce08dab26c1170875592e06a813b03bd0eee1db840e822f0eec08b548788c6521a1ded2d908ae477c240867703f20edc99280e50396045c21d8285066a4b2c1de81deac9339746e780fd1d5149260069248ac8f06b40fc5645801a002c0795643803a005c0785641a4ba0084078563f846248d208bc1172c6f1ed41a853d3868211ac9e9538988924e22a0dc21318a14e2632a938896ab071c0e48b54862f198409d963682c7058c18b454b8806506a1abc405027a4eaca1a84310a9504a60e3812906ae076216cc45d05b1582e091960aac7b1f0c688563b84263ddab1cce5f253e3d8a1b3c34106cd58de06b81e0ac6b10fc2208c80ac6705a40df5631888a203a705ce091c1613ec702562f82fa0f2ab16c7d1200d153631d854cac570ab4223882eac53195c8d8484388ae210aaa0c7592a8120462258810ac4f1024054562588de0ff42505515889254528d0d1a11182588e1f3848cac43087c177561f82563c02a43c3cf290d0d9e22483672bb9587600f801901e1586e00e801701e91a8622a86a0ac330f4c1d256178e820bba9c5c469271556feb0b95bf19e9585e1f383d51a3558561a783c2ac270d041b243298652091423b91acac23148c050560f803a003c06f560d8f96194c09393c28fbb110c3ee518586820f3c8c2560b824e2ecab04d5dd234a4ea2b03c3e5263e4e7ab02c0970551580e104820b05410d9e0958366ac0300fc06f54478cb6511aaffc773063d2296a1688a4a0bf11ec82f449f88de0ff424f47bd8f7a1f1c35355bf87b633b237fc4792b7d0d5e1ad83570dfe0b32094c447025157f645488a4a8730ff4a1c5515a34223048bac3e7091120ce2289174862f0d34a8a4285862e0a121aac3fd015104a6430886711662264212835505990486090812910650c1641288de86030c142108300abcb1d042bb5447a88e46428bac86312a645d41af9166a90f2424a438484abbb112432a812b03a94f6632d812b27b1575e2318488a347114432d886312a6468aad7c041028554e62359538ab471f14a7d55978f8653ea8d1d4f72346203aabcd445279e20829e9c15b0cd60e949e981eea9d30ccc238849ea30b12148c2836486cf46dc1b3544792b620ec9cf5339801e005c04f51b3a88e3eaa771c049008e0e2270cc0e31ce5367e0808dce9ae3434c3f690ce8c873a3470c80fd1dc50b4622082d084ef101c13b462186460c7c03a8d7086db00fca744311a64a) (ReplayFast.packedGroup 6 0x1a34502868b0d221912502c4b3206a46942db468d896a12dc34689cf8d261912419c6d709663f4c55584ef0af63fb236bc9cf096612c47e28fb71b0213d48e38fba86bf0d2c27584b309623efc8d2835f1f6e3ef427f84fb1ba63eec50286851226254c8b386d703721fec7d146d78036004c050435f86963efc8d284eb00364e8c27984ef09e23f8c6ed94891f561b5c05f94f725fe218c4358efd12262574342916706be252a36bc34b274613c47df91a509d63f5c2778fe309e6376ca448fab1fea006c0098e69006e52e497f904b01423bf479e818d021e1b5c489868514091b5eb7d8833239a254cb7d91670dae130aa5cc55d0f263fbaa44c01b002652229d1c34b1f7e469427584b30036004c7e5850b0a0e37547e493a31f4a52260dc80a0a7471abc36087cd09663efc8d28fcb0ff63f3a8d2d1a51fc24e163ce8fa0a34b1e643cd8f92a06b14042768fc89f7f0d2c7df8aab09661e6c81a84ed1f2140d62588f8e9f7f12cc2588fbf1f6e13dc7de4fbf89da140c7e54aab896612c47e284ed1fa52a9e55384b309622aaa6c3c50b2b512aae5558e2309ea3892555c50109de38b2553c5092ddd27ae8d280cc8cc727741e24207840a081c4174541865a40d21a5c663140a0d2c2a0857badea361c8e38fe08a8315ec00981d300422a542a080df06962a9c064858f1cc915ee36086af0f9a15ecb7987c31fd1262e23e81f88cc70d2c54a865b131627ac3318a950962244c431895329ee52e405f87410b1615da4f5c57b13d6244c431895329ee1574a5c49eb86962a5432d898b8d0a1a0c33286690cce12cc25b89f1157a182c4c5466386962a5432d86630af6244cb7d8aa693bb03249c2457b869612c47dc857b0696273c5028a950cb612cc25b94f710c6244c34186650cd2199c4f88abd2d7a262eb3989908cc71a0c332898a8af702fcb78879301922a542c5834b139e28142bd81d30cc5262e25984b70d0a1a0c9d1860b0cd22aac4c5967313d515ee25a84b10af627744ad88bd0d0a17fc55349dd88a24e6455349cf939e5bc4258868d0d2636048c149cf89623ee22a0c589139d0d2e54a834b13ba15042588fbf15963f146c091c78d221a2c8c14fbf8d5e1b043e68fbea2fb219447985a69f7f12c43e18fc093bb15042f3865b13ba471c489917d0c2a2adca85899093bb3efc48989dd156d3efe2bf8fbea8ff114c251434b86962ada7dfc953297212c443194f7017e1d042bb8aa086970d2c54a96fb122627767df85412a16277430a899093bb15042f3865b13ba45f6b8086809f7f15042bf8617139e542c4c545418a8215fc34f88230a831504502cacb13bb58244a549cf8cba51fa4a5c00314c919ee2ad8fbe8a8315fc25885412dfe244c4318953238e53dc8b394b9017e1d042bb87c3154d15062bf84b1096614fc38c8541096e1994334867b2e0252242ed814f0fb21cac3f4894b2ce606b44e7917d13b9252e03f899112960fd41f08a049297068c42f894b10095c063338abcadff196c34085ff156d471e228886312a6471ca7b56fd8b062a821a5c5590aae0d2ab7dc86312a656342d19166adf31ee408e9548adef19bc8c156f58d2a366c344868f230551fe25a84b128fe15d43a080bf06955bce2ce859f2a915bc62588fc4addf12cc258850f09fa43c292ed25d01e957362d184c2875b1e3c17743a7875a0e9a985c06f2615221e8ae9237110e090279bc457280512fe36984be8b6f57347f18fd509ee3f222d9c5b31e6e16dc7e845b38b6a16cc7a04ef7adde3bdc2ce8f00addf16842cf8fc0ab9b57347eb84fb1f8d573628684f51f954b2627692c92b995bb6228918d2971533e03694ceadd7099c02d932cadd30bdc76156e78a4641bab72c063268912fe01b84beadc701740168199011d5b8699c8148a3af01348eb470184c61c02121c88b04855b7e02c8195252d4b5e0188ec8a58b1b3428592d6a4b74b1492d56dd80920b8493c54a580a2529225fc55d097d4a5e2859296a6d717449b5427d80de010c13e80a2adb71634071878b0f0e3a22b6cc86b07895b5e34785c4adab115c0ef44d986de4d5a000c4ed0aae1b4c26c8001097d1d3639882cb0e994cb637c932cada7373413682671ebd5b46233866924215b3e1ed95d6ad9b0494ac691c32a095b2e338847303f14be6036804125f15b26b6496cb1c65407680e826304ba37c2b65d0f90a12445ab64d6c91c7e13cc88256c989de13f471556c780d6028292dc70324b55b167b18f7b04be3742b61c03d04355b061658ddcad7f45948a055058bd2541234bce0309de381231cc6390d2d5af63058684ad77054423582d2aa57116410e952aabcb02fcaf25405928a41622aac5ff0f86195c2c98667280a244448988f112a616944068809083a155445c56b988fa19dc99281f902c2551ab5bc48924021a124a4c47f103523fe47f8948ab771c242705175887e45d2abec6670be61a029f8d3a90f964fc2aabc66b2b75537e2009556a537072c94d540b88d655f20b1c40102c51eb620387aca3bf115c8ef4775857a1dd2813c64d204d4d3e01c94de9aa300e46a8531f84ce4d3a8d5c4472815403e033900ea15f12a48d5506388864c7a76ecedd215e418ab5ac44f1019599e2ff8b50a63f4c7c0eb411b826e046a4e0c7c3138156860759666a34b46949fd550388ce)) (q (ReplayFast.packedGroup 6 0x207a73acf8920020bec75e4e2588e64f0270ec7c32d692b2e88e8f76957b56d44894ab79cc63d9c1658fcc9543401c54ac79f1f392a3e2f99474950711c4ab84a7588ae1d92535c4f70a22388a52bc6530b26049c9f8457b867249ba11bce7504c23a52009c0130af608da520c5831fc128e62ac85571cd528ce5198a3922721fc48734a398fda1fec8774a33a1da44ec3fa9136944f11942454a119f725aa47ec49f18486238241cc83903e1127622b849c93771114905499baa06454ca4849918bea482a48bc64f08865b4240dc64d088a5b42360c4ff1c49009647589168027193401286c114ae19cc00946c18d822a82009c013157a206cabe46c18c9a004c3608ab7088a53e44ad895d117a2324abe96cf157a51f453546c1802627c422286c09037244c4a994f9156d1b0600985832da11abe15a84b388fe38521afd20109110bf6326957c804b0d7c4dd401ba73a244a009c6c1004a12cc54189f114661abc009801b067208cc50883330672290451380eb08da0ab4910899b015a2a84439808d11422a5417e858b0043097c7b4401b8042006c079881b22b6290240dc82508ea1dcca768e1506424a0425bc42d27c512ce54184810cee008441288df29c9060619694e4804b009419d8a82804b1b04541882506aa2094b13801b096e1dcc01080f5004a4c940c08a330c9a12cc4c844b7904a11d4a83881b0ce65962259c4b3096e179c7138b3a946719a44f849918cfe24448a889f11322486c4cd846d14711b065198a83104a0d4c35786c10f9e29963e2900694af072c3309182948f0edc0544a3394662a0c52b8475104a114c53583f7094128ce1af8a332dfa26ec32681cb0cc252ac8c189f10ce62af42fa96ba94675bf44c88a571e9226ea50bc4750875272e8a89568933707c40758a409297115c93b434babba4f2c2d44237929608dc547834b0d7a194c56546b78d6e430470e46bd87ce1f1422291b12786257420f955286a31f2c780423786be272c22b8003148e49dc532835f1396115c0e586bd0d5e009400d80130d82008419983390936124419d82c1146608dc50b821308760d449b4899b013e02246e54a47800629943578013148e0ce419d8a33046e469c50b4a47800629941af89cb08ae12742378a4707aa29d2814cef71df53cb6afe83629c2b1dcc191434b8696266c565812712952b3e8b89490953b100c05449fb890251da35bce1509fe142c85d44b59f4a374427f8faa896313cc6ed434b86961abc36084b50372252c1a98f2d08021adc54e8acb0fa61f2425984b11bbe27ec7e746b794ea0d4c35b86af0d82185456787eb15961f4c3ef87c920093cb608e834b096a252c1a981b90d6e1abc00d80130d82285c11a8acb0fa61f240958f732542364c7ce89cb0426097c5198f8708ba466a25ac94b096a2a3c1f38a4786a61abc36087cf0f8a3ec24fdc4f31f8112d608e86af002627ec1ff84b508a60d1c8a6838906720cec11944b593f60ffc35780130d8229943e787c5096a0ce419d8a33046e1a3450b49fb8d5e1b040018a650f9e1f1425a8a6514ea1adc357801b00260ccc19c833b148e47845198237142e084c11d9018896b12d497a468d87d6594a25ac6af00261b04202840914ca1f3c50b82350f8a40a410993af14650d2e08e834b096a115c0f186610042004cb6a93ad01c112d65478f2d13f62b2c22294f912ba2324a4883e709690d2e346834b139544be24094e4a20711149ed4f5b889646349d44f2d823a1abc3608f2d1eb62a3c20287cf22062b2a796c4b3096e1a3454e912f023a1abc360963315961f347964f5b879a047456584b3096e1a3454e912f159e1abc36087c329f21f344ab88371e5a17b49fb8169222a16e47ad512f8cea59ca881c3ff2a323cb653a86b70d8212c456787eb0bda1f7c8978f2d0b46440a8d2c391036e0e2a88ecde304be3e2a885c78b01c94406a7a96c4a1fb244c87dc953275112d625a894aa1e703d499250a18b1e4a0a81ac32b237112d6411869f0b1e12d27dfc5b31e7538d633685dc9c4f19cc2ee49c1880a497a346c68d1f7e13d471a8e27234a2702713c68d1f7e13ec71a8e2709621e647de4fbf896238d42598fb69c6b1a3427785070a0212cc8d28fca9c4f1a3425984b11fa613bc7e24d8b8ce22aae32f869a938312cc25889c121ea143487849c189f613d487e468d8d1a12c45558e271c6a270414d8d8a9c6b3efc555868d1c6a0a6c8594fbf8f3238d67df8e350f3e42aa7dfce2709e212c47dd4e35a25a389c27884b12209389e2598fc8955712cc5558fc89b1742842769090955713ac35b86af0e5a12c47f184f11f7527064e090fb09e244724e0c4f709da440236bd09109e6426a346c4b109661b5c346886d0f325b22436d69b09fa144c28490f48daf1a3436b8799138212cc258886d154f13bc27d8e28940b114c9f1468d954e1a324e0c4b309625a72436ce231067141c71846d7896612c4b6446919f763f242798dd88d1b12cc258868d1c4e38bc2768e348d1b12cc258868d09f21414879468d896612c487d84f322151a2e334846b10d915ee1af86af0d82208c2bd865f1382558a2bdc35f0af65bda25ac4b5152915ee0e586af0d8227043e68d92896b12cc25884b486bf12cc258834b06be12d636b84b51b163614276857a896b20cc36b84b5096e) (ReplayFast.packedGroup 6 0x3de47b08f971e6725b404582689d73375c3cb8dce9363004400c80a1013e0f3439596030f2e1e547f0453b879a02fc00880190412039c07f80fd13621d0475c80a1013e1cac29d96030f2e3da275ccdcf141b1e5c82749b18022006410489b1013e5b046e549b18022006410489b105963d846e58f6901420a6c29c92f29363004400c8ddd1f323f64050829b0a723fbc3ff8fe483df032c010842903de03fc07e89c30416004400c820913623d847af8dcb1ed20a6c05087970f163db42758f6f24be3dc24d8c2cb1361270e05f969d29e228324d8c20b00220064104853b01425a0c91a82a48a77082c275872b2c0614ec7c28fef1fb21b3c8e6878b1fed14ee3cb877f1efe3f5c9108fda83df11e423b961d08de082c008801904123a9475382cb1d6e3aa419e91250f2e1dfcb468eb51d623ae405086cf11b65374756851d1d5d07b61e6820b0a7626c4b4480212d3a031c105820f29fa2674104814f02e2270c33581ef0712069c4de9683054a3ccc165923501fa07b443888fd224a0f0c3ec93f4a24b11dcb0e87911d6d07be0638453135a119cb4a81ee9363008429d969d018e08244d29125013a26c4b5481a702e206bc4e185f71ed60d6c77d56a9879a52ce105820f2d0d4496010853b2d3a082410583cd054a5a0c10794fd1e660b2c89292358f223772892c1030f221e743cd91249e670064104801f296514ee1e6853b017e4eac1e6820b041e53f406580190412007c7999235215e52ce6e580fd01e63a9291aca510f962a8a857c20b041e19849b181e5034e10a41e04f3386ba18de3e18a588a7702fc9d586b10d861f5435f820b041e08247b982cb1ff23e743ae866126c61e5c0f28fdd0852040c1e081a71bbd008629d8020892b11bc22b919880430e547998a25004218dc31e84948c6f096c10580110032083c10490ae80432894b5c80cb04b602fc1058209092a0fec1ff833d08ee18dcb62810300421e743cb96d31fde0b2c7b64021841608240108f7e8c6f096c008820d0032083c05181b303725aa42c59235087652cc31b56a98d620044361820914a2084c3ea8aa309aa3bdc7b55235a6c6117a24ac0cb04b6004400c809f2d5248d423784952d9202246b49198ad9302fcb4d91bf130d5b1610582091b9a372c3c896c0ad7b11bc957c495233148d612d8414a15f5b14a7e809e9e673e34032c20b1ef208247b0820b246a096c008801904be373c80892af0146027c2948f4b1e663e5427581b31f223e3c03285b51de61b6c857453b84b6082c0088019041e08241e694f5013e53f412d80110032082410594f5014602fc00f96bd04b6004400c8209041653d4051801f04ba09ac7c1853b1efe03fc0798ea6acdf082c104966f1ef15af67af82651eda14ec7b480f326955ae612d80bf0416004400c8209003e46ccb6280a30a7603cc83a56a9ad72096c0088019013e5aa46f156b9817e082c104807f011253d4b6283fb2d3625bc22d81e5019619844c356a9841608246e7879b1b995a764fe80c71341564600f8019002208349f680dd0416082472f8e591cb60fe41fd809f1b4a097c4fe959113415a6e4b280c712dd58661a0961886cf0f3c1b356738ee62082904c2452411388e5538e2287530c8c1d493eaace3005400580dea16317b48585669a96e07ba9f7c34727dd59661a383fb0719594e32c80c920c558ce32988b4ac4f3ecc7d487f31f5557f6233928f2ad157260a985f505a544be33b912ea29f1d2c9eb46dd8dba472a197c471065e453a426c84d021157162fa8680ab6b199ca5f55a98fca1f8436253b3a766003c82553d7888a4f5c245558f8cde209c23a881caae70474431958c90bb069442e8488aae319cc40c556387e611144cd542f8cbe50ba1a5c65502560d2aaadc3b32ac11c1e38387b50d89004e05880470025554eac7946a9e9f10547c644c180721c7c2608927024e3d3aaa3c18f24dd54c603b91ec90933f7c75e81011bc1075e082884903ad54362bb92911ed152fe3248680a97307c4004d58d001253daa55c445273245c489e47118e220c3c1d38252a9171b34379855d1ea9456680687ea8027004c8ac548980265ae280fc013203d520e0099572a7e3004cae453ed802659a22c3c0130b0d05ce009817282cf004c0b34875802621d29f5c0132a8d4f8600995c484af004c12b4439802610e29edc0132ab54f2e00993eca787004ca8653ad80264faa3b6c0130ed94e8e0099530a73b004ca4152638026522a92ac01324c53d4e00992548d8b004c36240278026009a149c2932ce109a637c805b04d200bc9ce82411ea60f840474f538d9e3d4c420539d80b61b3c134802f110a22248fb83c904320fb404742e785ce49e2999d1eb0d66154213cc27926654cb614796e6836306c429594ad0c3e15a42b185c8a5eb4bd46ea84ef1ba54bd628484fd1f6d4ac60338f0aa543194c9f85281808a133a937c02f00b2023a92fc6c92399488636791cc85171c2c14592b6a4030c34a5f51cd85f6018499651c7808201b40d380a0a2cb119c221864f22ca075a13fc47504fd46e621b842d071130de79a8dd1031e3bd2578cc3715e60f9c5784c3787da0fcc61b51a7801e4ac28c6c13d27c1460e1fd9040a2a716e47e4511d88865b3a4ddc64d137543be21f83e509114306222929c9f9b19bc40c4e9588f6))) (q (q (ReplayFast.packedGroup 6 0x4d740fc847d01e90d6e22e80e0863b5b4c6e68f8304be3db20edc20b04123ddc7c58261270a3fd2043d3a922e243ba032c125024e2692010c20b002200641078209003e0084032808703b61ee418e847b07820d6c80f838f01ba069c72f80a10e561fec734435b94a61f140ed4359941a28fa18ec0870416083cb43820900ca082c04382a503b6096c0108019072a0c7472c8e5b1cbe369436c835d005e086443c887f22ba0f2496d87011cc639c4292930f1cce13aca4e431d810e076c3dc80110032007c06e901f02b90a7e008801f01ba3d1407041db83b6085635886c30f99076e00f8011010e00640108e6f01ba407c14f8fb1042a076c23b961d1d760c741f3966b13bd0c764ea80eb1469076e10a801f0022006480f829f04123dcc7d88d930416083410783c10876053c0ed8f0106b6286c52589d508ce35ec86c88bf0c4a4d1a10ac01f0022006480f829f04123dcc7d88d9304160834107847929fa10ec0ed8f0106b6292c1f98976810f019412d80210d62082c008820d0d86083c00f839507f2100404380dd039608543e78f87063a51f423c843b03b63c047ce8299052e3fc46ef86f900b6090444483c90afa3fa41ac92c70c390d6619889b0863b019435886c307f21f3c10a801f00320d6423b80f3041a082c198831c86b3587475d8f9d052e377c0808aa11fb9085603283f902bb1f1431b40878d621b0c3e78e6f033a1f140ae80871cba0a5c6d2419d8f8a25da0aec20b1cb6082472c825b1cba0a6414b8e691b4a1b3c37c805b2aa101965128021041a083c0ae819d1ada0194503846f0876114c10a4065804201940ce8e5f02ba082c10784831cba0cf423b83c306b22684a99865b10c6244c3f48a132afa39cc4118a1486b3082472c86b10022083400c86c3003e4fb4500835d0faa39ba0cec15d00ca1ae4358820b0022083400c86c3041e082400f80dd03960d647b18f8d053e0cf423b825707864fb40ed8a011dea0d840ce43598022007c06e81cb02ba019435c86b1041a0064361820f04120a7c50383591ec214ec415849508ee095c9f681db14020d6c779482b8022083400c801f08f205a49f6896d07ca280229dc20b041e0f049438479092b27fcb0e915b13990d66008801f01ba0a7c503833d03960d6422d83e714010d6623b919882bb01940108011003e031406e81cb06b212540ae4359acde3e320aec011003e03841058019041e082419e8477250e0f0c0ae8f6329ea0e6c05194fd02e2162c07980e882bb004400f80dd01c21984358820b003208240ae94f504ba09ac1cd81af1f0645bc7c0879b25161ff4803415d841608248d9879b1f69031610582091cb2396c12e8e5e80cb00841058011003208241ca815d1cb2396c062806504c2097c7348da50a523d2c3ce87911cc6398473292c91cd5031606289ff08ee00841e6835907ee564450343598042057410aca010d621b0c3e787c51cdd057606283cd00421ac41058011041a1b0c104801f01ba0a7c1ac842903b6116c0ae8a0713fe280429d82150f9e1f147c38f9d254612343cf87890f3623147ee83271fe2212c07381050a225baa29dca010d621b0c10487cf0f8a3dca0aec011003e03741ac845b03b61ac400c86c304120e54032853b1de205746e5892103723dac3e78f730b421f1452c415d8412082c7af826702ba3db229dc011003e037414f835908b6084c52583cd091a23044a994f914b10d66008801f01ba0a7c0e586b90d621b0c10783950a7601941ac833c8a77072c06286b90d621b0c10789ff06b311dc12b429f83961252062c02100220834107801f05ee031406e81cb053e11bc22b843a853f004400f802105ee031406e81cb055a0f34106820f072a0cf40328d77140e11042329511117e22cc41582091ec2076c22d8ef306b22802062cd6d1cba5af419e40218412008451280cb053e0314b4e89c313fe115c22d833d140e28044c3846522e5031614f8a3f018a0a7c51280c7019608244d89325136a14ec506c0eb13d914ee05f853b1d520a5c50649b5a64a11ec05f820b0032008c10783c307823aac3f480fd01d6060c6e8899d215e279a4d8c019003e03d23b4cd791afa538414b8d68853f11dc105820d2bfe0cc414f453b9d4a0b2c75b429f8042283a0f7d015091907b60758eaa833b4a2c7d840c5944a0f3401080bf041600441068023041e082406580c703da07bc1e183c1018a1da44d8819d059610ec14f858b1ed215dc0818dcb0a760514299969b18123bc20cec0bf00220834011820f08760a7c2c58fd90aee040c6ee853b028a14ccb4d8eff033a3f924d8c209136202fc008801901424c3c55b89b5059637740818fd90f3a29424dac2091b96040c7b4879d2d1a26d47b64a51ad1a3fbc4dac4ff141126c67cc898785963d823b4cd730596363a29dc011004619848b5429f936a261c22d845714a20f9453d40c5804207b429d829f0022006404f80a1079a1afc35c86b10d86082400f872b2c060cc43bf87950ed2031492e8ea48ed3006400f80f51d69031627580c50d9e3ae449391f704321da4914835313613ae638f86f3200526c6358801100461b0c0a487d51e010a7e01081ed053e040c2bf80bf2b061e546f1429f879a02fc105820913623ae414f95831efe3da43c8968d1e663f5a14fc3cd041608243cb878f053e) (ReplayFast.packedGroup 6 0x80c0038f89026225347a0818f24263782002d32726f640141bd87fb1f6500062ab87310de6140c36684a90ec200047649203097a2364002803b1eea1efc781932720091d8639888cd12661d827fbd17920023ecc141826b1eea010ca738ffb0a7e14cc29c8fc31fbe155c3fd9005264e410c1c183711e0605e401d82c31d9247146c3453f8ffe3faa1bccfeb1b2e1ffc3fc90091f6640142528f7504c23e2429f905706f21f4229fc7190f3e14fa7f7c79f20113f6e14b8fd98ffe3eca7c2c0131e053cc600591ec8acb02d42b28f309f070cb48cb49458c9a1f144a291b09ee319142e286890c351d362ad86d5042e55d43a64f6d8886482a528c43f14a1251e2348946947711ac51d4f3380765732553c4fd154d3bfe13796de9b0f1b241d849a98a06361a394c72913511c1e10787069cdb0104a674e6988fe59ca55cc28726152a8e27b96e495371b6cb614439886610e2536c7532aa9148e29192ee825311340944a5d807e54221d1c4690745296604d93c288331064a754a5188c64612516d67d2cf1286e21896a293cf10fca4349d5889e54a24d4c4072ba9265e33995a9103925de2338d7a92e70ad4aa0435f86be1a024b7c20d041e285a4b4d1931f11245e22184670cd2245c24580ff2be103ee105820d01f5258e10582091cb2396c7238e691cda0bec13089fe92b30f3424641ff83fe1232418c9a9018e28723eac44929dd1cce2cd937c8d231ccc13a43c38c262a6a1a2c4911d550b1e0d681b90bbd0856228864d2d7e0d8486c415788a2122c46388bd145a541451440fb88fe57fa032c033136e110c0ae806514c229643278ab712b6257445e88c92afa284cb678a5d0cd2292450d89d480cb008c008814b006626dc0329609158d01960ae86b10d861f54b0f83e70c9e110c8c88acf14a2256c4f98463117a29b4abe8a1b158500ce008802302ae0514019806502ba1ac436187cd1e0100ce4db865b02ae00cc07d8831079a1ac436187cd004600440a28f550c22134c2f3821520621f0c23394050fb21a4210ac65b058e163410a96ed2bca418a10ac46708c63db4a3e8a6c81f7055c01989b7042a03ec1e1820b041e256477f83450412258c50e89eb1d6e29a24b1c44308c6575c7998a5092b325644b0c3f307b625ea4acc20b041e3bfc1a2c429068920c6358801100461b0c10481452b250f0e0ab8f71136d03ee0ab89b71ee2085407d89b6868b1fa41e14215936e00cc0ab834508c20854336882310391a460ab89b71d723db21a2c3cd0886122452888c10f72218c4a9958d023a3dc47aa93971d6e0b1e55189eb145108560ab80330cda120c0088023041e08243f48823081e104c10a8145072210a440f869f0416004400c82090b1e02843c5949282af00cc0ab89b7058e0fec1a283cd08861ac436187cd0d22196c24488c110c6075408e8f5510d228a2348c9b70066055c16383cd07f640c41a2c46128ee2802163c3cd02ba110c1638a5108c2119ca3b89f2858f110c528960908c2119ca3b89d482af055c019820f104650c47da81ff87ce0f6c5244157841600cc83684292b4e51dc50089b70412047e32d844309163ccc86c4033806626dc41181571cd6047c0ff89ed147e530455c41ff88864a3a0ceca3d01d6279a0acc66b2bf9055e35c86c3274a1fac96c411f88ce118c23289d3274a28da07dc4591dfd00ce4db865b00661a4408f80fb07ce25dc22c896f1cd6451c4b940fb936e03ec019411f936e00cc1f980fb89021ae4361882325b21fac96683b71f6900ce33788231cd6055c1f981570cb6110c0e386b9041607fc00c86c3041e082400f9447033a05644b189d308ca294424490632dda1ee43dd88bf1182218cac6811d0066047c1c88f550852274440e82c70596030c8ea80fb0fd622cc826933f10620e541a241598886266c55c4157804600640c1844303fe25844cb896908ce19ac4ac819d292240c4b348353117e23040ab815922a2218ca5c4959879a0f6ca59897a833b196c2218f8312ba20344ac819d08ce266cb038a5c9f07110c464886b292256344b4812313a93dc60ae80652a913db64f9950b12d13d56107820926093d161fc92089e671ee44609573071d3bfe107820907165be41c44ef38cba499a75cc82325b13ade3378d929cd719bca314ddd919212326e6c6530f8617b4a024acf8c9a11141f38acf2361364e41195129b1f4704abe4d7d90463e826bbc6110d3d261e4c38e5c9ae70b144594087810e107cb064c098682583255bc64d20b1294e3348a1294a3574c2444a4f8bf61f7c4014691839a1a4251dc15b2161286e23c820b041e05f4a6a4a138bfe52fa506c95328812806233846313b1270e008820d0032007c8188461083e4fb4b0689d4937b19a430589b58c9a1a024d8c601297d269640193c90919260e32690d88d2312048cc453b823a0f34106846b02a2068442c915103d603ac51d847f25d90196032869113250196032853b14b125b60758ede92cb19a4ab449598f8a2752415c5031ea91c066bc843a8db31f14530469192ee04ac4b2463792fe292c358801100461b0c3ea814906a22a1229dc1231379108610580190046083c0c195fb030d0b464ac895d113223241688421090d1496008802302921ac436187d51306293c54b8351824e0d4224ad2f50d210f063388019003e)) (q (ReplayFast.packedGroup 6 0x172c27342c5805a013c9ee8ffb105a02946f0805b0df200e46cb8af504f208fc2b685630ad204547388f71042e3f4443c888702223d0213ccfdf000e21220d8c0a51bc200b400b81b11fa201dc424823f809e481c416814506ee15b42b481e48363005c02d86f9005e00e4016902b200a1b2c27f8af510fa3f7c0d88ebd00e63d0444388792686481a0d8cf9f22d21e2c80040a5805a06cc0534039805a096c0528fb300723dd413682611bc22ae47c440398dda475a016c74d1fe600e47d981b1005a029613580c2805b00e47d9874d1fe60dc40d880a51fa200e47d9802d0e9a3fcc78192411bc248b427f96e310f63dd20d8c0a51fa200e47d9802d0e9a3fcc78184eb0a663784137805d2dc620fc91b934482bf1e2480040a5805a146405280c3a45a3dd2055d36b1e81029601680391f661d347f980a506fa3782052c0a500723ecc3a68ff301563e2429f8268815700b428c92be814b00e47d9802d1f3e1d347f98f031b2e1bdc37c86f31fa23e24800851904f249348f39179061e3dd47a085b11bc2473c9148059031e043c1ca815e80733e7c3a68ff30072014637b88571fa100e60168f9f1b2e02ac7c48281014a378401c8f7500a21bb482a901b00ea145c7384039805a02ac7c48f9f050202946f0874d1fe61b3c13680c31ce208fc9159001036200e428c852b1fa23f7c02e8f0a83631d347f9802d1f3e0a040528de104da3c0c0d8851110aa3f7c8fb856d269e52b480240399f3e02ac7c48281005a02946f0823f245640043a68ff304da030c73883191ff61cc43678f0300720804505934d124e47dc48f934f04321eac80283530dd21f4a11fc74d1fe609b4781802d00ea01f403c8ebd1fa23d0427f81012a8e3f7c420852b23ee458416240a5808a14cc0dc80a481873e7c0558f89050200b478180c3200a49046f0823f0b9a551c07e8f411d7a505c900423f9f3e1d347f98f030362144442a8fdf23ee15f2061cf9f01563e24140802d0e9a3fcc781934f10f2214c06181b1075e37820d8c4eb050213fc7e8932125f6479c9748f4081873c0c9a7887f079202ac7c48f9f01863784aa3935520123d040c6849b262902ae3a68ff31e0602ac7ba82610186378402d84d5001a002c0258e71036240149a7887922ba08fc07e82f701ea3af20d8c4d5009639c40558f750e9a3fcc13087bf018637840168f031b2e173408195471fbe06c47a045cd8e9a3fcc367892a89ab02ac7ba87bf0186378401684d51ce2237480286e909a614ac2e648dd8e9a3fcc13086cf11ba3c0a26ac0ab1eea1d347f982610f7e030c6f086cf1e06135480288dd9eca4d3a26ac74d1fe61ba426a856d1fbe21f600381011d79030e01680c31f3d1efe0558f75005a3e7c29f8de1052e0eba29fc4eb0e9a3fcc1308239005a016c27f85111fa23f7c29f800d0016012ca4d8e710afa21e48ae823f05ee03d473a457d805a085ca548ffa8a7f368c7fd853f059639c42b692fc8a7f368c7fd874d1fe60984781803904723e7c042887910fa4574497823f0f16400473a8d870f7e154c35484d0815702ac275922c8a2f03f475e43af89d604b60dc80a681573e7c016874d1fe602ac133812c81573e7c02886ed051a08cc6cb823520a2124480d8e7124624014016874d1fe63c0c055812d9bc2030e29992d281571b2c055892b26a902ae0c6818f08260ebc7a0402d9f3e1d347f98feb0a7e3ecc096874d1fe63e7c0618fd10a7e3ecc42b8feb01563784781802d1b2a1b3c13685171f12016c2be8d51108220fc0a791f722ba06f410c824106a60e54207849b2011145e3a68ff3015637841368f9f01863f4429f8fb31e063fac0cd851326420a040de8af520a6145c186884890af1be43798f89200201f4427c281245514fe3a6853f1fe5030e7f5874d1fe63f643a68ff31e063fac0558de11f3e030c096cf7500a248c448240c3879a017437b84d70336144c0168d950d9e09b40478841107e40248fb92370936086426d888306a616cc6a88f8905020ecc20640ab9fd63e7c3a68ff31e0601144a68f750d9e400c4af8fd10dee1ffc7d99009052e410c24d88d911ba238442791f710ae222c0558f41035a4c542098f89072a098496d40ab807208040878067032616d4988900f072a02ac2068353043604b416180c303a6037473850438e9a3fcc37b8045110640447a0495f92be3faa80ad2bf1f11257e3a68ff31f3e011428e895ea00701147cf874d1fe613ac27d8fd112bf01c47ed80a2929b1d347f98feb1fb21294482c7f920091efe28b83928ec34afc7e8474d9f3e1e6c80445cd82063f7a164d27d1ce10b169a79004840701ac14d8f4a800f3e7c1018e7100960b146f0806b000e13ac28680a31fd60a5c92083711f65001e0358f9f0096098437c86cf0e3e249c49291f722ba257c7e8851d0146028414b8fb32452411400342c5840639c47cf80b10b9a3fec13086cf01ce3654017851129765bac493892505ee47dc8ae808504320b24162931f29ba3f4403b927c8407080c0818de08407080c1308fd100d21b3c78590011f3e1e24804437da4820dc63fd90048407011413094af0a3a40043a693dd1ff5001e78181a71e81001612d80051e06001c802837d27020e0c1b88fb302f204c61378de0800f00ec37986cd09521f0c3dd87f90f8a1fec4828feb1f66) (q (ReplayFast.packedGroup 6 0x9ac7cf8fb306f2149c29c81b91fa23f7c4908e7123a203fc4668ebd246e0c349a2955b00ce3d02031c001040500163a68ff304ce09846f081b71ee900067cf825b010a001c7e1874d1fe61b340008f8904ce09841328de11eea3ecc1bc8043094a06e42938539123640147e88fdf1d7a155c55180ff11b239c48e482e1253e3ccc1bd8f028003096c04280071f861d347f980051eea09b46f0837922f2149c29c90011fa200047ef4005810a04c412d80071f861d347f986cd1b2e018c91590010e6241540248e71097e157446688d111a6235491b892f10a20ec4161800504f23f42098c74d1fe63ecc7fb813080c7096c3a68ff3000e3f0c6cb8015001601d4037807d1d7a37847e8826f1f660b7c11982e105aa39c43888063097d08ce16f822f04660dac35486ab0616094c16083a682bf1b9c17194c904620034005837506d6466c18586b305820e9c128412d800e3f0c3a68ff30d9a09a4b6e82e7252e3dd402384c11e0502160428fef1f3d02963a68ff30df24052042c0851bc2001c7e1874d1fe600c405291c929423f7c2ac8e711d923fec0af8553258a040475e812d1eea5b747cf412da3ee001c7e1874d1fe61b3410c87c9025a40120afc74d1fe6096c13694cd1ee902960428de10e9a3fcc6cb888511b23e7c0af825b04de099c1368fb31f123dd495f8fd104f240040528243002a002c9e782df0e7a0e9a13ccd9726023af4186807526524152134c05b00b23e249908f4082bf057c80442438e9a3fcc17b830f1d863e22028c74d00a23fca0afcf9f124e001c7e1874d1fe61b3438f86f302bd08fe34a9008825b47248fb92032466154c16185e2810b3e7c0038fc30e9a3fcc0428f8922f24004096836d1ce200dca4582399ff606c63ca9008825b1d347f9825b04723dd41358fb3036204b47f541b1810a3e243a68ff304723dd41358fb315723c0c7cf81b11fa21bdc0038fc31196233491b88831e8206b483f4239810a09f47c441b1a02a02160428f750e9a3fcc0d882651f6612948028f9f25a60b12101cffb036f539c7cf41b1810a3dd40d88fd120de0a3c7cf41b1800e3f0c3a68ff30df21b3438f8925246e01a49a240858e9a3fcc37c80071f8609849a4874d1fe609840038fc3007a47dc04291c9294206c43a58ffa83633e7c3a68ff304c21be40038fc30d9a1dfc3cb90011fbe236c8e68e711e0e3af2061c1af2765018e7639000807313ccb71402da2f24002003c0c31bc2001c7f9802d25c63e22016c02d000e3fcc9278feb0186378429a81b11fa208e4034870300724be47a085b31f3e080c3c28e75014e06cc26e8fb311c20e641214039800e3fcc0618de105363e7a003c0c31bc200b411f8e6d0072001c7c440398362030c6f080390a663fac2d98f4104d22384445823f036e3dd42758fd1005a0984378925b0ff23ecc1ca900503660dfc208400783623f440038ebd00c606dc7ba80c31bc200e42978fdf1f3e1b3c016804f1ea245e40d990011fee3c2a003c1b71eea06c47e880c31bc200e42978fdf1f3e08fc367802d009e01ac0038f89013e39b48bc81b31e8240047fb92b084d308fc0618de1007214cc7f584eb03623f4437b802d110639b47a0423f8186378401c85331fd63f6c7cf41b78072030c6f0802d036e4014a718325070e4c9c8a4809d028d06de01c80c31bc214cc16241b181863784986851d00723fca061c0c30e9a3fca061c02d007206c4a719005018614ac16241b18362030e7ef81b71f12040475e8075018506c601c84eb005a14ac2b6856b1fd639c47fd81b11eea09b464c818d032e0a347a041b18ad215b401c852b098a06dc7c4807f005a013c06181b1002e01e40e1916b028906de01c8279098a08fc01681b704d23dd20dbc1b7079224a413386f9007213ac9a64279807200b4a7190050ff23fac29592f71fbe21f47ba41b780b6099c01c84eb00fe00b41408f75005e023c0c682790a563fac0cb8f41036e0a36088804f0ada15a48b59224850308fc01686ed04d3475c1468f9e847f00e4275802d1f6609a47cf8f75050208fc73882e1064a0dc2140c02d107e457437887fb1e82401408894e3064a4524a52423f805613ac081949d1fbe14ac7f540c381863e7a0d8c27b23ad030e016804f1b2e030c137826d1f6641547ba40c38072030c800830f109e3ecc3ff8feb0a563f7c0808ebd02060b22061c0c31fa21bdc03f803909d61c64016804f1b2e06c47f585470ffe3ecc14090551eea08fc73883771e82065c44188d724dd0dde105802d009e0444a0e83b304a24fac28b423f83623fac016856d036f538c48241b180ba00e42958fdf1e16040c3648e710ae23fea061c0390a323fac01687ff0ff23ecc9d39004814b096c9158f9e807300b481590050ff6030c7d980a500723e241408f9e80733ecc016902b200a0b140528f9f052e378402d86f9036200e4016804f1b2e06dc41693dd1ff609e411f856d0ac615a408a81111ce23dc47a0821719323f444438878836302940168d971f3e0a5c6f0851309fe14447f58fd11fbe06dc11f882d022a158c2b48f70814b02946f081b11f120ddc27f876086ef00e4016902b200a1f0c62a41b1805a40ac80281b1036e0b120d8c02d205640140d882c58ff23faa0d8c1b1014a3784016804f1b2e20b426986a9058a13fc2888fd11fbe) (ReplayFast.packedGroup 6 0x76c5208a3c8077008c222864d012a0084055833d01e600ec231848b27ae0214460403b84123ddc10580110032280c50e82131596292401d809e810b1d041058f8b088a00441048a25010a0e7c1cb8f431f6a40445658a0e81e7008410580110032082400f89b701ba39cc48b969d1062031c4e88acb08c6055c23e9477013d02ae01080950412008c7bb820b1f16004400f80ab136e0374739883108c60854032815d079a047a055c3310042025410480231eee082c7c58d991b36111432680ab01e605741e6815f146a292423282ad240a0e5c91e415f8022083400c820f0412007c22d93f107161184aa1415d84b612347da88c7052e0a6445e8de31fea00bc37c86cf043247dc493934d0b0a182434240f39432119486c87c3145102ae1988021012a08240118f770c9a02941e7835d2cee28da052d3f30919008e04a8023151602945188003004229845398463079e0d04a8888c1015628541988a451b3258aa055c2092c75029601180ab15150256011809515160294055c337065a28545228465000629841f18f5b158d029601180950f2a2a2c2228a8b14621ac436180030042298436c87cf03fe29cc52883411b223fe445f84631ae502563cf87890f361ae41058011041a00643618209003e29fc222809500420294198847f064e03cc967954d09d21fac4fd85d3013e16dc18e85471411029600c801f01ea4c94500848b117e28fc4f6915112c902563cd8337065a082c00c8209003e03d499283592b56283a019c4592019008e04a8023104650bc0194023812a057c00f80a5015605740118479030319c473594e480470064011818707810576a3e899312c225ec32987c30287118c88140ab814a179c04a80330cbe057c055861128fa25841e0814f0286216c461848c82870684b50811d2a461492055c15f014a19c400c8023003e0f040c3802108f20602052c15f131a057c04a80330d62004400c86c3003e029404f8337052e00843e68961203e05747d840a582be179c04a8033014a050c233865f088a0fcc42e8dd1023a548c05582d90042103a0a1c3f3138627ca052c0330cbe022c05281b113c50296233844507e61edc8188ac30c222a5a04ac15f0d62004400c80230d8625fc04a81cb0cbe050c2f380a513be2a148b5863708b6548c3e6906d0f8624846ef80890a76281c1fc8a66814b050c04a945d0ce2197c0e580230d8602941e086450b92166a0a1c09502be197c0a14095833e02520a1c1430363163c984414392fe004400c80a114ee022c3068dd8812b057c04a81b1135a25fc358801100461b0c3e78a4b0286048c7804095935a02fc04a41b1935a083410481b1018e032450f8a7b08b21d6417941b18d621b0c3e68e6e82bf057ca2a803314fd067e3e18a8482bf057435886c30f9e04c64119006825b208ca174111a18a438c28190d28157197c008801f03c60d6c92b40a580220064011801f0b1a516a042cd991eee4e3c7fe4067a55e031202ecd6f2331016e0e5919880b308ec7694057839a4662028c457039625ba01dc45b027a0a7c9d54031841a082422e82f2805b19349eb40078c224ab2002c2a700860a82000c0071f861d347f9800109d613c4281850b1fa23f7c6f080051f3e4afc9968968800b1d347f980071f8600042858de10a063f7c2788fd1000a3dd49968f9e800b00147d9800109d6001c7e1874d1fe613c47e880a50a16378403885071fd64afc7c492ff1e0648a443c915d208a02aa002c74d1fe6001c7e180010a1637842838feb09d606e49688f9e8003001c7e1874d1fe600146f08f9f00763f7c000884123924b5c11c40018e9a001c0028085007615242a18fdf1bc2040475e80770002016c7c48717005900063a68085000e001401d85430a9237840288fb31f863fcc77f8f410ba200c40008fdf02023af40478103031a066473884211f0901463a68085000e001401d85431fbe3e7c7e18de1006200047f9805100ae249c49491c90792528496b8e550aa63fec738812d1091015e3a680071f3e01447e18001262e3fca01dc74d1fe600146f080071f8600c401d8fd100ba000402b808f031a1bdc04285450d9a1c7c492923709b616c411f861c80af1d347f9803b1fa21bdc0038fc30002211201dcf9f010a1d347f9851f1fd600ec42b8fd88077021428f8feb1f3e001c7e180051bc200c4000874d1fe600ec442888923920f2496287ff0c0e3ecc134808e8077021428f8feb0e9a3fcc00080051bc21fe48028f9f00763af403b805700b239c49aa818d033e065c0cd8fb31e823c0c1bf932102223e2476182f700c703d4006814880b33e7c0028de10e9a3fcc90e927d2dd23e2202bc0071f8600043a688451fe500ee042851f1fd61d347f98001000e3f0c3fc9005108a00146f080010e9a3fcc0038fc300ae233c78180fd252e39c40c6819f032e011c7d982f51e8100b602c91d50ba23d02002cf9f0002001c7e1874d1fe61b340d88ffb1fde3f7c2ab80050e3e20aca4f8927124a00a401d803d1ce247248ae8f031eea0b8425e8325051e402c8028e6d06f616747a08fb31fd61bc40da8f511f1100163a68ff30df21bcc0168f88800300047fd800500c63782002c0051f12096c3a68ff31b2e09bc1368f9f1f66057c7ba406380023fec0028f89010a096c3a68ff3000e3f0c03780631eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a400384210aa612644138fed1f8a03e42678ff5008a144c6f144998842001c4d989eb275e288a249c9b9095212b43314421904e19b400384a91fda3f1434d869f0ad213344168aa50dd23c142d09006878323ac05f855e86db12bc255836c853f503c14f8a9e86b7056ca9c84a70b790a7e003835b053e04b21cfc82309c24e841cf435b95260d6c4dc43b38bba0ebe3898392874f133c266800b20750dee25484af27521f2c923429f90460a7c2a9800706f50e8e119930286b716041ad439f8ede3f321ccc481259e559c0c04397895212ac045851486ff11941bec7c507ce195c881429f8bce184c14f82c513290a7e2f3800706fa0dfc1ad829f0b022a621bfc2c5137d0df62f3855306fa001c25484ab07e60dfc04585810a2a239c42f9453247d0dfe1628a9886fb197c0e58823000e12a425592fd06fe4bc41be437f904612a42558fcd0b9e43e21bec5c521f10dee25484ab1fa63f141bccf31099d0d6627484ab1fa5001e2c78006861f1f241a5429f895212bc32a812522fa5142003c29f0bce001c171c2c515690a7e00382e306b20a7c9a0848128ee259c4df860705890a7e336829f061e267a1acc00705c60a7c1bc81cd0cb61204a3b8359132a0fcca23955314b628ac1bd88c110c609d475b8aa486f7481488e8a43062a29ba1acd4f90f865824a85895d29f625e44b888c9240a44741ac437993ea53e4b04950b12ba275c4b588c9223a276c1b8c34707f650c2171c007053e0dec1bc800706e22b14a7c82c52a16257417188c9274a44745384371800e0734779837112aa09d4431886b11822574902911d29f246445378a2b14860c5452d437186e22a921bcc007053e0de49a0837b93ee0dc44fa4379938a26fc1b8c5ed05890db611988fb0b790b5655493fd145d001e2c780072505004e32d84a9095e0b52003c58f06da001c4d784a9095e179c30b8a871302195416a4007853e163c1b689e10cbe4d0400385e70c2e4c949678a89150e260452b8a4d08b6548c009937686db0a7c25484af0956209cac787d906da4c1c34f86470cbe26fc2f38611133e2714b65814f0b8223e43e188ef0b490db6ac787d9104e0a7c983869f0cba179c3088371029e4b3c4fa89e906da5b6447b4371895e12ac1b8836d154a2b142e088fb06ef218c1e24371895e12ac47788f711f221ac2e083c515510db632d84a9095e1f0c2d242d58f860b54a8b435d8ce2197c34e435b895212b413a865913b90d664ba831512f90d16a1789b8853319ac0e484af095a17bcb198298864f0fccb47429991f60a62187c65f0d310bd61f9903085cf1f0c86c429f853e4282171c9990bda265216fc65d23b90b6e3f485e085ab4e4c43242c5895212bc3e18653248e53e214fc1c90bce184430b82c5133226543358653053d0b1630882c511e20b542f3866b0532240443b950305b6191c1718a870cae0b7c55242e3839212bc256963285bf162498342db8cd6072411942d58bce12a42578ac505931f0c32985a4858b18442f388fb058a189414c865315890b1630882c50cd62aea162c8fb0bce072414c8ac5053f12a425784ad0f864e4c45d4299895e12ac0a985bc851b02241f481a48503114c92c42798b56189c2d74269866e087c39382a884cb0b6c809425382ba07f2121c60b2d5d08fe8738e4504c641ea11cc2b508560d341768f830092009a043c3e7010d08ce25684af1169085623b933a841f1c842a4420d8c024ea4950895b0c5622f44d8420b87b60f841ea8b1280a33e8c7d584f11f4900c60188050841319c40b981f884070c6c058908883ff0d4c3e287d11f6107963ac903483b7000c67f41b788ba0792034c06913e243aa008c011132d004e008801283630044ad4419f802252220cec0112d49061e008858682e700440b941678022059a0afc01110e9057600893ea82af00449ed411f80224f2a07dc01114b103ce00893ac818b00443b640ab80224e8a04fc011273902560089262810b0044487406780221b12013c011004d007e31881f88023007c00880fb2c3a0d64754401f8022007c240867701f65392032c60b241501766f6805d20ee097c720405d84da09846fd405b84260da202bc1ab24ad014651c8e608077084c6fc4031942228e433d4023a03a41c481e825f1c4100862c19216803319a4afe40118046006424c849300b6008c00c84930932015c01183390042004400f80dd00321e7c3c4879b09360cec19986bf0d721ac436196410076258c83a83df10610066011833906661afc35c86b104160044361801f0032590401d802100a20374018805d106236844d1405d9ada019c24880c48063008410589d113a6267401889d880a3008c00c86c30d621afc19986b92c8200ec22b8359041608247538ea500ba09741a2403b86720cec19989ff139a27f4156844f01d6008450183a310c254cc02889a08063031c11d8e5a8033006400f88df21e5008e53f80230c9a0254222803b066e0cb401889b7010a27fc23290d92d7e1ee4032811d1ea9021601d8337012a08247bb820b1f16004400c8acb03b609847f08ff50f2214a47a58ffd1fa64b247e2403184123ddc1058f8b1b36111432680110032452422e919908c2122c9eb88c50e82212c01880bf141e2b2c0ed825f010a027c7f081050b06039c53481f5033902161058f8b0476) (ReplayFast.packedGroup 6 0x3fa224ec4a9060a127228bc583243112762548b3705c6209496c87d9093a145ca8594471a1d145e5c585158c160fb44a2449d904a4b6433b95070ede11cc0e68453175e139c28a833927c64534201849d2a16337a24ecc61093a34a228ac6772a0e0a1499244e791da456226ed1b11a1512a66b28c1909522cdc326844508ce19a403244a98952350a26ac46317f900662228018897f245c8b244a99aca12a425ec333095f2cec30e8f94895b46c45c544aba346244a254cb37275e12a460c8ca719b6115c93b833b12ca03ac23682ad10e6212c45083030ebe541c31891bd017e04140448c6089534ebc60c8ca719b62594437886328f22eba252c7c51a09127604487708037193400d89bc8933181c3e1937f272d124ea19825100f24db2244d39126f2197c0e5866f23fe563c98385652842191220ec09d2919082632f937703c6011c23c820901624b1a20cd57f275602c40b3423981e608e21e0c46f07fa12721acd65d12b50c4632e858d2a01090e1f9824285c7115c99286770902073441293af2a0e477c1de8311050a4bb41e042c9a732470450942c588fe0ad421d82b508fe1dcc19694ed235a18843da871501e63e0a119d1510049056e3b9843508fe0cb48d691d929da1154350965117fd009645f891112a212244da87fd156d001e24980070be62aec2498007004a120420e414d8e261062003c00705c62a02012c14d13dd001e01280070926193c0e384af095a056c29e86670466546455d42338926001c32784af095a071c0ad82c90a79056e012814d0926056ca8c82c482b7126423a814d13ee19dca068499029a27dc23a867703f220941ac402582b60094249415b829a27bc24980070c9e12bc25681c70a7a11d4333866509562aec0ad81f8829b124c33480070c9e071c25784ad08a218bc45b823310d6256c4899167029a2ad2211c6e909991076a3b802488334754274807780ee4d7a009c4650fb9001e0038013157d0dee412921e82c7025c0b18091004d07f633a809f03f9035e06880d7004d0096305802485ab1f140a14013956a17fc00942c98cd227ba162c5ff13e90a7e1e78142804b17fc4ca40139372004c0038025159a19341628a8908ea0a7c4fb86772b0a2b1416487c306f623cc52f895702be4ebc16a42c5858a2b12012c493053e0b8c4f784ab083200949674419904a2a021cec4810fd21d1a052c64d07ce02921cbcddd12b90db63f48e6886b7165c0ba813926c10a7e334842285331114b67415b904a009696c85d30bb2445a009c007095e12ac00980251392199c14f8299135e056c4cf8473259e053c2de835b11f610744a9880d0f8a578c4d3415b804a0a644d7847503920a7c00389c90cce004c25784ad06b6053c0ad89ab07fe0e5c45c87d912a246d48d889a686b7009414f80071392199c1b64299804a001c4e48667073a0d6c4d5829f08f6119c25784ab05a61a0414c814f12220f3447c85bb0fb210621cec025133e009414f80071392120433384af09560a6434083cd122223e42dd85bd0fb2053c1ce89ab083346d41f389a6853f0094003864d139100960098419094a009414f8667097e12a425684bd14fa160c33e921912262884474845d2886157a25ec667095e12ac4da82991222244c47c89530b761fc455b429f804a001c14f8ac8804b001c55f84a5097e2a7c33380252da9129609e8007094a04ec25f84a9095e12ac25686670a7a36246bf84bd1b0512962528ac8804b160c25484ad017e009225fc0070c9a195c55744a5894a298a25ec519099d106620c80128847072425e44198926199c25f866109aa27d47a4831714b6112c2118a87083246f2211c64d095e12b429e8423241513567a484a514a913064648d7a897f12fc249435b895e12ac1ad44bf8392199c25ec4ad095e193429e44a58ca60dea249c007157d10660688167259d004e009898e8533111420c40138026199c2d884af095a193414c853c884319346c791b0883312bc256835f084614f2012c681004a157a1d1c4190749004e009800715910d163b983288533001c25484ab1b12360c1d18d7e80270a640038345002627e21d1c5190c350d161a283a28783120433b94492da90e8e96c84ab259e13a47e94345904a0a7c009c667002652fa14fc007058a2a32009c4a51225001e14f8013000e0d141d193d50c3d0e8e1d189b8868b0e8c210834487470e8c24984990cd62ad432a81c707820a7a24cc5ed1569124e55a8007093227942f6849289332ad42f589ef09270a7c55a84ab2d96053c32a84a9095e563c3ec85c111f623c42d381250256263ca268a548843209c14f43c1ab1e1f641cb43a380262aea1cbc4af09560e8a009c4210c26179c249849900260f045528989072e238c252c8f105910f060098499053e108430985e7095212b41e08995072e238c47484a5137e4de405f86570abd129625484ad019219642af43c18842179c32883c111ea0b221e0c01309320a7c21086130bce12a425688e511d60e5c2af80bf01924de44b340138932124c14f84210c26179c00384a9095a2a444c28a990ca2004c16489b311ea0f049bc4499800e2a4c2498581153d124e32e829f0cda20a42c6869c859312a425782c8853f0a7c5404421853e001c2108a79281e208c53e942f0cae160424944218cda10844138aaa8843)) (q (ReplayFast.packedGroup 6 0x57233dc5831a71198e2ff8c048cab3fb47f086518c2a164231bc583181d18be1ef93b884ff4f3ca22827e8c4f1f0c3e28bee8abf0cb415a867308fe1dcc73487e10fca157a30dc165004d04d60b28135037d180619682ea8bd70f4c60445d188ba463219ac335153917360ab94ec8b97005c00581488b4b063c78d459d80825b82089c01d02264b5226ecb3b2b6e2cfa26cc3e72a1e4f64431841f25cd12b63ec89a4895317fc655448990c609d2124c0d5004d04e60e683f9043a0d1c80691b9049250dc15b8139004d11c6204943c87730f6cb2943b186820f549ec43a381ee3aea18bc3b90f6a3c3201dc4ab033d002601d8e6b0011015e02281c480130c5c01d80570012209ca2680f7095208241d140578076015c188831680af015c26c831680af00ec18b882900ae074c00484731c4a50d4071859d04121f4474d4057807639ac02b43a38fa23baa18bc03b1cd60c5a195c32d0c410c5e01d8d4300ae503c66d80131ab1015e01d8baf10460024a2a942f04121f4402b80f709523baa02bc66f09024b3ca24805684131f143e18d0e8077359418b803b09120cac10483a308ce30621d1cbaf088a122c46088630c9a21a4a7b891717a908263b982b5065a35e47cd83a308ce08245a9803323422fc21d1c2c30c9a111417b802d1306122c3a086d1118215042d283b10ece24b2195c3170076122400481cb095a0e8c2338bd512aa304c7a48bf109ba588a18bc489007600240cf867722c60cac18b847108c634a218bc3170746118c64589551a450cae0cf81cd09560caa2b4cacf1a0912b63b9847f056a0cb422e91ad095a0824906824f0abf03cc3108f82895b1114016848b0e82150426e41638e4e0cc40b1948c865719dc734877308fa111415a832d0aca0c8c3bb845901ce0cac49d84dd091a122c2b48463095a0d148d083f11881137632688c112a61372195c55f091a15a4195858309a915a61f38b8a8abf19344608baf0b4a0caa256cb932af646849f08cea8913359401d8009091219dc8b183a308ca157a255c45d2c9512262228489091622fc8a88c1912ca336a238cbaf0c9a21a465343a3888a15a4245432ba34234120f2c317033d056e06b91be807700ec6a181e50006344c0ad8caf046a568c5da415b88aa1594412815a83cb00240f28235066611c48ce8baf194e568c68542358666252a0f2c64d00120cac1d182350b0635640f280bf175e53dc435895d09b908d622a832b066608d42e5864d095a12ac34145cb8cca12964129460846b0cac15a8455066611c4712919f0eca3e4c3c98235298a40d21d1c32b08aa0ccc23885711e6e0e8c53a919f0b8a08d47c98583094908d615a87870f2656cc17686a9046917163e88f9c8b7b19a460c45bba83e1912256c64d16a6474c256432b865627022a0c77308fe0cb415a86210a8116be32686830b4f47049fd403b8012350c01d882501ee12a475f426388aa4f9201dc2630006338c68987c5007610241ff8c691a5e08ec412951b25b242043d78f868077209401d4263a75e098c23981cd104a4c94a8d92d901ca3e843da828524c1098e66d85af275e11cc412863d264a4204a1a80a91f6a039c7c5833b04c6169a2d7d3af0c9a16bc1ff840508120f341718b7516c22e2c2568b93089e084c3e28957068250b22d7c473104a0b8c31e94351f6a2e4c1ea8b8a8077000c689844b1c4a477c0548caf176a0cec1569533018e00ec63442638476098c6fa8c8a895312a460c45ab84de37fa2d3cc652c12310226cd3af09b115ae22782c889b3209407b856b09b116964318953078a12b22cec59d019603245ba459d9942031c5d445898cd220f44b244d997c6304ca1f8bd4874704ec06a96d4860714c43d041eb874607ac3ec887322a23f3445088bf0ebe0c0a1d1c46707b205440f5887310e2454445088af117e0e8a004c009166d1356064857c87530af439f42f38396117406d82d908761364179420988ce1352004c0091cd61272004c49d281e12741d482091ab225546534007800e00222c3c0070f79048600381208b03001c48f449f800e1a9a104c209093e542c6ae449f84ea218c46093668413082407b8cdb240a22fc8a88baf093e161c23d882325ba11ec90288bf0396117424f80eb277e0fcc77482ab2511127e24483f320623072104c209175d1226233846517c50ea659b84891a860ea4a07849c875312745d78e6b1ab216041e28867113221848a880c91052114432d8c190952161c66d858907520cec24f8455194d1626630808903ad1606064882908e64f04071847310524f04b6591ff2b1e0604b6d814d24e6559c7328e631cb60e541db8581267a0fd472f45878952336c694846d2a7900c60188a1087530ab44ea40d988fa07343ac8459056a0cb404d854111da03641d4457da28653da244c49d0912350a2b5cebf095303ac66d4399a5fa20b492b420988ba08241cc449d966e12a424e856b088a19dc73487d907e64e1c6b04571865a25ca2b5ccdb240a15a6460895329f235822b2c2b5065a11f40e686771cd21dcc3bb843b235a1ed41dc87ea8abf118c661449d893a350a29fc4692c3114f619682b508ba11f40e6809b11da489c1d4c0c52b020ea229dd51f2a4a562a20dd44910690c0e20d83028a53119415695272a21127624e8d648a4b0d049dc45198fa2) (ReplayFast.packedGroup 6 0x2e1a1acd3970bfe0d6231ac7e9078d179634285c78bfe2eb229eca0d11810db6339836c8a7718245d144e3865a1aba26fc64f0c922e7226dc0eb199112d621994e489631e7c88543b3a45a0bba1d0cf0f0b4642421adc16b0cea0ecc9554315862a0d6c27884b086b73f2c2858dd4862b3edc7de84ff1ba500de01b850729150b1e0e7959484f7011402781bc80a312d4022805084df1c44069802684cb0f6cb47420b856a4b7a0a1c3db0285080e39583370f52204c3d241fdaa9a1e2496c41dd85f63e020bfc0eb19b103ce39d80bd81721542031c0f3041609ea00fc45d003e452403189fb0abe1934361817f017a1a0c0d0c5830d6102f633480bc82eb1e1c90f40bd8bfe305a031c6b9003d01362ff8cca803f117400f804d00c6157c8a481750c9a02f40bfc911122624748a88953119205fc902807c82ff25940bbd4f919b105d632680bd1222244c8a8895302ea05dc4b29441196105de8d88be682eb0f3422e813d06e203546028bbb0f86202410e83370e8246e417640d592ca3322031c04d003e11742af806301a903ce105817480c70f34179817700c503568a4864d0ce619e42d8867b017a24448a880d501e6417c3f487870f0200043fa8fd682ef11ec3f4845d039655fc80691b5056e05fc0bb802681e703cc4b28ae707c22fd2079cb0707c232f206acfed1fc2188c29b852b0a72147c2758ff51f8a378c7e986cd04de1bdc96084da809b007c02691490c9a5ab405e407da9f22f82026c04d0fa2106c03e91490cf219ec7f486511fb901f6026841b0fa219cc3b691491f62103c20a905f066e19ec0d0404d803e4524326804d017a2474464848d06e201f205ec6850d02160c049c669181d01f600f86792292013433d8685122a20dc03e8093017a3e9c2c8879f0f32185427140bda1be194486b4093823604f422e87d90fc21f943758803100a03cc21b87b90e32405ca96822925ee06c43b5873f0a9e18d4a2d81e705c21e942c886150126137c2a2407d8cf2452433d845d0abe03dc08d8673080e035405e84ab275645bc00080cf049218cc30d85e5058e01f426f85911e72367c7bf83a10f360b8418e8c4481ab101c8a4867b0d0a245441b845d0abe046c09e867303961f643f087e5288a200c40280f30f721c6406a8815275645bc12482650c664e6c35f879f0c2a173c0dc95ad0e261b0462540d58cf602f633c8654809b007c0e5804d0ce6417c3f4921f08f60c5407b87870f12367cac38f8d068e0fe452e404d809a452410196ae809b4524326867b0d0a244c48a8953106e0134339905f243e1e240d0404d817a117402680010ce6104c10e833701aa0684410843305da1d043c9878d1fae1fb440441a18f0e3e4a06ac337043a19cc7f09571103a1df4219914a809b19cc3ec87e10fca200c07987b9009a104c05ecfa7217a3ed2026c1cb043a20d4a9b83372296033c0ee82b90aa219142e38f94803f02f400f80d5009905d61f983e7162103564fd806387e60f9c58a404da8fa02f400f87d113f6103c06a954d25b21e1c3c0804d040635c486a404da5b255343c487870ce639a44fd866101b60b64026806302ea4d7a06ac9fb0fb2035432682030d0a244c48a891d12a620dc4648803236211143e196cf19d103563f287e113f6120406d82d90ae2068403182b726be07f42e980411d1d007e00f80d5017a27ec179c3f307b62c7200fc01f01ab1204339845d20be1fa437f813902fa027e48c83ca803f02f400f87670a7a0d6c240867308ba0354aa6876b0ede1e24a2482f105de0adc114822700ce027c92a81fd0b2a509206ac0bd0a7a007c3b389fb090219cc409944901a9080e2c18d571a4252ac59840d58fca1f843ec845d0396080c0d89483057256f200fc7670a7a0d6c4fd84810ce6072c07292d9243e1dac3ec81b12292080c06a92f1003e092432295650b8e437c20983370e4e14ea101c83508261d343dc89a483431d1c17940bd93f60684339845d017a0f34105827b20be1fa437f921f2a4205f41e3843704061d9c3c482f084f72c6c1f68ce4817b068420d87d1017a035496740bd8ece27ec3b6848108ba3e0c05e82d90cf61a1448a883710061f64aa687870f12434c17882ef081e105421b827b2c5d02f64fd806326be1bfc05e840f00823a4c77380fd1c3d1db690f840f21d9106e3e287c319e506864fd84810ce606841e6839d0a7a1d9c3b68b1b07be106c579476d8a7a0f841fa841b188906864fd8b25229219ec29e8685122a216c240867328921174967814f281206823b3c4810ea21d5c0d880110ef655323b2c1b10ed61cfa3b0c79f0a851d4e319903e8e9b08a4aec942687970d1c1e547478eb61d4c03347118e22009a2d5c5ab047d1cf6aaf90a88aeb15d4a7985788e2f213434245a98f8616a2389c45d28e628b2360d46913521b0487840d5819e0352129c47d04a5013622e81e702920134020860100c63922106c1270419018e2e5961b00c51c4692a93508de316142c18d4a817b05ec0ba92550179035606a809e817b05d422e809f0292033c0f3863501791b6600e859726f91b162ff8cd88c3705bc30d4249819e0922361c5ff1a811afe0b785dd00e206f235cc60b0bfe2cd2358c5ff1aad1a9e03896108d43160c5984601856a1802035c0a1209601ac0fb46998cea11f48ab81f902ea))) (q (q (ReplayFast.packedGroup 6 0x1d9e2d78bc68b7f05543ef85be8e8f4fec649429988da572200fc29916620a6400f88311a4252ac6ab401f8f7a0a6400f86c30e8e0db468a83e10cea32442278e690fb24e1c69d47478f7a0a6460087bd0532182c418864d2d76345239dc44108862dba1eec08907ba068a341cb4d273e2faa2a7cabd0d090a662c186c30532007c2d3873b16490a662c18298864f2dc488e8c8685330a6400f82430ee219d473487d906da169c3618c830c160f843428915106e1d1a15ec0f3057a154202dc3ed088e016a14cc32705321ef457386c312aa2b7a14cc01f0cd20c9c2d3836d0d86160c32586830a9e247446485af05322bf2193c6c3003e0c9c3de858306da1d9c3b8c0cb0ac11d9e5e68bcb08c61dc2193c6c30c9619a42c18683123a23243de801f06da0c9c3b3487d8b5e2eda43dc47724b121de0658b6890eb16bc5e542bd857a0c7a418c36d003d1f5e57883e90fad1ef600f85a78ce6129200fc64d003e169c3de8831181d1ef62d387bd003d215665a939f16f520c633a84731662182c41847bd9662182c41296bb0f79169e2c185a690632094418881c8ac3192c2b045a78d8621545858c710c16169c34243c186760f0242fc0cb2d15215600f885505c61b0c42ec64b0b1250fc5e84857904a3fb242ac6c301c6007c4128853907e39ca428cfd50f3e3fb2427c64b27f6321cb5d8b00909b1d5cab74849a3622fb22edc4510bb521169fd944118f9077675981dd1fcd176e2258b448af315e42ed48418192032c5b2483f8192032c5b8483d8c1618242ff8b2c906359ec7f6482b8bfe2c3209cc4590271060624081808d5f209435745a387ea168a2e8c4070ba11c0e2f495b480d31c0c034428188de0a02408c6c30011202623b8f44900b100c3e842d188820b423f8c4672cd103ee19880fa8fbb0f8452747cd8c9a11943e647bf8c160fcc233874d8c9a0d7e222835e803f007c59887bf19aa0fcc232874c8fa7111432680648f9b1114032401f8b06007a3dfc67b003d1ef690f8d20805b119401647b791921db23b3c6690c9a1a0c48891510ece244c4a9854f24361e169fd8c828ecf2c8c90d8d148c5b19a460145618b5e4fec3a5862d0ac1153e59185af15fd007e00f854f0ecd007e00f87670f0a25546384785803e1d9c232877108ca2c04016c74b00591dc6222860b07e65ada3b6c4651af51d9e69c954f0d0a244c4a993fb003e324a3b2c45b0282077a3a6d0311aad1d1ea008c948e7b1f0c69d473b8a9e25541218b008a9f090c59842bf9a7250fc64942a78a9e0afa112c2250dde011415140a185420a9c02180a084730ad411c4701a1ba44a2361d3af003d1abe3b582908b4b16947ac42eb8e4e019a148c4750021093e148926b05d5093639e8ee084730934380834f049e08e2328d05315620b6e0b882da8bcb2b449cb8af68bbb18c496145d78ce6417a2d5c58518a5168e1f083ed1869164610e91b9231115e693985dc878f4afc9c183c68abf46c468143d78112384a1acc04524d108fe11f85ab1c42099c838426b9ed20d64135825d20e50d66867826120d50bc60ca8dc2857340a47f485a31f75094e0e78880829359c4a9f40f181d62ba206cd64301e2052206ad411102102eea2b8912803f007c05d83d704a61d6406c854101a903661eb825301b219d43ac801f08b20ae49928481002208a4ac2927084a7007c05d86af03fa035607b80af84de3afa00fc3d7003e02bc04d86731cd2194419682b508b2157c2eb84b281a719d40b58252815f15e41eb80bb05e2034c30a85910c2a1d6499280af0e761942069c3d70176007c69a85e50d0a24448a880d501a62d241ac8c048bcb161469942f1803e15e41eb80bb05e2185406985918d86136a178c0bb0cf619e42c882f107ae007c069c0d30bc915e600f80bb1a822e6ca858b2489b703dc1378eb2886726c48e1951685e303dc758826f89b6300a0fec67328c1034e339875908b24c9424092cf2c3601cc93892492892495411482f10ca207f2057c16b0ea651bc3ac858b015e15e4069811b08b2488c137843322fd0ae615c893a8e77162c22c8229098a1c9493895650a91034e06980f48e230fc41af465190261942357c3d708b2007c0e686af07ae007c2f2c67508b24c9424087672c364924932958529ca4954a1382f101721d940fe40bb87ae116405d855f0176179425f844307ae11643888a2717c25b3c8c78bd917720d1c1fc821d277a0e243dc811d2282219443188f312264ffc389c62b14251c4605d85e5097e1bde46086cd92a60c8ea7c8c16817707341eb8459003e02ec15a847d01b20c8a05dc5e508860f5c992947d01ce1ac424587670c9e22fc460886312a65a7c05f883529f202ea180c7d903f902ee44e8cd91a4e317c11d894701760c0235fc86312a609d4a7c8d568d63118c2328cbe8d5f0ad423e832381360cb447680c50646175e3b385d68bcb007c2f2891312a653e45d645e5803e17943248bac8bcb007c2f28bad14a62d3a2f2c5e507ae007c5d680d916fa119417345e5803e179432ac5831749179600f85e48ca329b40d843d78ca20f5c00f8d4117361924aee886312261b0c34087c90c560d2a328ccf107af007c32883d7097e46845f643d7803e19448d0801f0ca2110c32a83d71a11195600f865108865b3ca3e8ce687af0f5c4604651814a) (ReplayFast.packedGroup 6 0x4c9414292ce90170d0422388c11016229cb0948b388ee1dccb0a8439063d22be1a084691e59202e45f88c11166254c40548a387d63b12450cf69282a5432444c2671d8121f643e8def20b6099c80c488388564dd2440c00f0016062a142c2852c9921f643e826104da37f243ed07904be390a43acefb1dda065c6e1485d9c6e5a0427d8e2c9087210c5eb485597ae210c5f9484580023bec3f98efc905f0634422462f868220bc456862e909f310c1a08c4890931f2409595dd236e50a2422c5fb09b9210e1098bc48fbb228c949473d87ce1cf2253d557094e502a3e6c1bb0ba607122c3c2131891095623c825486870734992848125b20394aae88308243048424f858706860d923b3c34725651d9609b813f004d1d1e2c985ed061d1cf61f88c428e1f20a48ff958f2db6174c34f45af81e22c2a2d4c5930b51089e1138026891311bc41287730b5e53b2087c489275e043a341c8291c49043e2448b39021e2cc233fc8291ce5043ea0c8829021d122659c8e6b09122c2459192051182254ca7c8b328913122459244b788f64a9c40f811f0fc61f9c3b582eb0f51122659c84b70cfe1a0c3878ae115de0d748c78ad509122302387c6830e7a195c23282e70e1d1cf632b846505ce0d74575470f80262b62341c65708ce0b9c59a467f866e35f20abc157254d12de59c8e6b096d082610484e08ad359f407c87a8896f2cc425b8b0712aa2bea25bcb25096e2c021aec82325b20d746c5858f259e174c30f455f92a658a225bc4650cae453a087c10f1c310f5e00091951fd21fcc7f84209aa62082219ad6b110da388a115cf691c7209b489042098e1e4afc19041b7881e422a087c0cb01922b4a003c10f000d02de0e5845d0415014633c801f093a06dc02880b71a4219341df8915123a232489e88370e7a1f7205bc01f041202dc33b81cd08a611d441283052a0e1dbc96c846109cd02de33c801f093a01440db8d210c9a17d433396bb016e2fdc60887df07c2319c47f9400843b1f7c4a240b782aa054c5fb405180a2193400f833480a301440db8d3881271934b184051812601440e5932508ae08241a383f7050202dc4408ee30ec9082600f86790c3a06dc305864d0fa23fa410483bf1226254c3e1855e812708740db80930456300422282c9182108ae0db8093003e0874115864d2b92105c23382c91a7508ae3df8d3c843b08741fb805108b606dc00f8679104a5894a7487670c9a182c30e90df07ea2efc14c8c2c843b06dc00f822b07ae19341df891122a20874210950319dd0f5e69e8569182508ae0db87670c9a0efc48989531222454410e948f01ce12dc441421d88422faa032c065170a049c5d34065824604946814051836e007c115800900ca2e6432683bf12224544a818b4d122a20dc42d85f50cce0fcc3e9846500a22dea032c06507ae193400f822b00120efc48986670582027c43181b72a66324204fc347013e116410e40658c9a007c0db822b00120efc4898863273e33bc22283d7122a20dc42d85f50cce0fcc032846500a221521ebc64d003e08ac00481b7077e24448a8866707ae0b0460043d7aa0634e2160c60b058108ae32681b7003e35641df891304560d1c1fb8ba508a64eea115c6830c9a007c0db8d59077e244c431867f273e218c115953318f508ae41292d90cee541c3b5815704c60ce442183fd076e08ac61d935f2bda0f5a341c01f036e356434183f7068e114c32683bf12264eec5a6882529d20a645bd46838c9a007c0db8d59077e244c431891122a21a0c14c948f10aa039c25bc82506661dcc25b46cb818e321233fc4211709033664780cd172d192e0aa815317e912de2599187096d16bea0180a9085a0ed418f453f84763d7a1dfc6672b8905ce33387cc80a319dc73487d9029a200c7729325259e1c6436580ed029e0efc1db817303463dec02896ea89b71164a9d41b78c96007c0db833580120c5e33385f505831a0448e88c926cd06de19a8317036e19dc19a87670902073400f853f104a0c14a83876f0ed64b6426d845309ce0a14160956726bd14fe0db83350ece007c2fa85830cf2209426d914d0962187488f44db8c9617d42c186670cfe244c4a9884488c319dc240956a87bb164c6654335866a20442c185551a810f160aa87df0a7d0cd60db82e30c9620442fa85830cce19fc48a885b1226254c43183c5104a0ce440885f508c20cd48a68b5d07ba2e42230d441170d06de0db85af062f192c3b385f50b06199c33f891312a61d1a0dbc5af0ece007c32585f50b06199c33f891310c624448a88461078a2d240e5845d09b60ad423f832d0ee6082c8d68621062e06dc3188e6889b719e42fa861d09b51186ae4948f08c2039c13782b5065a38523b3c01f001116be9d7801f0012192c2fa85830cce19fc412885308ae245442d891312a616bc3b9833329d21d9c424914d080621d41ee887c9093192c42447678c9617d42c186670cfe244c4a9891122a2523c0739187109d16be00f80090b06199c2d7885d0ecd16be32585f50b06199c33f891122a253042d78c7090a7038c42948878112570a441d4c1288232da400d3fb168508764a9886322d9027e10e84592a760adc23d8347039a2004114822702ae05ccaa6809f26bd22060b992ce90631c342734771857621ea1c6c437085a0e321eec15507b9)) (q (ReplayFast.packedGroup 6 0x6542a5430d886e10b417ec6e12ba10bc6af9838e8323064417840f186a6016446f835300b203c42d882f70cf2187459d932501de0bf419983310f3e1e6c1868f8106f60e541e58fc90b6e01a21bdc4132d0a3ea4179c2f318990bf633c80f10b6212ba11fcc4b29f23152011c23f205e008a16cc6772b8d091e18d87552b3107e626f8b5c82e7091c8aa407b80f60f2a078c0090d720d4c02c801f0d3219d423e915701da07e44838029001e154c17b83530ee639a43f287e10ba6176404a8fe51fce3f243ba80f10df606c44a084cb045a24d47dd8f6b239247dc901821909d6125412d80a681e31b4c36a8fbb23fa3daa02cc0f1050203c423a8173000e01340498825080603dc99a805912ca454448882fc82e7001c078804d01260dec0b9428187ee11bcad841738c9a16c433c861d0bea2094201817307ee437c1fa8bc082e70efc48988f1122223e42d886790c3a01442fa8667030a3d740aa8bfb059216a4140844f023a0b640b942818bea199c2c996cd0b7e2d1a0b9cbd305022f2a078c04d000e03c433385f308ca26ea078cb25000e0134049817301e20dee326829881e301440788c050cce10cc8a48b4881e303c45e6427fa8ea2d22078c44f0cce0b246024007801203c4af3800681e303c4026864d0d725682078c0072bce001c026809301ee1b0c23a882506f619cc40e87d9080609fc2c4805995ba03c402c8ae48b132f442278bc107ea4e1c60b440388a6100a003c007001100b62ff8ca4800f00b42c480068af3473c2bc458980320132119c5ff0c123532003c007009a08cc01643279a762e64173c451059108ceb4c82330b061622119d6991a7617fcad0402d800e024c02682330c9a11943619205118e22f4173802d0b06081c34242e785ce3042119c093000e300402686c32cc5001e003800882730ab4a094007809a04e4362874d06e21db4408818d0f6e1934222846d0cd208cc0f8913f0b8e0c9c46085ff10c62acc0034233888a11b433482328f6f11b433489ba8edb3d243a6c8110c9a1ae423686690d0224743db87d316010c9e3b683268d8b04e4408849d8cd2057e6a0856b192504e602680930012057c09c42078bfe2f4a0afc6f7240904e660286c3179a0336227862d059101f6327864916a1017e0668d30809b32dc012c025275e024c5ef8c710cd2113c1648cd8804b024c0af805f009a1b14222866908ce00948a8913f03e20b2432681c902be0634340874d12260f341ed886312a6081c0038ab70f72233c22d813d27be3302026c04d0126057c02f86690c9a1a04489895300fa2de49cb8cca80fb04f44158ccb05b2204409c8cc680bf2f6c2228be100fa0b244ae866711922f8cb67849c800f017c00381d4910f1d940e2449d86e22f620afccb70126057c24e8051161512765858bdf093a4ebc305864d2d7619a42298475104a12841fb8c7128ea2dda24ecbdf08a6127419c87592a964f8a24ec9bd122a216c3058679116a45341bd833b093a054c4438c2e916b182c32696bb0cd231ac22782c91981100e20195b8906b1114164482b97b619a441a415f8126057c6648bdf09d31934860415f8c1620aa049c09302be22d465b84e9199120d663682c91995057e0af93af1199057e45a815f012633c4412940702be22d441a809319e218f433b882511a22e1a135c79f0f3609aa469c0c9018e31ea468c4931f1611cc0af9449187a39cc11d80c718e923360af809319e122d60af8b15106a057c5c3950b1a1120d60af809305c633c22d2c2c919e506562d28199032a3bba3ded2492d8d001615080052c9d152e6e48e21032237121e5c14d021a55320afc3cb275e057a26fd39718bd057e049815f0cee120484189fb0012137c5cd8d470cce1a044898953272e35021e5c15f079613a624095e28797024c0af86770902420c5cd8d412b2e324a140c5930b7d057e0af88250cee4c9424094e5259e073423082812ace1ef4840845311da492407292d90942128c2a5870d09d2174c1e590130ed612c4975819d107a37a42d58fd482bf024c24086772b0a2c94028815f1736542c6a04785964e387457f43cb92364c921cec7851a2905f63e18b5e82ef2cc49fd8b008273160c2aa41338be622d206dc667166d027e24086ff0bae0e743f4817d07960fe448c4093812604cc65b4093826605dc40886670be6120433b809f2106111416489b5122624744a988c90126463cb6787410272014406d88351861027e0bb88110be6199c22282c9136a244c48e88c9231e5b3c5bf8953156e1ee4049874110c6193404f91412d3e30ac08e80bf2a5505de2408677119a420c58583f3091a23044a98176919b23345be48cf85922dfa466c8cd0c9a31c4a3c886910c61ac44898371117523365be864d18e2554c1f98b0a82732bbc09c8b04826704cc232864d05ce342245dd57d0011122e2f980088487492493c4133848604cc24548b98b723f4a245c465091622de45b881089171194222848b1182218c32682e7194a54cc5d642438486119433c88b9093a22de333864d088a22da45cc01f253644ba121c46504862b5c17ac2f51759090e12188110cce110c3278465116f17cc90542438886193c232848b228e2304461886310b65a7c967814f1602090c30583f3138d03067a480c1275522d63278f6c850b073424080e525b2) (q (ReplayFast.packedGroup 6 0x247421e8863119207545cd848d253a0fc45a0405f803e06ec09e864d027e579c3b9847f0bce00a4060805f0f720e1caf095b30576037407692b5254a16ac069868481db57843dc864d0bce185424a868101a64a9488085372b32561a069c91d1192244c4a996b502ed017e2f380d3003e04f409f95e70ee611fc33c805f0c3219cc0fe8e6925521f9450d95b3077e469417e95f905761bb43d280dd062a15fc342891312a608fca6595992c91017e3b9847f00be0c3439095b280bf007c09e864d0bce00a423f8615092a1a0448e88c91226254c09f95e70ee6017caec92a50c4205dc2278987101d017e32685e70d02244c4a9877328461e942c580e32c92039c02f8bbb1f19034e00f813d0c9a04743b9847f087a10b41c0831f2b661c543858e69254a1994340891310c6254c0ea817d1019030600f81bb027a193408e95e70ee611fc2f380290cf20d1c1b8918302da4a1c24a86190eca1a040e882bb2902244cb28862101ce218c4a9843d03aa2e6cac1946d0b1620045a6409f8f86501202fd49728da11ac1ce405d8c2a24e42a140538ee611fcb2c838f071a12ccad99645206d00a699280db05f2007c01480492aca19dc23e964700fe039c076876500a605ac04f80d3030e1f9404b803f008a010c1ad92b704ca46e43dc86dd0c9a472c37187c1210a237c02e826b0cf6160c11983f11c3501762d581430c121c5a029c0292aca007c076876505f219dc23e964700a609dc04b957b02ce05742cc91cb0fd60e3c1c6828f0eed014e0149565003e03b43b282f90cee11f4b2380532af64d648e5838e80a718f400f4049835e4b3a014c67701b611f40e6801f00be0304014845b275627ec09e82f9033e4b3c24781c52af60534b488049080e472c8f196750722421427387070962083c18e96b306e500a699280ef003e03b43b2812f080e0be402f80c101e2034c3f087e5045a00a436e92eb2cea4212014c12f06a6007c07880d301b60be43f087e5045a193407780ed0eca101cacd80e7079a017c060802923d6014c6f4853b1a6a1144aa9848d1182218c4a981d522ce168465240538b56091c19a805309621824b4040538fca237c84283bf0dd259d2014c02905f21f943b988df079a0bdc26380e300a613240d883bf23961cbc3ca84b103f2017443e86d1043619ec24688c10d7e195210dcf69045608dc165821b10f224cc3b186f30dfa41ca0fcc1f90cf6195424688c112a6137a0fcc64d03f205dc2469145173507e6460895303f108b623e81cd06ea0dac116825681e3237c077801f01da1d94097840705f2017c060957b239603c49ad879925d651ec257908481e3036c17c801f00be0304abd91cb025e0534004864d01de03b43b284072b360f340789675210a12c42a383090be25a046f485aa8613091c2f98de881e3036c17c801f00be0304abd91cb001204bc0a6864d01de03b43b284072b360f3423e81cd2026408418483350a8a091c0788d4f0be60e82123cc4b184a554c5ac412f803e017c097932482e70cc42594143988e050c625412f81da03bc44340c1868e05a41fd816d26be0714076876480bf19dc23e801f264a04bc02f89fb22c603046fb82f880bf007c31e805e818b199c8c78b9b29de0c9a02fc2f90cee11f400f812f264a017c062819f0f5a1ebc3f5870502e5031606982210f5a472c36e91e92a69017e06d82f9003e4c9407780ed0eca19dc23e812f00be0e3c8dc8df7264a091c17c867708fa04bc2f386150fca173c95a91cb1bca1ba4062837280bf0be400f932501de03b43b2867708fa04bc02f83850e0a4bac8fa838d21090e1602f801f264a03bc1e590210cf20be407687650cee11f4097957b0c32472c2a1838d018b12c4842405fa042007c992824701b60be433b847d025e179c30a80d30fc21f942e7822d018a019c21c872d01ca0c7c3cf893b06e610cc1c2805e88671bc434243858d6e1b041f8867a80bf2474464891310c6463c02f43738b561a14360891312a608fa17cc6771cd1099e1c2837281a7046c0694265827e07040c382f9071d061e30a8099038105de6118c21223a2d5a07dc5ff192903c68328e1104ce42d206dc01f00a3114c2028a82806b0324365401f86a6016400f9459006a007c361881100a211641a98059056a03c40c2847f065a1dcc9e68541096635e435091ad0ea210cc07d82c526621c543c98001019b3ce42dc8fc6806b03c400f8353006a0162028c01f01e20d4c02c8051006b1d642a0401f806a014400f803500a21934066401f8be6007c59b40cd803e036c340891312a605da01ac6b9006a1934132835300b203c406d86811222454448989530b1212f43c2913f029e51b40738467123a23243b980cd28ce16dc7a3956d030e25649f745b78c9a1a044898953088a1c442f244bd86a6016433c84bc8b132b7cafb8aea84cb00d432680f106a601642d3836d15d219a43408913123a254c4648785019b19a41328b1f0ad62bf201ac0cd0cd21efc06680350939152e4288f94819b03c401a864d06a60164066854b0b1103360788bcd019a30122c4c2c10aa712541b68bf88a9752ac60b403586a600d402c44cb88ce11ac58d44afa04259d224ac6670b790efe23f88130fc20efa19ad6b1066a21b455388328867479449c43f789f2444a1dfc4392b650dee0219664832b) (ReplayFast.packedGroup 6 0x1462108008805b0094003802d194a193caa983e71a1100b60128007014a2e22014c025000e00240168029084231fa016c42117110096028809f005a02ec012402d813e00b404980bbabba218c48985ff018900b604f8051017657744318913018200b4062c713061d030622184d881771924003836d18fa21a42318ce6813f0144a8c8b9b013e0f9c24690fb1181027e0038b8680a3014400480bb0e05014602880c1012501460288007013e030600490fd0e05027e1828b8280a30024333805108860b22028c0090e06244c4a993a90012199c0038b6708820b22012c0072a3233c2011c3d50439001e1a98023000e199c2d88093004a0144b49864d0d0224744648079240a027a03cd5e7003d01461a9864d0046001c02885b1091501461a980232b420092014c667151d008e01480c10c9a014400f80c5027a116c0118407027e0344231807901a60374b498deb001103465e58bfb0882154c16440798052031406080510906008c068845b003e04f4203813f08c601e406940d1803e101c2f380d101d901e623180dd0c9a1a04332848307b601e206ec4c11239034e5e996612061014602880c18c9a034c24580c101e204da069c64d00460cc400f84070182034c2338669018a03ec2f380d10bce007c2038441242215fcb4b872b0e52027406e958881f7030406980f188824a7206ec2212c09034e33480dc8183031406080090c9a19a400f813d004603c419886811222244c8a889532a7204dc23380d302850306326801f018a04f422d8023080e0304339802d1cd251b437580e7086e05ca060c023065e325407d87c30181034608d813d08b651c433081e701a2035c30d812e828753e4644413f868e1bac40441378cd2008c197815e825f02440e040f18be612a2069c01f07f60d1c1699497029e039c82084b3085a1baa062c0c5005a171c06986690c9a51ac25f8863122622ec06ec5a702bd034e0148023018a0cbc103966728f221ac4ae83230cc5031606284030045031632680dd0cd21a04489891d12a62324062897701a5031632686690d02244c4a980c5088a12fc1648b7281bb00a406e862d17a22d3ca3c886b12ba0c8a06ec64d0d02244c431895301ba03c4a3a8835169103c69cb8b4281bb2d44a998bd281b753ec5a740c18cd21934340891312a65ad4649402381b60304334802302bd034e06294752d6a1f0c5ce40c5992a4e5c5b540c180460146014801f0182014431640c1803e00a4028809f980a15ac5e6405f980a4e5c5a440238046030402f801f10363d240d04023803e017c09e845b0906008c0148073079a2eec1a3817880bf030402f84bf0b8d017e06080290c9a120c02f83f1013d0306274848300520304004801f018a0dc45dd40c18cce13a4014864d0d021b34489407d90be40cc5e74023803e008c1fd8405079a00a403e85e701a604f48b78f49037a191c0a780ed01ba030433d868a81bb19a406e40edacbe198c4aa820681bb11143f840d381a619a403e801f004610141e6815f0cd2179c222968f0fe223040a78863037a04748a085c681a701f400f8023080a0f34014864d013f599c3319553040d01f603e801f004610141e6809e80fb007c0118405079a00a403e93ab1e9202fc0398bcd1802160c2b0407d803e008c2028029079a01f431680c5805201ca03ec07d0d022474464848d04fe2f32060c5ff1a31027e326866902be19a4233835e80f319347348c170c5a1f6404f40738dee123202fc5ff1785014e1a3816d00ba1d92011d57700be007c02981c5027a04fc09b81c308fe00a4039802303fa186c3cd81d10576099c49f40238012062c03c80c501821e6c01140c58c9a55f406287b901a501ce3b9813708fe01cc3b2818b057619ccad9831f0e2a39a2039c0731cf9017e00f8053038a11fc1a3816d06e21d9400481d10576099c02f80c5927e17cc3cd8fec80bf014c00f8371001217cc7ca405d83a21dc2029c5e7003e01740d5805300be007c01480dd1102579c062879b205e53b436e838e80bf014c014801f00ba06ac06e95e70ee603c424a814f0bce19e432686190d0203b402f40f18ee64cdc3cd879128c2173431d83a881db4a94a65902123c64c743b0921480a700a402e801f03560374029888108fe1dccaf385e70cf218640628721205e46e4ad940dd8ce61f3473440c58c9a053c24a80c10d02017e488891322a2254c02f40c1a54a532c03c818b25ca003c81b40538052007c1b8849500ba1d9caf381ab029e1dcc2f386790c3219343408911122624748a8886312a6232402f8053266e14dc29887211166478c73492150c6218ec3c6857301c6560a029c01f0ece0dc401492a5299635ac810931d0a86162c071805307064034189964880a7007c1b880090ece579c0148053087a031202fcc4f227e2f0202ec5e70052007caf381bb00be030402e879b0f3a1e4492794611f6a3f842ee8bbb09d219ea02ec01f027a1934af385e7005219e402e86190ce607f4734879f2552037495285ab1f4e3f5c34287fb01a503761c0836f20420dcca6594d306150176326811d0bce185424a86811226218c02e92a501a656340be405d8c2a1dccae794d720421aa4abd8e69129218c431d879f0ae60174071904e8183007c09e864d023a00a41a3837102da4a1c24a8765060e1a040e8887b1226))))) (q (q (q (ReplayFast.packedGroup 6 0x1c02683530c7a4b3c1718d1b029e56fc23483410fbe0e944558943000e4fdc6a4408fa59e4c940968181035602c492b405f89d6023a02ec1c908960d04213940a809b01341a9882300b31f44532404d800e0134af4805907ce3d6c60f4059809a19ac003844b2bfa3372026c0592832013202cc3530fa2106c07b826f1d75013600f800706a64ebcb1e805917ca307c5eb82ad252a3054330804d26dd016600383530fa258f49d7805100b2001c67081f31a590166029845706a649dc07b833b2caa3b342538021800e0082029c00701d63372028c45701f5013608e85930bda4a82016c00723624ea432b8d5e80471194a5b94c08043161c646401f800e351200dc0891bcd00661968477047205e2003c01b0032001c22c86c3003e1594049401f8032001c016801f1022199c3618459004211fc3b995810a82026c15a832d02f201443ac8751279a47646bc931d27c2062c07382c50e2a1e4c32685b300021a044889151019a18dcaa2867a8043006c026802108ca006445b800680430064010802d000e4524326801b009a2044abe8911122645444a9896500bd0086326801b009a0064003802d102217ccad08c010b0615546024019805a008400d8019012619dc011800906da018c02984451cd21f6458a93871a11008e32680530cce111416482c100362c5c010c05300360064049877300461b0c2b2843d0046204433380930c9a55f4164891d11925b3c674918f065230fa00cc01b005a017400c805300422b8c2228059001219cc1b68e6900c61f649c38bee80b3006c010864d00ba2b8c18b80528043014c02e801b0cd2119c3e98b148033006c016804d00a6006463b8a27117e45444b28bec8033006c026805308ca017440886670042193400c85db1322016202ec01b00462044333805d0ee60cb48ec80e70266050c22282c917dd04ce02e8023065a1dcc8ec80e71022199c00d802d0c9a2f9c2f99497082e169203cc45d0492465a010c01b0041017600d804d0046204402984650cce017400c81331689017600d804d004620440298021a292119400c802117d5014e00d802d19e1014622c83fb00ba014c1a3849702da089a00dc051041a14543ec801b05f201e409c846519b101e60168d4080371934028860b2882256c45e86810f8a006c0168c0302720a7c232855317bd014603c86c300a103c615a847f0ee60caa06dc0e709c501e6a20895d1192588c0118b25005b4ebc0168457104a500c0cf802d104a01e41de80db009a0704a15875f17da03c463e41c1962a0024326829917d9036e0cf802d104a01e41de847500a219cc40e87d90a2a2c2ca20895122a22594574402d904a00b406d88df01264b643ec81c10a2a2b5a0e0c8df01264b643ec84211022070428a80928383024c3e294fb1601036e7128022805b00b441283331f4100b606d804d104a03dc9d78ebf01d600b20d0c4110151036e41280f7033e3afc9d785af0342511c3e280db1685068633480eb290a2df20cfd3af004501a60a88068830f59b46484183a53e4dec0f3417d90ca216c14640f192ca03ac23687dc81bf01b40c1404b85da0bbc37782b7009615b406f4035806a03c20bcc32d235905de1e8852482cf4a7c9bd81e082c30034267414b888e052a0afc341055a084c1e888a4829b1dbc3d3414b8f961d2c06a41438c9a17cca36405980b2024c571413f82d606f209cc53d22e904de21f93e880a70fec029412f8ca616a208dc4690271044e199848881bb20f4ae040d3809a32ea02cc35300b103460e786d8813f073c08940738a56134a011c09f0046001c03987d1000e037463f4023813e01cc0038649004603442ff87d102361f24069411b80e6115c870811a81a319a400380d121fa284a08dd5a10099034633482e716cd008e011809f17a102ee33093b6813f01cc011809f01a2115c05d882521c203dc0bf8ebe8177001c3e8807301a2115c04f802317de19348d887c512ae22a408d8bfb017649dc19d8bc282372fbc22b8a7507fe0cecb2a868d1785034604f8007175a568c684409f80e6027c06886150bfe215a07dc82526d1034600486670ad5027e0398023000e027c3e8811b01ba2fa204fc6490bfa161404f86690cfa244c4a995f6813f001c3e885850bfa01cc04f8457004619e45f687c9104a49dc89891270c321e2ca15409f8bfe008c00380fb089e027c06840fb8c9216142a780fb023719a42b540fb80462d3a068c0d117d103c643b8b8e81db409485640dd8f8a034e412900681a32d2cb048c0a818b0fac10991aa8177111c10980ba80e701cc011849d180501ce0398023018a03445e840c5800e247446480d308ce0312069c91312a6001c5e493a917a503463348a13194903168ba8c7c80e701cc4bb88c7117a001c3348acf14263422039c00700462fb41f3807281830b1c06b40bb87a2584a052c14b0375027e33482c8805b001c5f640258296073c98d4023805a27ec00480250c7a122c011402d804a001c68440238046349a012c025005218f44fd802d00120b8c2f486670c92027c15f84450d62482a04fc5e90cce335428b8c70805b4b3c0a789fb00120be43ec94ff11fa24543814029a59e058424086772b0a27ec0e6866103ca153406b807b0c8a4d8ca0f81ab034e4b64aa687870f02151c2ba4025804a00b401495191a81) (ReplayFast.packedGroup 6 0x355215fc00716790aee0038d2c8567001c6a4429f800e338214cc007181909fe0038c1484fb001c5f94277800e301a135c0071651099e0038d3e84cb001c6404257800e341a124c0071631091e0038d108487001c67a423f800e2c8211cc00715b508de0038b2e846b001c6464233800e2f5a116c007194508ae0038c96844f001c6564221800e2be210ec00718d1086e0038c42842b001c6194211800e30a2107c007178908360038c488417001c6284207800e2e7a0fcc007175507ce0038b8c83df001c5d941eb800e2d8a0f3c00718b907960038c5883c7001c5d841e1800e358a0eac00718c507460038cd6838b001c5c041c1800e338a0ddc007199906be0038b388357001c6a941a9800e33fa0cfc00719a505be0038c9a82db0f640a8846701d607aa0b2c7572c41058e30f869e827b59c4a6141399046487a09ac65f22de0302067c0cf16ae032c5ad40cf818e032461340918852408a01dc03b0006101c2e8813d00120d249d584ab019e092430d8091037504c632f9522825b001cad29514822f208c14240d78b66454c00040c1825a009a014c0290e02437487187f7226900a63dc890d21ba44ac3fe90e4804f045c013879b01e1009e01380c1037206b401480030012035c206829701e3001cb1e85c481af175c3f4876f02c5030600380c1000e00ec01383cd000600244fd963d00521f4409880f1000e58f43e88ddf1fe23e74288879f1fb900a6003963d0fa2401c0138003001200a430a81ad03660274206836d0fd219443a9888303c500a6003963d0fa2000c0048027026a103412d813902de05940d4802901ae4d8a014c007004e000c004963d0c2a04d43e8840d04b604e433980291cd2176455085468277001c64b8d3f287e333209cc0030012185401d818d09d63cfc6ef8fe91fe204e49488f730d9e49bc3f983c9000224a4409871f0de63ffa09cca950a9104d6003963d0fa2000c0048027007604c6200836d067a3e72013c027022f001c060d63d2c59009e0038003001227ec013813100761f44b1e80c1022e56fc07890e321b6437427d93832199045e0b887e923b504460b886348183000c00489fb0ce6009c098803b036a044402284cf022e19849b1856701220302088c007035e58f43e88673026a045c04b8091027256fc07890e3218a0444278879f219a53642e78e69239d04e6a1885d70c6a0d3c3bd876b0dde3d4a09ac0072c7a1f44805828f04fa18d4adf90868263027408bc00702661f44b1e8fb0804f001c0138003001200ec3e8963d022e56fc7d84117800e58f43e8836d0bae04e43c481310551009e0038003001200ec0e5818d09d618540e18135038a05bc0b8813b004e56fc3e8963d1c3e438c0b690dd1d26205408b92e081e3001c69b8c9b19fe347cad280f08317001c67a87c91a9105b60b6825b04da4dec81c416da6aa0f2449490dd102643a4379934d262e40e494890c482c713942f04159800e325ca0d8cf4829f001c42a4143800e58d2008c93b002104e6099833d210d04ce003873d19ea0fac6284131800e4a443e8963d210e384484a95bf026214142eb8787214d04c60038d3707ce33fa01dd3af007604b600180090c2604b201dc1310076117400180090396082c339836d065a1dcc734924b23b104c68a48029803e001c001800913f603dcaf48029025f001caf48bf306fa3052014c007025e56fc01480eb091a07bc460862512a646c4686412f800e487c2eb87892c7a1f444b680d319c20f9c8184029800e034c66b8cc50cae0b52001c007003251540014019805239ac00380191a1903ee0038d0c803300a411a80188163001c60d4019800e007c01480192b7e02c40f285712b4a026c05b87c501e3112c24380fb220502de0038d2a81631f14003801f003256fc01480b701e2001c96782f9029e1f6409780b113ce3492097c0070896323465189090cae4f1c45640f1800e112cad280f10162440c2438d2501f718a440540f1800e32345eb87df27a502de00380192b7e007c014803b08ba112c05b833f01e218047c182110e820d948d7923880331f140148019003e01341f381e50ae2001c22580fb1086307c7ad93a9083e504207dc00708ce3d6c6b1409b800e32a200cc7c5003e006404d83e7016203360038d5a81631d2c06582d127f5026e003844b19460f9c32b8397101901e622586570e964a5421280d4809b1dcc23f8331048a100410a9615063e1f9c15d816308710066014877308ba0ad401d80b7068a0cb400c80f1069a4f3403c800d278a1802014c029009a0144a2a8cb90fa21f0c0984051809a5064026808f009a5154014809b00a2503c222815917d650fc5e44051888a197ca2a845d03c604740ac8bef0bda0144a7c409b809a00a4a2a8cf080a34914097404d8052013404980d2809b0134171804d264a4b3c0288f49275610641214051800e0134014863d19da56fc67a87df1b9a3442026c0070052013402895e71a2101460038003000e33d4003844502b22fca026c029009a02c4014809b00a2001c64b8cf5055a1f0cace40b180520134003847b0162026c9d78cf48163117409e834707f6490a04dc465056501360268093800e000a026c00719da28ec5f94029809a023c014802d800e3372014c093009a001c24183530c7a56fc225923b1182254c014802c8127)) (q (ReplayFast.packedGroup 6 0xe0c3874163a3fe209c02c8163033e1a0c6a5883f2db505be02c8b2a818b21ac4ae819f23222e8a034c09300b208dc0cf8ba3288e06a202cc05900d20314412857b289a31e202cc82506a60162034c16f00d20cec062882503b606ac0cf8ba3018e05bc1f58213104a031403481db06a60cec161819f2c720ffcac7940f2af6038c1188e588357067c5d18c570e8e31520b7c06906660cec062882502de076c0d5944d1871076e161819f0cda184ca89836283570314a26819f174611346598be919fa031ca60846d055a03ac4378873112a212cae5416f818a20942398311286a33dc9d895f5196501a606292bd080a33e406292bd07fe34742028409079a067c5d1844d058620941a0816f04260ec40d5866d0c26544c9d88d4d0e9601a20d5c66f2b1e11d473595792af64d6cb1f416f87fe3474204819f17460ec462a40c5904a067c5d1816f0126076c063953310ce219444c88a906de0314a0381e4833f03bc6999419035505be9d7816e82db0eec7c640ef81de503c24180ef05822e8c09a810f02da0fcc0cf808f17ba11948188c0a82db120c07782c1174604d4087816d2ac600220b6c10f033e03bc411921f02da3474a558cd08583067c6a58013199d0a66411866f096d067e73580ee824f503c08740ef8126120c07780c1024e0b040ed86530d7903be1c8846308ca119c68e819f01de0a621c8cba32a2a076a1aec391226e0d7489d439187221fb43fc9132872344e43f7912c86bb1fcc898412783520b040938236811f023c1ae438d8c6618e21b5c83f170903b68488edd01da52c48564199907e2e9c0638c9e831f063c0874191986e06440cc420b84160fbc1f482428417082c1f2821a800f001c11c824902560afa003c00706d607ca1c1c38316d90d8e07183831ce505b690f816d1a390d7e3ae87a281df03bc992435783aa03ec109809a838b0b2411d81c4868b0d14121844303e50d1621f8449040d0c1612b815904c909ce01082c684db0b349c5889280a7014c058412181c6048201bce5f1f563ea47d78fad006e3e8a090c1f91cbd020e224834107be584c1b1827304e21f1c38d8083024107e641f81f90459096617b82512bb507be11982e316e105e60fc80cb05c609fa077c30501de0634049947d022103be049835f05f2024c077863d049103be3f38773004e19dc077847d03de0d140bc826d04b107be1ab848d1182218c4a99533275207ba1abd1a116e10d3604987d504850d2e04980c086930d241a6834b06ae38ba1c3d1e523d50e1613293fb04ad0b3e16783ed07d60882167c21b07ea0922146c1270bde0a320acc0270182056412182cf03e505663e280c1004e056416781eb042601e2167c6592aa5056606082070cb205641c2889a82b30b0c0ac82ce870b20eca3541f98196031c0fc4383858620fc0638ba087031bf498c4187907e061c0638b9885d71c8c175437da65e1a6a1bac3d907ca0b1a1b9c243056617ac162436f8f8a06a21b5c125048d0b562cf82d486cb090c10382c507620aca1afc243040e5824159434f83d603240f3426da3c6246441042618eb60d3a12fc2611b7e3b4412f8eca84c309b46dc82611b6d09b6136888886af0d3427b8e3c869f131494c434d86920d2c28684f51c610d2e288850f07ed0d2642e96810a2613f4886431f8a4e4d4a176c633205900ce16b841300661052168c4290d49066e16886c1135229aa0c9d0c321a21564748418f90ea064c0c7819b1e75064e6ec81931b8d0b4636082d10a0a13b471842d19c5213e487a42ab8ea6513a14fc827243d085610a86971c11085636b850909fa42320e0ce0b0382426c289909c838313f427f90aa834351fc0d0417dacfa0eca091c12302fa56320a5c7c30ca6501206ac61721410046199801081a707ac171820e80d3196c06a40118676209419c834908ae01a41ab8349104a4e541a48457104a01a49b482d101a60d0419d821507a20ce4183844704260b8c17e846b0006070414f81c90396124418a8653029622940e882ab0cc2004421d936f0d5a4d5a034c34905c60bf419c8307063e115c19d821505da022404980d32caa084c1f48e591ec6372c1cd80a7031640447a8807109d63cbc7af80691ecd0d260498339060e071419d821501a6212414f4255a6d20ffc2158254867f4404a4a92a4863f02fc06591bf03a109de42080c716f506ee23680eb0fba53020cccc371b8e0664776418b808200fcb6a41338bda0afa088c61d105e013618a8518804f0cbc013834d04d5009e049834f02220c7c013804d067e0d242218a2711820f9c4a994f9048d04461a7863d069e024c0138207048604cc1e6827706be04443f4818b0566091400095dd03761fdc430846d01d60d2c8a8862b03e10d7e6a180930486009c103835b8e8e0aca1a7c093061d0d361f3809304910d261f380d2867f0f9c0f9432f87e60fb4049824286571b7c37287a8864f14d402284d285ab141c465890305a90c8e7f185b51f95001e003960a863f001c39e431d800e213a18bc0071085043e003810e83b7001c0ed4315800e58f2189c00716a90c3e00395be861b001cad2430b800e2bb2184c00716050c1e0038c7285fb001c5f242ed800e2c3a173c00715590b56003860e85a7001c6b342d1800e3312164c00717290b1e0038cec858b001c68d42c1800e) (q (ReplayFast.packedGroup 6 0x124c02e81c7038a35d202ec0210356112c008833900ba08d418084690c5d01761718021003606ac2258011066601740e282c908d20d041e8938b2c562234449889f04e257bc07e811a80bb006c0d5844b0022031c166889311364e2c41d93890575008600d80070356112c008805106720cec10882ad004207a402d80d3041a071c063826c80430cec00383390422083c00880eb08da0724156801b0356112c1a9805106661f1401083ff013e198422b81830fa203dc766402186a6083418e83d51149006e00381ab08960d4c00883390676006c10882ad01360c5c0e4846d01d6036424d83ff00420c7402e889123de087206cc33b000e006c19c82110356026c18b801101d611b41568333013e115c0ff882507aa4da4106409f842207ac32d80c70252577a04dc01106760ce400d8211055a001c0d5844b00a207a402d80d30042071c32d80c7271621844a881d906c25ad202dc47305c60ce4199833b0311006e0d582130672026a003c051000e19849b78339000e06ac028833b023a006c11083090426004422591bf017e57bc44b87c528c9006e0d5801b06a6037418a87d10c463fa200dc00705c606ac1a9833301b2172c19d859d0672115c028866103060044081801b093612448df890b02b649fc04f805b0821027e2c580eb1b6a3a7404f8253032e1d3c74f8eb306061a1a081c1ab06a60cec167401b83da083c0a7801a816703dc6da4007904a06ac19c833b000e02cc0f54007800e06ac10981ab06720c2419d83530246181c11340078356112c1a9801100a20ce419d81d3296a3da40818dcb267256bc0038ef083af031c0eb4103820607d40f581d7042107d604483090472075eaf7938d2a65074e0d5835300a20ce419d858b014e074c6e5937b000e37120e9c08d011608820c4d16303ea09542a692490c624a343cf95ea80a306240288339104a214a0c4d41900220ce40498051062a57d404d41058cbe0b6a028c051021e074c19c83330676033462d8c9d011206240718ba5089a031c0828c0f2a3a4cac6d2418998b60b8c9bc80f7181e03ac0c44051819a0cec62d81d31052014419c81d7274a11cca1a8ba5193a34846ab8d01038e113423487cb02bd075e19980f7181e0ce40e9882900a2038c0758ba5193a031c72340518cbe01440eb41d3866600440e9941916f50b6e00181d7a76a00220c4c18d011206246da41d383a60b6a082c0eb020a075c423862513950b6e19c8333046e038c33f801085a70ccc07b42b9ab763f4a042c70d010909ce3a993b483673bdc15c41ad9062207a06bc3571f963f8c17e8fbc803309cc00c81ad03720b4c9a982db0d3e00242c680d70cde4a041ab81b326b61e0c74a957a86af0d5c1a483871f6d0d5e7e482ff1f750b6e411801885a709cc00c81ad03720b6c1694323a76a0b6e3198753270638d2169c66f28bd0ace8188bac84e700640dc90a084370cd417f90fe840f424c84e82fd215504ae84883492119006600c83fb01f600641fd83ff0182086c103812b06b600220d9c3231e7904ae1fd83ff0182081c0dc81b305b61fa41598f4d0256211210dc01907f60ffc060818ba342078a070c38306d60b4a00cc0e1080a4ebc805821b1ec210149d7900b0436062c00c83330022558429f421b880a4ebc1ab418b83160b149d7840504e6402c3518f608317120c070401980320386049840c8033101410d801903d64ebc059d5a304210066202821b275e06b40dc81b30396115cb6a818b00324dbc00486610ea65aac07096370166285a1cbc4eb0e3d016628480588723142c02c43878a0e0162046c08d00b10e0e30180588703141402c437d8a0601621bac50f00b10dbe2fc805886d717dc02c436389fe01621a6c4fd00b10d2627d8058868713e402c433589ee0162193c4f500b10c46279805885ff13c402c42fd89de016217cc4ed00b10bce28980588583144402c42bd8e3a016214cc33705310aae13a834c853f184c155405d88d601720bed2fd02f90a160c687d680c301841c0401986a60062028c2f700a1059619b816485031b7c193427d86860a1213bc0b9057908564118fcc8383016410a80f903810926280805882f30dd40bc42418c0a016206bc0d71f7d08fe336837c8117022c02c423784ee20fc6374231821e49e401d92648413234c1b541018c8604046de8e4a831f06f40c741e5aa0621c442d85fb07e6068a0edc55b085d06ae04980fa82472dc4108826502460c220cfc47d23ca0e1c10483930b59066e17983f507e20f7c58d4101820203fc6d44179847e0f3c12441778a8e0d2402c416f821e095c2fd87c5095a0be20b1c1931d16155c74641518a86066c02c4113866a0162077c4bb00b102ee2e1862b0b8101e615687c50bf60f1440388030dea1f643ed849f2a9a222c3af82ff25260184120405b85020f0402d811305f9016e119827d041e053c223846f08ae03bcaf78897115220942509369079a0c2c3e2807900b602ec13f40ef817e46fc0bc40c5846a08440bb826480d3183402cc05901de34ca02cc0591656067c5d180692a2e353a034c069104e054403491ff08ea03140b18cfb0f1651fa0b1c19f27ce2e8a0a8c0692b1e1f640b1816f10ca20dc02c869f0c3e0a7c2e98d1d07c23d0ca0081511815058e0b18068835357841ae4163ad96067c18881630d06) (ReplayFast.packedGroup 6 0x64c0ed8162814b06b440e40838106375a044cddb01b2376203dcfc51fc203e49408ff50582378a03cd1f1035247aa03bc1750bad01be7d28fa305fe3eaa02fc8251c49015603d80770795014618891108077043ca0781ae8073081c09582ff070e426a00fc09301f6062c00f4027804e163c016c0930057001c0784027804e163c049858b00560304087820b1e9e00b4013858f0126162c01580c1021e082c00f832d0f3e1e5c0a181fd11be518400486311336059c13f8233029e1d2c7b7402d804e163c049858b00560304087820b005a014c07b84151d5500b625880270b1e024c2c5802b0182043c105801f0afe03ec01681d5026e022446288c31096216c08480e700721bfc004828d03c100e60ea840b016e0964700806f2bb500ae2c7858b019a163c049858b0056007c01c81f3204e4fcc4ac403981260f341a287428057163c2c580cd0b1e00ac06481e2805700ac2c78093004e162c01c80510076079c0ac821080a308ac0ac82668077163c049858b004e00ac01c830507c6048201cc58f004e162c2bf81d50072078c00f80930076212c08380e7264a014a01dc867118a0aac12b813703a100e62c7857f01b615f40f1402b8b1e024c013858b021e082c01581211f1a0cb43cb8fad0072397c8bd967105c20cfc0ea4039821e0d3c0448dd10a5e3e8c2ae80cc8057009c2c780930829009e2c780930056163c2c58039004e014409d40278056162c2c7802703f2038c395825b05ee0cc47408e890f0e1e4c742811b1d05009e01c802b0b1e162c01d834b004e024c00f8051066206dc2c7858b005600e401d802701261cac00f805106620bdc12d8395048a123402a88c1045a157c1324055891a42e4833895511821be411e825712a6457491789250e920e5a028c05112aa0332028c22d04ca0dfc183403b8f3e00e42c780270076024c060918a80771e7c01c802b0e56162c2c7803b083a024c0878027003e0db4222848d001223044cd895301620e14b14816e8077163c01c802b0b1600ec1fc8401021e009c3c3825b0bae007c00484451336123409788bf1182230c44e88ab12a620dc1c29629245e0b9c11681d10e921d142328078807700e42c78027217900e601d83c100760ff4003802b0e56096c2c7858b01c607e47408e7700a21e1c3c98e851d061bcc36487ff0ff60e5c73f8e87125214e4295851f07920aa46d38e791cf60c9401c8e4e80a3001c1aa803b800e00ac2c7858b104a00ec07181f91d1100ee412858f000e00ac395858b05c600ec2d3877329da55ec35d835e807703dc0298ee080574ebc2c780930b1e009c0158051066e00ec0b692ce80774b643c3954c8057014419b858b031a0274091803b014a492484082310e56096c7d08f971b9e3de472e87930056015437c8f9900be1b24a6340a5866e1cac12d82f711be1dcc3c98f971f36046c7cc403b8246027401d805129be10040b4961b24920292091d32500a30cdc2c78123056a05cc2c78093066e048c2c5805102523e843c3832880a3591419b872b04b6162c0c6809d0462373c72e8fa11f2e00ac02a87870f26017c7cd8f9907921bcc36480508253043c8c58179058a0f4c121412381ee014c754411b8de61b244a091fb072d040e0458de281fb374c17e8e3281bb39141c38e2a81b30e1c6e940d39baa0bf46e94029abc200a2062c0012c4e1fdc3fa8fe28007000c00440839fae0e447dc405b80b6020a04fc1570ed63a5204dc09b0b1a038c07b96488137560c93d8d9e8107374c6ed82ff1ba901d67e08fcf05fe3fc2030c4cf01ad0176203801880af035c027805680b7016c7de83111f95016e1b183911f6d00be017805d053a016a02ec05b0032029a02dc05b06ea0d3484c8799213d016e702832700b500be384802f0a36139402e837500b2423c3cc909680bb380c124805b80ba381a017cf6104b60a74144802f1be6016c70182491c0e0a7402ec7991c25016e02d83191c1a41746dd805d1c1e1e04709405d8dfa018417d893c80b7016c38483931c91016e29685210f061e3c6d38dbb1c1e383410b915f00c100be144837500b600bc3cc9060805f096c02d805906ea00bc3cc908e805f3d8401782010dbe1e043cc878d214a428c37e87310daa417476d8061110a47dc2c082190f561eec1a987cf214d016e02c8375212e42a429685211581014649483968043002c269401b9fc23f141be82f905723fd2008c0111182254c2229399193d00461168483091a0fcc1ed810f190a04d49d2873b2cb62f3a003c051281e014419c833b002206ac1a980070036008402e8205055a0abc158807503d2016c0f78301046a031411d88ad1162229c447808280eb004402e82ad0042006c0d5835300a20ce4199833b013608cc07582d31d49017619d8333067201440d583530042001c02e805b01360ffc00d80f700a6228a02ec021003606ac1a9805106720ccc19d805d013e01d404dd4b5201608bc3cf858b249202340298dc080eb0cec19c8051002206ac00d809b00420ccc1a980d32ac2094403a8e17269622843cf858b011a37c2069c0d90f8a034a06cc53f0469034e22580d303ae0b22069c46902bd027e008809b089619849b791bf023a02fc04f83eb115e0da49fc8234813f0d4c18a409b86a60c4c330845703061f4418a8d9c80bb0084199833b05c6)))) (q (q (ReplayFast.packedGroup 6 0x1f441eb402980c20274014403f807a006404e806101ad00f60de87991e9a3f4a00cc061007a00640db403d80c204cc03680711c4e18cc09580f0803305c400c8061031a060404c804102da06fc01e803f1e263c4478a8f4d070e3c5a01fc5b1007e1c640e885d900ae42fc3f990c680af0b547d4403f80ae176485d803f2191015e7d58f4d0f3206a201ec0610032060402081bf007a17647a680c4807b0064020816d008605c40308fb7007a4124784803f8b3e008c60b403d80823be40308171013200fc020802500ae0a2c7db86db02763df47e48e6304ba167c8238b5f10fe032446a803c80af006404c806100ad074685d90c921960b547894181804e028a0b8c17103a200647d24171850207447e587ff050201840e88045222605c479281a71c4e060429792b903a505c6099806103a20a04889804500320474498817106b2074e3fd911483a30114038851d0145072600680150145071e5f58c1718022fdc1b38b4c838b088c39382a4837b01840dbc12b020d00a627293830051007e9e8801e807300e400f4035806a007a091c123003d06be4e7801e811f023c00f4117822e007a09cc139003d00b6016801e820b041400f41ad8646007a06ac0d5003d06ae139801e813f027c00f41a9847e007a0cbc215003d064e14c801e83170e3400f41899aee007a0c1c261003d0606176801e82ff0e6400f41799b26007a0bacfcd003d05ce1cf801e82e30b7c00f416f8302007a0b6c3c3003d05a675c801e82cf563c00f4163adb6007a0afd391003d056eb65801e82b35b5c00f4157a54e007a0a7d4bd003d0536984801e82874de400f4141a81e007a09dd257003d04de0fd801e826b47fc00f41338cda007a098c689003d04be308801e825b185c00f412b9046007a094c671003d049e413801e8227163400f41078d3e007a07ec69d003d03c634d801e81db1a5400f40eb8d1e007a070c65f003d037632e801e81a719bc00f40d18e124afc1c98320818f3c640588064818339ac00f40af8a8a044a056d2dd003d026e0698dd91f920c447dd405388ea0682025c723029900ae045836f0349009600f921f005605c433686130d26026c02983c729a238d402083710c7e009402580c08137487c01586930c2605c40e183fb07fe1e64060809b0c2606f43368e35022618fc13d80248137184c0b881bd03860fec1ff80c12cae49442eb409385e60164884406981ba38fa030c613003d014e2008018805705c43f4829f0055012e1ff81228073001c52396ca806b1154414824f2579008e01180271cd6024a011c0e11046008c0f480f7283202bc01380e10b1a208c0118105021e022c01a81390012054c0f2403588ce008c070858d10460414087941903d2009c1f9810f011603dc1cc80fd1b6a3ab475580a7053a103c75a813105fe05043538eae804700d401c80090cd60384013839f03d203dc2c6857f0096119c0308ba519aa110c0758023107202b41e680c700fe023464e8c5b066e014c083406181c2163401a80390012012c233866b004e0e7c0f480f700c22df413a886110d645444ae81f129f205fa030c4670cd61634013857f01d61a4441c80ad107e01fc0468b5d066e11140838023079a014a025ccc91a722e6ca60837710dd00e601a81e901c216342bf8139007209bc69c84d5173500e6233803900962df41dc8cbe8097119c075869117220f6c159403988ce34845d2844307b612144608953272e355a01ac1e901c203dc2c68007006a048c9d7847101c60064b24403581c216348ff876b0f06001c0f480f71046009c03081390522026c06887d1006a148c9408038806b163408791ff0efa1e0c0038027006a012c07180688097115410f804a806b009c2c6810f0116001c8ff841104c600d2068c0270b1a043c04591ff0f061dbc0038403014e00d40be884d022659c48f540358b1a00d4b6d409b8272163408791ff0ed611d4003866f10461a3c0688123275e51fc0d088052db6082404d81992b5e0d42030c0270c3e03842c6810f0012054c013836f03d201848d38f3a80c303842c68027073e47fc3c1806080d301a48c040e1804e024a04ad09f05fe425a029c269004e47e449183ad0551013604a824b000900b630b8126803f00ac016804d0006007a026c02b00a61874026409380561864070804d81260132070c02b01c1021e078910501da38fa029c82f02661372015c093010e19cc25280070fa20c5401580f700a63b7a088c825000e49b2043c7d1062a00ac0438111003e0db406085af07450446043802b022203040f18129025a0d92094c30f0486091c186903082230c3c185826b057e132c818408780560c543e8832f031a3ec4207836d00a60e8a015c02b28fa024c0948111035d00ae0498129035e021c049812900560dcc0d7408783c2021ca5582c68253024c01580c1003d00ae2408007104a51fc0154123800e4af2090ce7720fa03fc76a40cf869a0d2417e8dcf1f2e4dcc7c74035819e08dc01a93cf2b3d046e03485ae820f36ec76b83111db1034e0698059069a3eda01ec03d098503f6137903101f705fc60b40f181fa0d3402c90f881db0c4488b402f805e03b473f40db8022324206ccdd306fa376a066c3811f79014602880cd05f20d0c71540cd9c660e0487c40519c7601447dc40b79bc63f141888fd28163) (ReplayFast.packedGroup 6 0x5409587a10f52030400580f7020214cc2bb810f22f201fc09780090bce001c3b580d3005a061406f9365072a027c00c801d039e4ce408c86c70fb2154412d8337051e191407480e1008500b672b8f5701fe3a82007c017005a002c013812b0f52005c09780090bce001c3d0875f0182003c00c87d9009201441f9826f216e164c6a0405187e6001c5e6833707ea2ef2024c3f304de300c85b81bb07b9003e06080f70012001c0958003030a0fcc137864b1d45002e9678141004e04ac3d4800b066e005c09780070006043c0b7800d2ace0adc00784db0509003e0138017025e0054017800b011e000c9128003021e023c060802508c2397c7d38ef51f5a136c2ad8064801705a40609273004e04ac3d08017025e023c01780150f52001c3b5875f01a6000c19e932501ce586c0168141004a09f422f809f001602140078e7307e6061a007c00f1cbd010e72981a30162216406d88f90176010c10c8353018e01941658e50808721e443f915d11aa4b6c9429068805f00bc0218027005100ce001818501ee018c77481950b5d00be0138029004e04ac3d482e1066e005400b812f000e034c0608003005e00b407e814101ba45ec19f8072805f009c09587a905ae0b941708017025e1e843b7876b01a607340b48481259603c43da87d12c2e019c767952f2ce1005600b812f004e04ac3d480070f421dbc3b580c101a6000c00a802f039a023c0b480550092080c0194049867a038c14b819d02a21ecc2b7402f802e00b400a802702561ea400b812f001200bc19b802900870504071403187f24a24014845e805f030407b83cd0bce001c0018413067a00641d587d9005e35ba00ac3cd004e04ac3d48017025e00242f3800701a603040018015082a104c19e8353013e00641da83b70586060c11487d9021e4b3c07b802f008614cc0748ead00620272021c0f7005e097c039402f84de558c0a58c16805303840a64015804e04ac3d48297002e03040148019076e4b3c00a4029852e04bc014402580060092014c0c1004e000c00a8025a59e0086ab3816e802f009c0db400f81c602c406d81870a5208da005c22305e20712001c0d5001e002c00b80032b761e74089801f9f22033c7ca4003801605cc06b80170006044c9404003802e044c0578003003705840b74003801600241b5801b0016005c0018113003e50ec060802317be300c5a78013181d007e0118bc08037023415e8e3c803304ac0ab4017801e06da005c13300c205e400b80d502fe005c03080d502664a0441680290256030400d800b005e007c01180cd2a0d002e00b80d50846018407c812b250220b401484cf0182002c012835d24ea59f400d92fd23f20a8c00c88170f42008c60b807d0f860082017c4cf001659f407c9281067a070492887a28053018409f40219b663a5c1798e98803759f497e91f902fa0b4400cc94f0f1600a200bc0190256035400b806100d1006600b806101aa006426b80d6802f06f406a80610f32005c7a681ad035205ac0d386dd004606cc60b401780c203540de8799010e018406a81bd0f3204143ce87830f1e044c95f852123e6483c06896710356070c14982ef005d005607b904e801f005c0968061001e053c01091ed2b76032404186b3002a05dc09880eb02264df2007c12b003612e40968043028201ec096800f0f1610d2021c12d011205042b4401b802e04b402880ed025a02dc00bc061000604b40dc81b50246006c07681310226031400b8023009205d440f8e95182e10c42148df70dd6189c0e380ef1f81005e00d878b0efa044c0968783016a018418f80c501d604c407681b9036a000c01180490ed6033417780911af2010c056801702ca16448e5862700e9005e0e480a30aa2005c2dd40cd822601f40b140b580c2006c08980eb026203b40dc8003025a04f4071960f2c0202d419b8d790c8a166ca0f87b1019a1e0c51940cd803604c4075812d02260184001813d01c60cdc6bc9601016a1914b07941f01da206200dc12b003500060b68000803701840968141018a006a028c12b00a1020e0968061004256ec04180cd01b105de6c68d8105fe0e446c2831f1ad100fe092803e82e30a6c053416d91723d0a035c04500d504562f38127020e009c0118241182d027694291bb153500fe04e803e819b020c16080cc81e3034c0524073989a2f04ab18c60809f03ac098882d009e15b42b180730c8a1ab4078811500c2166a007c11301d604c403084cd099e1ab4355800d001e1cca044c11300c2022209dc0eb0262191492986ad099903c6027811522d65a9a06ec0e101ba59c2010c061029e47b43548020819347b427080170d6903162999280813b027419a837d1e39027679382f91e41017602e94a281330fcc1f08d1680db133c03640939d5e0bfc75a4089899a133c35686ab001e166c09880eb001a1544aac40578112015c1c882f31f7501a60348093225a0e44882406d80da446c87c83911c65025e32091a880db01b417f83631c5501b6722831122110176006873680b3016402e837d05f2446202ed0f7066a441a01fc03f1e510166891821b221d015e0448fe300b23ef201fcf2305fe3c7a014c0f9099a4a0426786a929b605da00cc13300c205e40148019013a025c267403d9d5a3acc1c38eb4805300f400c809d007e4e0c030802900ba)) (q (ReplayFast.packedGroup 6 0x9c006800b00224d4c1bc8056801700240028129039a044c0138011002e17540bd930f001647ac09b86b30029005e00281290226009c001935f13160ebc3de92490bbe5a9c0c7400b8022009c00281cd0226002409485d502f64c3c8f586b30016005605e81af00f1002e008800502f651f400293230862009c8f58113074e4afc00680090016000caf08057014e1a9c050837b081d0046002800d0012044c013801b004e035a006c0050f061e640724009800a4c94004877d000a03b40724009801603ac0028129004e07340088645002a00340018017001203b43d18019131602ac0ae831b0b92025c1124019804e03b40058011001a1e8c95d800302261ef4924806c802b000c0138017001200140948113021e029c00c400d8006009c07580050252073432280170012044c08787830f1e005400680198c3e494ca3e898b082649240a28190801b000c00b8129001a0bac39f82a70969005e2ca861e801b04a40e680030019005609481cd00061ef4006c00d131500460029325017205ba005c00508e6049c251842d0252561408982d902b602a4001802700161e0c9078081289603d43de924901724dc404d800502b60734013800301d600362e4861e801700142398127094610b4089805f05b2056c05481cd004e000c00580eb26d6003402d80a70f7a50e414380c304ee1722006c005024e0b640ad81cd0226009c09d805d01e61e8a005c0e3021e0034005819904823822006c7bd2502067c06b400b9b6236bc1a483871b5a0e9c6d540098b2e187a002c0c1001600240018113021e04540a1815f008e049c00380a9004e022c0e590b3000a013c05386a7053a025485c400980462f7c60184650006044c0878c0f004e022c2bf8011001200345e840098afe000c089810f0016009c04580231806004422e8015118a230c425885b021602fc0ef811d00122fe41ec811b034900260018113021e009c03b8009004a00aa00acc03240a2f7a008c109109623149b3400d8196042c4258025118a5442005c00b0046001c0938113004e000c00680a7029200d403e8e72801b009c0018113021e002c09381028017009c0018113021e022c00580f7002a003400b80ed1bc6002c001811301ee009c00a800d002e03b40a48e730016000c089810f01ee009c00a800d002e0094076826f1f42000c01380a702261e5c968828f066e59fc41f8010802f009c0018113021e022c6ec80a70292399c00f878b05060cdc0ee8236801b009c00580150afe00342a540158006046a006c00b0006009c089810f011603dc07680251bc6044c0138003014e0524353935300e21da40068014801703dc0018113021e009c005808b1ade36d41d386a726a601c47a6800d007a005699981588017006405f80170006044c0138015014e011426881650015006607b80030226043c013808b1c8e05246da401781ee009c00a801701263ab200bc003004e029c089814901ee05c43c78799052a0bbc72681130015005601380030226043c04580b28017008c03e400581da378a000c027000604ac005800f00020624002840f082a0054069812b1d2a1dfc6bc81930032030439c8030802b000c000800f004e04ac00b8189000a103c00580d301823a543bf80f70499001600580050efe065c069812b1d2a007419b86bb0029001600e872b002e0004007800b0182009c00180f700420a8400282e90326018c0904021818204ac0698027004204bc09c818b0af1008600e872b0256009c02587a7002e000400780c10006002401091e1126e172c0194021802e030400e872b025603dc000800f0016034c001809f0032047c3f1804d0dc61f640878021004a0fcc20d8eea804b0fcc137402181ee3ba407d8dcd04dd005e005808f0002003c00b875708be045a00bc12b01a605a4967800301ca1dac04f81b100410006005812b01a6009c00b812f000203940b4848100aa1de49898025013e1b943738151005a0e3c1db92cc805b12040478003008248949664025804a04ac005800102d203943b58017025e0056abd8014804b04ac0698001002e04bc24081cd08b2029415b816e8003050400b812f018203dc00e872b001604ac0138003004a0cdc0c98d790f4e0614016958708b2002416e80dd01e2043440b8000805b009c0a64025818203dc0058027004a065c3bf802900590096005801d004a526409580d30bc6529c00b812f018203dc01387eb1d2a0fe41a3877f0716116c016c0e32b0d009600b812f00161b9c09580d3013e529ca4c87350fd6065a00ec0c1001e002c09580d3000600743ab809f033645da00ec33d1f4100560a0875c801f04ac0058167022211d409a80070182009c0c4814127821cd4071957b007203dcac3400b801604ac0698725013e003c07281690ed606c4012400f8256034c0058725013e1cac001800f079a066c003803b140a168a007c12b01a6002c392809f000600740c2872b002a003c2098f34801f04ac069800b0e4a027c001872b001d00760958027031100560958027031204ac069800b0e4a027c3958003002a048c00480c1001604ac0698725013e000c01d815502a6192c60b8bd908ca40c200ac413001f001c029400b8182009c0018017025e002400a802f001603dc00781010a6615dc058810f003a054c607401d800600bc0138017001e) (q (ReplayFast.packedGroup 3 0x4d4357832b02ce4aa408884030e4e051c6848b15007e2e1a000c141000a00a4000800b01822df4232800305ea043a005c003021e542c6ab80c10002000c087950b00263362000cb9b0002000c08780090bce04ac002861f1a82487c04c81250f864e5c24c895711e609e41be90d7224e4e9c79540098256041c002c0270006044c087808b000a023c013800300121e743c58797000e002c05392d1051e0cc43de800d0006009c053825b02260524002812903ee4c8c09b91c7086211e4940838900c600da006c0050252000c013806b03ee4c8c09b936b238e10c423c838900c601ba005c0090f3e378a004c0090226) (ReplayFast.packedGroup 1 0x8007001204ac0028003001e04d40b384750c3e1abc954921f06560684201872700161f443e28058801700140958001000e0024001800f0c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32692 : (runProg 6 (evenMask 217) (s32692,get4 s32692 0) p32692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u60 Z3074 60) u64 64),(R (R Z7484 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4262,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨Z2255,(R Z6818 u24 24),Z2255,Z2255⟩⟩,⟨⟨(R u8 Z146 8),Z3496,(R Z7637 u24 24),(R u8 Z146 8)⟩,⟨Z1020,(R (R Z4523 u39 39) u103 103),Z1020,Z1020⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5438,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6976 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z360 8),Z3724,Z7748,(R u8 Z360 8)⟩,⟨(R Z1171 u24 24),(R (R Z4958 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1829,(R (R Z5617 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨(R u8 Z2043 8),(R (R Z6310 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2871 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R Z3263 u125 125) 127),(R Z7502 u24 24),(R u65 Z30 65)⟩,⟨Z923,Z4327,Z923,Z923⟩,⟨(R u29 Z1474 29),Z5315,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2293 u124 124),(R Z6838 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3540,(R Z7660 u24 24),(R Z189 u72 72)⟩,⟨Z1037,(R (R Z4592 u39 39) u103 103),Z1037,Z1037⟩,⟨(R Z1655 u80 80),Z5475,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2487 u80 80),Z7057,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z465,Z3773,Z7804,Z465⟩,⟨Z1197,Z4997,Z1197,Z1197⟩,⟨Z1850,(R (R Z5672 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u120 Z2660 120),Z7251,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4126,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨Z2152,(R Z6450 u24 24),Z2152,Z2152⟩,⟨(R u120 Z2887 120),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7524,(R u65 Z63 65)⟩,⟨Z960,(R (R Z4392 u39 39) u103 103),Z960,Z960⟩,⟨(R u29 Z1502 29),Z5346,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6869,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z249 8),Z3615,Z7691,(R u8 Z249 8)⟩,⟨Z1091,(R (R Z4632 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1736,(R Z5525 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z7082,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,⟨(R u29 Z1255 29),Z5057,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1866,(R (R (R Z5725 u39 39) u103 103) u106 106),Z1866,Z1866⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z615,(R Z4164 u106 106),Z615,Z615⟩,⟨Z1407,(R (R Z5200 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2213,(R Z6747 u64 64),Z2213,Z2213⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7450 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R Z7570 u24 24),(R u1 Z100 1)⟩,⟨Z993,Z4450,Z993,Z993⟩,⟨Z1553,(R (R Z5391 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3651,Z7718,(R Z296 u72 72)⟩,⟨Z1133,Z4923,Z1133,Z1133⟩,⟨(R Z1812 u103 103),(R Z5567 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z539,Z3899,Z539,Z539⟩,⟨Z1327,Z5082,Z1327,Z1327⟩,⟨Z1948,(R (R (R Z5817 u39 39) u103 103) u106 106),Z1948,Z1948⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4211,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5228 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,(R (R Z6791 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u127 Z3037 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4274,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1456,(R (R Z5269 u39 39) u103 103),Z1456,Z1456⟩,⟨(R u60 Z2259 60),(R Z6822 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u8 Z158 8),Z3505,(R Z7641 u24 24),(R u8 Z158 8)⟩,⟨Z1024,Z4531,Z1024,Z1024⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5447 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2466,(R (R Z6981 u24 24) u64 64),Z2466,Z2466⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3737,(R Z7758 u64 64),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1177,Z4970,Z1177,Z1177⟩,⟨Z1833,(R (R (R Z5625 u39 39) u103 103) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7206,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z4087,Z563,Z563⟩,⟨Z1354,(R Z5120 u106 106),Z1354,Z1354⟩,⟨Z2067,(R (R Z6321 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u120 Z2875 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3310 120),(R Z7509 u24 24),Z35⟩,⟨Z927,(R Z4342 u106 106),Z927,Z927⟩,⟨(R u93 Z1484 93),Z5322,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z6842,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3566,(R (R Z7666 u24 24) u64 64),(R Z193 u72 72)⟩,⟨Z1041,Z4599,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z476,Z3799,Z7820,Z476⟩,⟨Z1228,Z5007,Z1228,Z1228⟩,⟨Z1854,(R (R Z5681 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2670,Z7266,Z2670,Z2670⟩⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨Z2159,Z6720,Z2159,Z2159⟩,⟨(R u120 Z2892 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z7532,(R u65 Z67 65)⟩,⟨Z970,Z4422,Z970,Z970⟩,⟨(R u29 Z1506 29),Z5358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R Z6889 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3619,Z7698,(R u8 Z262 8)⟩,⟨Z1113,(R Z4655 u106 106),Z1113,Z1113⟩,⟨Z1754,(R (R Z5534 u39 39) u103 103),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7088,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z509 u106 106),Z3863,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1286 93),Z5062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,(R Z5733 u106 106),Z1870,Z1870⟩,⟨(R u62 Z2752 62),Z7309,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4171,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z5209,Z1411,Z1411⟩,⟨Z2219,(R Z6778 u64 64),Z2219,Z2219⟩,⟨(R u60 Z2962 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z7578,(R u1 Z104 1)⟩,⟨Z1003,Z4478,Z1003,Z1003⟩,⟨(R u29 Z1564 29),Z5403,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3672,Z7727,(R u8 Z303 8)⟩,⟨Z1140,(R (R Z4929 u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z1817 u103 103),(R Z5591 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7127 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z4054,Z544,Z544⟩,⟨Z1333,Z5090,Z1333,Z1333⟩,⟨Z1961,(R (R Z5970 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7403 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z724,Z4219,Z724,Z724⟩,⟨Z1427,Z5237,Z1427,Z1427⟩,⟨Z2243,Z6799,Z2243,Z2243⟩,⟨(R u127 Z3044 127),(R (R Z7471 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R Z3183 u61 61) 62),Z7492,(R u65 Z22 65)⟩,⟨Z883,(R (R Z4284 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1463 u124 124),(R Z5278 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2273,(R Z6826 u24 24),Z2273,Z2273⟩⟩,⟨⟨Z175,Z3525,(R Z7645 u24 24),Z175⟩,⟨Z1029,Z4555,Z1029,Z1029⟩,⟨Z1637,Z5455,Z1637,Z1637⟩,⟨Z2473,Z6987,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R Z7775 u64 64),(R u65 Z434 65)⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨Z1837,(R Z5633 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,(R (R Z4092 u39 39) u103 103),Z568,Z568⟩,⟨Z1358,(R (R Z5130 u39 39) u103 103),Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6337 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2879 120),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7515,(R u1 Z39 1)⟩,⟨Z931,Z4350,Z931,Z931⟩,⟨(R u93 Z1489 93),(R Z5333 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6850,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3577,(R Z7671 u24 24),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4604,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,Z3817,(R Z7831 u64 64),Z483⟩,⟨(R u120 Z1234 120),(R (R Z5021 u39 39) u103 103),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z601,Z4150,Z601,Z601⟩,⟨Z1393,(R (R Z5167 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2189,Z6725,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,Z7547,(R u65 Z71 65)⟩,⟨Z983,Z4434,Z983,Z983⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5368,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2334 45),Z6906,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3635,Z7707,Z282⟩,⟨(R Z1119 u24 24),Z4905,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1761,(R Z5544 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2527 49),Z7101,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨Z1304,(R Z5066 u106 106),Z1304,Z1304⟩,⟨(R Z1920 u103 103),(R (R Z5762 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2764 120),Z7316,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4194,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,(R (R Z5214 u39 39) u103 103),Z1415,Z1415⟩,⟨Z2224,(R (R Z6782 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7459 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7587 u64 64),(R u65 Z118 65)⟩,⟨(R Z1010 u24 24),Z4491,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1581 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3708,Z7733,(R Z347 u72 72)⟩,⟨Z1145,Z4939,Z1145,Z1145⟩,⟨Z1821,(R (R Z5600 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2575,(R (R Z7188 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,⟨Z1342,(R (R Z5094 u39 39) u103 103),Z1342,Z1342⟩,⟨Z1969,(R (R Z6234 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4224 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1431 60),Z5241,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2247,(R Z6805 u64 64),Z2247,Z2247⟩,⟨(R u60 Z3056 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R Z3258 u125 125) 127),Z7498,(R u65 Z26 65)⟩,⟨Z907,Z4314,Z907,Z907⟩,⟨(R u29 Z1469 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6831,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z182,Z3531,(R Z7652 u24 24),Z182⟩,⟨Z1033,(R Z4563 u106 106),Z1033,Z1033⟩,⟨Z1647,Z5464,Z1647,Z1647⟩,⟨(R Z2483 u80 80),Z7024,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,Z7784,(R u65 Z447 65)⟩,⟨Z1192,Z4986,Z1192,Z1192⟩,⟨Z1846,(R Z5656 u106 106),Z1846,Z1846⟩,⟨Z2628,Z7243,Z2628,Z2628⟩⟩,⟨⟨Z579,Z4099,Z579,Z579⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨(R u109 Z2128 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2883 120),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z7519,(R u1 Z43 1)⟩,⟨Z936,Z4376,Z936,Z936⟩,⟨(R u93 Z1496 93),Z5342,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6859,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R (R Z7677 u24 24) u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R (R Z4626 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,(R Z5514 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z491,Z3823,(R Z7842 u64 64),Z491⟩,⟨(R u120 Z1242 120),(R (R Z5031 u39 39) u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1862,(R (R Z5717 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z611,(R (R Z4159 u39 39) u103 103),Z611,Z611⟩,⟨Z1401,Z5194,Z1401,Z1401⟩,⟨Z2209,Z6735,Z2209,Z2209⟩,⟨Z2946,(R (R Z7445 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,Z7552,(R u1 Z90 1)⟩,⟨Z988,(R Z4442 u106 106),Z988,Z988⟩,⟨(R u93 Z1531 93),Z5377,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z292,Z3644,Z7712,Z292⟩,⟨Z1125,(R Z4914 u106 106),Z1125,Z1125⟩,⟨(R Z1788 u39 39),(R (R (R Z5559 u39 39) u103 103) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z7109 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z530,Z3877,Z530,Z530⟩,⟨Z1315,Z5078,Z1315,Z1315⟩,⟨Z1937,(R (R Z5790 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u120 Z2776 120),(R Z7352 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z696,Z4206,Z696,Z696⟩,⟨Z1419,Z5223,Z1419,Z1419⟩,⟨Z2235,(R (R Z6786 u16 16) u80 80),Z2235,Z2235⟩,⟨Z2999,(R (R Z7463 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7620,(R u65 Z128 65)⟩,⟨Z1016,Z4515,Z1016,Z1016⟩,⟨(R u93 Z1591 93),Z5433,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6972 u24 24),Z2435,Z2435⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3716,(R Z7740 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1161,Z4947,Z1161,Z1161⟩,⟨Z1825,(R (R Z5609 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z555,Z4071,Z555,Z555⟩,⟨Z1346,Z5104,Z1346,Z1346⟩,⟨Z1974,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2867 120),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4235,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1441,(R (R Z5250 u39 39) u103 103),Z1441,Z1441⟩,⟨Z2251,Z6812,Z2251,Z2251⟩,⟨(R u60 Z3066 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3075 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4266,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1450,(R (R Z5260 u39 39) u103 103),Z1450,Z1450⟩,⟨(R u60 Z2256 60),(R Z6819 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u8 Z147 8),Z3498,(R Z7638 u24 24),(R u8 Z147 8)⟩,⟨Z1021,(R (R Z4524 u39 39) u103 103),Z1021,Z1021⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6977 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z366 8),Z3726,Z7752,(R u8 Z366 8)⟩,⟨(R Z1172 u24 24),Z4961,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1830,(R Z5618 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,Z4082,Z560,Z560⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R u8 Z2045 8),(R (R Z6313 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2872 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u120 Z3298 120) 127),(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨Z924,Z4331,Z924,Z924⟩,⟨(R u29 Z1475 29),Z5316,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6839,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3542,(R Z7662 u24 24),(R Z190 u72 72)⟩,⟨Z1038,(R Z4594 u106 106),Z1038,Z1038⟩,⟨(R Z1656 u80 80),Z5476,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),(R Z7067 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z471,Z3774,Z7805,Z471⟩,⟨Z1198,Z5003,Z1198,Z1198⟩,⟨Z1851,Z5674,Z1851,Z1851⟩,⟨(R u120 Z2661 120),Z7257,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4134,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,(R (R Z5149 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2156,(R Z6470 u24 24),Z2156,Z2156⟩,⟨(R u120 Z2888 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z7525,(R u65 Z64 65)⟩,⟨Z962,(R Z4395 u106 106),Z962,Z962⟩,⟨(R u29 Z1503 29),Z5347,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6871,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3616,Z7692,Z255⟩,⟨Z1095,(R Z4650 u106 106),Z1095,Z1095⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R Z7083 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,⟨(R u29 Z1261 29),Z5058,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1867,(R (R Z5726 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u62 Z2742 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z616 u80 80),Z4166,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,(R Z5201 u106 106),Z1408,Z1408⟩,⟨Z2214,(R (R Z6749 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7451 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R Z7571 u24 24),(R u1 Z101 1)⟩,⟨Z997,Z4451,Z997,Z997⟩,⟨(R u29 Z1554 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6937 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R Z297 u72 72),Z3653,Z7720,(R Z297 u72 72)⟩,⟨Z1134,Z4924,Z1134,Z1134⟩,⟨(R Z1813 u103 103),Z5572,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z7120,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z541,Z3907,Z541,Z541⟩,⟨Z1328,Z5083,Z1328,Z1328⟩,⟨Z1951,(R (R (R Z5818 u39 39) u103 103) u106 106),Z1951,Z1951⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7400 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4214,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1424,Z5229,Z1424,Z1424⟩,⟨Z2240,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2240,Z2240⟩,⟨(R u127 Z3038 127),(R (R Z7468 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7489 u24 24),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4275,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1460,(R Z5270 u106 106),Z1460,Z1460⟩,⟨(R u60 Z2261 60),(R Z6823 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u8 Z159 8),Z3506,(R (R Z7642 u24 24) u64 64),(R u8 Z159 8)⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5448,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2467,Z6982,Z2467,Z2467⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3739,Z7769,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1179,(R (R Z4971 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1834,(R (R Z5626 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z7209,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,Z4088,Z564,Z564⟩,⟨Z1355,Z5121,Z1355,Z1355⟩,⟨(R u120 Z2068 120),(R (R Z6322 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2876 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R Z7510 u24 24),(R u1 Z36 1)⟩,⟨Z928,(R Z4343 u106 106),Z928,Z928⟩,⟨(R u93 Z1485 93),Z5328,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R Z6847 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z194,Z3572,(R Z7667 u24 24),Z194⟩,⟨Z1042,Z4600,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z478,Z3800,Z7821,Z478⟩,⟨Z1229,(R (R Z5013 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1855,(R (R Z5682 u39 39) u103 103),Z1855,Z1855⟩,⟨(R u120 Z2673 120),(R Z7271 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,⟨Z1390,Z5160,Z1390,Z1390⟩,⟨Z2160,Z6721,Z2160,Z2160⟩,⟨Z2893,(R (R Z7438 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,Z7533,(R u65 Z68 65)⟩,⟨Z971,Z4426,Z971,Z971⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5363,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2331 45),Z6890,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3620,Z7699,(R u8 Z263 8)⟩,⟨Z1114,(R Z4656 u106 106),Z1114,Z1114⟩,⟨Z1757,(R Z5535 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2524 49),Z7089,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3864,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1287 93),Z5063,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1905 109),(R (R Z5753 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2754 62),Z7310,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,Z5210,Z1412,Z1412⟩,⟨Z2220,(R (R Z6779 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u62 Z2965 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z7580,(R u65 Z115 65)⟩,⟨Z1004,(R (R Z4484 u39 39) u103 103),Z1004,Z1004⟩,⟨(R u29 Z1565 29),Z5419,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,Z7730,(R u8 Z308 8)⟩,⟨Z1142,(R Z4930 u106 106),Z1142,Z1142⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z7171 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨Z1962,(R Z5982 u24 24),Z1962,Z1962⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4220,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1428 60),Z5238,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2244,Z6800,Z2244,Z2244⟩,⟨(R Z3049 u124 124),(R (R Z7472 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3242 127),Z7494,(R u65 Z23 65)⟩,⟨Z894,Z4290,Z894,Z894⟩,⟨(R Z1464 u124 124),Z5279,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2275,(R (R Z6828 u24 24) u64 64),Z2275,Z2275⟩⟩,⟨⟨Z176,Z3527,(R Z7646 u24 24),Z176⟩,⟨Z1030,(R (R Z4559 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1641,(R (R Z5456 u39 39) u103 103),Z1641,Z1641⟩,⟨Z2475,Z6989,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7776,(R u65 Z440 65)⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z7239,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,(R Z4094 u106 106),Z569,Z569⟩,⟨Z1359,Z5132,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2880 120),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z7516,(R u1 Z40 1)⟩,⟨Z932,Z4352,Z932,Z932⟩,⟨(R u93 Z1490 93),Z5335,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z6855 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R (R Z7672 u24 24) u64 64),(R u65 Z226 65)⟩,⟨Z1065,(R (R (R Z4621 u39 39) u103 103) u106 106),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z485,Z3818,(R Z7832 u64 64),Z485⟩,⟨(R u120 Z1236 120),(R Z5022 u106 106),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1859,(R (R Z5709 u39 39) u103 103),Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,⟨Z1394,(R Z5173 u106 106),Z1394,Z1394⟩,⟨Z2197,Z6728,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z87,Z3422,Z7548,Z87⟩,⟨Z984,(R (R Z4438 u39 39) u103 103),Z984,Z984⟩,⟨(R u93 Z1527 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6907,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z283,Z3637,Z7709,Z283⟩,⟨(R Z1121 u24 24),Z4906,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1762 u106 106),Z5546,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2528 49),(R Z7106 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨Z1307,Z5067,Z1307,Z1307⟩,⟨Z1924,(R (R Z5763 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2770,Z7318,Z2770,Z2770⟩⟩,⟨⟨Z671,Z4198,Z671,Z671⟩,⟨Z1416,(R Z5215 u106 106),Z1416,Z1416⟩,⟨Z2225,(R (R Z6783 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z7606,(R u65 Z125 65)⟩,⟨(R Z1011 u24 24),Z4494,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3710,Z7734,(R (R Z348 u72 72) u103 103)⟩,⟨Z1146,Z4941,Z1146,Z1146⟩,⟨Z1822,(R Z5601 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z550,Z4066,Z550,Z550⟩,⟨Z1343,(R Z5095 u106 106),Z1343,Z1343⟩,⟨Z1971,(R (R Z6294 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7408 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z750,(R Z4226 u106 106),Z750,Z750⟩,⟨(R u60 Z1432 60),Z5242,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),(R Z6806 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3259 u125 125) 127),Z7499,(R u65 Z27 65)⟩,⟨Z908,Z4318,Z908,Z908⟩,⟨(R u29 Z1470 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2290 u106 106),Z6832,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z183,Z3533,(R Z7653 u24 24),Z183⟩,⟨Z1034,Z4571,Z1034,Z1034⟩,⟨Z1650,Z5468,Z1650,Z1650⟩,⟨(R Z2484 u80 80),(R Z7035 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z455,Z3763,(R Z7786 u64 64),Z455⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R u60 Z2637 60),(R Z7247 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,⟨Z1369,(R (R Z5140 u39 39) u103 103),Z1369,Z1369⟩,⟨(R Z2133 u106 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u120 Z2884 120),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7520,(R u1 Z44 1)⟩,⟨Z941,Z4378,Z941,Z941⟩,⟨(R (R u93 Z1499 93) u125 125),Z5343,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2319 109),(R Z6862 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,Z7688,(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),(R (R Z4627 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,Z5516,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z496,Z3824,(R Z7852 u64 64),Z496⟩,⟨(R u120 Z1245 120),(R Z5036 u106 106),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1863,(R Z5718 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4160 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1402,Z5196,Z1402,Z1402⟩,⟨Z2210,(R Z6736 u24 24),Z2210,Z2210⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7446 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7554,(R u1 Z91 1)⟩,⟨Z989,(R Z4443 u106 106),Z989,Z989⟩,⟨(R u93 Z1532 93),(R (R Z5382 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6933 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z293,Z3645,Z7715,Z293⟩,⟨Z1127,Z4916,Z1127,Z1127⟩,⟨Z1789,(R (R Z5560 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7110 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1321,Z5079,Z1321,Z1321⟩,⟨Z1940,(R (R Z5791 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2779,Z7380,Z2779,Z2779⟩⟩,⟨⟨Z714,Z4207,Z714,Z714⟩,⟨(R u60 Z1420 60),Z5224,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,(R (R Z6787 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3002 60),(R (R Z7464 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R Z7622 u64 64),(R u65 Z129 65)⟩,⟨Z1017,Z4518,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5434,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2440,(R Z6973 u24 24),Z2440,Z2440⟩⟩,⟨⟨(R Z352 u103 103),Z3718,Z7741,(R Z352 u103 103)⟩,⟨Z1167,Z4952,Z1167,Z1167⟩,⟨Z1826,(R Z5610 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,⟨Z1347,Z5106,Z1347,Z1347⟩,⟨Z1975,(R (R Z6305 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2868 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4236,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1442,(R Z5251 u106 106),Z1442,Z1442⟩,⟨(R u60 Z2252 60),Z6813,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3067 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u60 Z3077 60) u64 64),(R (R Z7486 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4268,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1451,(R Z5261 u106 106),Z1451,Z1451⟩,⟨Z2257,(R Z6820 u24 24),Z2257,Z2257⟩⟩,⟨⟨(R u8 Z148 8),Z3500,(R Z7639 u24 24),(R u8 Z148 8)⟩,⟨Z1022,(R Z4526 u106 106),Z1022,Z1022⟩,⟨(R (R Z1627 u16 16) u24 24),Z5445,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6978 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3733,(R Z7753 u64 64),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1173 u24 24),Z4967,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,Z4083,Z561,Z561⟩,⟨Z1352,Z5118,Z1352,Z1352⟩,⟨(R u8 Z2048 8),(R (R Z6314 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2873 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u120 Z3299 120) 127),(R Z7505 u24 24),(R u65 Z32 65)⟩,⟨Z925,(R (R Z4338 u39 39) u103 103),Z925,Z925⟩,⟨(R u29 Z1477 29),Z5317,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6840,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z191,Z3560,(R Z7663 u24 24),Z191⟩,⟨Z1039,(R Z4595 u106 106),Z1039,Z1039⟩,⟨(R Z1657 u80 80),(R (R (R Z5481 u39 39) u103 103) u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2495 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z472,Z3793,(R Z7811 u64 64),Z472⟩,⟨Z1199,(R (R Z5004 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R u120 Z2666 120),Z7258,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4138,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R (R Z5157 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2157,(R (R Z6716 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u120 Z2889 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7528,(R u65 Z65 65)⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5352,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6873 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z259 8),Z3617,Z7694,(R u8 Z259 8)⟩,⟨Z1102,(R Z4651 u106 106),Z1102,Z1102⟩,⟨Z1750,Z5527,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z7084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3860,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1278,Z5060,Z1278,Z1278⟩,⟨Z1868,(R (R Z5727 u39 39) u103 103),Z1868,Z1868⟩,⟨(R u62 Z2743 62),Z7307,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4167,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,Z5203,Z1409,Z1409⟩,⟨Z2217,(R Z6763 u64 64),Z2217,Z2217⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R Z7575 u24 24),(R u1 Z102 1)⟩,⟨Z998,Z4452,Z998,Z998⟩,⟨(R u29 Z1555 29),(R Z5397 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z6938 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z299 u72 72),Z3656,Z7721,(R Z299 u72 72)⟩,⟨Z1135,Z4925,Z1135,Z1135⟩,⟨(R Z1814 u103 103),Z5587,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z7121,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,⟨Z1329,Z5088,Z1329,Z1329⟩,⟨Z1954,(R (R Z5823 u39 39) u103 103),Z1954,Z1954⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7401 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4215,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1425,Z5230,Z1425,Z1425⟩,⟨Z2241,Z6793,Z2241,Z2241⟩,⟨(R u127 Z3042 127),(R (R Z7469 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7490,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4278,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1461 u124 124),Z5272,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2262 60),(R Z6824 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u8 Z160 8),Z3508,(R Z7643 u24 24),(R u8 Z160 8)⟩,⟨Z1026,Z4535,Z1026,Z1026⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5449,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2469,Z6984,Z2469,Z2469⟩⟩,⟨⟨Z406,Z3741,Z7770,Z406⟩,⟨Z1180,(R Z4972 u106 106),Z1180,Z1180⟩,⟨Z1835,(R (R Z5627 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R Z7227 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,(R (R Z4090 u39 39) u103 103),Z565,Z565⟩,⟨Z1356,Z5122,Z1356,Z1356⟩,⟨(R u120 Z2070 120),(R (R Z6326 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2877 120),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7511 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z929,Z4346,Z929,Z929⟩,⟨(R u93 Z1486 93),Z5331,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6848,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R Z7668 u24 24),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4601,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z480,Z3810,(R Z7822 u64 64),Z480⟩,⟨(R u120 Z1231 120),(R Z5014 u106 106),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1856,(R Z5688 u106 106),Z1856,Z1856⟩,⟨(R Z2678 u124 124),Z7276,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,⟨Z1391,(R (R (R Z5165 u39 39) u103 103) u106 106),Z1391,Z1391⟩,⟨Z2161,Z6722,Z2161,Z2161⟩,⟨(R u49 Z2895 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,(R Z7538 u64 64),(R u65 Z69 65)⟩,⟨Z979,Z4427,Z979,Z979⟩,⟨(R u29 Z1508 29),(R (R Z5365 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6900 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z267,Z3632,Z7702,Z267⟩,⟨(R Z1116 u24 24),Z4675,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1759 u106 106),Z5537,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2525 49),Z7092,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z511 u106 106),Z3866,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1292 93),Z5064,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1906 109),(R Z5754 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z7311,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4190,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,Z5211,Z1413,Z1413⟩,⟨Z2222,(R (R Z6780 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7456 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,Z7581,(R u65 Z116 65)⟩,⟨Z1005,(R Z4486 u106 106),Z1005,Z1005⟩,⟨(R u29 Z1567 29),Z5420,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z340,Z3694,(R Z7731 u64 64),Z340⟩,⟨Z1143,Z4932,Z1143,Z1143⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,⟨Z1336,Z5092,Z1336,Z1336⟩,⟨Z1963,(R (R Z6042 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u120 Z2817 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4222 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z5239 u39 39) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),Z6801,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3244 127),Z7495,(R u65 Z24 65)⟩,⟨Z901,Z4294,Z901,Z901⟩,⟨(R Z1465 u124 124),Z5280,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2277,Z6829,Z2277,Z2277⟩⟩,⟨⟨Z177,Z3528,(R Z7649 u24 24),Z177⟩,⟨Z1031,(R (R Z4560 u39 39) u103 103),Z1031,Z1031⟩,⟨Z1643,(R Z5457 u106 106),Z1643,Z1643⟩,⟨Z2478,Z7010,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z441 65),Z3760,Z7779,(R u65 Z441 65)⟩,⟨Z1187,(R (R Z4983 u39 39) u103 103),Z1187,Z1187⟩,⟨Z1840,Z5654,Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z7241,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,(R Z4095 u106 106),Z573,Z573⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2881 120),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z7517,(R u1 Z41 1)⟩,⟨Z933,Z4370,Z933,Z933⟩,⟨(R u93 Z1491 93),Z5340,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6856,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R Z7675 u24 24),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4623 u39 39) u103 103) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z486,Z3820,Z7840,Z486⟩,⟨Z1238,(R (R (R Z5029 u39 39) u103 103) u106 106),Z1238,Z1238⟩,⟨Z1860,(R Z5710 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z606,Z4154,Z606,Z606⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨Z2198,(R (R Z6733 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7550,Z88⟩,⟨Z985,(R (R Z4439 u39 39) u103 103),Z985,Z985⟩,⟨(R u93 Z1528 93),(R Z5375 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z6918,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z290,Z3639,Z7710,Z290⟩,⟨Z1122,Z4907,Z1122,Z1122⟩,⟨(R Z1763 u106 106),(R (R Z5551 u39 39) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2529 49),(R Z7107 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨Z1930,(R Z5769 u106 106),Z1930,Z1930⟩,⟨(R u120 Z2772 120),(R Z7319 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4202,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1417 60),Z5216,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,(R (R Z6784 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7461 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z7612,(R u65 Z126 65)⟩,⟨(R Z1014 u24 24),Z4496,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5431,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2421 109),Z6963,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3712,Z7735,(R (R Z349 u72 72) u103 103)⟩,⟨Z1147,Z4942,Z1147,Z1147⟩,⟨Z1823,Z5603,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z551,Z4067,Z551,Z551⟩,⟨Z1344,Z5096,Z1344,Z1344⟩,⟨Z1972,(R (R Z6297 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R (R Z7409 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4227 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1433 60),Z5247,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2249,Z6807,Z2249,Z2249⟩,⟨(R u60 Z3061 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R Z3260 u125 125) 127),(R Z7500 u64 64),(R u65 Z28 65)⟩,⟨Z920,Z4322,Z920,Z920⟩,⟨(R u29 Z1471 29),(R Z5292 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6833,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z187,Z3536,(R Z7654 u24 24),Z187⟩,⟨Z1035,Z4572,Z1035,Z1035⟩,⟨(R Z1653 u80 80),(R (R Z5473 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2485 u80 80),(R (R Z7053 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z459,Z3764,Z7797,Z459⟩,⟨Z1195,(R (R Z4994 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1848,(R (R Z5664 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u60 Z2648 60),Z7248,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z581,Z4122,Z581,Z581⟩,⟨Z1370,(R Z5141 u106 106),Z1370,Z1370⟩,⟨Z2150,Z6389,Z2150,Z2150⟩,⟨(R u120 Z2885 120),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R Z7521 u64 64),(R u1 Z45 1)⟩,⟨Z958,Z4386,Z958,Z958⟩,⟨Z1500,(R (R Z5344 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3613,Z7689,Z244⟩,⟨(R u93 Z1083 93),(R (R Z4628 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1733,Z5521,Z1733,Z1733⟩,⟨(R u113 Z2516 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z497,Z3825,Z497,Z497⟩,⟨(R Z1248 u72 72),(R Z5037 u106 106),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1864,Z5719,Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4162 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,Z5197,Z1404,Z1404⟩,⟨Z2211,Z6737,Z2211,Z2211⟩,⟨(R u60 Z2950 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z7555,(R u1 Z92 1)⟩,⟨Z991,Z4446,Z991,Z991⟩,⟨(R u93 Z1534 93),Z5385,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3647,Z7716,(R Z294 u72 72)⟩,⟨Z1131,Z4921,Z1131,Z1131⟩,⟨(R Z1791 u39 39),(R (R Z5561 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),(R Z7111 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z534,Z3879,Z534,Z534⟩,⟨Z1322,(R (R Z5080 u39 39) u103 103),Z1322,Z1322⟩,⟨Z1943,(R Z5796 u106 106),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R Z7382 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z715,Z4208,Z715,Z715⟩,⟨Z1421,Z5225,Z1421,Z1421⟩,⟨Z2237,(R (R Z6788 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 Z3008 60),(R (R Z7465 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R Z7635 u24 24),(R u65 Z130 65)⟩,⟨Z1018,Z4519,Z1018,Z1018⟩,⟨(R u93 Z1593 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),(R Z6974 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u8 Z354 8),Z3719,Z7742,(R u8 Z354 8)⟩,⟨(R Z1169 u24 24),Z4954,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,⟨Z1348,(R (R Z5107 u39 39) u103 103),Z1348,Z1348⟩,⟨Z1976,(R (R Z6306 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2869 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z776,Z4254,Z776,Z776⟩,⟨Z1444,Z5252,Z1444,Z1444⟩,⟨Z2253,Z6815,Z2253,Z2253⟩,⟨(R u60 Z3068 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u60 Z3078 60) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4270,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1453,Z5263,Z1453,Z1453⟩,⟨(R u60 Z2258 60),(R Z6821 u24 24),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z152 8),Z3501,(R Z7640 u24 24),(R u8 Z152 8)⟩,⟨Z1023,(R Z4527 u106 106),Z1023,Z1023⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5446 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6979 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3735,Z7756,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨Z1832,Z5620,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z7203 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z4086,Z562,Z562⟩,⟨Z1353,(R (R Z5119 u39 39) u103 103),Z1353,Z1353⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z6318 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 Z2874 120),(R (R Z7420 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3300 127),(R Z7508 u24 24),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4340 u39 39) u103 103),Z926,Z926⟩,⟨(R (R u29 Z1483 29) u61 61),Z5318,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),Z6841,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3564,(R Z7664 u24 24),(R Z192 u72 72)⟩,⟨Z1040,(R Z4596 u106 106),Z1040,Z1040⟩,⟨(R Z1658 u80 80),(R (R Z5482 u39 39) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z3794,(R Z7816 u64 64),Z475⟩,⟨Z1200,(R Z5005 u106 106),Z1200,Z1200⟩,⟨Z1853,(R (R (R Z5680 u39 39) u103 103) u106 106),Z1853,Z1853⟩,⟨(R u120 Z2667 120),Z7259,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z593,Z4139,Z593,Z593⟩,⟨Z1388,(R Z5158 u106 106),Z1388,Z1388⟩,⟨Z2158,(R Z6719 u24 24),Z2158,Z2158⟩,⟨(R u120 Z2891 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7529,(R u65 Z66 65)⟩,⟨Z969,Z4404,Z969,Z969⟩,⟨(R u29 Z1505 29),Z5353,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z6886 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z261 8),Z3618,Z7695,(R u8 Z261 8)⟩,⟨Z1105,(R Z4654 u106 106),Z1105,Z1105⟩,⟨Z1751,Z5533,Z1751,Z1751⟩,⟨Z2522,Z7086,Z2522,Z2522⟩⟩,⟨⟨(R Z508 u106 106),Z3861,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1281 93),Z5061,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,(R Z5732 u106 106),Z1869,Z1869⟩,⟨(R u62 Z2751 62),(R Z7308 u24 24),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4170,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z5208,Z1410,Z1410⟩,⟨Z2218,(R (R Z6764 u16 16) u80 80),Z2218,Z2218⟩,⟨(R u60 Z2961 60),(R (R Z7453 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R (R Z7577 u24 24) u64 64),(R u1 Z103 1)⟩,⟨Z999,Z4470,Z999,Z999⟩,⟨(R u29 Z1556 29),(R Z5398 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3660,(R Z7722 u64 64),Z300⟩,⟨Z1137,Z4926,Z1137,Z1137⟩,⟨Z1815,(R (R Z5590 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z7125,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,⟨Z1330,Z5089,Z1330,Z1330⟩,⟨Z1957,(R Z5838 u106 106),Z1957,Z1957⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7402 u16 16) u80 80),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z722,Z4218,Z722,Z722⟩,⟨(R u60 Z1426 60),Z5236,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨(R u127 Z3043 127),(R (R Z7470 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7491,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4282 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1462 u124 124),(R (R Z5277 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2264,(R Z6825 u24 24),Z2264,Z2264⟩⟩,⟨⟨Z165,Z3512,(R Z7644 u24 24),Z165⟩,⟨Z1027,Z4536,Z1027,Z1027⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5454,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2472,Z6985,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z408 1),Z3756,Z7773,(R u1 Z408 1)⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨Z1836,(R Z5632 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R Z7231 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,(R (R Z4091 u39 39) u103 103),Z567,Z567⟩,⟨Z1357,Z5129,Z1357,Z1357⟩,⟨(R u120 Z2073 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2878 120),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7513,(R u1 Z38 1)⟩,⟨Z930,Z4347,Z930,Z930⟩,⟨(R u93 Z1487 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6849,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R Z7669 u24 24),(R u1 Z200 1)⟩,⟨(R u29 Z1056 29),Z4603,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z482,Z3813,Z7830,Z482⟩,⟨Z1232,Z5016,Z1232,Z1232⟩,⟨Z1857,Z5693,Z1857,Z1857⟩,⟨Z2681,(R (R Z7293 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z600,Z4147,Z600,Z600⟩,⟨Z1392,(R (R Z5166 u39 39) u103 103),Z1392,Z1392⟩,⟨Z2162,Z6724,Z2162,Z2162⟩,⟨(R u113 Z2921 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z7546,(R u65 Z70 65)⟩,⟨Z980,Z4430,Z980,Z980⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5366 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2333 45),(R Z6905 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3633,Z7706,Z281⟩,⟨(R Z1118 u24 24),Z4676,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1760 u106 106),(R (R Z5543 u39 39) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2526 49),Z7093,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u93 Z1293 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1917 109),(R (R (R Z5761 u39 39) u103 103) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2763 120),Z7314,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4192,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z5213,Z1414,Z1414⟩,⟨Z2223,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2223,Z2223⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7458 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z7582,(R u65 Z117 65)⟩,⟨Z1009,(R Z4487 u106 106),Z1009,Z1009⟩,⟨(R u93 Z1580 93),Z5422,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6943 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z343,Z3707,(R Z7732 u64 64),Z343⟩,⟨Z1144,Z4938,Z1144,Z1144⟩,⟨Z1820,Z5599,Z1820,Z1820⟩,⟨Z2574,(R Z7187 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,⟨Z1341,Z5093,Z1341,Z1341⟩,⟨Z1968,(R (R Z6110 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4223 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1430,(R Z5240 u106 106),Z1430,Z1430⟩,⟨Z2246,Z6803,Z2246,Z2246⟩,⟨(R u60 Z3055 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),Z7496,(R u65 Z25 65)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R u29 Z1468 29),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z6830,Z2286,Z2286⟩⟩,⟨⟨Z181,Z3530,(R (R Z7651 u24 24) u64 64),Z181⟩,⟨Z1032,(R Z4562 u106 106),Z1032,Z1032⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨Z2482,Z7019,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R Z7781 u64 64),(R u65 Z446 65)⟩,⟨Z1190,(R Z4984 u106 106),Z1190,Z1190⟩,⟨Z1845,(R (R Z5655 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7242,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z574,Z4098,Z574,Z574⟩,⟨Z1362,Z5138,Z1362,Z1362⟩,⟨(R u109 Z2122 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2882 120),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,Z7518,(R u1 Z42 1)⟩,⟨Z934,Z4374,Z934,Z934⟩,⟨(R u93 Z1493 93),Z5341,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6857,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R Z7676 u24 24),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4624 u39 39) u103 103) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5513 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z488,Z3821,(R Z7841 u64 64),Z488⟩,⟨(R u120 Z1240 120),(R (R Z5030 u39 39) u103 103),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1861,Z5712,Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z607,(R (R Z4158 u39 39) u103 103),Z607,Z607⟩,⟨Z1396,Z5193,Z1396,Z1396⟩,⟨Z2199,Z6734,Z2199,Z2199⟩,⟨(R Z2942 u125 125),(R (R Z7444 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R Z7551 u64 64),(R u1 Z89 1)⟩,⟨Z986,(R (R Z4440 u39 39) u103 103),Z986,Z986⟩,⟨(R u93 Z1529 93),Z5376,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6921,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z291,Z3642,(R Z7711 u64 64),Z291⟩,⟨Z1124,(R (R Z4913 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z7108 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,⟨Z1310,Z5073,Z1310,Z1310⟩,⟨Z1936,(R (R (R Z5789 u39 39) u103 103) u106 106),Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z7345,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4203,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1418,Z5217,Z1418,Z1418⟩,⟨Z2231,(R (R Z6785 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7462 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,Z7618,(R u65 Z127 65)⟩,⟨(R Z1015 u24 24),Z4514,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6971 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3715,Z7738,(R (R Z350 u72 72) u103 103)⟩,⟨Z1148,(R Z4945 u106 106),Z1148,Z1148⟩,⟨Z1824,Z5608,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,⟨Z1345,Z5103,Z1345,Z1345⟩,⟨Z1973,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4231,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1440,Z5249,Z1440,Z1440⟩,⟨(R u60 Z2250 60),Z6811,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),(R (R Z7479 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R Z3261 u125 125) 127),(R Z7501 u24 24),(R u65 Z29 65)⟩,⟨Z922,Z4326,Z922,Z922⟩,⟨(R u29 Z1473 29),(R Z5293 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6836,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R Z188 u72 72),Z3538,(R (R Z7659 u24 24) u64 64),(R Z188 u72 72)⟩,⟨Z1036,(R (R Z4591 u39 39) u103 103),Z1036,Z1036⟩,⟨Z1654,(R Z5474 u106 106),Z1654,Z1654⟩,⟨(R Z2486 u80 80),Z7054,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z460,Z3767,(R Z7802 u64 64),Z460⟩,⟨Z1196,(R Z4995 u106 106),Z1196,Z1196⟩,⟨Z1849,Z5667,Z1849,Z1849⟩,⟨(R Z2651 u56 56),Z7249,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z585,Z4123,Z585,Z585⟩,⟨Z1374,Z5143,Z1374,Z1374⟩,⟨Z2151,(R Z6449 u24 24),Z2151,Z2151⟩,⟨(R u120 Z2886 120),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7522,(R u65 Z62 65)⟩,⟨Z959,(R (R Z4390 u39 39) u103 103),Z959,Z959⟩,⟨(R u29 Z1501 29),(R Z5345 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z6868 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3614,Z7690,Z247⟩,⟨(R u93 Z1088 93),(R (R Z4631 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,(R (R Z5524 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z1865,Z5720,Z1865,Z1865⟩,⟨(R Z2731 u125 125),(R (R Z7304 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4163 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1406,Z5199,Z1406,Z1406⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,⟨(R u62 Z2952 62),(R (R Z7448 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,(R Z7567 u24 24),(R u1 Z99 1)⟩,⟨Z992,Z4447,Z992,Z992⟩,⟨(R Z1552 u126 126),(R (R (R Z5390 u39 39) u103 103) u106 106),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2359 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3649,(R Z7717 u64 64),(R Z295 u72 72)⟩,⟨Z1132,Z4922,Z1132,Z1132⟩,⟨Z1800,(R Z5566 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z7115 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨Z1323,(R Z5081 u106 106),Z1323,Z1323⟩,⟨Z1946,(R Z5797 u106 106),Z1946,Z1946⟩,⟨Z2787,(R (R Z7398 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z718 u80 80),Z4210,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5227 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,(R (R Z6790 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3009 60),(R (R Z7466 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R Z7636 u24 24),Z141⟩,⟨Z1019,(R (R Z4522 u39 39) u103 103),Z1019,Z1019⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5436 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2457 u16 16),(R Z6975 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u8 Z357 8),Z3722,Z7745,(R u8 Z357 8)⟩,⟨(R Z1170 u24 24),Z4955,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,⟨Z1349,(R Z5108 u106 106),Z1349,Z1349⟩,⟨Z2030,(R (R Z6309 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2870 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z830,Z4258,Z830,Z830⟩,⟨Z1445,Z5253,Z1445,Z1445⟩,⟨(R u60 Z2254 60),(R Z6817 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),(R (R Z7483 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32692 ok32692)
