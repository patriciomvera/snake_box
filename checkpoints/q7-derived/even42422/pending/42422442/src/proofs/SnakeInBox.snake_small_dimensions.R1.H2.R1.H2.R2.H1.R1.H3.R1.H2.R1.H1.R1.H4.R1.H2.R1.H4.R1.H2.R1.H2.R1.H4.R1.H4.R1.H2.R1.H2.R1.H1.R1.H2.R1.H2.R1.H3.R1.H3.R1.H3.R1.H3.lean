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
private def s31913 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 135255903944894) (lf 286739) (lf 286739)) (node (lf 999903581552459918) (lf 918829986595848227) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719513) (lf 7527082324569524437036) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 90170020102166) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 4899020807) (lf 3391789) (lf 4899020807) (lf 4899020807)) (node (lf 10920940896786378440712) (lf 7895909108658213191704) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12819226783) (lf 105565330604086) (lf 12819226783) (lf 12819226783)) (node (lf 53332555800657) (lf 108864805060676) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5435940877) (lf 3228009) (lf 5435940877) (lf 5435940877)) (node (lf 11142112669538808283150) (lf 7084306414808068325404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535120453641) (lf 6789041405042750504968) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 9076626836764408348708) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 900809546141335580) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854107422429315212) (lf 118756651761676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919785) (lf 1153049061244076102) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 963869287243235380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 8781388851895389683734) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 900812293645844612) (lf 3440955) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521225897) (lf 8264898033328603856920) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 123158187999296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942040) (lf 129756331606096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 15944596496403) (lf 3539321) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 135249057988616) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 828759099599945766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846101) (lf 810737553727979550) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855654) (lf 112160789856286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 140749300662284) (lf 1728659) (lf 1728659)) (lf 16577880275))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 17181212708) (lf 1810635) (lf 1810635))) (node (node (lf 1946263563) (lf 3342661) (lf 1946263563) (lf 1946263563)) (node (lf 11745452171) (lf 6715425574329711493144) (lf 11745452171) (lf 11745452171)) (node (lf 11953940561512800755778) (lf 10403037198) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 134156257230956) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 734173610880778264) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769540) (lf 7305739390291907379208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 140749837828152) (lf 7315497005) (lf 7315497005))) (node (node (lf 972861642219094152) (lf 963857187447791646) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968320663) (lf 7379508369780556333096) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443285653) (lf 134149948997646) (lf 16443285653) (lf 16443285653)) (lf 16577781975))) (node (node (node (lf 4764917767) (lf 3522847) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 1008918473160097859) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 15570698344) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828892453707914) (lf 3391835) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511141) (lf 117657945423896) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 15570526312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1153012775078117412) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864357) (lf 6715389548831227346974) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 1153040260990173192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 7969930289725995352120) (lf 1958123) (lf 1958123))) (node (node (lf 85837127663780156267462668) (lf 864785690750451747) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 8265042157312772997160) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 7674674275065304383502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1693418338057388088)))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 101716973658265) (lf 7527091331768779194412) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288983) (lf 108861718052886) (lf 6510288983) (lf 6510288983))) (node (node (lf 4899151881) (lf 3359023) (lf 4899151881) (lf 4899151881)) (node (lf 128104447402149) (lf 6420178589958019465240) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 7896125297933001785398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 134153572876356) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1225023080049508360) (lf 3244397) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 97318524510375) (lf 6420241642551826022428) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933703852101) (lf 90169080578056) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 8560172045895129923620) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 10469531676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 7084369466302363254814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 134149814779916) (lf 6510223437) (lf 6510223437)) (node (lf 17248919729) (lf 9076843033735778336848) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 918834390481076278) (lf 99517145063557) (lf 99517145063557)) (node (lf 11584834534455200006170) (lf 8265105209906579554348) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101272217) (lf 91270471270436) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 7084324427007554584600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231119024) (lf 123158724870216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876645) (lf 17181573200) (lf 876645) (lf 876645))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 7969732104954111623176) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 8560118003799113007142) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988168) (lf 864780749256523806) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449555) (lf 6051207674188580175886) (lf 16443449555) (lf 16443449555)) (lf 958579))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 1008911876090257472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 114360350015526) (lf 1826971) (lf 1826971))) (node (node (lf 5167751181) (lf 3260743) (lf 5167751181) (lf 5167751181)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (node (lf 13758963909) (lf 10403102742) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 17181818990) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537312389) (lf 774702703288090648) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 7305793433487435923464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 1062963873080770640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878684850651272) (lf 819747502097350696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 8264952085320225423400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098997070428668052) (lf 792723703900438542) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986913385))) (node (node (node (lf 11208302727) (lf 3260709) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 14362894422) (lf 1384489) (lf 1384489)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 16510222454) (lf 14832738461) (lf 14832738461))) (node (node (lf 3154239499) (lf 3375457) (lf 3154239499) (lf 3154239499)) (node (lf 130304007577741) (lf 6420178592157042720796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 16509747227) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 972874287541846052) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301523) (lf 1008913529116033048) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 94568603549726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 112713566560397) (lf 1152999579327774732) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958063) (lf 1153049060304551992) (lf 1958063) (lf 1958063))) (node (node (lf 990895282651873428) (lf 918841537910636588) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543157) (lf 123156577386536) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 11812372500) (lf 122610110881943) (lf 122610110881943)) (lf 208914994659388)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 864792845495992472) (lf 7379562415175108132908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401625) (lf 135249997512726) (lf 5973401625) (lf 5973401625))) (node (node (lf 110511187370119) (lf 3391797) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 7379409281792660979736) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028280) (lf 8265105215404137693238) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345490649) (lf 118760544075846) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933166948361) (lf 107761266884616) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 8560181053094384680996) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 882802293383659532) (lf 14027432137) (lf 14027432137)) (lf 15638077617))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1008906383028650038) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 108862657576996) (lf 761939) (lf 761939))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034107016) (lf 8264916047727113371672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 8265105227498765598796) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 134154915053656) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 100066027552796) (lf 106114751783081) (lf 106114751783081)) (node (lf 128106595147913) (lf 6789149491433807593480) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 1153049059096592422) (lf 7315742763) (lf 7315742763))) (node (node (lf 119307280507029) (lf 918821190502735902) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 7379472340983537303592) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836805) (lf 101164599672846) (lf 14832836805) (lf 14832836805)) (lf 16443547829))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 963880282359513160) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094009373) (lf 112161863598126) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 134151559610406) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 7527136356769936703512) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490495621) (lf 12348489755) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 792724804888477732) (lf 7852630117) (lf 7852630117))) (node (node (lf 1237015) (lf 819738698689306648) (lf 1237015) (lf 1237015)) (node (lf 16308953267) (lf 6346436652957855711262) (lf 16308953267) (lf 16308953267)) (node (lf 15772246155) (lf 1153029265873731592) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1108013063494090856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286299) (lf 918841537642201128) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 8264961092519480180776) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 8560027918612425900046) (lf 65426915254343) (lf 65426915254343)) (lf 7986815033))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 6198808653873847435288) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 8265042163909842763828) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 114361557975096) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 7526983236581629083676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 101166881374235) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1107982276363206692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615985504407) (lf 783715955829489692) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 6715398556030482104350) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724033677) (lf 6051207673089068548108) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960209) (lf 1153030369411907652) (lf 16040960209) (lf 16040960209))) (node (node (lf 10551816850382935736334) (lf 963864889196724268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35737953443865) (lf 7379481350381815316524) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164807) (lf 127553281785876) (lf 135804116164807) (lf 135804116164807)) (lf 17249001695)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 918833285130903604) (lf 29140078370853) (lf 29140078370853)) (node (lf 516157) (lf 8265006130714777223212) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 6789140491931134230550) (lf 5973286937) (lf 5973286937))) (node (node (lf 110512261111941) (lf 3408183) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 6641584554839210524696) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 112163071557696) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345474257) (lf 135253218738246) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 7084333436405832597532) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 127552476479496) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8781623046772594769956) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 756691603313459230) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1044931879969292300) (lf 1728595) (lf 1728595)) (lf 1071986469257216176))) (node (node (node (lf 9463472261) (lf 3195157) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 918839888039215168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 129753378816036) (lf 680011) (lf 680011))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 7379481339386699038744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 828747552714588168) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 134155988795496) (lf 1925351) (lf 1925351))) (node (node (lf 12147925139) (lf 89620801413150) (lf 12147925139) (lf 12147925139)) (node (lf 11879686313) (lf 7527136358968959959068) (lf 11879686313) (lf 11879686313)) (node (lf 128106595131529) (lf 828759097586679816) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458493610) (lf 1062950678941237304) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094446217) (lf 10940039198) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 7379481348182792060968) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564237461) (lf 118756785979406) (lf 14564237461) (lf 14564237461)) (lf 7986798647))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 963882476215304259) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 13154779204) (lf 761933) (lf 761933))) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 7896107267041817853976) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 13288824902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 7969741127546529169444) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 7527028273677414498334) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388872717) (lf 1153030365385375752) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 1153029269094957112) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151174) (lf 828759097989333006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852466233))) (node (node (node (lf 7305658333200028598407) (lf 3408169) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 6715317487938654404632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581247) (lf 117659824472116) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 130854232637496) (lf 1827031) (lf 1827031))) (node (node (lf 95668115988618) (lf 3309923) (lf 95668115988618) (lf 95668115988618)) (node (lf 8707709976289488437388) (lf 6346436651858344083484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 792710509358055432) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8560118002699601379364) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782161559) (lf 819740898585133084) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859493557) (lf 8264925058224903012382) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898132676) (lf 101164465455116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927409) (lf 7969930297422576746566) (lf 16040927409) (lf 16040927409))) (node (node (lf 86441664369572064459407374) (lf 1008913530458210348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719541) (lf 8264925065921484406828) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 792723704303091732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753999085790))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2105569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 918829992434565166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 98967589650476) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798001593970114710) (lf 91269531746326) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1677795333) (lf 3440941) (lf 1677795333) (lf 1677795333)) (node (lf 10920940896786378424328) (lf 8264843990133075312664) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1564847) (lf 8265006136212335362102) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 114362363281476) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5435940873) (lf 3309929) (lf 5435940873) (lf 5435940873)) (node (lf 11142328850567594852390) (lf 7379454319987958022172) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333745223) (lf 1152999579059339272) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1153022670682914852) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 900827138327379996) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460757) (lf 98966650126366) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898083468) (lf 127552744914956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709713) (lf 8560262142076933308496) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 963869282075697204) (lf 99517413531813) (lf 99517413531813)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 9076536757075279380502) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7379454317793297612932) (lf 3473723) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 6420241640352802766872) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 8265105220901695832128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 130855843250256) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 17180983304) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1044931881714122790) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846089) (lf 810734798842003486) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 7674674273965792755724) (lf 16309215443) (lf 16309215443)) (lf 16577880243))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 13087801408) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 11812519974) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888523) (lf 3162439) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 7084360455804573614104) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 140747891392526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 135255768875116) (lf 1990851) (lf 1990851))) (node (node (lf 10268876933) (lf 711652308504789016) (lf 10268876933) (lf 10268876933)) (node (lf 3691421747) (lf 8265042150715703230492) (lf 3691421747) (lf 3691421747)) (node (lf 7969930299079227113608) (lf 7674674271766769500168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429720636300764741676) (lf 140750643134532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850667668) (lf 774711505823563816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 7527082322370501181480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854691524) (lf 135249460641806) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16577781943))) (node (node (node (lf 4765048839) (lf 3178789) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 1008918479804039244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 864795044384964764) (lf 8264961099116549947444) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 15839133804) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707908) (lf 3490139) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 123155503644696) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 15838961772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 828759099465728036) (lf 15638241445) (lf 15638241445))) (node (node (lf 84022336846697872777953286) (lf 963853888912646168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 7084324430306089467934) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939107644646129676) (lf 1153049057083326472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 8560226100085774745656) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914386137229) (lf 864785690951942188) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825655833) (lf 112161460944936) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1153022669206519822) (lf 119311441748167) (lf 119311441748167)) (lf 1693417238545760312)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 106115288604825) (lf 100067101294636) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348761) (lf 114359276273686) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 4899282953) (lf 3457327) (lf 4899282953) (lf 4899282953)) (node (lf 101716705222823) (lf 6641539518842936737816) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 135253084520516) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 149538950201356) (lf 3342701) (lf 149538950201356) (lf 149538950201356)) (node (lf 97318524510351) (lf 6715389547731715719196) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874309) (lf 91268592222216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 9002893903664964468772) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 7527091324072197799966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 135249326424076) (lf 6510223433) (lf 6510223433)) (node (lf 15906513073) (lf 1153051260938453072) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 4630585349) (lf 3522827) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 918834384642531382) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 11812503588) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 7379472332187444281368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620096901296) (lf 8265105225299742343240) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876647) (lf 127557845188696) (lf 876647) (lf 876647))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318524526761) (lf 8264952078723155656732) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912455614601) (lf 8560027915313891016712) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 1153022670817132582) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330573028832560971784) (lf 864777994370547742) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107957911) (lf 8265105202209998159902) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352149) (lf 90169483231246) (lf 14564352149) (lf 14564352149)) (lf 958565))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1008913531800387648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 118758396592166) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 11007123492) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 135256305746036) (lf 7852597349) (lf 7852597349))) (node (node (lf 12147990677) (lf 783715955561054232) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 7674728314962298044424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676941) (lf 1044953872617767000) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 864783498371137576) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 7084369471799921393704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269451923604) (lf 6789140487533087719438) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986913369))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 15033172035) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 2097328) (lf 1826911) (lf 1826911))) (node (node (lf 3154239495) (lf 3408225) (lf 3154239495) (lf 3154239495)) (node (lf 103915460010125) (lf 6641539521041959993372) (lf 103915460010125) (lf 103915460010125)) (node (lf 963880284776317062) (lf 16510050422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1044931881579905060) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 734173611149213724) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 7895981169550786134046) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886871693) (lf 81373255860236) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 7674737355146901635140) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282651873420) (lf 11544059948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339638497305) (lf 8265105207707556298792) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415303) (lf 101165002326036) (lf 135804250415303) (lf 135804250415303)) (lf 208914457788476)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 900818892459933748) (lf 1400995) (lf 1400995)) (node (lf 833265998702641304) (lf 7527136367765052981292) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510288969) (lf 17181098006) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261111943) (lf 3424565) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 86871619387416) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223011896) (lf 7527172407557188288576) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345490641) (lf 127556637229126) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 7895981168451274506268) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 108860778528776) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1153030367264423972) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 1008892084880957468) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 891809492638416908) (lf 15101206733) (lf 15101206733)) (lf 17248690353))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 1008913531129298998) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 114360215797796) (lf 761883) (lf 761883))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 6641611576436974796824) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 123159664394326) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 135254426697816) (lf 1990885) (lf 1990885))) (node (node (lf 10268876947) (lf 3539325) (lf 10268876947) (lf 10268876947)) (node (lf 11879702697) (lf 7896026204447548293148) (lf 11879702697) (lf 11879702697)) (node (lf 119311039013061) (lf 7969741112153366380552) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 936849889374634040) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462601) (lf 918823944785068062) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 94569274638376) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443482329) (lf 107761669537806) (lf 16443482329) (lf 16443482329)) (lf 134706416615604))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 963880277192015939) (lf 96218610196615) (lf 96218610196615)) (node (lf 499757) (lf 8265060175009817395246) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 135251071254566) (lf 6510321741) (lf 6510321741))) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 105563317338136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15369609413) (lf 12349300792) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637))) (node (node (lf 30238650343447) (lf 819744752580083736) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308920467) (lf 6715371534432717832222) (lf 16308920467) (lf 16308920467)) (node (lf 1053954476615417994) (lf 7674737322161552801800) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 140753059053672) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302683) (lf 11275624488) (lf 1302683) (lf 1302683)) (node (lf 31339772813353) (lf 7379562412976084877352) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 9002749776382260445198) (lf 48934106488855) (lf 48934106488855)) (lf 7986683961))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 6346382606463792283672) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 118759604551736) (lf 15101321431) (lf 15101321431))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 86871887822876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 101166882185272) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 140749300858916) (lf 1892455) (lf 1892455))) (node (node (lf 118208171548823) (lf 810737553593761820) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 7527055295275178770462) (lf 134702322573461) (lf 134702322573461)) (node (lf 121509793800333) (lf 90169349013516) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960177) (lf 8560226106682844512324) (lf 16040960177) (lf 16040960177))) (node (node (lf 10551960965571011592206) (lf 963864884029186092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543145) (lf 7527055302971760164908) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 134150351650836) (lf 135804116164759) (lf 135804116164759)) (lf 17249001663)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 918841538447507508) (lf 55528894341157) (lf 55528894341157)) (node (lf 499763) (lf 109962706092076) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 7231862349700968775702) (lf 15101272279) (lf 15101272279))) (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 6715371531134182948888) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728441) (lf 7896125303430559924288) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345441489) (lf 17181491270) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 131404458746023) (lf 7527055294175667142684) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333745161) (lf 129751499767816) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 9076770951952484466724) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346057) (lf 774708756708950046) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424767508503) (lf 7527172388865490616350) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151123) (lf 1062946278478807052) (lf 5839151123) (lf 5839151123)) (lf 1153052362061512880))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 918839882200670272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466523) (lf 100067235512366) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 130852890460196) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 13624500363) (lf 3227973) (lf 13624500363) (lf 13624500363)) (node (lf 11745468587) (lf 95667712540696) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 140747891343368) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 135255500439656) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657349) (lf 112163272884259) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 119311039013001) (lf 1044931879700856840) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1071957878195994680) (lf 1941613) (lf 1941613))) (node (node (lf 119307280490633) (lf 10603749406) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418983) (lf 95668786282536) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443449493) (lf 127552879132686) (lf 16443449493) (lf 16443449493)) (lf 7986667575))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 963882483530252364) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 13288996934) (lf 6241755165) (lf 6241755165))) (node (node (lf 774704907278172292) (lf 3424599) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 8265042148516679974936) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 13959913552) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549))) (node (node (lf 30238650327059) (lf 918841536568459288) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638579221) (lf 8264898036627138740254) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162573) (lf 7969930263337716285448) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 7674737348549831868472) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10478020865789331144716) (lf 783720904101576748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558553) (lf 7527172394363048755240) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 882802293517877262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7047159865))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7084252369413516525592) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 134152767569976) (lf 14967038111) (lf 14967038111))) (node (node (lf 95668115988614) (lf 3342691) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 6789032397843495747592) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 8707691955289546227748) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985488019) (lf 864780749122306076) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 6715425577628246376478) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117504253868195217548) (lf 107761535320076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936145) (lf 8560226107782356140102) (lf 17248936145) (lf 17248936145))) (node (node (lf 855771350710796430) (lf 810743601377476654) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974313) (lf 6715425585324827770924) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 8560027921910960783380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753999085758))))) (node (node (node (node (node (lf 1106053) (lf 2105537) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 11678277678) (lf 1335331) (lf 1335331)) (node (lf 106115288703145) (lf 8264952087519248678956) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 11812388886) (lf 1777753) (lf 1777753))) (node (node (lf 2751537157) (lf 3457325) (lf 2751537157) (lf 2751537157)) (node (lf 101716168335525) (lf 6198817661073102192664) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564831) (lf 109963377180726) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 118760409858116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5435924489) (lf 3342697) (lf 5435924489) (lf 5435924489)) (node (lf 11142328850567594852366) (lf 92369446043676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166964745) (lf 81372987424776) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 7305793448880598712356) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 918823944650850332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 9076770976141740277840) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 872488965) (lf 3211529) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 1008905283517022260) (lf 95119098552453) (lf 95119098552453)) (node (lf 516123) (lf 117659287601196) (lf 516123) (lf 516123)) (node (lf 119311441666201) (lf 1153011674626949142) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900812294652502150) (lf 3506491) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160329) (lf 6641602569237720039448) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231151800) (lf 112163608428616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 134154378182736) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 7527082315773431414812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 6125057697579801018376) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257833) (lf 140749300875302) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330428896601853558792) (lf 819744752982736926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104703966975552176150) (lf 8265060166213724373022) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 9002893890470824935436) (lf 14430134419) (lf 14430134419)) (lf 1108019665060905138))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 963875879145463872) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575917) (lf 105564793733166) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 101166210285606) (lf 1827027) (lf 1827027))) (node (node (lf 3020136461) (lf 3211591) (lf 3020136461) (lf 3020136461)) (node (lf 15771984011) (lf 7379508360984463310872) (lf 15771984011) (lf 15771984011)) (node (lf 11953940559313576148996) (lf 9932333076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 17181802604) (lf 1990819) (lf 1990819))) (node (node (lf 12147957909) (lf 756694357796782104) (lf 12147957909) (lf 12147957909)) (node (lf 3691405331) (lf 112160655638556) (lf 3691405331) (lf 3691405331)) (node (lf 8560226109437932765320) (lf 8560117987306438590472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 140750777352262) (lf 15906726093) (lf 15906726093))) (node (node (lf 7969822186296669536392) (lf 783718705078321192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 98967321215016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679371776148) (lf 17181032462) (lf 990910679371776148) (lf 990910679371776148)) (lf 16577650871))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 14362632278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 15973351534) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 8265105198911463276568) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 16375513115) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 882802294994272292) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517438318590189256710) (lf 963859940656201752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 7379472335485979164702) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724082885) (lf 78074720927756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 9076734934150581715000) (lf 1958119) (lf 1958119))) (node (node (lf 846763051944411276) (lf 900814494413422636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542185) (lf 8265060171711282511912) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 82473304375316) (lf 119311441748119) (lf 119311441748119)) (lf 208914994790492)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 1008913530592428078) (lf 417827) (lf 417827)) (node (lf 7084382990303170461848) (lf 7896026213243641315372) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5973401673) (lf 118757322850326) (lf 5973401673) (lf 5973401673))) (node (node (lf 79791760605869319544422404) (lf 3506479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 6715326495137909162008) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702584) (lf 117659958689846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 17181474884) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 149538950201352) (lf 3162479) (lf 149538950201352) (lf 149538950201352)) (node (lf 105015240155303) (lf 7084324429206577840156) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120437257) (lf 11812274184) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 9076680879959936892964) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 963859940924637212) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791060552) (lf 17181016076) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17248886993))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 12214362166) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548467) (lf 7379508373079091216430) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 101166076067876) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 7527046284777389129752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 129756868477016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106114751783085) (lf 7084369465202851627036) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668906183) (lf 1153011673687425032) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 8560226090190170095654) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84122774184073) (lf 900809546275553310) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 6715389554328785485864) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443400389) (lf 91268994875406) (lf 16443400389) (lf 16443400389)) (lf 958517))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 13422362691) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074909) (lf 109962840309806) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049483) (lf 3342663) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 1441819) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 17181868148) (lf 7047258181) (lf 7047258181))) (node (node (lf 12147925125) (lf 810737553325326360) (lf 12147925125) (lf 12147925125)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 15772262603) (lf 7969876220142187741192) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1108004267401068632) (lf 15906676909) (lf 15906676909))) (node (node (lf 253979) (lf 900812295390167080) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 7379517376979811090472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854576788) (lf 7305649321597894688782) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986913337))) (node (node (node (lf 10134610055) (lf 3162407) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 15033983072) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309039) (lf 109963242962996) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 107764488110136) (lf 6510338135) (lf 6510338135))) (node (node (lf 3154370575) (lf 3440993) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 6715326497336932417564) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 2097179) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1071953479344177188) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 711654507528044572) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 8264916051025648255006) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510062301381) (lf 792714907673067532) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 7969885260326791331908) (lf 16040911023) (lf 16040911023))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639465) (lf 6715398563727063498796) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 107762072190996) (lf 119311441649815) (lf 119311441649815)) (lf 1711431637323710524)))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 918833285130780707) (lf 1466531) (lf 1466531)) (node (lf 864792845495894168) (lf 105564659515436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332287234073) (lf 6125057705276382412822) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325701) (lf 3473717) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 8264852997332330070040) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 129755660517446) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 114358336749576) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 8560262117887677497380) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 1008913529384468508) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 936845488912203788) (lf 15101206729) (lf 15101206729)) (lf 1153052362330144976))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 900825483422752832) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 118758262374436) (lf 778315) (lf 778315))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 6715398552731947221016) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 10402988040) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 17181638744) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 8264961085922410414108) (lf 12953460911) (lf 12953460911)) (node (lf 114912455598217) (lf 8560036922513145774088) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 972878686393663544) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280507017) (lf 918821190502998046) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832836757) (lf 108861181181966) (lf 14832836757) (lf 14832836757)) (lf 2023543))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 13690830915) (lf 127005338443943) (lf 127005338443943)) (node (lf 499741) (lf 117659421818926) (lf 499741) (lf 499741)) (node (lf 794717) (lf 17181229094) (lf 794717) (lf 794717))) (node (node (lf 112710479093893) (lf 3293521) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532865973856059404) (lf 8265006119719660945432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758931077) (lf 13153894427) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 7231871364596804927524) (lf 7315693605) (lf 7315693605))) (node (node (lf 47830836387863) (lf 900803493190197272) (lf 47830836387863) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 7084306415907579953182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 7969885227341442498568) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7305793459875714990136) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 13087604776) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 7527136365566029725736) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 9076536752677232869390) (lf 65426915254295) (lf 65426915254295)) (lf 7852597337))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 6420169582758764707864) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 7896125296833490157620) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 127555697705016) (lf 1843423) (lf 1843423))) (node (node (lf 86871016292486) (lf 3539297) (lf 86871016292486) (lf 86871016292486)) (node (lf 8707709976289488486540) (lf 7895918118056491204636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 127555161251944) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 7305739405685070168100) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834823) (lf 810733699330375708) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447589) (lf 95668115193886) (lf 103916265447589) (lf 103916265447589)) (node (lf 130305886822541) (lf 91268860657676) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936169) (lf 8560262135479863541828) (lf 17248936169) (lf 17248936169))) (node (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543129) (lf 95669054717996) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 135249863294996) (lf 135804653068487) (lf 135804653068487)) (lf 17248936159)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 12080930868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499755) (lf 8265042159511796252716) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 7305649325995941199894) (lf 14564384969) (lf 14564384969))) (node (node (lf 756688309476966532) (lf 3359035) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447385737) (lf 7084306412609045069848) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728433) (lf 8265060184905422045248) (lf 141300197728433) (lf 141300197728433)) (node (lf 9445746397716005191888) (lf 118761215164496) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135164195684672269221896) (lf 130851011411976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1153040262869221412) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 774706001822973982) (lf 31337759285257) (lf 31337759285257)) (node (lf 30239992635415) (lf 109961766567966) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761491) (lf 1071953477733564428) (lf 1761491) (lf 1761491)) (lf 1153051262549885104))) (node (node (node (lf 11074084997) (lf 3162391) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 12885426211) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7895990173451506008088) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 10403020812) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 17181769832) (lf 1892515) (lf 1892515))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460905) (lf 8265006121918684200988) (lf 12953460905) (lf 12953460905)) (node (lf 128107132035209) (lf 140749300629512) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 1098979475960266808) (lf 7315742765) (lf 7315742765))) (node (node (lf 119309428007049) (lf 13087522846) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 8264925063722461151272) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443482309) (lf 129751902421006) (lf 16443482309) (lf 16443482309)) (lf 16577880279))) (node (node (node (lf 4764852231) (lf 3473695) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 1008918473160097827) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 761885) (lf 13960085584) (lf 761885) (lf 761885))) (node (node (lf 918820095354028164) (lf 3473751) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577771) (lf 112160387203096) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736550504451858498) (lf 14496235547) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 9002758795676143108132) (lf 15906709733) (lf 15906709733))) (node (node (lf 47830836371475) (lf 10939990040) (lf 47830836371475) (lf 47830836371475)) (node (lf 29140480991253) (lf 6420241643651337650206) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551661581) (lf 8560226073697495678984) (lf 59928551661581) (lf 59928551661581)) (node (lf 201218077835310) (lf 8560181064089500958776) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 10478164998020038606868) (lf 810742501865848876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543159) (lf 109962437656616) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 891809492772634638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338862825528))) (node (node (node (lf 1677795335) (lf 3522857) (lf 1677795335) (lf 1677795335)) (node (lf 57728185999369) (lf 7526974227183351070744) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 135252279214136) (lf 1826975) (lf 1826975))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049810471) (lf 6641584557038233780252) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933703852103) (lf 78074452492296) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 8781478931584518651940) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171532435) (lf 864776894858919964) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 7084360459103108497438) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707800064226900869260) (lf 108861046964236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936113) (lf 8560262136579375169606) (lf 17248936113) (lf 17248936113))) (node (node (lf 999886538786652302) (lf 819750800632234030) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974297) (lf 7084360466799689891884) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571222) (lf 9002893894868871446548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753998954686))))) (node (node (node (node (node (lf 1138821) (lf 17248821441) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 11677491246) (lf 303139) (lf 303139)) (node (lf 106115288703129) (lf 7084369473998944649260) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 101165136543766) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 2751668233) (lf 3506477) (lf 2751668233) (lf 2751668233)) (node (lf 92919941079177) (lf 6346391613663047041048) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 127556503011396) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 149534520999944) (lf 3178861) (lf 149534520999944) (lf 149534520999944)) (node (lf 11142328850567594819598) (lf 8264898035527627112476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259986953) (lf 82472499068936) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 7969876235535350530084) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 10940022812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 130851279847436) (lf 5436448841) (lf 5436448841)) (node (lf 17248919761) (lf 1153040265822011472) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 1008913530995081268) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 1153040261929697302) (lf 15101272265) (lf 15101272265))) (node (node (lf 900812294652502148) (lf 3350935) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 6715389545532692463640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151792) (lf 117661166649416) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214430691536) (lf 135253889826896) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715618958) (lf 98966515908636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311039013063) (lf 6789140484234552836104) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 7674674288259443916838) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988180) (lf 819741998096760862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564352197) (lf 82472901722126) (lf 14564352197) (lf 14564352197)) (lf 2007157))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 1008911880586788928) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 108862791794726) (lf 1827019) (lf 1827019))) (node (node (lf 5167620109) (lf 3227975) (lf 5167620109) (lf 5167620109)) (node (lf 8633859947400709554314) (lf 7527082313574408159256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940561512599404548) (lf 10403086356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 135255903092846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626117) (lf 774708756306296856) (lf 99516339626117) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 7896125283639350624284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262138234951729288) (lf 1153022668803866632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 1044949474571255888) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878684850667656) (lf 810740302842593320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 7896017203845363302440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854691476) (lf 6125057700878335901710) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1112522164304265398))) (node (node (node (lf 10134560903) (lf 3227941) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 105565196386356) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 16376004724) (lf 1810589) (lf 1810589))) (node (node (lf 2080497675) (lf 3318163) (lf 2080497675) (lf 2080497675)) (node (lf 103915728511117) (lf 6346391615862070296604) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 16375832692) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 891809494249029668) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 7527046288075924013086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724082829) (lf 6789041407241773760524) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 1153035866164822072) (lf 16040911023) (lf 16040911023))) (node (node (lf 990878240020267148) (lf 918828892922937388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 117659019165736) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 90169885884436) (lf 122610110881991) (lf 122610110881991)) (lf 208914994790460)))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 864792845495992488) (lf 8264961094718503436332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106505241) (lf 127553416003606) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92919001325703) (lf 3309875) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 7084261376612771282968) (lf 128104984289447) (lf 128104984289447)) (node (lf 175926223028284) (lf 123157516910646) (lf 175926223028284) (lf 175926223028284)) (node (lf 123710025179345) (lf 114362497499206) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 149538950184968) (lf 3211631) (lf 149538950184968) (lf 149538950184968)) (node (lf 97318524477583) (lf 7527046286976412385308) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333745221) (lf 101164197019656) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 7969885242734605287460) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 963856087936163868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 7896026205547059920926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 828759097855115276) (lf 123709085556937) (lf 123709085556937)) (lf 17248886961))) (node (node (node (lf 2483134469) (lf 3408145) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 13087719478) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548459) (lf 7527082325669036064814) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 107763145932836) (lf 778333) (lf 778333))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560118009301034123400) (lf 94568200896536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 130856380121176) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 7527091322972686172188) (lf 11879702701) (lf 11879702701)) (node (lf 119310502125705) (lf 792724803009429512) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 8560262118987189125158) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 900806791725080606) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7084324435803647606824) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161584277) (lf 11812323342) (lf 14161584277) (lf 14161584277)) (lf 16443662517))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 499765) (lf 8265042160611307880494) (lf 499765) (lf 499765)) (node (lf 999920077649821850) (lf 129753513033766) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112710479093899) (lf 3457353) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 59926403915789) (lf 59926403915789)) (node (lf 15369576645) (lf 1441947) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 17181884534) (lf 7047258149) (lf 7047258149))) (node (node (lf 6641530511650192507012) (lf 810731500307120152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 13758980235) (lf 8560172030501967134728) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 140751985311832) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 918826693899681832) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 7527091329569755938856) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7969732108252646506510) (lf 1761367) (lf 1761367)) (lf 7986815065))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 1008923970718318659) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 7896107282434980642868) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 108863999754296) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911371) (lf 3473761) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 7084261378811794538524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 2097307) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1098975077108449316) (lf 15369543845) (lf 15369543845))) (node (node (lf 87421443301511) (lf 756694358065217564) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 6641611579735509680158) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323589) (lf 7231790286609372577804) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936173) (lf 8560181070686570725444) (lf 17248936173) (lf 17248936173))) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 7084333445201925619756) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 118757188632596) (lf 135804250415255) (lf 135804250415255)) (lf 17249001711)))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 864792845361676440) (lf 7896071249239915102252) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288921) (lf 792723704437309462) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187370117) (lf 3359031) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222821) (lf 6420223625954293252120) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 8265042170506912530496) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474265) (lf 134153707094086) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (node (lf 131403384971431) (lf 6715398554930970476572) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933703852041) (lf 118756383326216) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 8707836070477622345764) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 756694358199435294) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772698647) (lf 105563719991326) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 972874285931233292) (lf 123159329734856) (lf 123159329734856)) (lf 1153052362330144944))) (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 918839882200645667) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 7379517380278345973806) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 127554355527716) (lf 778267) (lf 778267))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 3154468875) (lf 7084333434206809341976) (lf 3154468875) (lf 3154468875)) (node (lf 1614019) (lf 96767426232328) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 129757942218856) (lf 1876131) (lf 1876131))) (node (node (lf 10537312403) (lf 89620398759960) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766697) (lf 7379562406379015110684) (lf 106114751766697) (lf 106114751766697)) (node (lf 119310502109321) (lf 1153012773199069192) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 1044936280431722552) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007063) (lf 918841536971112478) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 6715398561528040243240) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449541) (lf 114358739402766) (lf 16443449541) (lf 16443449541)) (lf 7986896983))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 13691805772) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 12349472824) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856010252) (lf 109961363914776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 125907840311429) (lf 13154607172) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 7305658340891777351716) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830433718279) (lf 918823944382414872) (lf 47830433718279) (lf 47830433718279)) (node (lf 1482805) (lf 7379454321087469649950) (lf 1482805) (lf 1482805)) (node (lf 59928820162629) (lf 8560181037701221892104) (lf 59928820162629) (lf 59928820162629)) (node (lf 201218077835366) (lf 8560172056890246201400) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 1269899) (lf 963862690173468712) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 105564391079976) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1153012773601722382) (lf 65426780905495) (lf 65426780905495)) (lf 7852597305))) (node (node (node (lf 13356032135) (lf 3375401) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 6641530511643681980440) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 129754720993336) (lf 15101321375) (lf 15101321375))) (node (node (lf 95667109314694) (lf 3162467) (lf 95667109314694) (lf 95667109314694)) (node (lf 8707709974640019669132) (lf 8264852999531353325596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 76974940848136) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 7969822192339821985828) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879239) (lf 819744752848519196) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447573) (lf 7895990176750040891422) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306960629901) (lf 11812306956) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040927441) (lf 1153049061109858372) (lf 16040927441) (lf 16040927441))) (node (node (lf 10551960982613777399822) (lf 1008900880973979692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 3825541145) (lf 7895990184446622285868) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 17181081620) (lf 135804116066455) (lf 135804116066455)) (lf 17248936127)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 13087703092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499739) (lf 112161729380396) (lf 499739) (lf 499739)) (node (lf 14564384921) (lf 8560027923010472411158) (lf 14564384921) (lf 14564384921))) (node (node (lf 900803497552822404) (lf 3391803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716705222793) (lf 7379454317788934766616) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 117660629778496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1013431976714764496) (lf 127557308317776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 8264925057125391384604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135754527527676485861384) (lf 134149546344456) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 9076843009546522525732) (lf 7047028777) (lf 7047028777))) (node (node (lf 48929945329673) (lf 783715955963707422) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424633159703) (lf 8265042151815214858270) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 1098975075497836556) (lf 1990867) (lf 1990867)) (lf 16577896691))) (node (node (node (lf 13221568645) (lf 3211543) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295240175770) (lf 8264961095818015064110) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 135250937036836) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 8264925054926368129048) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 140747891376140) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 130857722298476) (lf 1990891) (lf 1990891))) (node (node (lf 10537345173) (lf 702645109250031640) (lf 10537345173) (lf 10537345173)) (node (lf 864788446912544936) (lf 7527172387765978988572) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668906121) (lf 7231952413996934955016) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 1107986675215024184) (lf 7315693613) (lf 7315693613))) (node (node (lf 828746454143238280) (lf 963859941058854942) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 7084360464600666636328) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832672917) (lf 130851414065166) (lf 14832672917) (lf 14832672917)) (lf 16577880247))) (node (node (node (lf 2617434119) (lf 3490079) (lf 2617434119) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 1008918477656555596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 1843421) (lf 14496956504) (lf 1843421) (lf 1843421))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 8265060162915189489688) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 14496784472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 9076545771971115532324) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836371463) (lf 10201096216) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638464533) (lf 6641602572536254922782) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344237589254090412032012) (lf 8560262102494514708488) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 201218077802542) (lf 1153030368606601272) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10478164998020038606860) (lf 819749701120606252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772715033) (lf 7896107275837910876200) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511405016791359471638) (lf 140749300678670) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1693418338862694456))) (node (node (node (lf 2751537159) (lf 3326251) (lf 2751537159) (lf 2751537159)) (node (lf 10920724715757726105608) (lf 85772107743256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1564855) (lf 7527136373262611120182) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 17181376568) (lf 1843297) (lf 1843297))) (node (node (lf 1006739465) (lf 3211625) (lf 1006739465) (lf 1006739465)) (node (lf 61026049777679) (lf 6715371533333206204444) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 792711608869699592) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 9002839860469435924516) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 878307490923020316) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 7379508364282998194206) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132620) (lf 114358605185036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040730801) (lf 1153040265150922822) (lf 16040730801) (lf 16040730801))) (node (node (lf 999903581552459926) (lf 864786796906020910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719529) (lf 7379508371979579588652) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 1153040261795479572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753462083774))))))
set_option maxRecDepth 524288 in
private def p31913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d425050a780261b1a852c70709bf12c426f50a3869210fa850c2910e2a01a4131509f80ca41ea492c925104942762d3864ea1373ee447e48d591ce235284cc011002e03d284bc7c91cd1425636387a10c9d424e103802f0d9e0882848c429115224d444e5011840e4044110508f88d2122a846c8eb0d0d247649687df1033206448e508b88921f9a3f2c6550fc9422625784c29adf00bc01b8d6e89bb12c426e48c39246230a843ce2b1cc209bc7215085840e0872841c067013d420622787e6a0ff12bc366850b098541f61af86cf0066087a83dc2bb016e03ca83cc1730cf6080a071c67d090a1ffa070c0e1000e038a83bc58902153ef623e8fbc9ff33fe434350758cca13242bd50738cf21f143fe50718ff60edc193506f839a11bc0a981f49ecb11a47b2506d88a61d043f5506988921954336905d8d123fe62478f8991e223cc45841ff83a607fa7a6c6751e993d4615d832d06493d364038f4b88f21ffa79ac5dd0957236c42d44a9841e00f4376837d053608f2053c4ab085612a2052c0a7000a0292408c0670149203e0018811101d391e39a85529c0702d42b380de908f005c05a818b0be6193a275c07509d514a61968ff889e3247c42344eb897217dc38b84f0861b3d2c79b87d31ea10a3e1478f350fa23d32147c7db0f9e3cfa07dc483100101fe10883b505260992028c05300aa015c028804f00fe36d47048e5b1c8e0c3c10890691d2603ec38c8e990fa239bc14583b504bd03ee8348e9304223e241338e6f07821f4474c40818d9e087203fc05300aa014402784b900fe33246d38e031c0a0c3c38d80fb09e240a433d847d03fd01fe082805500a2013c03f8e5d1b6e3924187871b20d240a47c48e9f078239c43e88ea680ff01fc03e808100aa0144027852909d61c6c1868f89051e41bc834905d1b750a3e38d8f89061a0c3c147905d9b7241463ed8db09f130844836430d89720c32294c4b91c861c6c82e428f84221c6c1878dbb0a520a3c8288f88a0df40a438d84b901f6060c278506d85160ed41325051a0a20992835c47f0ff516f62f584ee8b5b16b42de864ea0d30844387828f04c50c5605b831501e5419e38b879f07721f1a832c351087d418e332857e9f1312e4294870d09dd3e161a483c49ecb11242474f619f0a3d847b187cf1ec93e167c28f830fa63e227c2c7db0fa23e12830c115031541460bc8a9e89d7013c27590511c9513ae25c84eaa0a3013c8288e4d0972418c278871720c1418e02790511c9a17dc830c7cf1ca5417e2909048a0bb414482484f11cc2149c2fb8e5f0f9e39a282dc4b7041e012c01050598b3a193a41cc9251071415e47e890d9246243282ac6ef0096136245fc8e7117d21964928864a0a71e7c3e344eb8bda149c27550518a52413e3869048861b17b429384ee817b075c05e4309861a0c2421f504d817203d2825c4b909d5412625c84eca08f1c4c38d8320a08712e48214225844a008240fc8610d12207c47a50398cde309a42bd03910ad411613387150e322002821c71b09d9410638c8264a07f0844133503d822a06122c7c58f0d3d3e863318fa0a07711840f45039926a23a281bc149026e00820a1c1330286008281ac2bb064907a633381e8a06719942e250318e2e40be25c84f0a05b405c344502b89721c6c278501583a24052814c2110e36099a813c45b094d40962ce85caa02707448095023825222f441dc9131075242648d8908a043249445c501f8e36099280ec909123622ea80dc8e911af24d446b5019909a23aa440c92b1101405e49488ea91b7206446d50158cd2404e22d81ea86630cc42515011917e239c435500f88b23fba7d1c6691f45403645c892511fd402e0e981d701e940263d6844f0fd13fde1988ff6a00f224c48f892ca00b0aec1905003a0061f543eb8e72a00739d43ec8eaa9d6339ec75887db1d71400642989309fff02fc39d8fee9ffb021c6864ffb92523f9a7fcc45909413f9e2268fe69fef102c2504ff5880e3e9a7f9c0d503d53fc61098215087d3fbe15d82f48f971f343e58e729fdb3acc3ec8e7c9fd71f2c3e48eaa9fd309bc71f4fe78cba1eb43f44fc388ce3f0a40dc81b1062042a7f2c8ab109b24ac42648339f8e122a40ec81d10653f8e2088e569fc3088c22e82ee9fbf03c4100411b823607fa7eec8ab112324ac4484fdb897612f43274fd98ace193a7ebc4530cba3e6a7eac36b1f9d3f4e08f87a70b8d3f461a48fcf8576117421f4fcd839619740ee4fcb877220027e4c3e90f5a122c3f38fc7925222aa7e2c45f027a124a410c82111ae17727e1c34307453f0632e87e89f7f05140e44fbd83a605c40ff4fbb90c63ee6491886c91ef03b46d740f981f2003c07d48b3903e22ca406c80d11ee1ab2445c9191115222649a88889f6f04540104fb583a608027d9c59d0b8d3ec611482ac925324ac4944faf80ca03d27d6c8a91f5724d442b485f91e6217a7d4c4051f4f115c2504fa588ba0bc27d1c1d101b23e8623081ea9f3f11a47cec4470396123c06288b103be214e40e88529f37072c06281df1f33042c7cbc84d125620ba0f4c1d1027e07a27cac6bf0d72074c0ff817302e21f1a249c1d103d11246249841909213e4e0e58657088e07727c8c1cd0cde11ac0fa4f8f81360722346c54d0af11a2e346862f0d153e361ed84670921) (ReplayFast.packedGroup 6 0x12bc26348d387a23f0a0fcc1cd03f107d60e681f483e707340f9424f8412093a270c4b109c1092e104824a8493082412448b589023f7a271c4b109c5131628784c4815f22d4057487d916a21f2430c8b510c1215645a8854906b22d441a489f91e6227a453c8f311e1212647988488573229c15c4817914e205a40ac8e71029232e47388ca91a3246446948cf9232233a43dc91910f520c648c88309127247c449488f9256223a409c92b1025229649588d0914324d44504897926a225a405c92310151ab647d86ac914723e4356463b91ca18ea450c8df0c75227e471863a911f238431d4429914a10a243fc8a1085120ae45184289027227c2144347911e0d1a15cc87f057102be41580ae8007204c001480b9016000a40ac8150005205e40b8002a2630744898513b80ba44ea87dc1bd21f5446e031911a872312e41c850db841e436a10ec6d50439429603190a49adf00cc6b7507983a641e2723c4bb1c8d41f613c907c8a5311d4294431580de0c527d0c1d11f4104760ea811c858f084c16342638422098a130c21104c1154e25d855283cb07440f241e783a2079a0f6c1d103d908fe107823e847b083c11e4239841e08e211dc20f0475097e108825e89df12e42774355842a0d5211bc20f046d07f60e981fc8407074c10141fb83a607ea7e0c4551f81136625b84d8a08301cc82051478e2e451a03fc07300fd41ce23f9072a05301dc8145055896e41528bdc05d00c6371a8bcc57109b145de21c8435078920461468810a2eb05a401051738522407a1b9c373087d0be60348211051a0c3c13142f385e610bc17c5171853e02728b7c06b205d131601a84c4a143053c00b80daa0871c4c8244fd18a5e01ac821431ba21e137a18bc47b1fa1099614880690422428438a8317063609921bbc49b06ed45ae08a916aa2db01a4148911e90eb229c43a512984e644a28b5c3c10315099613283a9875210fa261c0310192130a8b4d09b0e410f2e01f85370795459e04e9165800e03da820c21107824102300c6010e41458e40788c4a2c30edc20a515f84220edc38c8260a2bb0844132826307520c2288fc211223d43d638b90f4a2b71b2439044c5895e1b3426251598516407a8abcfe50911452e258914aa2ab1c641db9052a1af01dc81545bf8b7e435a8a9c4af09890936104824ca253082437d9128a2a31b34390514f85160ed420a5115841244ec17f911484cf01cc10883c104cd1aa63548720a03f084480f514d804e067c046514b8ba6138280fc3b5203d452605a864e922701c4817486d924621b4489511f8e32447a0b3c113032e059a8a0c1b9228116ae2d5864ea28f12e403a85f709dd451633285c6a2871c34276c4b900d613b248dc72f0eb5244648d8910a28300ec051513f900619d4351489d926a227421450bf88f242fa89ec45d071d0eb61048393075a0fe412782fb067d44ee37f84dea27306ec89bc03b013d44d625c870d0a6213b2899c211203d173601d809c8b93172431f85cca263199c0f3512f8d8e0b0c3b18324a25b10bc18f512b806a044c2628167116e20f6491883ca2530e5c126437786ee105a893c37706da10fa1d9c72f0e850eb61d683b305b5442e3c7877901c543fe0898166873f12c41cf90ff223616f688588ca8ae715cc2b4864e8a5b12e4385852d0b79449633c87fe877f06bc20943bb87760efc21f512384220992855c70d0a461b8439647058412015438290aaa243120c21f511f876e099288ec4af00561312830c1af20c1249642688589173249445c511b84121c1c126407f8e1e01fa88cc775222f121433e87fca22b232c885824aa22706f4888c29f0149241624288298cfa07fa173c829114e241439042db85ce0b6c21f510fa0422312886c7c70e223d32885c8e710e5442632385788bd30ba42ba80de8bcb17a42f2864e8c03230c47e45ff8bfe1914300510780ee410a882c61f220716742fe51018f3e1bac3634165896213840b28841119143fe38185d709c1209e4738826879706d403380a287930f2421983caa1fb00e4860507d840e41f2489c2090df6017c12644e9897213a2420c913108143ee152853f01490e4603884ec871b0e44216838ca03f01dc80f50f982e619ec2fe50f7827e199c2e350f58bd613a2879c44908a62ff2878c47f0ff9063601c809d001e037a0c4c18d00220622877d0ef21e238dc13b8e74a1e309ec13e8e2ca1df346468782791a1137de7668e4106ca37da876cd051a3e0d9468450eb841e010c11b50e988d619bc7fc50e787ee0fcc56150e5822a053a871c65f0c4e1a7a870c659019241b43a082d521bf24bc442c9191109437615a8304a1b71bbc11f50d987820ee415450d78b5e193a86ac0b101b5434e3cf87b288631e7c37587b2840310c42158677040143461d983ad087d433e23d83c2a19b04540c350cb90061a92864c0c916910876103802f059e0872863c14b0715431605880f6a18702c407950c18162037a85fc805094d046e0e9811b0c9d42f609b90b0a1770844133c71904cd3d4623a8f50a17303dc15e80b105ed42de22c90b588f2129a859c42f086a1a9e19b84a68d4b1a9c31e86a49137247c44d50b18cce124a0f5c1d103d542be05880dc8f4b167c3d2430d816203d2147c28f061942b610982bd00413ea67d4840b029d42ae1cc824ca153)) (q (ReplayFast.packedGroup 6 0x38fc72081b90fde379c71d84c505fe45ac45b416590e238a418d860509b615042798e371c021f5471e85c102ca065c6f34165a14a231c48884db22e2181471b87cf1c02464c6f38e3f1c82044c3f781651c7603b43af4871822221c471980671b5317a48c34871836621b671b87db1c591c4e302831b0e261504784806b0f9e40c478647138636149471846f39c720ba40c643ad882a0eb420b46a988fe10fa1d5c3ab031517a601c809c873f228442541638e2640ba073c0e702c5044618d872b022238da1ccc65f0b8904460888dc9063604441cc86a91da20c6c134805909e63b9c1cf891f1de217a477646a989e614bc2928ed11dd209a43e787d50df63b947788eef22a21c5c82988fd072621b21ccc1111b920c6c08882a907323b4427986a90df609a47738ee9214a14dc461875b1dc91aa613487cf1de2016c7738ef3123e1fbc7764399812609a4279852f0a4a1aa41cc8da91b9e1f3c3ea8dd520ce374a354ce151db21f3c3ea8edf20ce3b721cccee90df6016c3e787d507321b3439088ff11fa40847dc84c5049a37e48c08e168bd31fbc77943999c363c348338f0a82230c6c049826909e60a7c08883991db63be48d18f110a5e21c478a439982220a7c134831b09e617a46e38dcb072e45e41cc8dcc8bd3044418d80930bd21aa437986f9205e3b5a354c29f1da61aa476a86cd00b209a427987db1db214bc76b86018c02137a354c537213517a602c829f04d213cc2f486a91ba23bd41cf891f1e023bf43f78f029ba3024c2978ef710e340c478f46a98df6016413484f322520e5c4398fb9119623f485287db0d5214bc77d46a990e23c1a2f4c059053e09a427985250a6e17a477a8ef7073e247c8bc8f011dfa0e4c38887d520a63bfa2f4c059225221cc46590a51fe5044614f831b013609a427981111b52371c6e88dcb073237348959178873314bc8d44111853e09a418d84f30222387c70a8e190df617a470e91790d520e643f78e248bd30a7c04990311c45044618d8093013609a42798eeb0bd23c147888edb1e1212c402e90a5041245c48bc88c5119a0e4c43a818b0496044408a8dfb006a03a44074f0584d23c1476b8ed500ba1be48ad84de9e0b45c4782515b91861d6a782c05b04d23c14126912b87260624870c4851e2f19f47da4f0590e63ee446588fd214a3bee8a88f048bd33bac8c4831b1c6e0a7c049809b013209a42798f171dea3b4c37c90a522f2230c1c988fd0316005c2f4915b1df53c5e29b8f1721371f6c76c4f178a6e024c04d809904d213cc8b887db1e1e42948bc88c3072623f40c580170bd2456c78b4eeb853e0c6c2978eeb1dee13ac78f4eeb9c6e1f6c3e884eb1e3521c637d909b04991d6e47e9150863736ac3ad8eeb234e38cc8ae8eeb21c21d6c438831a9c4304e408e4ad7806244aa18dc0691f362b5c051803f00720c6a56bc28d1c2d21c656b8ca702b20554642918d17391d6e77580a51c56463c870915d053e09a47008e311c52468c71646a99c3e3854710805b05fe092c4388fb9122223f4354875aa34f0a5405250e19dd643840525197807e1b8426c516b921a1d7a870d16b21c145c637d87071e2141c6385872c9dd736ac8cb918f1dd6462401c915d234e06f48388e3100ba38047168e29072e429438388cd10ea38ac8b8824ea34f00e48d3806901420a3471551a7837a469a8d6c45b092546ae23b81faa32f463c775915d232d46a63ed8dcea34f38047168e29072e38b471b8e2904e61bec02d824d10e6232c8528e30a3470e5c8bc511586960472775ce331dd6468a838c29500d20282775ce33231e3bac0dd90709dd738cc77581bd0b6e0e343148de71c5a38f41b1858b18f53bae8c791149dc73bac77151a58cd2079a8d1d18f1c6213d471751a18cca467e2e2919d8c9615ea8cdc67d03f935c614680691fbd0c6e6b88e1f1c3a386c37c805d00620c6c8954e239c3e38643e88e22a33319dc0fe5197a326329a8cac05b0412379c6b98e01022600b4055880ea32738c471a85d31c01464677b8f1504e63b628c7c06b20953c7e78f8f010f9e3be28c6c47d03f544568388e32a1c338cc88a806b21c102f62a780bc87330e5c1cc8e22a31715648445189a30e38ca8aece3322ba00e48c3cdab020235ca8c1c8ff22a140368069150a137426c8a8515d80ce45748c1809ea30b4544366803511fe40848a95183836638b288ad1151c6546061c9906095b3182430b8ad8a2ff3eac0fa517d8df2137a8bcd0a50b7a446a8aed15d00ce45ac050517185fe1de471d516b854638aa8aec067220206d404f512b8ab241fa88ad04b21c13c7e3e98f1ea20338d43ed8e36a1c338dc27f8e30a0e338d427e8e309e3f1f6c78f50458cee3ed2801c807014d3fce3ed8f0e9fdb198c0f34eeb9dd609cc7684fdf86223f0e38a8262800720ec0014f9b8e3613ba758c1972255211e0078846926b0a2c8ae416580c20592495c47f20e1248e2288f9a898712bc261491f8dfe445248cc6ff123523ee22990e091f3084482247cb8f963fb2479d0031d6123c625b917891cf00e48b848e580ca45c2471c07322d5238625b9100873f018c1cf4081840e02020eec1cb03b907c60e681f083ef07340fb48df8cd23fca110c2070441087e103821e83bf072c0ef41e1839607820edc1cb03b5130625784c0898f) (ReplayFast.packedGroup 6 0x13ec7bd523d84a20c8a1e4c257079148ee723864ea46f111491b52039126480a193c6ed047d0c8e1938435064548e609f9130a403117c900506d8ca6458c8365237856a0b5291ac80324671da4915523190061a82906c7c5241948be09f85c4a2ef09448bb8320a45b05dc0e3522b89061ffa914c6631f89489e192828b0651489623c8807242507e61a181f8a447222418052218dda08ea90fc71904c1487605f81e4a43719548045219856a23ea8f1c40b23c5485e2d2811ca42b0d0421f4ff788ea3fda909c457080e1292908c06f04bd483e8a38f9b078948360bc83c6a41719d435052098c521a92903c89306cd481633c8f4aa407112c10c83ed06d1480609e81e4a3ff1ba411d5191823e46428fec457094947ee331845b1e9a42fc3bf913ea3f3223418251f78dd208e2446c85f111947d61218300a3e7401c1b351f18b26198489f51ef900a1ff283bc65f20ed47b622d90b0a3d7109c1b351e984a20c828f3c42f085610b412883210fde0f12840c7ad210147964448304a3c70cf405351e188ea0cd425351df8e8219643f651dd8cb241b28edd1351155476612c90cea3af205445151d58e9a1d1c36351d38f4e3f028e8c3e5211d14fe239853ea39f0cec8e6c4790941472e1118386a3930d241c551c78c8e15fa8e2c8330fd1470e12b83c2a3833f1c3f541f988de19c40b087bb03f20e8c8dfc89b10b546f637584d8a3771c54130507f8cea41fa8dcc76909060c840378324a36f168408e51b5916624828d9c9290fd146c617791af8dd208f28d4c805234f116419d84a6a347115432e873b0fd5465609e838aa32716742fd51918f4e0e2a8c6c2430741462e08f8492a31319cc31186a0a30305141c5517180de00828b5c459067642fa8b1c931114e1a0a3f2c9290fc9457633b8fbca2b71824345514d8e2e13a28a5c12503b944d64949008a25f0e3c21c82f0a25702fc0f051298296124a887c5a90c9d426e1658812a10b05641d150838686227283bc67320ed419e833855ea0ff197c35050778c361a82833c8d110a113b638b84eca09f1bb411c50318aa6193a2b0c92f11a215827d3c47307f23e9a815c047046d3fce128831e9f87198c8094fb78cc607aa78fc07520953c76239840109493c6e06480ed03ee41dc78cc83110b93c4601e823a9e1f01b47db4f0d80a20232415c305111620aa785c6cf0e413c2633a87fc9e0f01c4821471380de1c4a782c04304753c0688790a49c331bbc0258e189dff098c18b91229dfb011c376838504793bee46c85d89c8f02d47234ef79156123239bc2d90e6e0b1a77ac02b0119386e24c843e8bcf0a5c1be823c8bc7179c2f1864e8c031bd430048f1808a23c2144c2891c351d7e1bd823c8ebb2434355c75d0d561d7a779c075209d3bc636d90889ddf1b6c8c54eed8a9a1ce2775c349078d3ba603690b89dcf01dc49a4ee585c224d4357823d04760dac16c8309087e0ebc12f42e185c20dd411b4edf8e36098a76ec2d9087d3b5e03480a29dab06d48414dd19ba24222768c03506be087a1cbc05f072e0932717c6ed04793896357823a9c4711747f74e1f82da047270ec6e3047537468108dd09c371c3c3718e19a246098c11e83170475385e377823c9c2b1bbc11d4dfb85c608ea6fcc067036602726f3c4b122c61bca6eac03d046d374e4328dd191fe1c826e7c86507ae087a6e6c069051a0272298c06b0a6202826e4c06b2269371e01f8539014136a609e845f123319a424948c7806e1b3c39088ff2042219484490850aaa0b2487e486d8df609d412547d3904a208c4328fb9043e4214125824d08960d7415a846d102622641d1458380aa09d48a6457d8afa19042c14713863a3f0a381d00d15ad16ae2da85aa8de701848a5407f80fe36aa29fc4010941137e23984a286ef2214415431b8d0e223c475429586920e1a132c3510f49044616186c680ff0444034831b09e638cc38984db00ba0a54148916d199638fc38184df118e232448888410de614fc387807f1c6a098c89191931c020bec1c981671c82379c0dc837704ca1e0471d89191c711bce02e84f322da38fc38184df118a408414880691c6e1bcc71a8537037a38bc56b85e91ae50a56389805d09b604440348211063638b4436853f052a1c3c71a826322461f643e9847b1c7a390471f86df0f3e41043c7912f232629a2436ce2d00d213cc71b886d0df21f4471a84df1c7e390429b88c711861c643f78e2f122223f471d86cd0e421d7c13482fb04c521c6887913a89370de424d84168eb71cdc059c0b3058d1bce3798e368e270444718806920551bce43687cf22da38fa1d6c477094d04467158dab022205963c78e408223044418d81650e261d6c4388e291c6a38dc18d853709e638cc85288cd10ea2314383805d096204047178e010de644a471685bb199635cc71e87c91c7e390424f83ac8de740848ca8de7006a41fc2aa85570de5247e2ab907e90e338a402e84f30e0e429446688c310ea23f471a8537037a38bc71b8871225238b2438ce1904e645423adc31b0eb614bc718475b82ca38d2389c16502220c6c71980671b5213cc0da81b31e2a3b648c88ef70df6016c3e88f1d1e361fbc78c891f05fe3c3c12585251f721d6c78341658222059438988711c660c6c30284bf0a8201ac6d448719c5238dc37d87cf10da))) (q (q (ReplayFast.packedGroup 6 0x3ed49538ff1003602dc3639341869a10fa189c31326814d562c688d512294d4e0b081f0a6a3133c9a7c7b10de14bee35986af0f8d232e97d838e86270c4c1d388cb0f1e4d360718ee981f24cfc6e248cb86260ce41d383cf119603e499f8ee90f2a1244457883117d2424c3f9847f082a36ec6e187cf269718ac6dc5093859236fc6dd8db71b7a330439786c91dba36ac13d81070ab6424c3a1890910cd3ba61d388cb267e03e43c98dc491970e9c4654313874e1df4465933f11960c4c6e248cb88ba074c33e84851dba07fc7748fb48a4713cc7328e5d1cc6390c39787010eae245446588d5214a163472d85570a4639629a4c43f1fe20afc363532d88ba4cb29a0c3a726824d1e07c93459b5e4cfe99f8c56a6872004734863d0f923f0473387e906fe19642498b48a683117433e84851f6a4a9c05b80b105e94cfe0768ba8a67b0af4953c1ff1f6a01b407b43a788ba120c3b4832f057640148dc82f106d60e9c9538fce9dbb11741b58edca677005c0c5533980ca466a8b7c54b22de150299bc06904bd3f5615d845d199e3f541775335884e0c0a999c4c90af14cc605b82c6a65f132431585c8a65b0bc41b5843ea65719f42428800a653052c0f653278f7e1b1a970c66725c14c96128809b055d4be63a092f8a6470afc7765321823e1e9c2e44fbb843e3eec126531f8ed24c7a917c62b245d4c7e39583330f314c7633881f6a63711ac0fb53199156213495f531788c2036417a531581da4c4e0a981f0a6231dac77648fb8892477447d8933084622cc247530f88fa10fa986c33904464b141c34dfb808637ea894c45f22514c2e0b0867103e94c263258578a60f11740a580d903d94c161998e56a607197491f530186661d8c3cb52ff8eaa0c0a97ec4cb0de14bee21c82f6a5f3032416a52f7860a4bd644488a8a5e30ce497852f388be124a978c09b04460ac2977c45d065e08c415d82f0a5d7032493147638ec61d9c3634f1b88e23c6a772c2851dc94b4e97492ea8c0313fc300529d8df64a72937c1d124dd49d62249274834701540d14ee78e363b9a958c32f25a549fe36c92b0a41b11fc90652418b3a49028cac67124fd452e22f91949e1b11348a54eef804a3c322c1c51b0b052b660178eee875704641d543478c262b620e7c20d068d02be0e780ae8573082c15c40cb88a2032a961c45525853bc601b8ef0a4fb1bb493e51df88a6477a894c66722510b8614b82e0a1eb12e487a52ed88ee41127e4c4491f91237e0e888de916b074c45a519788b607a2176c6e905d938560258e148a7314e48cb4f9b80ee3e6a86dc04b21b54bae33e80e3222e3ef438887c6a5d311dc92c51eba3d60b42065c65b01954b9e33b92e58c521a82971c657089a185c343901924d94b8624981eb016240da96fc14903d9464622a865d109a24a40ee91911f814b7612890cea5b715e42be864b017e172c08f81daa1e319d487852d98cc2164c34e52d7888a122295fc65b257d4b5696986c7069a3f3a969c2550ece4012968c8051e954b3e33686570d0d4b361fa84909e6b3cd40fa4f1983ee3c6408640ab88be07a2001c0ab005a000a965c67102aa07d2964c67710121a8a7f9c47b1fe54b1e0b8847d07854b1621c842d04460bc28b8c321064a02c48b852c38cba077a85dc06f21754b0633481eaa57f031c0ef52bd89061da43fd52bb884e119c244839506014ae6034828d0141108601e829923fd0bb602182ed047d0e9e142911e874b0e9c21083a490db015443651438a72450a95bc0370db6454a95ac6190c2e32ae3088caaa56732f407f8cc0a5630d9410f460180c618028b4d1690495337e66b8cdf09ee3362853c015214d3b4636d8ed099eb1b3484446e78a421b9a679ccf504fa33ca954c04325514abe0228544a55b05e40e152ab835a0272954c6e905da08ea953c64910014a460ea81d7252147fe17291fe93b713cc17345e78dda179a4b8c971018a276a952c04305e14a8e02080daa54300e40504313862603e294fc64d03a2190c0eb80e101b601142bc47038e02142c1378702a53b1b2413a8720a537197422a87eaa5333eb42464edf80ee3b7a94bc65d0fd54a4e66792930f124a5621b86490ffd4a4e3b78cee8007000c09452918d6a1adc0104ce199c2335a385c70b10010c9e0238326a51f0124872528d80ae1382945c4b70972151a373c6e70ade1362944c50b0e05068e13881a30119410e293904299c3336427c8ce0a50f232c48a52858cde490a87fc5cf0726014c0c990fea5071c3c131528188d6123293fc15503e5386638d80771c3149f61be82388197032c0ef527b84a2100c1575279828a10240e252778e8a1d2c36352758caa20cc3f55273913622b2938c7350c9d49be33380b90c9d49b632b914aa4d705f40c08020a4d3167430143858b3a18742e24327870a0c9a933c2c10649499625b84bb0af1498e043810ea4c311f433d818303fd1c362a585430e1a40ba92fc657247d497623e817103f5496e33d817303f9496633d817303fd495e0678020a4ab11f40bf81faa4a7195c91f90190d0d494632b923f249f4064344524d8d16042c41ac83511e9492e045810ea4931c8c2728540a48f03540f652458c96191c2fe524383ee0b5e42b868685a70b5c20e82d2a47b0ccc91e52418c3e48ba91fc451018a077a7b9cf731aba) (ReplayFast.packedGroup 6 0xc4c1e780850e76087439987730f120cfc07183fb081244a43fb4733843a1cec22483cf0e6645c43a2874b20c24d0c3c084911156220449487eb0fce194432e87a724ae43f458f8b1504d248dc2648e591cba399473086f52511495e6678da9268e117c33e848526563f6c7f892af1dee4bf420a8099012613240a585cb03da168492b53758cd207b2993c0b9016215ea957c45f0cd23fc47ed86c7069a1e8421f93810c9d45c610e873b08920f3c24888ab110224a43f586510cb219746298c231692052c91b845f017e07b2830c76f1cd51cce3c38771268508763b4821d0e661e24199922b257a19148949061082a13240a2862b206541863c28789079e0edc72a8ebd26ea09bc13a8e410842348a399c74b0ed21ccc3c0872b0e4648ac07192bd26f219e420a9053212d1cce2c887690e961d14241873b079e44a487e83fb08121fdc33e873301f51fde2248523091a22a44558fab12521fac317865d0fee2cd2399c7b508120fec39d8449079e1ccc0ff84eb099215142a082910536181430e8321075641848b8842f25531e9c1c75171923a1f9a87ec449079e124445589290fd61f9c32e87a71322265484b84151dee1b7284bc145265d3bde3e193268e67094c07883228dbb425c730421d8ed2120c1e786dd0f12087491546dda70a3bdc1e79387199e120c22f8ff10ed20f3c87e87810dba1c8c07192bd0ea64de439986e0a1fb117c39d8449092222ac44089290fd61f9c32886590f4e298c611814b03da02fc95482d5071e0acc1a4834b06420c948b8913321fa4aba77bc76909061e1c77b922aa70f0fec48a5385879e4dba40ec81d11611b8619086fd064904b622f81d106924dea042c44918f60c4c1e78085025a0cfc1fd928b091222ac42686e10b2244a4264857d270702fc9618b4ca70315342a782c6a5fb1c5c423c4c90a891b8622483cf067e0fec945848911562134894936d16924c0c46a437981be43044238202825b1da419986e10f261e3c096841506f2199426481450c564c242e24379879e02ac9b7412d825a44a41bc91618c7a191c9994379a53e0ff41a4848301f645843e183b90f7e07fc9bf842f06ea0de4194931125fa429c07a801900361b1a94fc6430c9a4a7c2bf537f8f861f14241843f05824df42be84b709964dea9bec0db000a133401c902f0a894dee24187c30f7e0442096c3cf0259499e74f8e3304de39223cacdad1b5609bc6dd46e186661da4915863d0c8e1b8420a87951f9716449994795879e1da4915863d1f8a4dba370c4830ed248ac32486470c7a4af41a487c3076e1efc77b859124ca15e43ca857f0dc21334088842f08be435419441119fe2044421f4ef7879e087610e936e8fef2a0c8378af68feb0d0421c83a104820ca2291c46b08ce2e4210ec6490c7a117c24981eb06da010421f82c101bd021663d8313079e021429183fb0e56087477b8798843b1cac1fd82690ec21d94735877b0fde1fdc3fa83cf09e6398c66789151cc24ddc73486c91b5e1bdc07c8721254e23fc05888651aee15f410e84cb1c560dd49ab4523a4ce3f2c1e789150b221e6439182610a454d0e07193429f9711fc9bb8daf01f219f47e581fea6ef039478b933ea4cf499c8dd8e6b0eea1dec3fb8415079e333c0968da926ea421c1ba836b1c2a10fc3ad857ca6bf010c86a534381f24cfc6ef528b88d24d7a933c761069211fc73587750ef61fbc6678e611cd21f247338379087e1d6c16380b726c5021663d8313079e02141fd931f1def164448ad12901c2235447d8d77018a2d2246ac449181e308c233936d1ded021663d8313251602122c6c06f223d02163b482fb06260f3c735858d082a02143cc871d0e4604b46d493751cba1244457887b11aa36bc191810304820a0246ac5230dfb01bc891412da2524dba042c1910b0a16443c6936926de0764900813d1cc639947308491017e37a439786f5115e1d64418890f021e20e4042812c8b1b39ac3b48483079e4d0c39387230f1a16341db87bf26ee0c8a2c6c48305f603ec31e8e631cca39a439786fd0eb2245446a858d26de4dec22f81eb0926499c02080de8b1b397427985550b194dee9b7845f26d707ac249804121814d0e1fe8769090611241e787990b224dac9b780e508be0c8c7308491076e22ac4949342a6f3120c49583b70f7e4dde19082c10586429c07a528b8ed2120c33e80e3251603ea9bacbb5160e4dce98193719fca12429b7c449092222ac426936d16924c0c611536d925221348ee92bf16294dae2c2859126d212444578831021a021c55888fb15bd4da65da88fb17c94a2e0ff8fb5116a0ee4275904101de10541909259035e06dc0b481b3087210bc109928b0e461e3482985431c2a0e3a945c5472516134401053679b5e2f646248c8324224d961218e42a69b090c6d64313862632829a2c22305550c4e18993450ee61e24197934ca6c735dc72e81011b5d41ee83d90c31fc14d7e2338c3ea6b304146bb5345a6b24d129adc4b926b54d169af935d206a4d129afcccf08ba19f424280e303fe3ed440087870f0213ac9af92a7016e02c49b0c43f06d60bba9afc3b91f9e40141a6916d0e321f1c2f78548a06b120c81a535d81f2120c15d8fd523720c329accccf0e9a1d1c22e876f0ed21d949ac535ba3aa01c43de902ea6b33ba49abc67d090a)) (q (ReplayFast.packedGroup 6 0x395c611879320e94cce32e8f9ea5e3074c22f9263a0c210fa910c8b31ec941867da80b7254d1fd63fa933f01f24d1c3be8dc48feb1d8423f867d05123ed49538019003602c43fa87ef1dee39ac73f8d8d0ee60cfc1fa8ec504562ac41678e408feb445c3ba877d1cc2395c3e88e688d570ad48309302851f445c3ba877d051d0a2633e81d308fe0d2422e933d087d087609a8147004104b60968449010a31ec355821d0a460a2461387f5091e22ac426900ba6062d323fac21d184e148c3b484830892117c09e900b0f6a23ec24788a9112e323c1ee8caf0cd207b40679263066648841a087f5074603d40a8862b01220712931c5910ed2120c17d926304d21cac98f873b2685402e6138769257a03ec31e86470cf223ec6578591191e0f749998f3f0f7632ca10ec7690906112499591292016458447d821d08ce123c455884d12524c0c5a490978c56051484b84c90cca164481987a70c961f9c39d8578843b23ec6458b350b224c0c10e884d0e7622ac98f849107e62f428b0c449181e2c5423383dd091e235445590971252474a805c32f0576401438c86e1122b1cac97846ab8d56148c1448c2726b64b5c36ec8ab109a4c0c8948b4c85131da4241845d065e0aec81a90052372402c18680f51f9e3f8417780070dc20dc414487190dba399a355c76909060bec279867d01c64cac8b0935511f63ed40ff84eb122a1aac1998789061e4a2473c8e771cde3914380891b250e429248ac5910f26322c1ee8914a6b70fd41ee8acea687112427984911e763cdc45586f512521f9c3d587210eba23f2931d26325130fcc1ee8bd0a4c71ed42248491115622b4494881924c61e6439d874b0fce1e9c9a192890e3210e419052638e3a1c9c39187dd0f4e4d0a56fc45f0f6a074c6458adf07ba3e344568667029620640f68379000a134401c8043070a1c341c686050f4e1f7a79cc45f11f613cc2c285910f0e1e4c3c68c8b15be0f747c68f391e763cdc457866702961cfc37a883103da246c05f891124c624064808720a6ab309c8b0c32f0ed24cac071867d03a6120c22e82bb1f9e40d48028ff123720d341a587191dfe1cac96287870e8e1d349ad916103fd04b6042812d18f51aae7328e5d26aa1aaa992d30326133f94247499596da30a4558873388d60fd494c92ca825b27e43998349089204b461388fb26124ea43f89393273a4c949b4937d0f121e3c94f937f085e4e942249369212e1e9c4ca8fc113214c96395833326494e4e1a481d108be452c09e83870dda4dec9c98a62a7530d2439989f9184e23ec3b4848301f60f1431e864704a232bc2c8937d26671e2499953a5926224cc42988b32606123c2358af6a6fb395c1f98be8a443117c8a5813d03da0e1c06a9220a61311240969309126622cc247849108d60fd454a53098e6604b49d287c50f861ed44fc8c2706924e6c2c88665099244a498487890f1e15f42bc854f26f94c2672b930907e60fd43eb8aa10e5639829d2c9f9184e23ec1a48769090603ec1e283c70c7a191c33c8259219a061c65780170012164407a92f301b64d8c86cc7890afd24b60fb86519f5622a4247412d8ed219f4995892d0ca224c4499885311664c0c24883f307ea3ef41a48a8312d22a84096872b06664b7411590d88ca319f47de8650a6df0fcc9b849958f4e1f9c7e0873b132a4c443d88ef6a6d34dbc1f993688ca31ccc496876926561f143e187b50cfa074c4fc8349090611249cd8591274a1e243c78651218e3ed4077937d274f13242be46518f7e1f0c24187a70fd23f043288fdb0f6210f4096931113223bda9d2ce5707ea2b8a984c5910ed211243f387e91f821cec3289265263e1e64984872702594e6e47d8cb115be0fd43088491115622b4426881926061f7c9d38b48925b1da499587bf0f8a1f0c3da867d13f20d24614892d2736308c3a58727099616442be931f22de02fc5da860507e6124445588ad109a206496187df274e2c52496c34908924e9449689311032214c95f8b1527523ef455853a987ea18443ef93a78f4e431a9d2c6590aaa0d2422487e90f4e431c58a80e1018e48ac963862b028a09449d0c38d1c2a1722915cab107ea35e2863c45f218d27e61a4876909060cbc15d8fcf206a46e480547338ed2112491580e30c920c5c39989331166309c47d8caf0b22123c23593a109220ccc4fc53a18f361cac7a089f987e62d6a399c7692456192418b92bd0c7a19142248e6b06664e844fc88fb195e1ccc39d87e70f4e425a9d1cfad03ed4e8673f939f87e60fd455049f9889227e431581450b8e17143d387b109921fa40969236a73b1644657539b890627d44fc8c2324ae49dc21e9310a73311a42358b78a72f0fd455f53958a9e4a9a9c9c6651fb54e4613388f9271f01bc8cd538d91f201bc78b538b82b2069a9c4c24307b23c8221ec439085e10f40884ae595ca058454a5387887210bc1c4538581de00829bcc1ff0236062a9a1c6e1087210bc9444c91959e32440aa8b90a6132c1c54183f11cad4a261c4838b008e08ea92bc9f513f21b1a424c849116148de32c865d169147961a58020a2e311747e78ff1069a1b1a8b0d0a70d8e062c25b85ef0a8102160428ca0a1fb199426493090b8541868f2884a8fef0c041ce81f08e6716443b4916124550876229865d260640043f5408598f6) (q (ReplayFast.packedGroup 6 0x112424780ad115622bc5a1892910f6051416e8b0701160fcc38f82808fef0afc21f47cb839a3eac44487f711390e8640e810c857305bc8ba40ad8cba117416488ab0742213449492c3257e3f043f580ad0da20ae2398c06501410b7622e8339044643da06cc0d926e90a2662b82dd0eaa0a243e58349241a1cc47b247cb86924b1c0b882412336039462b8469060e4bd47b2428985ba24b4945828905ba1d54224867d090a245464787cb17f24c9458f47cb88921d0c6138b4d1096213415a81cb111222744558303072a1222144c2dd0eaa11743e5834908fe48341449399267e03e462b8cc1087e2ea415991f925f91f2e16e87cb125b03e499f8f391bc61df46ec47cb851e0b7616e87f5267e0d2490687f5273211243e58b7918b219c449647cba7321124247873191523eac97e8ba885bb1cc4944933f0e621f2c647928b08920b74247481b9036217216ed2f1027a4a249458449115222ac7d5892905ba2de40fb866b0c5e20042198cf122950b7622f83dd0cce07b405f8c272176090c16e52f1a5e24a2c2248f3909114bf679e8cb2a5e3315c94587b51152235409e845f25120f7433381ed017e42ee4578831020e01ec4558881089203e46138be91bc6376415a82dd0f1e0b44120821705591f2e39887cb187e303c9998b348f971cc4944928b089242ec2478449115222ac7d5884d12521eac95781f70cd619c4400843308561fa48c887cb0c3e2d3a85dcc5725161124247928b089222a44558fab109a4abc0e681f107ba225c3da8db11cf242ec17e8e45073a2272957cb6d26062bda47cc8f9181d4a2633e8485122a4a2c2249257891e491e455884d0e85488e0b491b6a017141c7b14743a016309a398c731267e1cc43a18c8ea1ef0e1c1c692c50f4e1cec3f348d5912e222412183d911a9283611182a88e8703e46d88daf07b21d0a485c61f0b3a43da141c08b0e3e0a0a3d5c62f0cba07dc57b47318cfa121499593910f6a4a2c224848f08ba245439880e5191e080c0a888a9112e22ac5a6919107ba0d041d14731a516112424788ab12521cc43f5865d16991cc69458449091e1cec3988c8f0892123c45488972446109c1ee918d141a1d0e19c8be88e6322ac494884d08ba0b2458f8fc125864afc1d087ab01820ae639882b912161d0a911c449091e22a4444845d0602090c1d08b07028a4c321d0c8ab1152072c8c8834111390bf621382fd0741485623881f6a2c307541a58fcea12f197422a809303b9421607893849e7f051c9234f3d81da11c498e4adfa58e05c49c78262851311fc0e992c702e210fc8cd82bd00de03da096c02f1941024e8008fc0805f021463d812d005e024c1448ade9e7722144284adfa67e2b7c79cc3dd191d2b7e07c8db08be703e499f8db0851317cc1444915a67a480247cd30316690a269458449091e22ac49480ab26da458484b82888be724541479289090a19f499593910f6a4a2c224848f115211742f948d5a31a109c18045f383a6418490a8cd086f308bc857436f81c60a3e242867d20c2488a049c12d18f602140178093267e03e49ad8db081334a2c224848d115611748c88b35163e090c58383391cad024e242867d025a31ec042802f2516112447c80931f6a4a9c99e80b926b6122472b88ab0132038c3c9907526da0a2446a40999cae1df473f4093890a31ec042812d005e23e414780930cfa4bc2049c4850cfa4cac9c887b501c6074c9ad86671fb6112494584891152225c22f8ff106820d2c2f987230f822b7c506833f0f260dbc1568099012600840c5919b01624ca21b7c45f090a19f40e9836f053208a40f692fd06f12b7e55f8c59210a30fa2f9c34d08720d040e9935b0cce3f6c224928b091222a422f8ff10f8e17cc506833f0f121e3c3c98adf0d8e08ac9a84adfa6b6199c224928b091222ac4948eed0e722b7c325814b0c3a19642e38cf18f4e1fa2506cf3b19e23c8417e889c8be7199c5fc8f3911f62b7c0a585e589920e12147c66708be121433e81d30ec2283421f82c7001e005c05b80bb0406062c32785e50be60a3a506c7650ec21124945935b091222a424281d308be3fc41a0834d255e1df43f7876f0eea3cdc6788f3f113a28349a886ed0f923cf2506d2570d8e0ad450652af869a121433e87650ec24d6c0e99117255e1c9c9a58f410ee64d42957c45f1fe2495c95786c711f6298a9a5c22b067e3d0299ecfb501624a9a47cc4850cfa074c945844908ba4d6c7da81ff20c2488c036843f265623e41a087b526794d0e17b878905dd4cf624688a919a3225c0ff8e7919a239140a8889d07460bf461f52238eca1d8422e84850cfa074c7da92a726ae02c44cac45d0e9a08c417b402f805e1fd499f80f9132a36c46d7833f0e5636ec3ed934a932b00bc3fa80f9267e36c41f9891517d11fd633e8fbc85bb11a47b282b5244622a2144d23716923e7c629402f8fea0a243fa847f0692112499f80f91b6236fc9cb9347005e0cfc3958dbb05ba1f1489483f5132a4ccc54142dd8fa2370a017ccc10592117416d843f1aca0b7416c8dbd070e4e1c6d5872f0daa00bc110886712121d0c2ae85c11b6548ae08281a885134cac3df87c50f861ed4071867d08fe0d2414492f11f6a4a9c8308019003602e4058922b2736164493b857d0e72132c77b522b95622c5491583f5018e) (ReplayFast.packedGroup 6 0x484467e42818132097423c8c4908fe320c1218357271e0c7c0428c97079e12145cc80ed08ca1c7c14088771f56222444b81f103ee3cf4183830102a219ac65182fd0f6a441218fc09904ba11e46248485173203b423f8c83086611741ab831f2722088c1c3814515aa054c9bf903d01f2369a18fc09904ba11e46248485173203b423f8c83086611744228223070e051456a81530672088c22e82a7063e17cc6d348458132097423c8c4908fe320c5ec824306ae4e3c2428b9901da04b4685939d1b591d0e22a8fcc863f019483d431381da4d3212ec099062609745258a47063e4c1c67987428ed74104995431f865e0c4a12ed175108a0c7c189832d0ed61c5412e8f51061a3f523b5c313065a21141fc8405063e0aec891876b0dc145d6189831f108a0cb4202917499e70aec22e822305e2333c9aa4cb799e632da8bac1d30576491c18b8eff0dfa01cc8cd431f86260cb422e831f094d457e27c8d52863f457c18982bb065a0c7c802876f1c460c343b5c015199e1daa8afc84506260cb40e9900508ba129c15d876f26592116294831286df0d241e1431381320d5c9c29307079e0c4c4228c4922be2e64238933906dd457e983831322be0fec945515fa2be45d41da93a52655211620283f922be46ec40287fa86274c1c1e7809906ae4eb46248313173211c4422933988120fec56a8c8302a64c5442d808509e2325c84fc0890c3206a27fec85b0112186427881a8908b0c4c04c93ad260e4e141b7cc4917b22e64076845d26ce333c6d7834907fa10fc56a909f1ff90c4e04c93ad270a4c1c624836f06ae19f41898c97011609a49b281ff1a1a320c0b880a486df02649d68bd9108a0dba668c0672671211604c93ad260e102456a83570626325c30c80890cfa0f3c56a81ff1f6a05440d48845109a24a4894822308ba2cf46688fe188aa3f8240ec4550cba20729c3c0bf270d4ed649987eca76707fc0368fb4a76311740a380d303c94ebe04e85e9007607929d6d38508ba42fa9d5ce431b5e0bfc73245f38be6019c0c2530781324e1498353a98072027a983c45d09423282661ce4d0f1e395265fc667260d32ee6618cbb01fe32fa131c71900de098a9d2c71323354e6e032939b01394e7603280a12737001c0795397a72e09dc1388e28a72f342c1358d08a7274e4c13982711a314e4e726827d1a154e1619d9384a2cf01948b3539197b2320c99b921107c234049c7c08b025a325a56fc171258e0f1c38c8ade9dc33cac69b82771dc14e3613c8e28a70f214c9615385813232829c1c45d045e051c1c3537f80de01cc6d3537d8eaa1ffa9bac089192d4dbe033818aa6db0f8c56a470f8e1e0c829b4d1bb243e1fea9aec00903151dae977876aa6af003c06e5355a5de1d1c96a4099890e02628e1c17f23854d2e1218d3d266e3c92977c74d25dd4d0e06982eea66712043b492470dc14ca6044861903554c963339328a63b19642ad87eaa553487c814825f00e617fa04cd1290131489e043808917c13f867e68fc1023e4aa21d3c3a707e20f6c5e843a7959e0f6455042dd810e022c56d409981320b741978ccf065e0aec2418769074e1d0c95892270e9e1d343a38fe122e2003485742dd813200bc19782dd258b4d6c72b528b8cfa12149c645f3869604541c34099805e026419c8e6b0be64d1a931c4490fd117ce19c8ccf08ba19f42428fb50be60fec9c6926319a30ce41118439258a3f843a78781215e00e415545f3890a19f46678e5726b60d249314099805e4a2c9cf80990be6105423f934717d222bc4188cd0a6331df433c90938f8a2002668cee90f121e4c3c7877d06ae03e499f9092813300bc22e81d3013210541a493188133074c017928b08ba334404c931988fa4bf621f91c78cfa418204cc02f26b6471c04c8e44a51712447b2939699a322a4017834108660d24945935b238e19f472b8e7f0efa4cac22487b519a1107620e84889ddb1d1477652f5828a0e32956c3fd25591db63b680fa8ed71db43b59170a497161c92552f1a6124afa944c229070d495e114838ca48f120c3b6832123f31c6499551c7890a45d633e91bb27224caa85dd319092123560638f988f931d8499847ab888e4afa017c0ab005d0a3e242867d122900be017828f079e42ea0dbc1b703fd0a3e0178409051e1d0e19787690e864d7481a474389020cbc15d876923724cac88f9004851f00bc1fe8409079e11249458489115222ac7d58929051e03e499f8c8f17d21eac6e28daf18ae23543f4878f0f9236ea147c28f01c619f424281d308920f3c1fe928b091222ac426845d24c6117421c836b27064d0a31fc44908d6495a017d129005d0a2631f864b0b0100be1448743005e0d2412892dd258e05d43b4825108f60ccc91e832122970b0407a492d828a0d2c911402f85121d0c0178449125a21444268855110a22ac499848f0846119c59a8c0f028a3f0406287a705a2085c1c6492d866624b447c4743805e2fa49b78742a1ef0fcc24850bba48e12427e7c7931cad3ce610a91e498b30cbc15d84830ed24af43708719200928ce3b480e2925b0f7472b481d8fd6400496140ad8c7a471a017d12906ae00bc1448769065e120c80282110482458415d903508ba0bec056846b08ce0b745c88a3303a64cac8428fcf0e3208bc1a691d505e10b766678316815b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f229dfc3ff014d0d664258851113a22141ac53b981ca3fca1acc42706b20b429d3c80514654df642a893320114dee2c893a6a6db21544998fe6a38f471c7f3535d909a24a47e683631f814d6e26986f0a4e7234c9398488a6870d947e0531988ce12327ffc4550cba21344948ffea61700ec0a752c588de4c2a95cc7ad01253ffe9618fff0fd54abe90f91bb1001489e42681dc9c2f012c70b51bf82c219c41d191bf03e9479e19a847509453f762448fdd06cd471e49888531e1943360048011013934d632e84551a6a4b0a422c8451ce9427e25e84b70b853f960218041070d3c160708d8c9bc3040c6864da39b46350c07f8de099e71b749ae80de85ab111416a4cab864a0c84037830c8dbb003c00280de8be7006c00680da84bb00e495c402fa6fa00bc1e7825d0dba124212ed35b1941091e26a814d206504b622b92c4810b19942c0864b0b9500be123825d069202149df848103a60d5c33e90e114661da4017812d03fe4cac2f9817b0666479c8ec8ca11cae33cc842937b029a4c3a5a1c03f0af9026658a803d070d02165a18247013211ec1ab8f0507fa0fec04293b9014a343469187930f1e4c6468a8d190c5a345c28a8cab15b53c165a18247013211ec1a483571e0a1da409685f304a24b7419983c5064247648e387c5085e0b0c0c390cd003e4c3c77b45f3814a17cc9134f05805e2d0e1238099066a3e9a47cc13d1e0a480204cd12926b609741e780991686303c6418fe511f12d0e12e935b005e0f3c04c8357010a4d0c5a18b99255e3f962918fe525ad2d0e650846f25ae22ac456884d09e24c0c5418b4302a6427a9a1cc1915622db460e93430892148c0a98619091a21240d4535b88ae091c962c335217d09769e093bf048e0d5c096825d06664d6c9628c82a6b7091c12e83331cae4d6c9b6425d84ba0294913d2271a1d4f0601793bf848e4ef62418457276f0cd42504d3784e634da3f3c2cb0fcd1b8e37186df07194d0e9a18ab09f5f0c8419182c11f5d2eae0ac815317554dfe35f86b90f8d4dde278885aa6eb18742ce9367899240ca9a3c23507194c1e38c87c6a53b01cc19151d98426084419051c784b2476403683229e6b19e44004ee988be4c940a58f04962b0e1c987823a8ef30954191463f8b3a187433284c90b850eae0bf817b00410b7602080430719091e04c824705ba0fe41fd833f07fa0d5c9dc8d0d010a029216ed12905ba00bc94e8099048e0d5c1d5833f05160a8414f829704d218fc33e848521c24ecc0ff92a7002e006405c818b0ef21e4c3c493b720c62c523bcc09906ae1ffc3fe87730efe1d843b285ef276e2c542be88e10ef20414754463f848e026416e83ab067e0a7c9b3802f253a0d5c07c8d6519fa4c1c042863f26e91de668c8d170faa347a1d5c09905ba4d9c017929d199e35dc6d78b15268e19f424293b303fe4a9c00b80b903160db6332905885bb11e41238457253a201416e81d103ca0db421f91c71dd10b7623c880526ee091c202936908ae42fc20380991e6a074c33e80e3222e471c95393b303fe1dfc3bc843f000e0274275836b075617bc2a48be905ba4cfe68c8d0b04de342279acc5701f2323c6d6846d04863cd294ec24701324dfc9df833f05160a8414f829704d24f043c98789277a0d5c07c933f1b5a36ec67e8dab1b6e4a746de53c1a77a3ba29dfd347277b19f4242933ca777001407b53b9810a489e16e922715414dfe04c8247080e101423c912926ee4ed49bf90e119fa315c5718c8f010e11b479a537fa6fe43129dbcd751b0633dc6b98d7f1b0a4a7601486cf043e146443290c991fe4a7258ad0c9162a031c61153b58bd200e400780daa19303148644f3f8cd2117c79f52898b4a193a0a3c45f028e4a229d6c445091d4bfe12092fea74b216c9cfc4f1034d4d5652f8a6300413c169878f05070d4c3e1c386ed0715091e8948246a4af11f41e251c388fa470a863c349218d3d2e1a4930e90bf19e43aa8f4a8853217c21442d381921d0416951d7820e0b444459354848f091c5a651758282495a123c65d048e315c7cf937c848f45d46504245848e09148eb539d856a0b429c9c06501394e46236889ca71f11e4909c80524254e167e3848ea6eb4dd456a50c39af236c4861937f800a43529bec099184d4d9e07290e1267d4d967e38fc0805f00bc65053578aae3bc29aac26d06014d363328578a687022460e51df87ee06a286fc45323be437c97c53398cf6060c101533188e23eac44481f7060a19ac9be532d867a4732049c09326054c5613c8f229a6b21549da4d31a66210fa692cd311a4a09e469a530796da031457b4f35976a2c1c5ad8453056a3cd4981517588f241ea776c7611dd941ee22b880509493ff631e85c49fab04146804f358f96212a6d3d3931a1e391413a8e7499e70fd44b4470b8cfa3f6a384c7090e15328e3388f34992f0aec19582f0949717a401c9356874f37e42f48069079909761d3825d17b121de3008e6e908b09bc722417582ea47622f9d39f17b20fdc56a431f88ba08bc9a1430788ee129212ec3e107ee2b3a04cc25d09060262140c455257d026612e846501320d5c23c848508fe31245cc8c83063e0f3c0428c970502102456a931502a63ff2140c25d08f20d5c18f8085013231242428b9901da11fc6418bd9271e090c14080a51a16) (ReplayFast.packedGroup 6 0x51e699f827b04ea38a2a3bc46b0cde4172699c47b1a6551d61ee9318a8e719dc23b81fea0231b6c80845f58bea4532770cee104e209ac696547180ca027aa37ce2d1c8a09b4687546d859e346aa35d3091f2551a632f85c2a8cf116c5d554658c9619042e152a1a8964a82a31c6650b85404680884c6a8c3185c345545f82a611bc16b4fb38cbe186c7d948cb88ba088c465545d8cba1a0c80b8fc0a3030d241fe9180a8b724749315459890219f487081ff02d24212a2bc48d1f121a2aa2ac4830ff54f0622193c0a8a719b43048686a45f199c917535388de4d4a8fec40323f945d62049174a44704cc911531185864c4291bc655246d4b9e32f92e6a4ff00cc93f526d889a49b23e9c0330fa547ae22591ea9bcf01846f34eb1895e3ac2907c075241d455e2239156a79f07549e7545188a61fa208ec16b0239455e8ab81de9c3f04c470f541181da5042a27d00123b9513623592caa42b03b490a544b801e001406d485790ae1a22a1fd0410bf10b1616287389a7f34fc27c8d409eaf3d5c27d8f5c9a9b3db46a6943f1abd50e6a1c85caa893192c32085c6a88f10cc2158388a88b1a2c7c48490a887005c00480de86f31174178837905e942a631585488997151425b84cb0d8d2c5622b90a8869700241a5813916294c9622f93249c4316847105441811206a29a4cd0d1cc209d4721434d869a4d227a5c1d31e953dd622381de9edb3db47ba84fb1ef950fe27c8d549edb141c2898f6c9c3f169470f436f82f20dba5edc58b17b53ce67d693ac843b117c79c838b0712083c10e45798cd215e2a1ec449250150ee107821105593e3e20481451f1d3de61078f78a87341541c65437818e2b9aa1ac4d900161b1aa19c349286311fc1e14e218696388270fc34b1c3d3f967f280dca85f1ec41c453498f5e1e92422c8451c59443e2d9910e917322e40d14f8388ba4d227bcc211054d356e7bc8f830a0e356aa16ce2d059e39da897c45d225d4f56219842b071d2e261e7848c96a72e241f983dd16a540b623f87bf27a93cbe0a0804c9e5319bc8164f1589c64a1c3ab4ef99b6239c40808d789db33b6477c8d7f01fe345277cc101020633da76dc06b007a028242bc85703e93b666db8d65020a33f26f0cdaf1bc2397216bc66f05ae07d2769c0c9018a2bc2699cef7100134ae1a486a8965b301c9298b2c95372a6c1ee8a9c9a4b34ac7698d3304de09ec6924ed39a5609f41398d249a67349c13a8ed29a5734ac699826b04ee3492699cf2904da3512695cef91db609c46954d299e2a34a4137827b1a6534a669482751db13c5678a8d5f04da3cbaa15c6170c262a7aa14c5ef03fd509e6c08e9d020a345a9acc46927093c8e21c842f071d34ee72e93591a1934be69d8f211e4609f46974d3ba84e34ec1398d38a84f09d41388f36a84b05cc31285faa84709ac71549ff81da27faa10c37d0b91507e22f81d123cb3fc48f2843e941b1024506541d914e1a22a0dc66f114150663d3938588924e1493154178e3e1f8aa0ac6131725504e2c48b58a82311c49424b8996aa0f845c4540fa4322d8aa06c3dd16c12f6e2c48bdaa31b11b48c652438cde11ac92154038c2e1f821d0c3a10921176633685d8a677003c99d53db8d861aec3e353a59c2a47dc875857ca52f1154426892925864a5c05f93da875b18440aa93a525950b6e16d83ac992343ac81581e495cb2b9464850b588b642d21acc47906b149ce37687b2a483199c9204315862a0eea5d5c66703d503ce9f180f30d8d2b965d58ae48277034c09d81e4877f0ee420843bd877a500a183c46724e50b6e88b845b060e121433e81ff0772438407181d1280610fc18c833705b60efc0f2540b9aee343407f8daea777001c9dd5409836607faa03c007000a03d29b7d0cd26dd42567ed909481e7429c00d80f2a80b08e4843540382325002114c4090452025415354018f460d529f9c343237f11bc8df537784322f6299ac24307c24cd48c64af78396073457b52dd8cd204ec9f951fd82d64b72847cfc7211d0d6620291fc85a3072c1ac82d103c1036623080d8834b06949bb81f0a5bf199c23080d325bd4ffe0768f18a7fb19ec88153fba09e47dc87590db205602129fcc2191c814fde10c8e2aa7eb35e48758e2ca7e703540f353f18886111460253ef88921faa2d1c5a30c9d4e563239394a7db0ad42258812a7d7196480443ad88b60eb298bc74f262d1fb622787eca7d3102c05353cb8b3a4f2a9e1c12507ce37aa7c7c62b1f1d4d0e22693c29f9b4d0c7e64ffb9ff622ac9f3c3e909214f9611382f2a4e70f44939536d889a4db495f53e38032004c07953e1802e004407b46a788b21a9a9efc3d507454f76332864f0ad2172a9edc73b05e5420e2369082a7b3047c2e5538b8c224e2a9ebc7c522090dde9eb837718d54f5e1f483d719054f561a883c4a7a70d0c1b3432b8656094423d9004a7a314ac04f53cf86a610fa9e6c73b0f4e1fb2978c44725e14f2e30f85c69fbb0d0c1e88fdca7930f9c8ab8f0ca78f083c10882a8a38f19748e353c58ed20c82903c2cd113921fe903887ea12711fc849533988e60ffc251437787ba318a1adc47d26710b461af835b06ee0b421acc44b06b14e7e9cf884ea7873fec45593c187d21232850c04121414d7622a935ca5bb0d3c96e47c98b42167c1aa43198632)) (q (ReplayFast.packedGroup 6 0x33867378d0f0a0e39d266fc4fb1a3133661a183d70f7646fa66bc485254d2c5622491c4944f0d241fc838a93d3406434549d19a4609b472a49838efe038a4b4d39728dd215e07b90e0903b165486547f18c921a823e8c32d201d1b5e2038b148d3319dc33186a08d2f120492c46938c7a124a348cf6d0a0a146c2888f6e8b7b19e4327450989ee140c6a744e3806e404225ec5bd09c512ee2878d5689733a1474884fb1a2d12b6337846f10ad0d8e0ab898a8377197c0ab81bb293e07444c185950c92438a0ddc4b9096e0d8a0abc4b9096e055c0dd836386c612ec66f8cd909ea12b225dc6d706c612ec25e86930a121a4434b864e8a1312e42848da51c111a4e25d84bd0d261a6432746d786c612e474d89d109ee12b475a43639a6a12e425b8e8d1d02335c27e92651d0906ee0ab84f3097212dc4f48da50dae3a0474385070a06344474281bb0d1623ac4948fc106c606f43eb8e6c86c70054006809e8377289c36b84b709723a040ab89e91b4a3a1c2818e850a0e34440ec8357037637b4092836312d206f473641bb803e00340dd814e86c70d5c35a86c3096e0d8c3d98e888daf055c4f48da509e600543e884fb09ee13e47558d190fe239d436b80bf258644e442688551be223ac499868b1f820d8c51346d782ae1f4427c89e91b4a13cc74f84f71d5613ec68c87f11cea3af400f8015001a006c6c1803119c244e476a809f1be2383c0c881130dae23ac3458a2726aa0d5c40e46d7a6ba408c4948fc10dae131a670c55d0f0e3ada3f8c015001a1fc23e8c15713d2369427984b9002a003474985130a1e344c74887d11cde1fc60de809e8fa3055c25c89e91b4a3a4c74d850f1d2212dc67084bb1c46443c3e887f11d31388e25c89e91b4a3a4c3eb8e969b4b36947548dfd8f2239aa6d2c78d0f1e3972284c50909ea3a424f4c15713d2274425c878f1b4a13d472d4da5896e39624f4c4b9096e27a474084ff1d0d27a627a850b1d25274625c84b71d1a13d474d493b8a26457a40ec6b50d861ecc25d84b7097a19942e58581023e1cec800874290270d2422e91ca8b6b513c06545b387fa0dba106ca630501082e105820d102515661978e22895b526c66d92651d51055e52781570c4e51a20abc157149e12b43158969238e289a256cda502af1564527865d095a16cc0ab8a4f096e23ac426892925864a6c05f873b0b2215f22d9c5b30b6a23ac42689292586157494d45b58ab2293c32e84ad8d161a24335866f0cda12e425e89bd14d2185c6fe41578ab2293c32e85b50b66293c32e84b711d623b4426892909e21d0c9618fc1253600d484487a70e76207445b86050c561874804895b14b6286c3a18121258602fc08f893b095a4c0c06089e91016232c028815723be2742531c0c720cd16ce2ac84b71d0616cc2ac8d3514c6293c32e84b9097a4b0c42688eb0d1219ac337866d137a29a4a308dfda84a25822dac6890cd6427a2d9c0bf269a1e1c06380c5149e16442ac8d3514c637f431e8a4f0cba12dc4f4909f11d6207429d862b0c3a16d44ad8a5b0cda52642d992e313a2232c50d5499810e344284fc4b9097a1a2c344915b0c2e19bc52d895b284a26da6fecdfd023e1d0c426885511d624cc3458fc10c0a1e9c84f4dfd896e12f46fe8931114e1a2c30285c49bfb12dc25e949d1f8134d669a934d096e1a4c34c8cd71fb5298e5318da58cba1ad436184b7144e00bc80487b312621724429811f0e85298e2ac8a4f0d6a1b0c5318a27005e1eb43d9862b03b2007c00684b712d204940a78dfc9a6b12dc7414a63896e52647414559949e369469a85590b0a298a932c6970d223f6a2acc5591a6a115431392651262214c95f52658cba40245134d358ab2181432e9265294a23ac69a52658ab21974a5188eb24c9528e2c294a2894f115c25354a392524a6c25b884d258602fc39d857d14ad49963028d358c3a34d26d2c6270ab1298e531866524c934d6a5386868ab315642c286a5100615662c284b72946076435a801f002a0034361801b1a6a4d542ac8a2701ba031c01787ad0f663692513c02f144d529e3368a68a94b11544268929263a4b0aa51c5851a6a4c862c48a56903b213449493208ab315642ab881ca003400494d5469896e12f432f94690b8a52863d3811f212d51a625b84bd28d1527e33a8fdaa93b1e9c2e5549b8d3633bc34786951fb5526634d934ca4cb12ec25b92650af61ceca4bc0bf10394d3625b8e8c9a6b12ec25b84bd0cca170c9a6857b0f4e1cec05f8d34a6433f049908742a14f429c07b54958c964d321d7c78305e50ea61d783a8a28301a48a04ffd8b3a3ff48c9549388b647829abc45b25c11b9637290d2a1131b4c8444e09a6ae3aac74e84ff1d2117462e88e090baa3a622e8c5d30ba238429abd3571d3e140c74753578a2a13f47494f478cbe1a7a799cf4704f23cca780c4f51e024d5a419c45510664a6a3afc75f22894aae03392aaa92309d402a9168a91f14ac76d548d80ba45f2844c0312111406e80d8684a917015c013819d01191d7e023875e8e0b09c4382548990ea093a77ac05303323bd2a43c02b123d52163668513223942262ae90889deb144c77a54838bda3c7a143c069007a0a1c05054818b2603843bf877b1b4151fe34a85e2a8fb1bac7d9547b88b607928cec665233a172a8b4c6fb22d1) (ReplayFast.packedGroup 6 0x84410794231c8550d671482731c6e14f471980f5230d50ae13480bf0422002c009820f00322114a3780a10a7a03d477c5427a85609a40058013013a509c691542b817e0844107807b010e4e5ca3783fd283e251c22f81eb019219a44ab54278422083c686878f267d50964e180c512dd4dce00c80130016084c81f80db0422083c6bc8d731aea0fec1fe809d19ee09b44e1937312dd507e49e80c5128d4f7e1a193dea0d73bdc83553ff8ed220029edd03721c14ede08688350d1135262848d48a3b30c948ec9036a6e3003c00280dca6bb4a640fa5357828a3eca9aac65b018e455a9a6c46b0ca24852990c58b0d15248e3298922a62b055430582d6a6131d048e0530182a207c2970c83502194b563058686a51f3ed49d99010a4ef1f043de864ca4db182c96751c188924704247526b8cea201c23c87fca4cb047c4268742a417171c94785c2909306ac424848c8ff319e43fc51e58cee411400681fea3ab0fd422489b69fa7213449487431fa61fa28e5c7ad07d2516a8e2c663241546fe1da93368123025c0488020a2e302c4020800ca2d33ed421581eaa2c70e3470a8084a2bf4dc491f5143882e395a89ac0712095438e7538dc3020634827cbc1071f2e077a865c57d21b638ca863c1f700071d0c00192c28e2b1c5418883a904c1374636686f50aba374285bcd2b0f8d3c3e05a8552801b003478750ad801a4d5a699c00d1a65427e0069458a10b0034a1a421d801a08727c1c00d1f05419e00691e4a07f0034a0f43ab801a0eaa15cc00d057140de0069084a04700348b84111801a044221ec00d08793bde0068ef6a0230034970500f801a4b5278fc00d23a91d8e00687629c3300349804dcf801a49aa0a1c00d028521ce00692768ebf003481b46c7801a42b2326c00d0d8d0086006802084ef1bec02a827700521934126875f07c602323afc6cf1b9e2092326c0550d9e09dc014886f10e62194413821f07de0232174c2e921810f2e82486b90aa5028e82a854f0aca15a470b83cb0c9a42ac0518d1320aa15a46be8565020a3a3a326c0a320aa153c2b285691c2e193409c905b204641542b28569207d1936051864720aa15947a385690c9a192c70b914506fa3efc8118e191b4e509ca158be10c322a82051c00d20aa153c3258e1700961bbc107900f0ebe028c0108e211c3e06cc78f90111cdd1d7e3af806b20233a443ed8e92a01f41542b285690096450c7478d7d0142019480743cba0ce0f2c710901120b5419e82a854f0aca15a470b90232906388482d903f80e23b62811ce8f1afa0414689501180d601947478d7d201f04046da475f80d639bc254875ea0030a64a474fdb9fb6344c27b8d109fb714442828e808af31cec2bc4fc78d923db27d6c6cf1ed93e2621885c49edb0bfc02d9168823700ec03381ad013d045e08b811b0856124a7a4c46b088e195c98481de9e6b167430d85c2844b003417a82f1016208926a2c4791e69350e21c842f070d35067038d0f032637aa54ecd411a8a13fc6a14a999e922a741f48a989e930fbc1fa8bbe9e6f047c7c94f21888e51d278dc47d02e20ff477549bd8caa26f2771c44921d13a5633a87f89d0711fc3ff49e98c2e27a26a5c475065a4012536ce531d8e0bfc6e14a6988ee469a4e8c9d11c8106ee77181bb04d64c5252dcd7d1c620b3c74a4a578c12494a527d0090c12458a3fdc4790ff5290e23a93b6945f0b3c7a4433188ea0cc250fc4ff0a32352250dc33b216d06ee790826f1e6d003600681bb14d928262c48ea889bf115c26f49e993d249b24f7c469091d2756a4488cc9037206c0fb44a188b612824dec4491ff126dea268fad250125fe3058ff892c3195c223947692b7195422494768e17141c6a5436391a223ba006c65506c600340e886690e163db433c897e801b0d8c0e8865512c200344ea89b6801b0034333844903a23f6c33c8a5b28a61ccc475895b12523f148048a1a92ff00341b189bd14d211ac4bf945292c319541b181d112c22756333870a92c300344de844912c125fe22488eb11ea24a44599263201251d424687a7143e28bc1e790c692c30034491c58928ed1b0e15d86bb890637c235acf890919055e32a9452803f44d4475400d92c2007c0ab8a43001a26f200ac657124500367e386b5001a005419d823b13aa0cd419d8a0913de03b423882b51e363a0c78c8a5710ba022c4458a4f0602164400dc26d1c65005600d801501ea1aec47b8a088d77201423c8769257a37c4191911f0be710bc8e6415783a61c2c3338157090a19f400d880514664a9a25bc32f254d007e00f833d1485007e00f8a4282af055c4bf401f900a4efc40293e9002a1aec8008769207e006c07b90bf08ae1ad436187b308b611642f9800d047e007c25b814f26c61ddc155809f0a761722800c80508f24b443fd867927b53f1e33789bc92c32584521880506ae1ad436187b30f5a3b327b6c1d10cd23f6a4b0c9611486287c23c880508ae28bc4c5c3f9094925860ab89612642262c32a81d10cd21c2c7ed89bd0cf229a4305945e92c34c844b08a1f1b52262a7abc479087d3d5623893fe9d2f3eac90a4e8383ee03b45044e2388b642fa707c7890ee6038a69acd351eae35126f8c769064937b67e392809b4b101405344df87f2137a513c457144d34fe24292589a6b34fc28385131ea9))) (q (q (ReplayFast.packedGroup 6 0x27149f188f7132d1266005801901b60d744e5833f03a2126422f83e9138d126623d8ff084ef017c00d800b0032059406d81d10986126413b44c3a846395a13bc00b0032037c1088013042a083c19f847b219e0f1413b8e2d272e17a405092c702f2164407a807e84ef002c00c80db01be19a435b82110026083c13b939704d609e42f481b51c9a3f14725878f21a61f6476642778422083c422878f1cfd0596108820f1ae635d41358d7880bf006c108800b0026083c1c981651ae635d413b805f04de09b46c18cf70a62371c3c887851afa35ec6bf8f011b0909de13b89c508f6006c1e784c307f24dcc4e544c38036059410dc9c70d6e1b143d987ad1b11059613b83cf00361adc108800b04261b14107801901b60d74261842b03c6117c0b289cb138a271c354821b0f661eb47288e671bee12443c9877d0f1e22bc75283291d7220c407281070a325242354c9c70d6e1b1410787b30f5a38f20b2c00b0032036c261845f03c6037c35b80130d8a083c1c9805f0d52059468488e701421ecc9974165841e0844714827502ca38da354c00b0032036c1ae839300be130c22f81e301be08444ab86a904da330a4abc6b70422004c362820f0e3a09bca3c88e7037a392c3d987d51ca11aa620b86bd0d6e002c00986c50f664cbc050872d1a31130e005801901b60d740e886bd0d6e1b1410a83930d52017c261833e8d53074413b86bd0d6e1b1410a89c5098711ec088435d83a2126213bc01b0016084c10a801905f609dc06d81d106ba11cc22d843e86bb002c00c801b05f609dc06d81d1056a0f3c109821507260cfc02f8ccd1396111423492d711522274354820f1c56078c22f8de906ba271a13bccbd1aee513c19f401b841e006c4f580c9098609dca128981138a116c22f833f1396271c4ab84691f9109de2618a0504ee130c4f580c50192083c4b990e112f626144c6c0ed1371261605f853d1b5e0a7c4c6497ba1c211fc05f82110026007410a83c5078636c43e280ff01da061c687896b1c0a26ca4b9c013003203da300cccf19a64acc14f8cb4898711ec1088213278a0ccc261453d9b560b3c6de44c38036274a153d0d31cf509de4f583cf0036084410a820f0192031429e8601078a0f0c13b84c312e602fc1098215087e4dec1534973841e25cc05f800b0026027c8a38a5b12f60b3c68d81051d421e444c2497b841e34240828e330f2250ec4bd8e36930b50ec75b897b8a0e27324b9ce6312af0b3c71544c399960b3c67142a7930a255c22f845b142e0f9c51c4277803614f44b982770016004c04e809f079e1b0435e86b70d8a083c00c872b278e0ccc3b9878909860a9c8538daa8987004c00c80f71b750a9e27986cf12f623fc81084c3054d25ee39086f51d910a9e36086b70ea6004c00c84c901ee36ca13bc01b0a7a09dc0828585017e34ec3c48d2284ef0f3c05f8211041e25ec4e782a71a7639247198785287609dc74f42a7879e0844107878b0f060a9c7218e2b1cc209de4a2808904ed273e68a878b1a1925ee0058013013e02741e7872b278e1e2c3c48ea892e70f3c05f800b0026083c072810101fe25ec39d89cf013e02743958973278e1e2c71949cf9a1a26363c58ed892f7002c009820f12f60274a368d0892f7002c009820f12f60b3c7158d091c66027c151853b220125ee00580131a36398c750809f054614ec75b87db1d591806064801b0856180408080ff130208440058013041e25ec7158e291a1238cc151809f0f161dfc71b84f31c723f1c71d497b859e25ea4c0c0bf284a4b044e7497b8422002c009820f12e6027c7bc90fb055925ce10884f30e564f1c4b98e4f1d6e3a843678f6d0efe3afa4b9c78b0ee6392474f8fad1d45180623e847b27c611cc108800b0026083c6d58dad059e36f46d7833f13021e2c3b9943b1b7636dc6df809f0d9e1c0c3008db30a4a36d229ec3cf042214f44b99433018a084410a92c712d6083c0a88179131a19c44bd8def828a0e1a4c0c47b27c61e146de497b818a115c4bd846b1e7207d24b9c01b0a7a5094062820f12e63ac404d8981252606b40bc81b5131a183471a835f1bdd4a4e1e78f8b84220854a184eb1803614f4a12820f04220f3c1568f79042a4b1c75882cf1f1643ee3c28d1a9f1704143c287910f1e3e2a758c013041e006468480ff01ea36aa702c211042a19a48d281eb035a10ac1e1453d817e48e200dc53d00351266239845b1fe1006e1c98e0513d6006c75887f509313ac613482110016004c10a820f1d61006e4f5942b018a032413480bf0422083c24c83fd08020cfc23d90fb28b2041400d87910f1651e475b82cf1c6d006e108820f0036392287dc2690016084c0098215014206e4a0f859121f610fc949929ea83f48e44c250fba34a118a24cc0c904d2002c009809d284e43ec2398499283e021c65a8ff0a83f02fca0f901512ad5166108820f267e34243c2946ca89f11cca1ac4991fe143ee13484169d6351bc963809c9c0b395c02fc2111c86083c7158211210e09a4005801304da34346fc90fb014202742988dc71c0a397c27981b91cb6396402f85d31bd21b6c758453d84d208440058013042a083c1e79397013a4b1c134800b0026083c1089397014202fc00c943504d2002c009820f04224e5c050801904d609e4726853d1c92040407a8daca847) (ReplayFast.packedGroup 6 0x1adc005801d0d8a0f120aec1a101fa1adc005801d0d8a05741e2c7b3029e3eca0aec1af02ba261a1bfc7c5078906be4c380fd06fe11940d7867310061ff21bfc3cf088e073e246897b11561e9c42688b90e8506be0d080fd090e1f144d48803082206bc36086bd0d6e1b1432f8f35098624f20d7c67325b21b0435e86b70d8a0dfc32f859d127a130c2e241a181fa261c0e783cf03420ff40d793570f4e0dba261c59521090dbe223897a835f119492c894483431adc36287b30c4619cc32f8f351f6606bc8c981a11e8d073e0e780fd042a200c9068e7f059b0fa41ee8a0e839f084407e8a1108560dbc92c8945130e083c0afc65d088e123c50b938481fb03f44c38803039e275c0af82cd1372281479e8a64859b111c3284277940603b44d942058ce24d320e7c6bd0d8a45743e3911682bf11ac2338469133e45744fe415d88ba284a07ec9870cba03f4382815f02ba0fa44a6845d128e275c7cf894a82bb261c0ae80fc82bf261c07e83f502bb121435e86c51006445c3e38829077239fa07ec6751006275c0ae83f502ba197422381cb0d7a084410280130d8a08541078019238e09dc0af8939133e11a44bd848d22ae20cc3d387a9115222ac4268743023e00b4090838f0fe210ac4cd87fd059a0b3c061902f01fa1f1c44e8f1322f620541c981ce82bf111c4db8a6482bb00740098187088e081449b8965128211ac33884c304ee4a049ae8357115222ac0ae815f1f56213486344c3879e0f747c5895284ef197422389a112661fa4261827708d626dc9e48a209343111c459885525021d0c4a0812513411fc610a820f2279190e32187f0942f1e9c45592650719284e10a820f071252841c34a11842a083c6f749ff9006445a4d4c6751351275e33a9234939f22cc24849cb8caa271e22483e91bda40224d4c80325b1263680b9452930b200c73542cb859622724c0c65524c525ee9b2848c8e0b074c38249739ac2389c0c98dfe92af24a490d494588d6119c4d2493d8ce6186c34e49198cde185c47bc6550d0d22e608f8fb290d71f7c8da849090d319549c24705890a3fc236cc5ef0c591aa688c932a8a5b12348da87e08a2319bc90a44c38f5a268225ccccf087d108e3d68a2486bf0844009801d042a061c92b818a85ab24bc499888511660b54211848a86bb3f6c25c421d8cee004c00c919903fe120407b421b88c2037a0d6d479267e39341368e36834708441078e411caa09bc6fe8ebc83431af4009905e80bf11349e4401b8422002c0098215041e006400d805f043606843d381a308fe0f0c1ae821d071a036c0d68d79013e1cac3eb8d8286bb28743d681a0854f263450241a38436084410a9431041e017c108821b055a0684134801b00260e4c1538d731aea35e467b86d906c200a410f886310d63ee4413911b0e0a35f46c5852d228e360427981a2854f086c0d087a70016004c00c80db043a1eb450e41a188fe06820f1c00b0032036c48c80de8343078c10d805f04d2006c108800b042a083c00c8393078a0f0c15380db1ae635d46bc81a10b7616dc6b58d7b1ade1b6c768886310d63ee445f911b22a635f427991468343006c005801903c60a9c06d8cbd0426017c10d821504220f0c21f8d791aea083c6b98d8106ba35ac0d0835f03921f6c6c182a31aed0d7e49e8093128d0d761c185c121ca35ec0d680370db633dc28888b922390a9e108821b042a0f1435b800b0426004c00c903f21a5078e00c800b0436004c00d8d8901b608741ae8e7b054e078c23d93e31b820d7c1f489ff13510d7e4d080ed13f5078e15380190016004c10e835d041e38f473d8ce70422084c10a83c3087e05440f18df306be277450889a108d64eb49c288a90c5e45fa153c0190016004c10e835d041e38f473d8ce70422084c10a847d258e10fc0f18df306be28441fa894c8437017c134801b0d6e084400586c500320e4c1fd84030436037c15387b31ca2399c150829f1d72347c37d8055049a21bc81086a909863702354c33312e5130e0818e671d4a0a842b88eb9290a3a2224cc1d1023e078c0d584f11fe222b42328488854f017c1fd840304ee1e9c00580190726006c1ff821b01b6037c33481d103b20f3c13482130f5a284424888ad116213c445382a7023e078c9948a130992126426186270c3a28940ab8a208987397c15090d11fd63aca24cc6050c22170c2ce8a20854f1e9c0058013041e0a9c50980890c32510404f8d091a0a00cc93f811310d220ec09542a789920e142e48a210c4e055c512421b8d6e1b143d98d8904ee1eb410d80831aee0a7c67b42778f5a253210dc2111aea083c6b982691aee0a8414f8d8319ee1b3c37d80551f75017e4f5801b0426085413b82a7197a017c4e58473087e115c10d405f8036017c1538d7904ee084410a84871aee0cfc23d83c5093225bc981865d109a23ac3e289d728a6363440189d88933002c1098013003240fc4e383e724722512153c27700be1af435b82110016084c00986c5042a083c00c80db03a212647168e5706ba0cfc23d8111078a40fc0f189c71bd60d9415344998016006406d81d104ee017c35e86b70426004c3628215041e0d744e584991c561aa447b84c308f6044481f81e3138e0d7c6f448f78016084c009801908fa05c481f894507ce271a354c211042a0f0c867847d0987)) (q (ReplayFast.packedGroup 6 0x2041438e5281ff228c040c0811c7e0dc475d824104e639f42548ecb1cd2444c07f42e79d860b3e2108e688483020471f82411d323b6c14c8e688483009c74583711d761bec366872111fa230c031917c81030dc475d86fb004e3a2c137918306e23aec13780271d1600dc4328081204233d412087411d85090673483711d7609bc37d80271d161b343b9878b1d8e3a9c3818f6d1b16231c6e1420790e23b1a0cfc4fb2915059e6b88ec6804f009c1b88eba815309a47ef8e68804f009c2e08ecb015203fe3ea8eb2815316e401340998efa3b1a019d4831c21009e01380331cfa0dc404c8eba806739a41b88ebb0066028e37c82211d3100ce0138e6919d600cc729828b02ce34840518e3f00961bbc7728dfb00de03fc6c540a38066394c0cf83711d76009c734828b02ce348413d8df5014602a441f419f9cd200cc729828b004e059c69083711d7609ec6fa8f0b11fe02a643280a882cf00fc29b81bd1dad028e279828b0a0e3a648ac91331f3643fc7084033814638fc1b88ebb04de00cc3678df502ce3b2c6e9927e82cf16dc0134033814638fc0138e690066348414f8166806713cc1b88ebb04de090401380550a0e146474c8ea70066001c0029043033e218c7dc824b05f603dc536419f804e37d4054d27f0b6e3b2a019c02719d61b9c761803305920b3c6c588f10ae21abc36e8e030b62178c27740338dce3b0c1b88ebb04de37d401982411cd2020443188671f722424125877f1d8e29b453287570aaa1abc26c40a3804e39a41b88ebb19d61bbc14b8dfb1b1602a427985b102ce34842838e990146178c89a80ff81fe370a0b3c4f3024f06f405240a99cd2009c1b88ebb015209d409340a99cd2012c3778297047633ac11e8edd092a37ec6c585e71d96009c1b88ebb1bea02a4093cd210a6e444a054c6cb01520b9c77740a98322064c20a83b11c21009e73483711d763acc1038e7d02ce0dc475d8e69024e3a641038e7d04423acc0548d211bea009c67486cf04f6067c72980550b061f4c412882302a221947dc81c1043e09341ab83930822127c767419f86e23aec0548d2104f639a40938e99040e39f46fa8eb3033e146c8ac828b03822a7c76f8521061e438a110c6fb0dea394c763807705163f7a103c37105f23aea093ceb306e23aec68f83711d7637d475980a91a4239a409381679c7e012c2f38816824f0f3c02b86f909b6067c28d802719d21b3c13d808d104a208c76788651186127c10f928d0de60d5c2e887d31ca60a2c1da840e81533acc73483711d7637d401f883d1c7e1b3c46085251d321be43ed8e7d1d9e0a7c486849f118a2324466883910ca210443a80a91c2206cc8a784151ca60e4c137911a815300cc103811300c2065c2e981671bce0e4c054840f06ae088409382c90186076406d8d8a921b0dc475d86f9007e1bcc6fc8e108a4b149475948a3a20e394a292c3711d7639a401f85251145230601f8e6906e23aec27985031d32228e0358d61014120f61b88ebb1d66347c25488178faa3b2a3abc52107210dc6734878f1d9d02662db87d71d95000613487571bea0004765927d209e0e041b88e7d013200d613e8d20800300d437a86cd095e1ea43ea87ad0fae228c7598e7d041200047298129203e38440c98fd11a411d5e77e902b1d960dec3eb8e7c8a83155c37a850b0d9a130439788b7121a1d5a24dcd711d8e39f414682791c7e00f42108ec305f214dc29d8e8b1d4e155c3eb8ecb1dfa38bc1c083711bea026401a82c9123e407453242f98fb63aca073ce8b095e3acc134871d09e633ac3ed87d51d9e39f476584a91c7e081c01b826f1ca60be46e1854122e644cc7738e110726126c02c8191037237d495b8113116e230440b883d01cd150638e854085f30be438d85418f2615026b5c7931d9d358614f8d1f8fb639f268dd1711be934560e886790b3a15cc9204cf3865e3fba48ec6550f5a24748044ce78ada159484e4ce3801200140c54cd39c2e199414493d8999b111c7fc4a5b8cf2296a517ca2f1b29268622189a0999719947e544c7806a131a284c5050a11330e13e8ef494cb1b241d9493b8a1624ea52dc17927ad24f632f893c947300ec9554a2189064ffa50bc65f1e69284e1489140942313fca4646df8dbe434a21ec435087927c63a4932285a311441684245841209121d3c039074d1f2e23687ca93cf4ecc9bc49e5a5de403a4d9c66525b526a623693348837106c95d49a188ce3f724bdc44d1f9925de99d8cf2860f110c183496587c64e2a4b0c45325f10bf623682fc92a719e493b87fc929b04fc06c494b88d64eb24a3d33d2471250615d93168d6b1ad43434939842608547ab493782c2384a46acfe91ca522e6223846b0cde25842478101274506861088213034120a6108820f1ae635d46b28d831b0e0bfc13789c4902b0f3c24842cd859a1242382c977018a277a328c44d257d130e46a87aa878b12546d8437f88aa1954a358365270906be22a848f1156213496188b1114e24a432a93850f4e51ac08f89f10cda4b3c0ae905d0c0a279498e85c90992279a0d0c4832789057630392ce81fb03f430d81a101fa261c0d7815d078a084410a84c314260dfc107865113be16d44d48a288ca3111c2339319142e25ea261c4c307ea0f744a944c384220854509837f88560dfa1e2c1a101fa) (q (ReplayFast.packedGroup 6 0x119c0d7848124b20272014c01b02ce083c00e8e4104223954005801903c6261c06d8d8d0e0a119c1bf8a1d00520f3c0af41e38666006c0b3820f003a39041088e5519da33bc224865503c6081c01483cf042627ec5078469056a3d941ca90908427002c1098013042a083c00c845f20ce0e242329418805309a42488e7f11620a7c15088a71a463af401486fb0d9e087c43288ff1e16086e2c586130d15081e89489dc83c70ccc00d8167041e00747208655035a0f441b0935913f906b68ed8490803b059c00e8a47035a27d4017801b144a28c423383d106864b5c45581e313b20ccc5058ced27d9078e10793f8835b0074523816706720cbc5058469005e289422489d907ca12244558929109a08440058013041e39044e8897b013a40ec4c34167803a1adc108800b00261b14107878f02ce291c22481e306720cbc4ec8a0b08d200bc24781ad144a22ac050809d07ca213442281b90f664cbc81d8a5f257e26420f1c01d02ce1e245238449148e27d435b86c5005e006c51284230f660b3451889a10686339476088a908ce0b2a0b3c7930efa1e3c35e82110016084c00986c5041e006451f844902ce006c0f1833309060ca407a8905265613ac3e38d3f0bde027470481ad0a9227320f1c013003203dc8708945091e22a450289b91f5614420b3c78f06720cbc1088013041e006407b90e1054e1e544e940fd88ba34aa00eca3f003a200c8e280fc81ff19dc4eb92a681b3119c58a401d8c36059c06c86770026007400c821d0316006c23e84b681b3059c4ae81670016004c06c8627013d03660b38605147e03f422481e3040e086c235866308920fd44248d0f023e4bcc07f80d90036104210dc61b137d081e009801d0b9e061c683815902aa269400d83f51f463e8424c80fe83c703f43318089040e078c4d6420788921ccc313861b14a1078e2ca913e82cf28fc07e81278c52200c8e240e78cbe039a07fc66300160064249821b1fd9039e33b92e70c521e4c34f40a999da390484d8ec4814750d40b2409999823fc2040c1d11fe101de1218dd680ab074c7f8405388b6074449c404788be04f40f19200806b084c107846105ed00ce32a91c08063385402385c8805744cca1f4027822601644054001804e3a2c1b88ebb000213cc27c850b0a263a647538d21005639a4883900111a900ae1b88ebb004e3a2c00085131a42142c75384f91d3200ac71f90011cd100ae0158e7d000213cc0138e8b06e23aec27c8e990102144c690806b0a1e3acc8838e53227237d483e88631f720e5c019402b86e23aec0138e8b0002144c690850f1d6613cc0de91111cd100060138e8b06e23aec01a8d211cd201dc7538001104a4084a43824080030dc40138035006201dc2a585451d4e34840818dc300e2000402a8e530e36014a000c3710062009c01a80770a8a152c69080991cfa3a2c75d8cc31c2217b401580011d4e040c6e1808d020a06440ce8d8b06be346a04cc371004e00d403b8ea71cd23a2c690802b00023aec04c80a911fe408467a948715ae15547618d8b0146438a054c371004e39a404c8e8b0002454475d4077804e3a2c00083711d7601dc74c86f9201a0dc475d80351a42009ca428e8a80ef39a401883711d76149c75980770442347a03bc3711d76009c74580351a42521400083711d76009c8068e8a80c31a4c0ff405380a640bc2f68e10806b39a400080271d160dc475d86cd024e3b0c6b58ea70aae00d439088ff2042130201ac3711d761bec37a81671ca500060008ec3006a01846904035806a394c13483711d7633ac13e827b1cd239f40548e3e80c3000476180351ca600c413483711d76009c745806900ee38fc13c8e691cfa039c297853b037a3a6475388e71b162b6408088b71b86230c187917d237e0184708407780020b9a01ac3711d7609d41378d21059e38fa000ce6904d200c40138e8b06e23aec36680011ca609d413782731a4238fc73e80e7007a06f4297853b11ca3a647538dc30aae284408088c51b16408417190eb098e0dec6fa40018062009c74583711d76000471f827b1a42039c6b8853b1d8e15047534001806200d413480271d160dc475d86cd19d601dc7ef8ec70e5e3b940218d8b2112157445b88bb117a22fc461890910760ecc164800101fe3a6201ac3711d7639f424d803480ef09a41b88ebb004e3a2c675800f000a01bc03480771b86348474c827d1cfa0b8411d82e305b2362c38a8207211108ee170823704760dac35786b10612098416383a881531ba417291ff0472001c002837506d624d418486b9058e0ea412f40a3804e3a2c1b88ebb05d201048c28df481030dc475d86fb114500c60188d21004e3a2c1b88ebb01024084a424081806234841b88ebb19d621bc4628e69010209a413e827504f639f47298e3f220e3a6407f8ec70152028c007800523760b8439b83a881ff33ac89d8dc3061e01bc8b28ee48103020476740a386e23aec17d831110da394a04cc37101463aea040ce6911fe009c74583711d761b3439086f5013100c673480271d160dc475d80811ca635c476380ff04ba362c0188dd104833b0c093c7891d9d03fe1b88ebb04d2090471f82791cfa03fc0938eb281ff020472983711d76090471f82791cfa284c6fa8e6901fe3a6437c80271d16131445b88c30de638440d988108483) (ReplayFast.packedGroup 6 0x10947fc44ab896a12c425545c1896612d432a831a88374b7433e8485043a251a11dc23b12bd0e5625a84b3039a0c6a11dc5c102aa08ec1ca896c86c711241b1423b8b8205541d8866d0476106c25784b509661954224831b06c6335466e81950b72331220dc151120a26aa1e4c655131a40221b1c4b509661ad4212831a8477116c8588149023e05440aa845b02b219b411d91ab134e199c89490bd2026268c05f8363136a033c01088f7096a12c447488ed11ae13c42ec837f0f6a26641ff83c886c712bc25986530b121a1c1b1855e847708ec03884af09623a042dc8e908747106c1d145d38e82158a2e0c3b1096212d433685db11b623b447b458f815244c228ec76906550ed622d847704810ec61068a6a872b0544482420d872a29048fd865f0b1e19d493588070f6a1a8c35086050c5208341d881cd12ce24fc338865d0a790ec6403865f0cea1a8c35086050c5208342c78a67131219741da420d8b0a163c1d8898f0cba47c41068a588763257c93587b513760ec425a84b128e605442ef88dd119e29342c2851c8a7b12d4258853c8b1f186c1ca83b10b1e28d48f888031476471432c85871312083625784b3041916c62a680988b1f201c83b439f8e8619741cf44c1896a12c42604395a3e20e5452a45839a2a48e22abc7a726ad15060a1802109aa1712255c161258a12ac2ed44e989d2412c357800509b114de26c8a168a4b200c274914d0a6d0e561ca880320fd125e2fd871707210e56314852507620e544aa8497127d0e5629289890c3618142a0839510060ec425885830aae3a6a2c1c3b1092e26ba2abd0f513fd15061d8849714a514f617b8efa892f161c24b45378eca3a52298c485120a4cec07f451d895e12c4044851c8a4b186c2aa88030cc6074433a83b10a4a1d9427485310b72169c91d91308a6312bc2588f708a4b198c0e886751d2a1ffc215847f092607ac9bf8f0f0b55142e23484ef8f5a0fa432c8b14872b19c41ca84ab2899136e24282408997121413644c789d612c474d438589a20e120c1c1830f8a4ff2262c34907fa4832172c4c905ca1e9c87e94650e76525c83a44c185ee23642ed44b7a3ba1d04254c92f11a2158a24ec7a70fd61cec87e449b909a0a0224cc6770cc61a8a24bc4af09661eac32d8a62892b1a3404c41f5839a12d4259863b10c207d2211c14b1f6510861fa943c878b033c06a806b00410ed60e684b5096619c4308888f11b20e521d8c62710390eae330858e875311240e684b509662284454892725021f64931439d8f8a17fa1cbc54f02850e5625a84b102aa176a1c4c67b23250dfe04383eb03550dee22b90a286eb0ce4113872905610dc63d3945086d7081c10143698c2e2b4a16fd3250296117c77482df070d0d8630b944484e33da46b182711e610d7e15d842d069e0bc4679804300410c4e33380a90b950be623691f485ef12cc25a888e85d311ec8bb42e7899218ac332813f245e00648cf85a10b3e03cc06780910e46152a172c665212e3f0408f8931270e467a170c3dd07c60f5c56142d99cda39d427c8e6e859f19dc10881fe822f074408b864e859b1d3c3e842cb805e31c215cc021029e03345d542a788c207aa150c06313aa4292005c00b12a50a1e005917084f7002c83540918016024213bc00b24ed09b600591e484bb002c9ed424180164a3a112c00b04490036005800c8477002c8564221801634ca10ec00b213d085600584ca8427002c84a421180160eaa107c00b0571081e005903683c7002c77b41af801640420d1c00b13c906860058f1e82cf002c3b14165801638620afc00b1b9d050e005814281e7002c43940a980161d7a051c00b11c10266005864c8043002c0104081828a18ac00ccccb0c964d9a005c019001606849f182a71b5d00660058019090a19f40d092a680ab185c7fc405384320da2023c53d1ac900d67708f2b1e0609b46a340298b1241a200ec65f0b2a189c34e401b8cde4d32009c7ad2709002e00e8013093a125c040801d0026125c24e8055003a0cec00d800b0032036c00987930efa1e3c24f833d066a1b0435e86b70d8a03cc01a88291df20f843824013803a0cec19a86c10d7a1adc108800b0d8a006400980f3006a006c02380db0052014c382831312e1014e65e80a3092a0592014c01b0422266c4cf896b00522692023c01d00261b1435b86c1066a1af4079803508b60a9c108820f1b5a36ac04c826b078900d619d833d066a27144cb89c3056a114c076801b13921f2c425930300a625ba014c0c5048635d2009c013003228cc42b401d947e007432a8167041e1124720802906720cbc01a8987008e2714234938506fe51ac3d38a1d023e1fc2023c0290672059c1078e4104223954005801313a2068c1378ea91d7a1e142988dc71d8a3a6c7808e8c806b083c72082111caa33bc22486550016004c7d184611fe2119424791c1115e1cec4188035017e274c4e881a304da011c04e8ea9020e16240728a2924ba09da023c2111caa090c0d18a09140500a600e84490caa059c00d8029067e057c0238467091e470405488aa808f083c72082110016004c4e489df043227445078047013902a639d82111caa1124005820f13d602a41ce83951c2639fc6fc89d113a5057e00d82110016004c1078019130e036c6c688b9284a1c14062899b13a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c1f7891c8763201488b867d25a21d9423b81d308ae15bc2c1833b239a3e9c2028c5517ce0ec464645838cfa4b4418c90e08adf4d0485b455ba01231e207accb3174e03d45708655089211ac337805481eb03d464f44c788ce2e3a24ec49d0fd1006e224801a896322e47a440f5996612c423a8769066a45ac40292d128aa42fca4980a70c8a18f421786bb23720c8465580f52132447c8b683b722aa001c7d482931a764dfc97d87970ea615bc2e544b5a0122ca2259cfff11d512c6570916b09622e9c6128c5508b642fc19e851101da11c415a885d1062222c182875525a218f480980bf020e021c5f344b1a2d62e9c6128c550a222164426925f169512860768471010e3c621d8c0872695007e32a801f12310ea6908825f00e646aa059c0b3087d0e7e04d927a859f198c7db8493008202c623e82cf016241121cdd3b1240202c4107435f83420d7a1cac47307fe12821b0c6610b264b2218dc3f506c1046608c807303150c5624182bb087e0aec2418769065e4af48028cab0f461c640d08cf285ef1da494a8483065e401481a92bd08b21a9c18a8c58841b22a44748927091a23dc3ec898083bf135404241978762077c3048a670762077c30b8197090a49644af41f58e2e174a0efc20d0762195c0e584b509660c6c0cb81df041a0ec432b81f51482115417b8a2d28ea0f7423388ab116249d406c9157109a24a4453873b0f4e02fc3a1868b023e161498e8a55010a418c26984d50a9a153c13b85d885ef49840cb41f58bce0ec20cbc1971375077e0ef820d0762195c0e584b5096607d418d866d05ee4ba453342f78762083432b84b50966072c0fa8583063507d60ef819703ea4ba44dd41f583ea11e40cb89c10cfa47bc0fa8197138211e433e81ff100a131a0fac6090761077e0ef83b10c2e257a0efc19713760ec41068657096a12cc0e5831b08f219b433584b114ce0e6c0ff4197841a0ec432b8395041a072c25984b50762195c337889f1262077c8e9819683bf0ec4337811f073d065e1068455041a072c25984b50762195c337889f1262468c10683b10cae19bc25984b5039618ec42a81df017e1814a2482f711d61a242c2889f1262418c94d820d0762195c33784b3096a072c31d885503be0bdc4758689113e24c42ad83a91476065c2378a2b144e17920cbc20d0762195c33784b3096a072c31d885503ba227c498860503ea05440cb89590386101c2f2cfe714310ea610683b10cae19bc1d445e38e4e1e722e9d02f09d6158e038919a873f08340e584b509660e7a20fd32b0b3a19f48cd841f0bf912de23492f0841b08341d844af900a41ca101c09523fa023c010415f8cf6057c101420d841a2622254c0cf01aa00821c2c90521c205bc91c92dd04ba43120c0c6670302057c054838486c7466c1c480710172081c07b420d841a12bc25986550952199c8948617129e0d8c3098609201244c4249895512ce24bc05f84610bca23444a485d312b10d8e89486550c0a12d4259894f0c261824804895512ce249c1b18943039a506a254c20d09521e9c25b8655095e12cc81d81e92472110405f87e9125e23442b1874113d912a625b86550c1240ec8cb9239121602fc52289f30e8212a22c1c66f137512de8cb9239096e28ec68a8a450c0e0b9c51a44b783d2110409f86550c0a12d425984b7039a19bc23581f5114205444548b89038512de91c80bf03d210ac81d86550bc649642c184b68bcf19b453345e383d210ac91c85e325ba033c30489c10cfa083c0ff45e38c122962173c59105cd177e1e880d886c719ec2ce813702920d8c937815f0042139c1c443638cf6167433381d103fa45a48a4815e8477199c2ce8362841b262411d820c8bb319e42ce848502be4cac10193fd083f180c30e8f0686c718742e3420d841a0d8c53785d9148a107c4e085db8cfa0ed22ecc20d14de157c8948a228b83119c35a43638762107c2e089bb06c62014520436389620d8c48245c18762170445588b11252229c4c0868b0f4e16242c58a550c7e29322e0c4490cf251d47b285c10f8a28b22e0ca21140d157e32a81ad87d206b229ec9cf126513063e28a208957423c8ee44258b4a05f409a9114872b19bc1ca441f8cde109220dc44928e90e6e4028363a22e17bc2fb8f7e8477083425a84b10476106c4c9866d0abe0d8c4be84ab12da11dc48281510bb60e6c46c841f12521fa43d6921312e912ae20d836312fa11e40e6855f041a264c336823b096a12cc1cd815102c225e4200853d11421ed44938eeb201225d21cdc41b0abe08344c9866d09810d8e20d820d132619b41cd84ab12f2157c23f846b096a12c416b868706c6054447483cf11ae17643da85c08737106c4b6841b0abe08344c984850cda12d425883630d0e0f3c47488d70bb2176c3da8151073625e42e0ceeb07d225d22afc41b041a19544c9441b8476106c09f91970bbe19b42e084af0966178c51d85890d0641b447589e3114a118490e855e8bc719b425a84b111ee0d8c47488eb11ae24a42ec87cd1301177e8cb813f0b820834530820d1492199c2ef84a90e8240ec4fb44a9895e12cc25493ee8bbf083405f80c903da11844fb45c1841a195432c8a60896f12bc259899d096e26d220dc23b076219b420d8425839a170220dd197076219b420d89ab0892195425a84b30636) (ReplayFast.packedGroup 6 0x1b5e31286d68dd31b1c21f46d78042024491646b7865e0bba19bc3371b4919860f192bc81530b0405443978f6a21aa00cd37b19960064a2583968ab721343d540d381a60082263c25b1f0904d60e983fb04460d246958d4323864e0c15e8135004112d68728dea896711ec8f443bb87ba4d521d1c3bb0f464c1a030c169025e01820cbc13b043900ce01989d7032d08f639d8288832f065c11e84b30065065e0cb83a30479065e019823d10124b9c0cb44b3832e198433a880725c908f601989d704790ece26a85c8851f0cbc655423d8066327c11e91f118aa12dc656423d80662d2c4018197010318a48e2403399660a3c11e8081096600cc1d9846b174d0ece5a58449091e22ac42686551f3a4b0c45c8b6a80671da415d832f199e3994019846b098e2bd407e8ffb170900ce164865508920bec0198869091e1cec36888ab0ab21adc1d9875d120d12ce147823d0102065c0e884b30dae11ac5b588fb174636a45c2855b27cd0a3e040823d032e087433e8fbd051e1ba425a846719191ba696e86e908ce303447d8c888dd3112424791290ab50a3e10e81d302760a3a36bc4490caa00cc434873b0f4e2e9c36b895b21d216142c5860521fa329a2fec9cb18e912ce3b4848305760cbc23090050966131c832825b0b0f06846558cf289671124019848f0e7615642ad42038e520ccc101927a851f19f451087690902112415d832f0c060c94923845d01ca12cc776855b0922123c2fe8467051e14747fd83f3178d156e32a88ab1252156a259c587092217f425985890af117f61f48b288b0f19544558b4b0d6e12ca147cb3325f63fec8118c60810332cc11e81970b0e020432a84490cfa3ef42fe848f096a22ac494828f0ab5020632a84490cfa3ef42fe848f115624a481d8b4b0102156a2fec4690bf904ee230813a8b0f11242c3848f11523eac5d3851118a91b5e5d38923195912d65a586551f3a3092040c449091e4bc445888a700661cec65680810436329a259cffb18e90ec696e821c85ef12a480a423d8762327c11e802f18fa0bdc61482cd25722d3a17bc4590c06201417b423d832e08f4166833508ea3fd45a58c25257231e2166c3351c4508f632a81970dae465c11e8589195a0b3405f8b4b25862154499855a847b116436b8335047a1ba432a84b509661a22374c66b0a7f2014919423d8dae0aec22c833508ea29a47fb853f1cba1e1c11e92a50fa108f615d877b0f0e1b8417886af04791b9e3378ba6896b195457a8f2909691b5e19686d68ab31da4241832f057632ac2ac46c18caa1a24298d01723b90ec60cb8531193e1b0440280f907623712366c62b05c91b1622c91ce8d8345ac360847703a6201487092d3222e038c73587a30632386a360c477100a19f487080e3014e4cf495387730efe02e483146bd890a19f44a346ad8efe39aa2c0ce170b010ec61d88ba68bb34854492925e84fb09f469b4531993e17641d1d16b100a03e429883a28bb3176c2ec802f19622d3c9b68c7c8bb345ac07086ad1aee1af42ec8d7e8d7b1e4c6c646b7909a24a414084b48d5b1ab406480c716251ab661080c5168d1a9e337881f0a210e8e5bb8ba324322daa182c3a303e21ed442e8fab1d2a222c454875506090e8e23583db02a607c442e885b1f56222c44d88a90745065e0cb8ae08af3031c31d42c385861ce228fc4bf0a3d131e23584c6832f065c4eb805e832f017c8f881968567078c88b419780be15e41598cad11f63092013c197004d000e0cb8002848b065c122469f832e202a34ec1970d591a360cb880c859f065c40742b3856632b43d5884d11564b32159c2cf01f231547b288a91f562d2c5d3868d08fe200c784847f1eca22a40e88461174e03b499883f51bc60acc86842cf859e2d2a349c4d10b91161e235846916ed15e65708579193e161c8f8805e8b0f017c5a589d7195a161c1408851110a212c7d580c71012115432e8ba707621a3462a86930d060cf499c845918491a4e5f380871f2d161e063880908ee469c07084771012469ca398f4d24d603fca4081f504ce4cec6bf8d7d1aea0e4c1dc858722f20fdc6bc468d87623154646847126251a0e15a8960883b12040e9874f08ba0aec19792ef0ab24d0406b841c8c773e64961457980be47ec64f45319b8a0ec60768c54859f1184167853081eb1974786405f99662b8402f80f507620c6c2c285890b1618ec6568ca70caa074c33e8a210f6a185c1fa91cb092221ac63c88ab0f4e1324992814b12524f749f7864b0af1193619789408c77162c2c48c55195a329c23480330e7619f4242933d26f5180e15d832f0902074c33e8a210ed2491c21f90050f460eec3e345fd88ce30f21d8c3b1193d17b623693de863f0cbc15d84610902074c9779341063e10760b3916123b10c1620e83048bcf11a415a92f725ad17968b083170315017e57083b101ea074c2f2867d090a24149d98b4b00be28843b4832f200a238c1e09041031609a48b084110bda4f0c2f3405f993e438448284850cfa19540e992a7016e4cec07e8c5518f211a402f45eda38e31a22f3c32f18f22f9c22e81a304461d1c64b45e58caa2d2c6128c9f07ea457a1d8ccb301ea4e9c1d841af81e206ba2ecc58919590ec607a8ae10bb60ec22e9c4c90c5a51221d8c805222e1ed41d885d3238e31e22e9cb290b07)) (q (ReplayFast.packedGroup 6 0xf5c71088230ebe029490f807884cf19e4133809f1daa01ac93442678cf2117476c8de105c60ce43be90931002105421994470b760e1a09cc6790b3a0f641eb83a70ebe099c09c936687af1fbc1eb43d98f621f2a1d3c59d0bf201d488142678cca16743af8e1f02721e8c04f90330ad23b62130c1830cca16740e9867b083a193c2a78cd680bb060c22e83250b0e033419285210cfe195407c805d0c0a187430f88250b2e1c5c47488f51b6e336c7d588b304ce1afc13080ed1f1a2a4a133c679019a060c22e8349212634ac1d3877d057a0f3c7f2936284c31afc430844713dd0176066832503061ab407c85210cf201743de87c10f8a06841ec86bf04ce39ac6e283390efe098476482ff1ca9099e3c9878d0ef614ac8c9826727551afe35f84b116391afe5b88b7315d2119c1dd452b8a5640a49a2934927562eea1eccea91b6e336c35f8ea10fe61fbc1308ea31c921cbc380805b05fe1d6448b88750496093c1ec8e5d1ce21e3c76e92668d5b0c9407c80cd030601743e781850d5a1fe23e7c0cd064a14843e78ea88a4316245d084b1168906162ce86790bf2440c03a87870f261dec295852121262004a0584351f4a08bc06e8017030a0514a108fbe8f9f000474e8e5d0f1e1f3a02ec67901f2173c33f85970f2a1c5c6db880f0f7a1f043f781a11d463a8439788171d1e1bfc02e8f14902f412427693711db1203e74e859d0002440c2fc8ef30f9f1f3c74f480d8672502a192c18308ba03340e983250306033436347178cfe165c3ca8ea88d8f19ec22e90e1090a205c9f093bb215e4ecc95386c7132a0bd405c880f09b50d8e30f859d21f205cc1c487171c3e117487088170f7a4eec03890b90d8e0d8c118880d013121b674684e31c81219e93c809b09d9218e233846918750c9615d848125de0cbc9a08167064a0de640b837890c32bb42888b168acf488447a455f8b122d121ebc9f104ed060e1eb81830ace033459d8fe710ae24c44338c9887af319c0c1c0cd07ae060c2588ffb1705060e06683d71ff603342b381830b120f5c32b8c730e9e157c455884d1eea02fc9bd455f819a0f5c223947524c2317a1ebc55f164d060e2b380cd03060f5c43084b107d227a45498a5b171a119c7909355115621bc5d0486189622e0a1ebcb2713962bca0c1c86310c2195c2b383d70c4a060c436486f909a3cdc9ba486d9fce1eb442b89310bbe321c433c8530ca10f5e93083d690c721842b386570c3a215c0c18c7318be031c23383dd22ad0f5e1eb82e1082220a472b4861819a2c9c32a90090f5a24c42ef88a716621a2c302818290af18fca50937490831a244ab88ea8ec7255c4554567819a159c3b1858b192a2e742588b408ec7210406687630cde2cec32b868911d624a47f38c66898319e426048418ec603342b38aef282a195c34588eb125220e23b1c0cd108211ac25888570d1623d43b18b2690af12c43098b409093272c5934841819a159c57988410d1623ac47a892911663f9c33c8f211eca2dec2608b6e9083184c5ce46c3865e1b0a41fc0ed1889159e06685670b162d046368ffb1929159e2ce80cd0cfe159c30f849721c1207e21a92a68acf167433d81d3103e0f5c3c3859710521dec48286652656193c2f787bd0ace482c93982f2906b135406b857c90531e4c4c1449782e619ec24b90f887af49841eb482386721ca43cc481fa4c210441708e7e8a8f13442a347b38f66207c27c8cde903f3a4c2898d128f673a0474385071a211e8e0ea928885b3338401f82d88ebf1e8c06880208e6f0aec890473587ba036235fc72b06721e743f7879889b74cac3be9116899f0bfc72543d785c2104473842b98e6a02e42a940cd8cf2118433392df0572253430f9241027e242c3f884cf03da03340b691032326434c273875e85c3208c17042b98cce136c15380cd08c242f489492df09260ae47d181d10cf2167432785531c8e1afc35882bf21260d543d9843f090603e439b86050b86136427385fb0bf2099c3f98e551052371476482ff10460f5a39bc4110cfe207c4118e730c3a1e5439b481f8e2a1a2c47488eb1f5624a441a86551071136e230867909b52076995881f222d0b86170881c907b1dec839483b8b120f7464343d7986a0f5c6154839a0122df241ac5111889208e1708822905341cc2088e7e904b1a2c34385890cde2e821d3c67921261f14839847f062e03e43bd877d1bc24d8c72b834907f60e9a411c3f507d22b023a8c7a701b11c4e3898750903f1df417a481d959a0fbc62d4817890a1d1c3a68277001620463b7932a901f09dc406c7610e71202e1f18bca8fe31fc4920475f88c204f470f875e8fe346f4485475186920f323a4c7510e9202623d1c7a3004116068d7858084fb09f413847d9a5c21a2a385cf7312761c2c7b5436b89020daa3eace171c5e170a3e9c68b106a043a3e6d27113e11f2e26994628f471b1c05e47958b16162465245a5802e1694818477391ea1d8e45993c082db05dc0b6475f83da034e06680d28ebb01ac9e847578b122b7239bc5971ce11ade15d86b68e67027c76a806503f91c6e21a93b30d8d05f633d84811f6a07fc0be82068e2b162464c47058b122e82381c3e123191be68dd921f1a89161e19782bb0cf2120c3b48a210f7a1f042c3416d82da0082379c4e70a8504be0b6812f0385) (ReplayFast.packedGroup 6 0x106c21283f5091a19ec38080cd14421ed418d886b0f2a1e9c48e823b18e51236212841b113623141fa8449091a22b440c86370cf21afc30b80cd05f6173c9198a210ed21ed429687df117e1c743d383330f12105473b88f31cf217ac39786f51cde1d6427f928709b916f62ce85bc918b119c2358b8a917f185c35f852d0b0a1c743cc873b24e9109631b841b019a1c0402e88bf098231fc1f1867b1826185c0e8865508a628843da8715123a1a2c63288eb084a16743339325029624a42de86dd0fd202d401087a7008a172a460d21b2252319245fc63708362e5431b841b0c2e226c45ec65528be31fa380c41b168a106c02e87010cae0fd48af8c1e8e0318dc20d8c9887bf021c1ef81a88aa32bc47868b8088432ab49288a7c8837162402e841b019a14fc2a88ad28837162420d80cd06361c5c33d8a210f6a130429f805d180e185c1f1868b123a23ac5fe884d050244a4586405387de112c029441b8842106c31b8a8f00ba23ec543441b819a19bc210853f098201742c486530d121c0447a88b30d82106c55347798b121b02363c3330ece1de2210c05d019a108431b858909821b1c38bc0c90ac11b1e5b18b6108ce1b1a210c05d0ca619bc2c4868911ea22cc31b80cd0982108438b48bb8d822d4245cc47b214522960648b0a91471b045b048a18c6a1a1a44fcaf30b6a2da244dc4c10199223e2228ae6901f436c15547a3882e39fc54c83eb21cd1e6e149879a8c6f033429fc6790a7d14a605f85288a630d0c31b9390819b195406685310f46203c5d047a38a621e8c066488b985e3c3458d480f8cf611dc56e8617101d21c68b58c1e8f472b7430b880528be1e8a298c5890a61203e402880f0ff9158632985608a6301744388abb17ea185c298868a872b0cf41ca4877819250da438c0cd10e2176c02e88738ca61a9c90c8b6890e3017407080cd100a21be40b8d8c90db3a743c98eb490c3194c8ee8c0b28be2aba422d009170520d622a8834907f477490d8c02899f36e42678eae90771ec40a69346906b113c57548258c2e184c55c4823818e03245844817818e0324588480fa8523ad211dc14b047504d622e813481ff121407f4587900a161a150c70705410b7e21c82de86f711cc1bd47f980ba00ca3e5c0650bd114a629482bb08ea0cb4667845926c10b5622282d4858b11ac9ae41a38666068a066c2c5019a1f2c6288add174211a433787ce8f9b195423487cc8fe7185c1fa87ed88d61ad632a84490d691f3e224865500a91f362248054858b162416247cb8e2a0b123d1d073190d1d7e45986ac8e2f19bc32a868911d23eac38b88eb12521c0483791dd180d1c5e568906f18fd18d63378b968ac31b048ee87410c6a1582380cad10d822aa2378c2ff1c911ba68ee8b088d8f112435fc61707ea515a356c4692759033693080cc8b8b486c59144ab889212aa026c4d100990336066805d2776430416287150b12218c60f93ad11562134494925f168a486c9928c72819b017416287150f2a16244318c511076307c56e8491088a185c45588ad019a21342788ba124be2d148cd81510caa4e140d387a7023e08ea162c05d0aa2311402e82c50aa3154447d831b155d154618d8adc858b326490c8c14855f1544162422d845a1bc401f82aa85530aa4157803d013d16ee73a8e711cf221dc7224259857609621afc35f01361cac81490a886bf026c395835e80bb45ac02e428588e6262a129d4010dd1068695882bb050a094c35b8c9701a64f3c0d045878ec2002a2b4c761013114ae266854485df1ca404c400b88f2002a14dc29b21660bba25cc66f0a2241bc61c435f88160aba12cc25906be12e21cec65528bd0d7e1a8825b06bd05e676f92a902f20e72290c63d2211138e33c909287af162c5ee427d8b3a09e413a809e84f300fc01d85c484eb019c035919284e71624639415f810e34f200bc01700124f840af426b908a09ac139938c84d738dc1358e4c84e309c413e8d4704ea3caa137ce3304de09e41358f2c84df3d8c1378f2683330664682437980de01941574363865a0aec22c91b10fa10c969b893a8857f03b45494183a3e61fb2066c46b2532144202ec0cd00ba060c192874f06c6156415f436383060c9420e867b0e9e033422e82f521c212140058231276642e2192c0cd00ba0c9421a82bf81f204e621b8dc4819b060c066813925de19e451083d7065e0aec22e858706f21aea133c67b02e60daa09cc1390306051430f859d00ba0d8c07c843704ce4d9c38a84e30f2636ba133c67f030604e41b1805d030a138c1338596830b162c64a4139830606141338138830b060c066867f00ba1c5433c86c701f210dc271878d0ef6165c6dd90930c3a061429082bf082a4142290c0f9086e36e2271c0f91b6e10de41f8b96886b19e491942f1828a4dd215fc7c10f7a068422e822306721cac1789351057e09da1d3c7af03410bd615f8eec84c31174986405d8306117402e82610b0e060c02e81390cca15542ce8357059219e41338cef0f9a193c2b28e8d09c6390473582310efe09dc3fc42678cf21d3c332859d08ba1e4c3c6877b04ce20041eb82310f624d6a133c435086e3f6417a413984c2060c07c85550b3a0d5c1648679027233bc7548dc50202363473582e30ae621b209cc74f106a04e430e861f04ce17bc2f587ef0f8a))) (q (q (ReplayFast.packedGroup 6 0x19d432c89c721ee4bc455988af14ea00749928831157214a605f924a89731124401934d0ce2108e83b803287c70ce44c243cd83c643c21cecae313ae2b741ce8ab711f62a8a1cecad3073a2aba15cc80301c612140e986750cc61a6499e90e103ce0ae42d543639ea232aca038362874724a49f5439d88d21964984427b8f8a09ea167c349071d0ade0918f04849712dc53f42119a9a1a446a4412b88223d02091c0c9018e29ca090c189126d044e089800281bb1e9c21140af83a2118439b4083908a3c3202bc6311041015633f80cd00be02ec02a80c102460374643860b0caa1b2c47684f107be23d44598f8d146e206447488d7112e05640ec866d06ae1eec1f189650bba1784a0183a5035218e42cd80570df6020c992812b017e20dc7dc869f015e092a06ec0bb024619fc066805f0182015432a86cb11d223ac47688f51f56213449484f11166048487089052676338c00680dd0422182c3368f8d16720f7c929929b1f822f54609873b0f4e232a108c65518fe2cbc9f78981056e4b0c39d87a7179e232c4394123819a0304091867d03a6115c23c8805274e4b443b291170eb215ba091c0c1225202ec02a867f019a017c1e681890c1619b406086550d9623a44758fab109a0844091840507c6381a108cb2f1716494c96184b90a523022090c60b04220f347c88f8d1715030605d83a30182176c066803300aa02ec09041238c16517c3658b590f9a23b2090c60b07920e72060c0bb00aa033433f805f0caa1b2c476881909e223ac494884d11d2225c305866d10c24b8c62e8a1502b20f8c3dd896525364b0ca2081a9074a500c0908123018201f416790c8879b05640aa8b8a873b31741ce8b80842322f45ca405580aa1954066868480ab015432a80cd042200cc36588eb125202ec46043b58caa4fba1d1c0cd00660e8c336865504650e8e1e48c648423084433e83b500a9057e357815e84230844894805484f711fc40092ff0799084605d80cd04f60e8c32a86cb11d23eac10883c9289a31921d1cc9b0bfa2e8a13dc0bb0d82195436588eb125223a47d58211232a03942f988b884230f245c0415f8eca09ea02ac0bb019a057c01980551672195436588e91f56513457888ed103213c4305866d07ea1f3c23482111635015602a83a30caa03340af80330d9623ac33682330aa2213405d9303182515461a4871308ba1e9202ac655019a02ec0af80330d9623ac4268f0d18ca11241d188ed103213c4305866d07ea0154234821111150e8e32a80cd02be00cc05d86cb11d23eac33683a304662e521d1d44d193108ce30b83a282bf195405d80cd195a1b2c475815f06920fe45a284572321057e2a88655019a02ec65686cb11d621344308f0d109a057c9818c0082bf201488b867d25a21d840f186c506764a5c1ff83b904662f0c8cd939302bd154606680bb195a15441fc834908ae195436588eb23222bc440291e708362c6a2a8c655019a02ec65686cb11d621344748fab0aa2106c8ca888b01ca17ce40283350ed217ca44dc46f0f76328a439c0c5181121861e48b24908b04949cf40cb9822032c59b483f85c2104470345f38d7624ac2f943b7a3c2029c21783b706411fde1218e288f9b13c41ef46cb8cda4b5216cc66d0f99084633e8a210f6a07d43ef940321c2241438e86cb01de05441e083b9042206a472282d9292102ee32980cd01761a1601984258cda182c1d1c68711ea22cc96640bb819a02ec0198425113502ee1d1867d084a1b0424281d3019a02ec40293a725a21d943b091170d0a115c2b782c786320b1c99d919a81770e8c21286c10fee182c33e81d30b1220149d38761222e078c34284571f4e0fe41bd8349261e20a41638f87017616aa342c6530c161624336868511d624a441f47f7874619f496847598cfa121483045c581fa4a9a212c425074603342e245ed88c209022e2c5c508c21fda2e2c67d090a074c87089052766171407e85e501ed03f615e80fd2675171632987f90c161624336868511d624a442682810b8912360ac87bb0bd910961d185db0ca61fe430585890cda1a1447684f111d624a44268281100a0cec3fc860b084a0cdc7d38b0507be2cc2212d21b164d0e8e1d1848d0ca6109436043a3891a1b0406686530c161624336868511d621344748fab108a0a0457781d108c21d6415d8483065e1da439b900519560e8c153863d14411d668948758908b4c548ca846501ca10dc15d832f1be11b060668032891b45ac06680330ca6182c2c4866d0d0a2014437845b11da13c44758929091a1da419a91e70d8221147d3840511460f7c45d48458ca62112360c6530c161624336868511d624a44748fab232a03944958860891b033401985890cda1b04439848c8d83194c30585890cda1a144748fab1e7a1b045fa486f81c221ba45fc08723bd22e679e921b1861226e32984258cda182c34388eb1252109241cd2c5180d1fde242867d04811e96494884d1fc11c4e111845d1e960af423f834903a61fdc118822f03c60844995871323351d66336860b0d0e23ac494883908360f246154569a6561e943b285688e031c442b7452d858222e215bc3f1092103a621c842f071502be15b80e9015d13762b08bee87bf05641ef448d8d822d72212d1dd1829106e2389314819b106c0668adc847722a49d640cd8c2e) (ReplayFast.packedGroup 6 0x185c32a945f18750306202932c8177005406080bb00aa2a24258912914e9030600a82230c0a2094060859100661994264859d0c7e49241ec87af01e61252131cbef26062c62111cc4516ea04d632a8ee28183173c45e4015826a00540608c310c6e311205dcab70176310a060c015018230c455d867f0bb6015422b867d25a21d944029117090a074c111805f0ade098c3a786c5066e0fe482987c70f42182c02a867f0caa1b2c47588ed09e2128c58b83df15f5098e33e92d10ec2201426f82c6844720142ed805d05b9030600a813518890056060916b002a04d463340c18182005409a8c67100a478c00a80c104c604d463387f50cfa20141118b2684c7030400a81350bb624145fe921902d20e1463242278f261e3c1374225818e031460042238752395423b8015267a2f146c68243018a2fea060c0151592088c3fc80c1044e116402e8805239e0cec88b87b50449089e32a86ca844b0f3c02a874f0c1619fc47688190fc21c743ce85910c5a182c7a740c18446005409a80c10ff2182c02a8b2324da241447588ed02a224a427888bf177e0bd43a78339090a19f49d9890521c201743ac933d254e4f8411282f3267610b411381e31f821e9c2b440c185f23e8c0604223802a2b241318055002a088c5938c0324be2134475861510ae31b217cc5db1585098e00a81350bb6319a111cac90cfe017c336860b164e494c6014163a77651c207ec58b18d903ae0fa81632655005600a916b026a03f469f8033002a117433e8485122a098c9458609090a19f411181911676195c336868711d621344748897147a32045eb87bb0e060be41a280eb0005088e0a284090672088c506826125ea1c241d3401581fa005431bc4852425098e0e9834907fa05c478d8d2b258e466c05b826304ae03da00ac13501fa19f424290e1267a4a9c07280b90c6e00542c2871520ea061200ac015182918de33e8485122a2cea2bfc665109a24a43a192c31f824a6c08f80bf0f4e1cec2bf85d38c96174a1bdc22b285d08f6961929b017e08f207ec37b01f9174e33285d30b95128e426866508aa0074294862c86f719f48708485254e02e448281d30eb20dec99d836d0c6d0b7688b80e30ec209dc3a5871108ae19f424281d30bc6128c41482dc89bf038c0e9837b09be1d6c41482648bc719941b6859d0f62134c9c091270b950bf62c885e285bb0db43de82770a9e16c43d882dd01b503f609a867d090a4a9c87080b90cfa24140e98ad306d201548948b3b06da00cc07e866d24a6305217cc89711120f844d482fd05f1232e56e91dd155d14a63328ccb09924dec32585290b952326494884d08aa4b0c3a187eb017e047c39d9162918f162c92848c18c12223245ec6170c122af2132c88b222e4cac3b2876f0b621ebc13245c58c2e182454045678c0a0b941a345518cda2b8215ec17b1c4105e615e80bc826b04d40bc8c30826b05e42b387f90cda1824242867d0aa2245422488f711ea22cc87b9475026a32fc02a45518ace1fe4304866d08ba017422488f711d623d449488b3130243dca3a87a70b8a15448c08b168aa324a44c087a7076a1cec42686550aa23e4c7ba8bb7023e02fc4654567a2522c742b3865517ea497c7ce884d10c623ac26288b88acf2c7432a8bf522be0fd455d4135952e04d455a41798ace05e42348655117a514c69f8032917b1954a298033019a2b2443486150f4e18fc63648b9a8a600ca44ec609006517160e985c4912300e486a4867a77643021c4c59d0c3e05cc1c4886721f105e62348179095722743fc41799122121c2348449091e22c4453865528a600cc0b9867b10d21e9c0a2859d0c3e44141c485c9228a219c70a90ab02f20cfc97a9087079e2ecc2558be2912344a4448489d8cda1954224889c912311a4448867f1172017c33688bb8f9e29fa45cc1d3019a19ec24290e1254e02e41b648a38cfe0d1c3168eb49123224445187f88b8b121433e85c51209228e33684470cae11a444ec6091ff12246223865708d2123c7cf88ab115a21342788f75120a0544557831b0c2e0fd4915488d8cae333230ac6152641222e3e187bf01e616c23f3c343089622ac3f3889127a521ae23d8769205a10f4190423b8cba08ec419920722ad150633285408fcf22a4455889d12521f9a430c3ed1b95211671991f7219516c62be906309a616c23b5c009000a063a188c3110ed5210e231843e904335746ad85031aa51f7602484d88d831b045b647cd8f5a21aa3d2cb6d0d822e1a39bc005029d069e0b6924482670d3c09991b680af04940d3805701051c4e5e4834317a1015e02b88428d8308645ad469f8afa15fc26a854f00411a6644690dc8d0b19c465945ab87d216aa31cc1bf0bde07222fec21917a117ce23e8ade8bc34bec10945d58262050401045ab87e62f222cdc7e30baa1f722adc2bf157514a608f912a897311542298a72845f08bc01042b993ae0ae21dbc3f309150ade23988050ed20edc95e4013802645ac15b43e3901229a215bc01315c60adc56e439d9012363215bd1fb10120ada009cae313ae004a125c65f0b8d004e56e801315a5007622a8fd280272b8c1ce83e30972004c5448a97057243dc53a855b1155004e1f184b91006092c32c846900263d94457883105722a145458675003a4c942948a90897311ac25c8a971006)) (q (ReplayFast.packedGroup 6 0x1b9a10ac2150bd6152a06dc4830fde1ef406d421f9c2a16e41c64211a44e23aa0cccd4d04221a4428484ba832b411c489418b8a023df2056c1fb03fe43540564123815a011429040db887a1b82011c195033100361ab80771466008c336835700ee036c02a800d065e1e4c3ab91290315003606d802303a60d5c03b800d062e44a402a87570cda038421081231aed062e0708421024635fa006c0db0046173c1ab807703160c7c22f90e1120a03bc671800d12ee07920c5c67f043e0d5c03b80db00aa008c33685cf0902074c17d87570cfa1da451081f521c2241445a937f25f6338c2f28753218210840918d7f1b0e35f46c2818b0f1a165c37f891b04d2360c27989110d92240208cc0690139036e1ab807704561e4c3c7877d0f124c4433e80db057a0994110825d008a010c9a740db8cfe0d5c03b822b066a19f43c4877d0f1e0ccc20e80230b9e105408c90e1120a03bc1878ce326de036c6d3937b068e18b41eb886c8233120422f8f3f1dd20b7c1a5820706d60464194422b86ae01dc11582bd0cfa28843e1890504ba0f041dc883b10d508ae332835700ee107401185cf090219fc10f867d1442438448288b513ce338c0c580ef001a192c2e990530e1209541159367013e0aa41be82aa84571e9c33685cf0cfe18143168591263e1cec47b87e511d5062e999842f0315088e21c837b0879087e1ab93a700ed00d61388e1d0069062e20a834b0315083618e91f90df9058612a8fb080eb01d407540bd858202f2011c35700ee00cc066817d004618140a6402386ae01dc066817d0cf612047da80ef03fe22d401180090aaa0bec1ab876914421f043de85ef0bee03cc7568eaf1d224c440b086ff04ee246c26b8235121e3a1471a902110ca3bc410f84f306ba09a405241618da61b54742905b1c6905362ce824680ef05340ac807682274b140b08fab11d2456ca2986310d02226a03bc14d08f2044c013804b002a201406080f926d201dc2888fab03c723a40ab414b88ae0a12089c027029a012c00a8113029605661fc847320f5052e8b588050296195436588eb0b9e062402a867f1c26228c0ac85910afe2bb20a5c0c1100a173c0c480550c1619fc0a586550d962da4475845312521fa43f587a70e76174c665862d014a25ca0a6c04b004e0534336860908d226f20a6cad3004e012c00a82d9172e044e32a841a8187494c5774027804e00ca03cc59d26ea45141b88c1a804f009c9c78027002a03e402e80cd0cfe11e440284af0cf21ff4892858701821be403c4077950a0afc03b8a8c80f3115c2ce86650f62134c1ec863f204a17ac36c80a5029a01e494885e30949030622b80c0804f009c019402d80ba3e745b34027804e00b400d804a805b044c32a80270096078c061802d0095077659d85b51829030e0618b3882531154337928505ae1a1c80c8058818719bc02e85d9182500b62c486a6804f005408981e3004e1fe444f40278226033400a804b03ba078c32a8469032226c457884c517160f748ab80270ff22d9a013c44928ea22ac4268743005a11a41ee836f0f5220cc36888a9112e22240e582b504761cf406183450252091441b8301004e1a343dc83a483c702ac06641dd802a044c5ca804b00ba503a089c0330096077408981e308e2195410686050b3a19940a294190b8d0836238866f1379078e238866f0ff2167433291290caa083430288bb03c61ab400e88aa841b11c4337868711ea1d7c0f1c7cf155d044e0ee804b22521fe432a811303220bc40f186131929078e32a84710cde4a1434382d711d62cec51e884d08aa0162089c3690cf211c4337868705ae23a40a88ad3182a2224a2f82b5022632020eec04b002a00cc0ee912900ba2bcc32b8f9f16d1077632a81dd03c62bbc2ce861f10ae199400e8b9311d6184c45041e39b520776547912915de215c5c9805d16c64c0c80c861482b73fe4446888e8197032c6494113869209ea02fc01d0c264232025cc310007000c8b5801500be000c5ba866f080e115c32a919700962c2422a81130c12184c0198bf105e22fcc2c4924f257d044e22a81450cde195434388e911d63eac426892923224afc3f4834917e61e9c13786652795012e5ba866f0226056c3028609006616740a2840708ae494404985850f4e460497a85c9228a1bbc0258e1509b20cf41af415b8cde494a089d1971639000e00a805f16ea044c0ad86050c12184c055805f0caa19bc224846b041a3eac7c881f7028a05440c887f90066070c956840905ea0cfc00180e1104635da0adc4490cde11ac1068fab1f2205440fb8655039a017c0c886870d6a23ac1e783dd07e62134494820b00b226041da87a70e7602ac58b8afb028a4bd41a4847f2392098411583c7085e1ba40f18eed1635044e02f81130c12184c1118c4105e2310c0ad8b190b6a1fe45f7415ba64a1fe405f858909b9044e00a805f16ea19bc32a868711d223ac7d5884d125202ac58c8fc10f4e098c22e918105b9016602c811303b9000e02c8449163630e4500947502b622ac426800285eb16740a282f1228a30dc3d3873485bb1fe49628b17096230d2163c5d5039109be337925317ee4b145f642238c12311a02fc05f186102ee264937b279a467202fc01501762aec5ba891911da13c430b867f04463e9c257833d00be055445f8bba8447) (q (ReplayFast.packedGroup 6 0x12b42c28715030a0b9459d41b588920b12061c02b0186003400484070062184c0da8b6315de2e4c2da82f1172906d60158605001a00c400483cf028a030c2ce8141892222ac49489810f4e4514048c89f174100ae89480c3001a00241fe8031028a187c2ce8d17038205dc24186790ed20a14510802b01c21f046c08091020a21b2088c5890ac1030e0068009080e0ff41e78031113a00cc33681112252030c0a086550d0e23a47d592c51659050633687ec8187195434388f5116643dc0618b62826301148de409181221b82088c6550066088434388e911ea3eac459849117964b145aa4091a2960c8a039c58917c500d61a4817502c21752004d3bd036a003408881c9027a050409881c7090600c41138009086a05b43c781d7058209c447940098066063c039809100121e3c01a40918caa514c10f87a70121089e3b481310906089c2ea818f058219e437083210e322882113c06d253906d600681110392120c1a48175098a175401981d7058209c40da821f91e618243c78eb4836b044400684c50066182472f416183ae14b2088c031001a05840d8938f048a04440da82270c56087ca41825b0dc61e3c83892bc844f48046d494430dba063a0dac1110062120c006816103620914110938f02a218141a482270c56087c90787b30caa1a1c4748fab036a43bc6d390411442191431e86490b960e0418442278ed21b8c3c787852466198432382c2822300340b081b1048a4e3c3b4848300620444113876b0c56087ca41825b0dc638743968d430e1d096e00487b30caa2f345e983dd05ad091633c86391441089e22f920111f210e46554009a1de369c039818f224600247124111801a05840d884830c0a00c4315821f02221b8c83884c70e5904461a48483001a13149078221271e05443d986550d0e23a47d581b521de369c65b825b208228841a686450c7a172c1c086ed0221087e2db821e836b2d5c7c88bd282c300340a281be812323d445988eb125251440d14031a1c209ec0068031009a334433e8481281203bc2ea809102e6099c122803f09da3ff2048c031001a03bc0268091012a09ba048c12d006600c4668800d01de1754072827b009a19f4240940900f6058497d820d1e220e346a187a70f3e1f1c0b3892d248e038c1038091105200e401f91a10caa06d43ca8226836b0afc1eb86070fb105863fa800c809b06d44824031801a02ac870800d05521024096827b02c209dc24080ef01e216342ea892d040e00c416e82630b3a0384026849685bb0f3c33e92fb03ea0b64384907120a61a4a16cc03305b2151c33f865507ae0b5c30381991ab613542cb403186fa00c216cc6091a510b5e5e98bb122be2c0a154c00d02c20aa487042c786661aea15fcbcd0e6a2f4a154c0ef01e20b1a13bc34902e20ff40ba919b039203bc2ea4161801a02ac00687f504f619f4240800d036e09dc1c4821d22ea1e7c3e3870902c109de13d800d21c203c407785d501ca19f424081b70c0a083413b838d0f3e187c3e38709125a16dc3158d25040e3cbc1eb80bf249909de13d800d21c203c407785d50cfa12040db82bf04ee1c24885905301d24cca13bc12d057e00cc336800d21c203c40758e1526be19f424081b70c0a28cc31582770f261e242be82bd11ea22cc15483d70e162f345818f2117a509de00690e1041a04b413d87b501e203bc2ea867d090206dc30293331a5e03a432a87a70d0e23ac47688f5109a20644598276857f187c00642a98552032a15ec7950d150aa669a870b07e61c52065c8f5116623ac42690f7019509ee33e8a2084ef068c3ef925f15fe0f74580427187060dca133ce1f04cd09be496820f0042023c93c4263925a187c0a68266848b189404b81c4846b16242af9253183d08ae2c4855f1f3a307a0d1cbaf175a3c8457c412d801a03ee22b8407148501660638872801b0d5c03b805913f203ec02c805d0ff204b422e835700ee0aec006818909060cbc3b491b90ab21aec6678757200a1d1c0ca81a3062a3bfc38c87870002082e70585d71d1d03ee006805906ae03ec03b412d80b200341ab807700aa03ee3a7855880b3016402a812d00b2015432a80fa825b18240668ae081f703342a8868711d624a4465405980b244a407d83470b22159c2e240fb80b218141ab80770b3a0f643b4867901f61ef43e08277087a3bb202cc26f0cde19fc122812d2252195434388eb06ae01dc3b4822b098201642358aa904c629ea02cc4b90cde1a1c47a88b311d621340e682d7250a082c0728059247a29ec1db8a70845719bc12291290caa1a1c47a88b311d621344748fab06ae01dc11a8271258a09ec08f82850456258c09442858ed2199433c80fb0f7a1f04079931104ee1ec4269902484f712e43a1947514f509c64a8812914f109be122800d1525099697d9070848b185c122866f0fe644a4122891911d61954a2f866f025a0d5c03b867f165a130459d8c1504c724a422987eb0e7651443d3884d0afe14a42c2862d048f21b472f4245a2520034096865506ae01dc12282470466098611084c11719091e1fa84490caa00341ab807708ce51d406c87cf0d7e49d445587a70cd608842c2873b109a1da407d931115e609dc26989b2848b003411dcb6315de18d4929412d86ae04b403b423588d611bc566422ba58a517c54042218cda) (ReplayFast.packedGroup 6 0x4e5499e864f221e167c2d3919d25a61e1c14440ada74e028633e8485019602b405090e0819748e41d8933c815b00cc0018463015a032c06d83c9002903a6408911681b7161433284850cfa048c13d40cb8c5602ce1e480fc815b24140018463015a032c059848503a605c40b480fb21c102ce242867d222e4cac3bd87610ede02cc48240cb815a000c23184850cfa181487081b70d164f849dd88f521aa22cc0748665090a074c88b932b09b61dec3b2876f0eea0c642d8869f219610fc1a88379145e3ccc0d140ad8006118c242867d015a09ec0fa80cb233603bc078814301b61b7c3cf843121a649cc37292fb0406006408e92a121aa07241e7915505b102b600180330cda181487080ef01e209ec0a1868b015a23a2091c0cb233603bc078814301b610c437294951f1102ce33281d302e205bc0b480ab0d3e1f24059411d851240ca074c0e9120903ee9bf94011a6103a624281d3077a4bf206dc6650b8e17242d084d506d5032e0e9817102de0ef497d843f21a60b040a183b3041d02b646b89050f6a19940a88171041e177497d84d50b32434c2e540ab8cca193c2a785408143028430f859d0cf605cc2fd8665092e01c407b84c90b224c9a050c61f0b3a19ec0b985fb090241e424b807101de028203cc65500f1006631580188143050c9b340798cda293a01ec3e922bd00b61e48032804f10f439c400983fe048c0564003807a01e41ab8009002a00b432a80270006514c47588f5109a22cc356803126062bba03cc357001200540168655004e19b4001860928a623ac49480790f4e02845b1846902b502860168357001200540139453000623a444b800d028a115c2038a2707162d841a087bb0e0603045a8403d81560032018d38f001900b61ab86550012009c01685cf113900b61ab80092822000a004c0a1001a00c4004802d007a04d4579403d8196036c01e80330cda00b40068009081202840a280310c120ccc07d93250caa1824222866d0d0e23ac49484830ed232ac67880e881f72bb432a846702b5032e06d803d006619b40168009014200340188ae70caa112409a8609281a17045b0403d823a003401880a101b600b4004803d0196051414280fa81972b9ca068b610caa1d44485402d805a00cc065866d14ad032e004833301b600b4019866d001a00c47c78657081202840a28b650c12514c2c588f528ba120c3b488b30f4e3c8407491e916c100b600680090062036c0ec8f8f0cae102405081450c3e167401e81290b6a032c0164129a81a2d943098e728197032c8a241118c6a04f207dcaf10056044206dc00d014200c407d8b96814304a40198157014211ac06d800d028a002422f84090cde23a47d581f701ca1b1c0a082c68143036c0948033001a05140049325232e0ccc20480310c1202843d384830ed203a4655412981b60476992800d00120ccc204861f2482047402280df218204a206dc00901b604b47d5814703c600ca0a3c655001a002406d812d1f5623a4235866f028a1a24142822a825b00342358333081219bc0a28f9103ee05440728e21037e0254047802102530b0435d40db828e036c337812d0caa04a4343414780120ccc337800d11d23eac0a38033258a05dc0968609165905de20481b4828f23a47d58009001a19bc70f861f081205140e18fbf02a205dc04a81f30042039416082c681b7195406d88b90caa19bc06d8689001a051414280fb0e29036e0048333001a102433788e91f56051c06d81b5869211ec12891fd02ea0f0c114802102a20b049dc81f281b703ec06d414791d621340068145050a03ec58682811825050611187af01d104f63bc8b94826b102422f834923fa05840ba81470041047670f813d08be3cfc33481ed019e12a40b6808f038900f623d803c81b720e460b40bd8cf2288421a8769263e1e6439380da807b09442d94009a25200340a280090c0a00f405e811d0cde04a420393a10f4e1824019800d0caa1de4a2880931262229c344858b16820bc45a241298cde181459d81dd24a232642c282e50309047605e800d028a0024302803d00622e5c20393a101971e9c061c09315e502f60068009007a30542038605001a05149d087a70c12184c0198b1118363f0442b8931183e214c1404009a2520022050c66f0caa1a1c475892928a23052004c0310012003401e80fb001a051403d8655047619bc34388eb11de24a446780a108a61de492994510fd62ce458087a70e764cbc9508b37010a1c7c2c5851e814319bc34388eb125221341ab800d03222784586812905023f042378c130f4e2cb41fe88c880f33f04a288ae6807b44a401e860508920034050846b091e22ac49486090066051432a8449124612c4a3b858b00f22d12050c03d0c0a121c018800d113a05142ce92ad16a60502016caf1118a00b201ec135017a00cc2438009001a00f433580c30c3e167413a866505e209e405040c38062002403d800d01c200ac6c087d30c4a162ca0980cb057902f63368135007b121c00480310caa1a1c47588f5125222cc24883cf16a60ed44c0873b0f4e00f411a88c915e500f6006834902ea01ec01887d3276e02fc072802b017a17541c6803d1c2a0084144811c805721dc7698b66801344a40158605001a00241fe8407079e030c3378145038205440da800d028a07040a886551902))))) (q (q (q (ReplayFast.packedGroup 6 0xa67d18469003600a45c040c3803e00c4633403588ba0ff40b0803506920a540ba822e81270c6c545402d819a017400b401f805a195406180450c2e0f242c1921b0f6a24c4453868b0d0e19ac00f827b0066024c09a926110c5024e0e8803106da107c0498184803f19540168617243624c445386870f5a007c0188b97026a177c234826116e9030e01686550062185c8e3858324361ed449888a70d0e19ac59d813508ca11a44008769163900b6061805d005905de15d84830ed20a3a0a1c0ef2446050c10380d703bd03a6074881c82bb039436140c3a43624cc45993e7002e00c456940938a9e060203cc2bb065a0d8a018d16b00f2116c40291e102ee01e4402803105b6024c02580c3240a1d545c1815d1805030e56480330caa106c5c1409382ee01e4402803105b611e401686790ffa1ed42c18abb2436249c7d58511152501e64028079018628cc00a91170f6a024c2c18a7e812728cc00a91170f6a0f243fc80930b060052049c0150f5a024c55740c394d2005a03cc079100a0cd473540798186012c40280f922d6371407680788187201407c81771b8a45ac2ad8179238e1eb40618ae682f319bc07692e3163905de8b5801682d7054c150415fa1d640ac0f6406183a611849d9813b00c2094a0aec51101da11c434c40ab80ce061a02cc0590155056e197900482af43ac81581e6828f0d0c15a821907a621fa0a0c929076904f632a86092485017e02f8015151504d63b193c08267110c8e840b7843202da01ac3fd006904b6106921082531d2c17e4123866a0ada068c66f0d09021635c815e80ef012c619405f86ae01da02ac0d102f101160c88054807b11840d0401d83aa169200bc045007a005c8cb801d00be02145b4866f024604462c4924f05010216022801d183d017e32b8653161d007600e803300be048c022885718350076042866f0246195c332801d00be01140018128803b1b34264862b0b0a1a24475884d12520072042c05f0246005c0228b650b221b3202fc1230cae199400b8045010a00cc2ce861f16d219bc02f4085824605744758929109a23a47d586070cae00f400b8045000604cc962845525861d0c3f587e9017e047c39d87a7010a134c4029009000604440968bfa82670f245af412987922ffa091c045007a465c58840458252011432b81230cde000c92f925126fa09ca022c1230cde00f48cb86550252157c42080448253114c32a81290c5600f48cb80190b2212743a587451262229c402800b1171007611e801c8253000c094813324be21544998fe718d904ce09181290cde231a096d3110cc104a601e919716821954091866f007a465c001812911d624a48048b268253162c3444123807a465c00b81230f5a030a091c01700f1044e30f81c88223504402540fb87da505a06dc669231502ae4528b2e808719bc1088686807b005c001803d008602ac6098b6317fa194c3378589108102ae01e80430156036c3378043007a000c6328655243624c438a941c81b7010c01e8017022102b61f6821923d502ae38a871680e7112c10c80aa8087044c06d866f0ca601cc02180fa80e702b40394113815a00f460f40fb8b121a22039c003180500f601e800300e602ce33c81d10c3e242c920836d09aa10c42a781a680e700cc05983c900e502de1f68282816700f405680db01660b9c4e580b6816711ac00188f5116602ca06dc0ad002e2da205bc00304362ffa059d3c1180502b601e80ad08d6252c45888a70caa21a43d3890b117102b632a8003002e06b45c140ab87a64f4a050cc690226316a048c62b038d01360b58132807b005c01e804d0e2a18d459d86570d1223ac426923f00e61944609404d807a005c02684b101210136001804d168a2c9c2218922807b005c01e86351676305492885850d9a0612039c00318cd00f603984b100e6195c00b8079007a2da203cc003170501ce0018849009b005c579404580062c9a021c46b0ee5005e0508017232e4ba4019866d0156005c02192e9008a0052021d3a7002f121433e804d128e013402184850cfa074c001807321c205cc52d859d0bf6005c20f8071280203dc05b884280e71fd400180a1006601e4231804d21c24f8405985850086121433e81d3251603ec88b932b09b61d943ba891322de152486d9409013606ec03940798006118c026804321c24f849dd87f5090a19f40e9928b01f6445c99584db0ef61dd418c843f06aa1acc11f8f6128120aac207404d9a7e013433e8a2121c203c407781430086000c0198079016502ae3048234809b34fc33e8a2121c203c407781430006010c026807980f203c407580ef02860724055870d0a921344395820f004204cc20740ab946619f451087930f1a151c1078021244604cc1a98439248e1f1a03cc7f5043a4bec01f90d30b91013633f80a10b2e00cc02186091d39010e050862b0f2a010c00a861f008b01e401940438c3e00cc336867d090a06dc31590e1009a181405081d3000609ec07780f10f6a02ac91c86671f7a241410e8f9500864bec0a880450aa6434c10983130e121c642cc82ad1a4a17745ed8655203502ae050800308c6038433f827b0c56165c870804d090a074c48283bd087e0c2c69d40a1814224140b4867d090a4ecc0e980ad0156167c40292d2815b02844828665090a19f40e981b1015a) (ReplayFast.packedGroup 6 0x1340f18671015e023c04a802103c601140e4844d006a050c90a865d10b2213495f923f03ba06ec07c805484470114111423587d201140e8423387ea0fbc02281c880030004389422f80021b02009c001002508ae00082ca84530004572422780022bda111c00106ed08860008a94843f0004558421b80022fe210bc00116f108460008abe841f000452e420d800230fa105c001166908160008c628407000464141f780022e920f9c001172107a60008b8683c700045cc41df80022b520eec0011939075e0008c0483ab000463b41d180022b2a0e4c00118d5071e0008ace838b000454141c380022b6a0e0c001181d06fe0008b6c837b000461141bb800230620dcc001154106d60008bea836700045e441b180022ef20d6c0011769069e0008b5a834700045e841a180022f620cbc0011679063e0008b48830f0004595418580022c1a0bcc00117c905de0008be082eb00045a6416d80022fa20b4c00118a505860008b1e82a3000462b4143800231220a0c00115c504fe0008ca8827b0004638413b8002313a09ac001183904c61ed815308d603b4182412f8e9a4f92089c6750cbe1a8a088c80320e503f63e0876c81f7188433983aa81bf19dc822926f04d902d633192f28087000c019925b00864962059c003006602cc05a80df036606f40dc8667121616740f49239248209e421686eb0862136490b83c50bfd037e05a8003006604fc48592390c3e490409892dd03824694067816c816b40ec001803303a219e4485923924820b9c26885ad016a037a074c0011832327490c8c488167000c019867901d203ec333859d0c3e02ca07dc003006607443128097025e1b5c4859239248202d42d640e9800600cc09f8112816709e405987f0819b000460c937718d5032e00087a4818700049f840af800216ac63583ed17b100be0009399170e13bc5d240038002000c914802e800700a44eb8002814319644e340038002000c63d4093800231ea001c029059a000a02ec0011751000e00080150052000c1bb805d07621934291805f00c21eb4227848b01422c52030c001191d01763d68001002a000c1bb802900ba024c000890504f605443da80af00c20c1c64540af8002113c6078c2311a619648d988988127000422785230126018458a848b1916028631987e6812700046078b6d0f764fca02ec00100060ddc00a8029032e118422780af068205dc35b8cf3042e1cec1b390072115000e3d680290006005401a83e90762193402f800101262d6c02e82e7173d024e000844f0ce2252c16288ad1032166c5f4871f05ce32a202fc001184d000e3d680150006017c1f48061011b000465740618e82032416a91dc80bf00042278c2307d2196429e87e880bb183405b80fb10fa2482025c44f0cb21d0486f8427030500d63b484830666094420182e9205a0c843e182c1040610f2001c0290ed2118415d8197015e1474197800302ee0d3c8dc8135000e46bc35b4029824e00a401a804500ed00d602590e1120a00d46d492010736219a01ac0010096121433e80290fea00d46029219019631da025c029232e0004017800118d600042248205170d0116000802e808710ac9b54035920a05a40b784850cfa118409d80610e36034c07440298d7a00a2018c4f3011900b60e6844f068610a49a94029824e00045d480290ce20004227934d18ad00a609391970029005e0008016803f00040768c56803711a494c8f3c802f17f4607401580023282006c0871a4d000e197847b04b2056a000c01f002e000c22e805d0002180c00a4001802e000c018800d0ff219b402e845d0036120c3b491610ab24bbc15d832f02b600d43a78747237240d466790d72046063c07283150e321e1c32a85d100021a1c4748fab04161c1498d87148037007c025801b08d2005c25580028037005c01880030caa007c02587f928a623a47d58511172d005e0188017003e006c00a802d006613041708029018619545648c5f01b20c6c3d3863f01f900b632a80c30cda08cc00f8017159100a632a80170186007c00d8015008a00b4563803311f619b455281110c06118453b40178186007c00d80150ed2005c02e82bb065e40d43018655237210b422080430e9e005c3fc80150caa514c475892900522602021c0170ff219b400a819728a623d44599475008631740888b208087005c3fc945311ea22cc3368015032e0cac87b8bc302222bf2014c7a70285006e00f80310086006c06180291516017c01984c105c2104430b8e730126187407e405f803e00a432a80431516109406140298186010c00f866f08d61f3c564401b803e00c402580c3003643cc4f788a91f5614445c1401b803e012c061846900861fe433680290caa006c41a897f00bd010e00f80170ff219b406684830ed20aec19790352372039402180a10caa04f457584490222514c5c088eb11ea199494b88b31956501c82694750b0214745bd40a18086033400b87f90cda11840bb8cf30e7619543048687028223aa021c0cd002e0cbc3b4903501ca0aec8dc87f90cda017400f80310caa2df4050860928a6147494288eb083224a43f587e90e761e9c02681351646044494b8fff008631941758cd2826b11840698fee8053007c01440cd803e012c00b87f9018611a433680cd0036230457540cd803e012c00b87f90186)) (q (ReplayFast.packedGroup 6 0x2bc4eb93a7044502be72b803b807613cc8708391015e19ec07e403b86660cd406e8415016e13cc052803b0b261e4c0d88d46815f0ccc19a80dd082a02dc27980a521c203c48258829221602ba01dc0af0f1e351c01d8f6681bb275c06e40af815e2a7206ec3b121c20ccc19a832f01e2120492c822309e6412c33e8e0f1052442c09380af153a1cc44488b42815f02bc06e8f5a824f50240db813a816f02dc1fb83f307c22b3205bc0b715350406081810119f504860e383d103a1036e00981d50c221eb41cb827a81071514041804c80b70ad43d68611091a1f8c3ef86f70f6a1edc34e932b10ea1d5418190dd00b60932029c27f273a220443c404b82b20e540258123042d012e0df81e9034e032c225847308b604849ce8883112620142528f1d079e08843d6804b00a6036c0fb4121817e4054129411d80ca36c206ec5190a023d7202ac619009b01540268c94815b4a8c9ee405581ba04f402a8135024e2d0407a811d18d9015605680dd00aa04745628127168204d496180bf26062aac9358807015a004c4eb85930d8a156c49e888b079e00cc0fc8c84823b04740a5880701b9047606e8807190a01540569077024200ca02ac0dd015a2a4409a8127168203d45bf8743023e49ac7a6871108f2115c96180bf08aa4afc0628b9b16ca01541a483f903161efc9878f8316ae02941fb8087197101569358f4d0e22201c33a80ad1522197c08e87af0f7a1e8408981890b96171c1ac80a500aa339a08ec0ad0cbe44343a48fb30c36053413e87d1023a09dc07c8cba826b0374403813f0386037409a8b7f1e9a11e433a865f02ee1a8a0e1c1c3026a212c7d58c6d194e4b140a58c84838741dc06e41778efe129a09fc0dd027b0d847a688070226049c1f18ca5102e520209ac8551266049c7f38b4081bb011405681c3024e2d048e3813c815b02b44028a1b183502b606e8335067a02b44028177026a4b9c09f4135824e2d04062813507da086440280ad01ba05dc1ab833d0592049c9fa840124d647c497d80e1047235ca09fc12716822ee45ab8bdf018a11c4076867110361614904413581ba0cd419e80ad100a04d40bb813f244a2f020bbc2c9024e19cc31192d9046504fe0569225024e2d042288c2d16fe31bc0628f3d08e20ad4076885910ba220441891d6826b02b440292e681bb02b4801840718da02b48018401080e102c164880501ba41dc33a926b08f2275c95792fb20e2501206ec401190a102c056880525ce41dc5ab8cd917bd02b6402812716820374022822b018a4c0c428884f110a224c0ed80ad23c605da093c04d192a47ec09f40dda2d604d2050c3bf1cad013609f91f1027e0a545a0804d05722e72026c13f052a2d040938013009a4754019404d802602841fa813f100641cc642815301ba0132050c013051e04fc4018285189602846164295851e329425b8c4c851f275c09f408f902e2c92011cd410046023a144c6470d410a1e14383f107d60722143c1a107ce06ca119c0e104663632142d07302623212141d47d09b109de37580a30b5a153426c42758ea61e5a139c4850cfa1da495342318e9a08c43d8912e84e305b4049821900bd01b6482806d21c1065e0cb81c9088e061a0cbc443089a065a137c1d5019a075a136c01f00b9099e070818f1af1098e0708d77031f205c0c781bc84c30bec12f938884b706fc2ed8b1084b307a42ed818684a7063c06485db03ed09160c881d9024a12d204bc0970439050e68681431bd1060e09280c51bd242846bb416b808a19440e44161808a02ca09dc13b02d605840c18d54847f1e6c190423d83ae47740ea423b84760fbc1f681b8847706cc1fb81d0846b07a40d383eb0441033601080b3019a072411a8186819b1eb40598021019a08d40c28219009508d632d915e819b02cc0cb865b019a08d444340cd85920334169423590a648fa0c7c0c9018a063a119c2c9102e031459f42118672436a024c537142e01247d9420d8e4a0bba102c3db07ce08120d8c08b0361076e3d6813c836302240dc419d830a031c0bc418b87f6204a0c1c16b09fe357a0b5c13b02c2145427e8d5682c3146428b818a827720846ad851b0a0a3dea05bc3f5101502d622e82ce815f1404805408381061c2c49d8a1e81071c2c041850d09ea355a041cd4f0a023dba02bc0570c5e020a026c449287a0b1402688aa80ef117c7db80b521c20a1c482403b8a0214347af90ab1eb1006619a8018806b06142ed81a6803300648cb80190bb6085c19d821b015e116c19e81b10422021c0228077192208641f58d731c5a34242f480a5007637e46e6806b09e63804714816b1c61006619d821b067a06c40b08451018a0064108804500ee04940ed884f112600d200cc0450676086c0b080c5067a06c403b821907da4fd42008019041901ce78e8401085a17ca00cc34307da086c10c816108a219743d680730306012c44a873b02d221ec00c80b70275064e4b4928321dd050e866930a815f02fc064901502d1025641180c51635023e6a08d07033a379202accc7196a064c664404d8c5e46ca01dc03b007251ea01ac7ad00a500861198021046a077a010c04500420fa4049402184461fd41118a5b0446011405981e3032e02bc64f8671004200d40a1921510b2213498192c3037602fc07c880c8043088c02280b3032e) (ReplayFast.packedGroup 6 0x1bd4364891b20ae056a027c0891a45000e001803280970f343b08e82806f1da407c40359f7223f40ad402d9206056a00cc65f0c5205ca00bcd0f1ce6066c70340119a12040c6d5400d805247c4000c33d066a0cec014809706ae01fc0068011006e005c200800101f209b4430401180fe003404b835700520cec19a833d00e6465c0088017a74a375411b87930b224eec045826d1a05004619e833b0052006404b800d0002004403f833506ae005c99b825f00de512c8c388450f2616440458d2c802f00b43d68016805b1fdc0e04017889e005c0db820a802f11b40a34011a32e089a000c00d012e113c1ab801906760cf400881ad056a00d411781cd08e203b4025849f0802005c000802d1056217c0da404b867a0034008833b035a025c01a822f003203b423882b5066a465c0d681850cba031416890c2806b006419e833b002206b415a800d012e113c01481ef006e00d400b81cb0cba0314841884b124e07841b29450806f11dc2ed833b066a0cf40294011812e086419d805e801b00a40088669235a0cec008809700520cf408f800d0372087c10c8019089e405405f939d11061eb4901400d823e0cec008845b012e0d5c0148669067a057c2ed8019066a052409b80bb0b2208ec01b804b001a11c402783ad0065013e264861d0a8603e427384a9015d00360d380cb0019012e08f8011029204dc05d8037067a025c1ab802904760cec22d866902be176c19a939b0096032c1368dca80970cf400885cd023e052409b80bb006e025c1ab823b003203b408e4037867a025c1ab8011005208ec264833b08b619a40af85db0032104ca3382f70096013c23880ed036201ec3e58dcd00d606946d98dab1b5a36d40aa86db006e056438388b7118605320d8c4c90b220eb4019861d0de502ee19e818d014a0cec008845b012e0d5c014866902be176c00c8335047602ec209804b01da041607c8cfc8177349c11780ed01f23402008c805002201fe19e816c802301fc04b835706760cf410c821f010e02ec00885cd1a4502ee19d8b11012e087c04381251a0a025c19d8b11043e03d442a89330052197419e844f276a02ec052407f812e113c1ab801900520cec19a833d03624e9471981051a124334052930b26ea459c03f41b7818a06da082c105038606140db81ac8387021c10f81c5036f4e7479d93028363025c1ab802906760cf42c880a5031a4fec684418d811602240dc4073805220a419a8477272a19f4707933d20c5014e7de925d00e64e549dd863d21aa1e4c86c402980a600a419d880510dd039e06481ac80a7014c8cb801280a747ec00c8029067a014c07680e7031a021c0b6418d820e02fca3340e7803203b4238833b105a20bc7d58881259607c40198153095e1a0c0e04053832247ec02280190bb6076419d833d04b6012c1298035046a096406581f3010e112c1218052805300a400981b106760cd419e808d17c6307c04380e701c22d1422880c5036e2e84976916719ed039e5f185db1f8603e45d080ed031900a604680e7066a03e45d0833b0362202401480e101da2d1460f80c51ac900a63318029038506c619a8019036247ec58d41c3a31200ca0c6c191010e063467e41b183b206c20dbc0ed020e3e5c416862f1d2d06c619d8335012a03841ce801883330644052808919ed062e0da89b7034d028e1cc824b0e22028a0bec7010ffd05de0bb8e931d56045c743417782ee04b40a58e8082ef3a440908e8482e719d4918416f8c820a220b5cffb02e9056e279872082b313cc8a9414d89e61382026c5130099052e287804c8117022c026413f8a1a013209ec60f009904ee306804c826b141c026412f8a0a0132096c5030099049e27d804c824313e4026411789ee013208ac7ab02d500b6237802c81bf052406f40638e0e018a014c2fb0051040619c812e8177164405d406380c612f412740fd90063a52008c0110e6d0376102812081af346474f81031b750226044804c812b025440b8bf2817b004c860903b215d023e112808e815f368c0808fd51acd02b6a26885b09e218441fa81a8812f0114049403b801200ec0268097274e008402284111cae383c9bd40978076013433e80af012e18ac2c884c90e19002633e80bd001215d42b585770e961d1401d804d0b22074c0568213144102b6391876703a628cc3c48a21015a193c38c8083064600e42d08206817b00242b58577007601340e9867b017a1c8c27280dc817b168c0794009801202b400480d70076013427284e70cf616440e98a21263e4c443de80bd0be217a488585730429035e34b80ad001102be008800502de0daa056c67d03ea2882004c0af015a002406b89d7008a120433e876921c22884096825d120a056c86a92fb21a6045433485d3022d035e10e8009815e00ec02685910902001426680d50072035c38680090c56338a057c03b009a1644240867b015e03740be81ff099a150c2f786a881bb00ec02680af0b2214ac0be40af807205f2056c03b009a164498f403b93ae02bc87080f109e6120433e93a7008a10440db803b01fa05cc8249192807719f424080af274e011420894090762103c5108769146600ec87080ef01e213cc0e9904b25f64dfc86980dd0f1a0a4c106815b0f4202b469d40dd890206dca0481d3024e06642b2856d04264ac412a880e815f))) (q (q (ReplayFast.packedGroup 6 0x8f203ac0e500124984445807527c202fc254810719a202243958846806300f40188fa300bd00c601e867d225211f42f68030818700f4010912902a211a402888ab1252420404940b787de06aa058c585004a02241d04077900a003485a40358cbe189c2dc85a70b6e50e2004c009008a00d2021c0a5031a343a01ac0350cd23e8c0ab85db001202cc01084171cae38b4707833f120a0c44414827b221639dc3b4826b09d61b542dd4009806a00246d480b2801300d433480090926237c7db80cf0995002601a8677085608049d9804301aa12a4058800927c1010e01a859308be00d48d2842b01be080421780e70cd2176c24c80e924c203ec20680b7018500d601a80772076198c021407782c200d601a804500ee00d615c85db006a004c14380d3081a03ac0438d0f0f964382075c0d3036605e42ed81a10346119c27740d38026176c143803501d603bc6878087034205e4482817b02fe034c47d81ac81df1f2c92a85e881d7176c20b4035857200d433382a6806b176c01a833f0902014c07580ef01e2163a075cfb503f618f40f38a391db100d62ed80350025037e2d780de81d315f42bd8781272a020c3c4819481cf039c0338a390bd23fb2073c677233207fc032842b275d0286050817481bb04bc09681171a1a398429c8e5881b7000c316405580aa156a060ccff1bb6049c6ee400f8fba16fc35780c1001e4122066c59d0ce6012450b86af0182003c82485fb0bf21f1481e40c39a1e39c409f8e6c81831ac42698552817b05f43fe40bb907a138a057ce6f1cda048473a40a1824a025a04dc13d011206a2034d16b01362c440c287f5038a021c00688051f4e01a49fb8186813720143fa81c507fe0034060818707de3d02048c0dd015e077a03ac0750ac603aa046c01323e2050202ec42b2259014e0128596805300a4131402f805e00f6022809302d6005201ac287228500be0068034804b16542c8802f001a009401ad16b04c500962ca8045005e00340128053006a00f2029c02f0bb616540068078804b00bc2ed8595008a0094029823b0b22004c0068585011a09b407c8dd90826054402e8471095e0344250881b01ce05e2046c2cd005d01a66ea8d3c80a700bc2ca916b001a16448cb8262806b1deca49402f804a16540228591005e02cc0098287228600d40128595008a164401780b300260a1c00a832f0f261e2c0618435146648cc019863d136e055c0fb81bf01961d0471c4035804a16540228591005e02cc0098287006a09b407c84171b6100d6414803480a311242444035804a16540228591005e02cc0098287002a1614046809302a205b40998087115e22b441884f125d60434087805f01ca02fc230803506b600cc33381ed023e18441bf403582da103403082611a7201a49c4402f8b2a16440468595008a16440178015006a061c91b91db102900d602283cf032e42ea017c5950b2202342ca802f018e05d2017c02f0b2a01140128591006a014c0288179019a06b2029c1bb019a0772028c595008a1644012802f006a09bc1f28266806b165401285910b0a05b401a8175002a0114028883102160394870826c80a32144457811503aa04cc0b440358b2a16140ae863b02e900be2ca8045004a16440098287005e099c72b832f0f1639dc01a8d7914964dc4171819302d900d6009819d010e343c29a8e6d0aba0232017c0250b2a011420b40258b2a0114012402d806a0932012c0250b2a1644016802f00a203a2017c0250b221654017818f01c21cac13482fb066636646d0877b0f0e36740298d9a805f00b401285950b2200bc0b08021008a00540288333025616542c88025005a00bc01080450e560054028833305f609a41c982510922024445581bd0746075a048c4911ea63c9447d88ab0df609240ea89291f72420447e873f02b5014601888fb011900c60de81d70a16086a017c793005a1654010802f008a02cc7f1402f8f2600b4012872b0b221654017839f008a004c0108015098211242488033115626dc494805d047a4fac06d402f8b2a00b4012859100620fec201801300421dec13484e3002a00cc22489b7092200bc45488ab115a222444b8929103208f49f59081041e06f40b4873f0e7a11a402d4031805a16540108fce805b00b41ca802d07fe0034012872b04d216542c880e1031e36646c780310ef61e1c6ce8d9b0dea1b243ed87d702b6365c6cf89030a7614cc2938827056233e46c88d93064e067c6b64031801a4efc016c00d004a16542c88805005a03840c78da0805b20142ca800d004a1cac2c885db005a14fc3b492bd25f64dfc13a402d81f209b46ef4025a2d616540228595004200940168339006202844824031a22e1dec9954025805a0ce42c88191013602ec048811d27764a2c05e872b04d239ac7308d0d1c8635dc3c3802500a21bec73180310d92276a08ec3390e5609a417d8a330ed21e1c7308e6500a6398a048c09b005a100c0b8809081774384016c3390b2a01e415d82c70b2a011419c80790b2200b405d8e6b0ef60caa016d40706721cac13485910322026c05e8d0d1aee39ac730802500a21dec3c380311cca398c41386f50d9200b205dc0131fc602be06e820307aa072203fc761056501e607c807384da36ba01ec5db08ea01e422d85db08ea352c15d8cab007a1f443c3833080a7) (ReplayFast.packedGroup 6 0x2005c9d70001002622b838e800300248b580090002004423b802903a6002c131801b002e4ba401d867d100a1d64332939525a21ff477687650bc1006e00580090002098c00884770052074c33293a70cfa24144029395254e4fa42de933a80230024000916b0022005c03c8805014e0ffc85f842f08f21da400d823e802f002c0a080a1008a025c0ba80090002060c0a18087035900460048001100a029c005916b008a102c13193fb04e238aa005c0090002388a004c01d008a00240058011002e1044148829f004211ec3b48fae8043002c01080650022005c14f800900e50086008800b002e0a7c148801d008a104401e800900420c34039866700ba3fcc0548492804300740058009007a008404f80250022005c14f82910cce07ac9b1842b085e4f1407c4021800e001401c858e802f00440048021002e36c498280f8802f00240108011260a09b2008c00b007a199c00e8009008a050401084170086004472b80170b3a187413c87d5272638b46d880cb065e09b200bc009004200740a0803d0cce002c0228417008600440f181e9219a00cc05586111c0e39cc2978e6f0bae1f32008d0cd0022011c01940118b9e167430e8279013a4e4c08c806b00ce36c47228e6f1c0e03b40a980628017007400480450282008400584170086343c01280871ce206cc0d081a70206110c2359281031622a430e8fab2602005a005c01d0282002c04480111a19002e008800b003a0114012872b1a7600b41768799001200da016c2b1055610441288257218900460058009066603e2005c00b003a01140a0802100fa0224012872b01ae37841998151005e00440818e711d460a2c37840119bc209a46d88db71b7e1044145829700221bd41c98dad0d9e00b2017c77d1b8a0024136400b8042343c67e8d0d05160ccc685815105fe34743be8d22801300740228141004200a4208802f120a338c0048175048a025a004c00b005200740178905267609cc99590e1090a19f41208461003a0114014802f0822002402580f700524bec9bf8025263e00ec3a9404b8e560094668807100de0de41568211010500be00590e1120a012c0ba8857005d012e33d859d24de0602005c01d02820224014804508220084687806d0015011e05581551c0d00c6044813d0355007e40b8c1f018a2d1200ac45910120a6c801400ba26e4ea46f591310141000e00189d7090616140058335100a409c8f0916b02ea10bc00a400b8006275c005801d808a02cc01e400b8006275c0a0800313ae07bc005801b008a0244012803108223f3c21a401b93ae1da40128335100a524c29f87fb014e05040ba822900661ed41e78097027a015a00ac9d70d76039402f400b8006275c029802513ae13040198123007a036c00587930276397a005c02513ae048c01e91290982036c33292bd246602142fa87bf0c8a03cc988866109a6170c36f81768007000c401800b03de03e48fd8139004a000c2c98803001602040098089002a044401981550159005600580030b26200c040801323f602040f7912920ee00cc0c48155107d002e0f7800b002a000c2c9801301f20094044801b086e326459d8cfd018e0c946b2401b804a000c2c98015002602240f780f90cea200c00d80ed026233f46d780a506721dfc0708e8300b2359200dc46b1006314458e87ab10963eac9658422802b002c00e80330ce2000c012852503de03e42c98585003e11ac00a8b4518a2111c076801b10363c641e780c500f6022c60f8be30672014406040158006164c005801d0066007c23580250a4a07bc07c86751006011c58e80c70f56212c7d592c51876012c741877f29024d0c00a8c30808f11ac3388593004a161407684c310363c6440b807b01162c1419c84490182006c1e78050803f311464c8b3b1e7a126c42c401d801607bc00185930b0a044400e8437193215e459d401d88d6007400f8b1d077630ea00fc0ed09862cc41ee8659138e03642ab8b26803b11ac6438b45088e0f740e74015828a08c2005c0031e9a1d840068593100607bc0128ccf0032004c00580150065002e32f926b1e9a19d42ce800b0c3600742de80a30aa6033400387b1029d005600a80250b0a02240aa801f232a217442d883109e2042404d8817079e1b1200fc155002a000c7a6802501da2c7414080c7109e520427886c5079e026a00ac0031e9a1d542c98b4518a211c407686ab10e1000e00a8487007a007c0f780450166000c012858500a603e47d18db31b5e01d486d878b0ae2011a00ac06100ee0052030c58502ea00f48b5801f00bd000e001806122d600f2030c0031f46014a001c0250b0a007c001807502a2114c15a8141004a16140448069021a0114068882d012602ec298806080eb086c81c8069043d000e00f84bf000605d402fcfd700bd000e920800280d302247aa405b9e8a04847a1405186ea009482a88f1075e0ac2018c189045218b495a8e0c805319f493087f50062176c034808d0142003440292d122d601fc014812901124ad404b80f5109e13c405b4031806200f40048769066648f4259842f035d00c68708015007a00843fa8141225205442348051115e20c4454888901ca00241349261006602c406180310bce0ad43aa872f06024cac1048075059205442348051115a206445589291152225c444873f00b6)) (q (ReplayFast.packedGroup 5 0x1c00f800516d1007e2c280190052004c00080250112000c5cb800708c2007c45788ad106213c408780bf03ca047c0108b8d07b601540d54021803200a40098025017600cc0118030803f2e5c7b28b74800f043441888af25990016064810f1062008c45792d680030014001800d005a00a40128019000e0294192800100563632003c025003200a40098005005a013a002c025003200a40098089000a03e400f80070042006c6918005003200a407c8025003e001c010801b064a363400280190052004c07c8025003e001c0108023003639ac00c8025014a00a43c5911105320ce4a168817183d008601280190052004c0448d17014a0c946c080210efe0a3419c84cf0129001e0128005003e16140038246803f006402a4007800a006401280290026022407c801b0046348c014802500320294192875d231e01ac30080070075001607c80190052004c012801f0112330467e80050eba463c0358dc9000e009c01dc3cb00a5007e02180bf003e00640148025007a029401f84d9020200ea021c0f9003200a40098025011235941928cfc803f03e4012803d003e01bc6d9401f803200940528029064a03e400f87830f1a0a741798d69005200ea01ec025003200a40098089020900ee001802a806b006c691402387ea10da010ce5b01ba397a00fc2a30149004601f8732801f1814016802100ca018c012813d00d200ca004c009007a00ec0528011001e00ec021805880230044021803b007200dc028877700c23a0c132400f80da020a004c03700ba00a401e8043003e02342dc803b014a0024007847308ee104c0c48022801f002401d90550b72007c8f6803d011a16dc05291a901c202240cc90ed011d002601d90550086007c2dc85b708ae00249ea8f230876003a00fc5b90b6e00f401d80a5008a004c82a8035082e105489480b501c2022400f8cf6808b01740228cef19cd00d601e8013006a1e8a007c011017900162748047001e017c003800520920f2c35785ad009101be6da81211b7501b600d804c80d3011c01c9058809b01a47c08f71009a3562034c069024204d46a840699ac6049c7bb40279b6636e40a58dba802b02640b380268003005400040198032000201ac0350001019e0b9800080cb05bc00040638c860002030c0fd0001017e141800080930124000405d8226000202cc5250001015e07f800080a751fc0004051a27e0002025c2010001011e3398000808b1a3c00040438c36000201ec629000100ee31380008073197c000403790060002017c677000100b640380008053164c00040218d4a000200ec6a10001006e34d8000802f1a5400040118cea) (q (ReplayFast.packedGroup 3 0x440fe8f170096520c08d843308fa0e1c17080ae800f00143c98d22800b001401c8066800b000487080050ee2000400d80e2800b005c000802f03a600143278009000e167c2d0801b0f2e002c0b28207063a16a4116400b804a006c00280070f2e3c1c00c8017000200bc0e9864f02c6169c0264007802e000401781d30c9e1ddc3c180090b3e00bc3928729000e083439c82af103d001e2cf8014800b000487080b900ad000e0178039003900060058001000600640148013001e519c8f68041005a0034053802501123d3c01a85b9014a1d74152805b1ea5000e0018b75172e11a400c802900262e8401280890b0a) (ReplayFast.packedGroup 1 0x1b805d004a006401480130112009400c80050f2200343c98007014a444414c833302c600240018000801300040178019004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31913 : (runProg 6 (evenMask 217) (s31913,get4 s31913 0) p31913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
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
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31913 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z774 u80 80),Z4385,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1445,Z5434,Z1445,Z1445⟩,⟨Z2240,(R (R Z7293 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u8 Z148 8),Z3528,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1014 u24 24),Z4915,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1593 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2446,(R (R Z7444 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u8 Z357 8),Z3795,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1169 u24 24),Z5077,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1825,Z6737,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z7520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z4150,Z556,Z556⟩,⟨Z1351,Z5238,Z1351,Z1351⟩,⟨Z1975,(R (R Z6939 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2877 120),(R Z7786 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z4446,Z908,Z908⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,Z7316,Z2273,Z2273⟩⟩,⟨⟨(R Z190 u72 72),Z3593,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1033,Z4947,Z1033,Z1033⟩,⟨(R Z1653 u80 80),(R (R Z5727 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2484 u80 80),(R (R Z7463 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,⟨Z1196,Z5115,Z1196,Z1196⟩,⟨Z1845,(R (R Z6791 u16 16) u80 80),Z1845,Z1845⟩,⟨(R Z2651 u56 56),(R Z7567 u24 24),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z581,Z4202,Z581,Z581⟩,⟨Z1382,(R (R Z5277 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6981 u24 24) u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4523 u39 39) u103 103),Z936,Z936⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z249 8),Z3641,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1082 93),Z4979,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1733 u42 42),(R (R Z6110 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2517 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z4054,Z499,Z499⟩,⟨Z1254,(R (R Z5149 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1865,Z6830,Z1865,Z1865⟩,⟨(R u62 Z2754 62),(R (R Z7642 u24 24) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4231,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1406,Z5342,Z1406,Z1406⟩,⟨(R u106 Z2182 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z984,Z4603,Z984,Z984⟩,⟨(R u93 Z1534 93),Z5592,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3735,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1132,(R (R Z5030 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1789,(R (R Z6326 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z7500 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z531,(R (R Z4092 u39 39) u103 103),Z531,Z531⟩,⟨Z1322,Z5210,Z1322,Z1322⟩,⟨Z1948,(R Z6868 u64 64),Z1948,Z1948⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7705,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z696,Z4325,Z696,Z696⟩,⟨(R u60 Z1422 60),Z5377,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2214,Z7120,Z2214,Z2214⟩,(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3310 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4392 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1453,Z5445,Z1453,Z1453⟩,⟨(R u60 Z2248 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z159 8),Z3536,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1019,Z4923,Z1019,Z1019⟩,⟨(R (R Z1627 u16 16) u24 24),Z5674,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3813,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1175,Z5088,Z1175,Z1175⟩,⟨Z1829,(R (R Z6779 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z7525,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,(R (R Z4159 u39 39) u103 103),Z561,Z561⟩,⟨Z1355,Z5247,Z1355,Z1355⟩,⟨(R u8 Z2045 8),(R (R Z6943 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2881 120),Z7806,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4478,Z923,Z923⟩,⟨(R (R u29 Z1483 29) u61 61),Z5494,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u106 Z2281 106),(R (R Z7398 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨Z1037,Z4955,Z1037,Z1037⟩,⟨(R Z1657 u80 80),(R (R Z5763 u39 39) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2491 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3874,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨Z1850,Z6799,Z1850,Z1850⟩,⟨(R u120 Z2667 120),Z7582,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4210,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1388,(R (R Z5287 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u106 Z2165 106),Z7054,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4535,Z958,Z958⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5537,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3647,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1095,(R (R Z4983 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u106 Z1749 106),(R (R Z6234 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2523 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4063,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,Z6839,Z1869,Z1869⟩,⟨Z2770,(R Z7662 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R Z617 u80 80),Z4266,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,Z5347,Z1410,Z1410⟩,⟨(R u106 Z2186 106),(R Z7083 u24 24),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z4628 u39 39) u103 103),Z989,Z989⟩,⟨(R u29 Z1555 29),Z5602,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3758,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1137,Z5059,Z1137,Z1137⟩,⟨(R Z1812 u103 103),(R (R Z6341 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7505 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z539,Z4104,Z539,Z539⟩,⟨Z1333,(R (R Z5214 u39 39) u103 103),Z1333,Z1333⟩,⟨Z1957,(R Z6900 u64 64),Z1957,Z1957⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7722 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4336,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5392 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2222,Z2222⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1462 u124 124),Z5454,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2252 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z176,Z3564,Z176,Z176⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5693,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2467,(R (R Z7454 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1181,(R (R Z5094 u39 39) u103 103),Z1181,Z1181⟩,⟨Z1833,(R (R Z6783 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7533,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨(R u120 Z2068 120),(R Z6972 u24 24),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2885 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4494,Z927,Z927⟩,⟨(R u93 Z1487 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1041,Z4961,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5802,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z488,Z3878,Z488,Z488⟩,⟨Z1232,(R (R Z5130 u39 39) u103 103),Z1232,Z1232⟩,⟨Z1854,Z6807,Z1854,Z1854⟩,⟨(R u49 Z2688 49),(R Z7622 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z595,Z4217,Z595,Z595⟩,⟨Z1392,Z5317,Z1392,Z1392⟩,⟨(R u106 Z2173 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z4566,Z967,Z967⟩,⟨(R u29 Z1508 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z7420 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨(R Z1116 u24 24),Z5003,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u106 Z1753 106),(R (R Z6305 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),(R Z7489 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,⟨(R u93 Z1293 93),Z5193,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1917 109),(R Z6847 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z7676 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4280,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5358,Z1414,Z1414⟩,⟨Z2197,Z7089,Z2197,Z2197⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z4905,Z997,Z997⟩,⟨(R u29 Z1567 29),Z5612,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨Z1143,Z5064,Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R Z6449 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,(R Z7510 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,⟨Z1342,Z5223,Z1342,Z1342⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,⟨(R u120 Z2869 120),(R Z7740 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4346,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1430,Z5421,Z1430,Z1430⟩,⟨Z2229,(R (R Z7196 u16 16) u80 80),Z2229,Z2229⟩,(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z4435,Z894,Z894⟩,⟨(R u29 Z1468 29),Z5459,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2262 60),Z7309,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z183,Z3574,Z183,Z183⟩,⟨Z1027,Z4939,Z1027,Z1027⟩,⟨Z1643,(R (R Z5717 u39 39) u103 103),Z1643,Z1643⟩,⟨Z2475,(R (R Z7459 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,Z5104,Z1190,Z1190⟩,⟨Z1837,(R (R Z6787 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z7548,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,Z4191,Z573,Z573⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2083,(R Z6976 u24 24),Z2083,Z2083⟩,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z4518,Z931,Z931⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,Z4969,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3907,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u120 Z1240 120),Z5139,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1860,(R Z6818 u24 24),Z1860,Z1860⟩,⟨(R Z2731 u125 125),(R Z7638 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z605,(R (R Z4222 u39 39) u103 103),Z605,Z605⟩,⟨Z1396,Z5330,Z1396,Z1396⟩,⟨(R u106 Z2177 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z4599,Z979,Z979⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,⟨Z1122,Z5015,Z1122,Z1122⟩,⟨Z1761,(R (R Z6314 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z7494,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,⟨Z1309,Z5199,Z1309,Z1309⟩,⟨Z1937,(R Z6855 u64 64),Z1937,Z1937⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7696 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z671,Z4294,Z671,Z671⟩,⟨Z1418,Z5368,Z1418,Z1418⟩,⟨Z2210,(R Z7107 u24 24),Z2210,Z2210⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z139,Z3509,Z139,Z139⟩,⟨Z1004,Z4909,Z1004,Z1004⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5626 u39 39) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3773,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1147,Z5073,Z1147,Z1147⟩,⟨Z1821,(R Z6719 u24 24),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z7516,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z548,Z4143,Z548,Z548⟩,⟨Z1346,Z5230,Z1346,Z1346⟩,⟨Z1971,(R (R Z6935 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2873 120),Z7769,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z750,Z4352,Z750,Z750⟩,⟨Z1440,Z5426,Z1440,Z1440⟩,⟨Z2236,(R Z7203 u24 24),Z2236,Z2236⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u120 Z3298 120) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,Z4386,Z776,Z776⟩,⟨Z1447,(R (R Z5435 u39 39) u103 103),Z1447,Z1447⟩,⟨Z2241,(R (R Z7294 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨(R u8 Z152 8),Z3530,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1015 u24 24),Z4916,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5658,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2456 u64 64),(R (R Z7445 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u8 Z360 8),Z3799,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1170 u24 24),Z5078,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1826,(R Z6747 u64 64),Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z7521 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,⟨Z1352,(R (R Z5239 u39 39) u103 103),Z1352,Z1352⟩,⟨Z1976,(R (R Z6940 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2878 120),Z7797,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z920,Z4447,Z920,Z920⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,Z7318,Z2275,Z2275⟩⟩,⟨⟨Z191,Z3594,Z191,Z191⟩,⟨Z1034,Z4952,Z1034,Z1034⟩,⟨Z1654,Z5738,Z1654,Z1654⟩,⟨(R Z2485 u80 80),(R (R Z7464 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨Z1847,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R Z7572 u24 24),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z585,Z4203,Z585,Z585⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z6984,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R (R Z4524 u39 39) u103 103),Z941,Z941⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z255,Z3642,Z255,Z255⟩,⟨(R u93 Z1083 93),Z4980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,(R Z6166 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4055,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1255 29),Z5152,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1866,Z6831,Z1866,Z1866⟩,⟨(R Z2757 u56 56),(R (R Z7651 u24 24) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4254,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,Z5343,Z1407,Z1407⟩,⟨(R u106 Z2183 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4604,Z985,Z985⟩,⟨(R Z1552 u126 126),Z5593,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2359 109),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3739,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1133,(R (R Z5031 u39 39) u103 103),Z1133,Z1133⟩,⟨(R Z1791 u39 39),(R (R Z6330 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),(R Z7501 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z533,Z4097,Z533,Z533⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨Z1949,(R Z6873 u64 64),Z1949,Z1949⟩,⟨(R u120 Z2817 120),Z7706,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z714,Z4327,Z714,Z714⟩,⟨(R u60 Z1423 60),(R (R Z5382 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,(R Z7127 u64 64),Z2217,Z2217⟩,(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1456,(R (R Z5446 u39 39) u103 103),Z1456,Z1456⟩,⟨Z2249,(R (R Z7299 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u8 Z160 8),Z3540,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1020,Z4924,Z1020,Z1020⟩,⟨(R (R Z1628 u24 24) u64 64),Z5675,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3817,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1177,Z5090,Z1177,Z1177⟩,⟨Z1830,(R (R Z6780 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z7528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,(R (R Z4160 u39 39) u103 103),Z562,Z562⟩,⟨Z1356,Z5249,Z1356,Z1356⟩,⟨(R u8 Z2048 8),(R (R Z6944 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2882 120),(R Z7811 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3370,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4479,Z924,Z924⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2283 106),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,Z4956,Z1038,Z1038⟩,⟨(R Z1658 u80 80),Z5774,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2495 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3875,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1228,Z5122,Z1228,Z1228⟩,⟨Z1851,Z6800,Z1851,Z1851⟩,⟨(R u120 Z2673 120),(R Z7587 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4211,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R u106 Z2166 106),(R (R Z7068 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4536,Z959,Z959⟩,⟨(R u29 Z1505 29),Z5542,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3649,Z267,Z267⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨Z1750,(R (R Z6294 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4066,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1286 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,Z6840,Z1870,Z1870⟩,⟨(R u120 Z2772 120),(R Z7667 u24 24),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4270,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5352,Z1411,Z1411⟩,⟨(R u106 Z2187 106),Z7084,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R (R Z4631 u39 39) u103 103),Z991,Z991⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z306 8),Z3759,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1138,Z5060,Z1138,Z1138⟩,⟨(R Z1813 u103 103),(R (R Z6342 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7506 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,⟨Z1335,Z5216,Z1335,Z1335⟩,⟨Z1960,(R (R Z6902 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u127 Z2828 127),Z7733,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4338 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1427,Z5403,Z1427,Z1427⟩,⟨Z2223,(R (R Z7191 u16 16) u80 80),Z2223,Z2223⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4430,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1463 u124 124),Z5455,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2259 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z177,Z3566,Z177,Z177⟩,⟨Z1024,(R (R Z4929 u39 39) u103 103),Z1024,Z1024⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5708,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2469,(R (R Z7455 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,Z5096,Z1184,Z1184⟩,⟨Z1834,(R (R Z6784 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z7538 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,Z4171,Z567,Z567⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u120 Z2070 120),(R Z6973 u24 24),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z4496,Z928,Z928⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z4966,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5823 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3879,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u120 Z1234 120),Z5132,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1855,Z6811,Z1855,Z1855⟩,⟨(R u113 Z2714 113),(R Z7635 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨Z1393,(R (R Z5319 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u106 Z2174 106),(R (R Z7072 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z4567,Z968,Z968⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5554,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨(R Z1118 u24 24),(R (R Z5004 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 Z1755 106),(R (R Z6306 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2528 49),Z7490,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,⟨(R u93 Z1299 93),Z5196,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1920 u103 103),Z6848,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2785 u126 126),(R (R Z7677 u24 24) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4282 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1415,Z5363,Z1415,Z1415⟩,⟨Z2198,Z7092,Z2198,Z2198⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z4906,Z998,Z998⟩,⟨(R u93 Z1580 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1144,(R (R Z5065 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1818,(R Z6450 u24 24),Z1818,Z1818⟩,⟨Z2575,(R (R Z7511 u24 24) u64 64),Z2575,Z2575⟩⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,⟨Z1343,Z5226,Z1343,Z1343⟩,⟨Z1968,(R (R Z6932 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2870 120),Z7742,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4347,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1431 60),Z5422,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,(R (R Z7199 u16 16) u80 80),Z2231,Z2231⟩,(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3335,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z4436,Z901,Z901⟩,⟨(R u29 Z1469 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2269 106),Z7310,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z187,Z3575,Z187,Z187⟩,⟨Z1029,Z4940,Z1029,Z1029⟩,⟨Z1645,Z5719,Z1645,Z1645⟩,⟨Z2478,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1192,Z5106,Z1192,Z1192⟩,⟨Z1838,(R (R Z6788 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z7550,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z574,Z4194,Z574,Z574⟩,⟨Z1370,Z5268,Z1370,Z1370⟩,⟨(R u45 Z2096 45),(R Z6977 u24 24),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4519,Z932,Z932⟩,⟨(R u93 Z1494 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7407 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1070 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,⟨(R u120 Z1242 120),(R (R Z5140 u39 39) u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1862,(R Z6823 u24 24),Z1862,Z1862⟩,⟨Z2734,(R Z7639 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z606,(R (R Z4223 u39 39) u103 103),Z606,Z606⟩,⟨Z1401,(R (R Z5332 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u106 Z2178 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4600,Z980,Z980⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3719,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1124,Z5016,Z1124,Z1124⟩,⟨Z1765,(R (R Z6318 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z7495,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z524,Z4088,Z524,Z524⟩,⟨Z1310,Z5203,Z1310,Z1310⟩,⟨Z1940,Z6856,Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),Z7697,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z692 u16 16),Z4314,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,Z5373,Z1419,Z1419⟩,⟨Z2211,(R Z7108 u24 24),Z2211,Z2211⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z1005,Z4910,Z1005,Z1005⟩,⟨(R u93 Z1590 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3774,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1148,Z5074,Z1148,Z1148⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z7517,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,⟨Z1347,Z5235,Z1347,Z1347⟩,⟨Z1972,(R (R Z6936 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 Z2874 120),Z7770,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4370,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1441,Z5431,Z1441,Z1441⟩,⟨Z2237,Z7209,Z2237,Z2237⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u120 Z3299 120) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,(R (R Z4390 u39 39) u103 103),Z830,Z830⟩,⟨Z1450,Z5438,Z1450,Z1450⟩,⟨Z2242,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R u8 Z153 8),Z3531,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1017,Z4921,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5664 u39 39) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2457 u16 16),(R (R Z7446 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u8 Z366 8),Z3800,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1172 u24 24),(R (R Z5080 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1827,(R (R Z6749 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z7522,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨Z2030,(R (R Z6941 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2879 120),Z7801,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z4450,Z921,Z921⟩,⟨(R u29 Z1475 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2277,(R Z7319 u64 64),Z2277,Z2277⟩⟩,⟨⟨(R Z192 u72 72),Z3595,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1035,Z4953,Z1035,Z1035⟩,⟨(R Z1655 u80 80),(R (R Z5753 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z7465 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1198,Z5118,Z1198,Z1198⟩,⟨Z1848,Z6793,Z1848,Z1848⟩,⟨(R u120 Z2661 120),(R (R Z7577 u24 24) u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4206,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1384,Z5280,Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6998,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,Z4531,Z953,Z953⟩,⟨(R u29 Z1502 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3644,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1088 93),Z4981,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1736 u42 42),(R (R Z6173 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2519 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4058,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1266 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,⟨(R u120 Z2763 120),(R (R Z7659 u24 24) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z615,Z4258,Z615,Z615⟩,⟨Z1408,(R (R Z5344 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u106 Z2184 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R (R Z4626 u39 39) u103 103),Z986,Z986⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨Z1134,Z5042,Z1134,Z1134⟩,⟨Z1799,(R (R Z6337 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z7502 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z534,Z4098,Z534,Z534⟩,⟨Z1327,Z5212,Z1327,Z1327⟩,⟨Z1951,(R (R Z6886 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7710,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4330,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1424,Z5385,Z1424,Z1424⟩,⟨Z2219,(R (R Z7173 u16 16) u80 80),Z2219,Z2219⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4404,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1460,Z5448,Z1460,Z1460⟩,⟨(R u60 Z2250 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z165,Z3542,Z165,Z165⟩,⟨Z1021,Z4925,Z1021,Z1021⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5681 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3818,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1179,Z5091,Z1179,Z1179⟩,⟨Z1831,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z7529,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z4166,Z563,Z563⟩,⟨Z1357,(R (R Z5250 u39 39) u103 103),Z1357,Z1357⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u120 Z2883 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,(R (R Z4483 u39 39) u103 103),Z925,Z925⟩,⟨(R u93 Z1485 93),Z5511,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1039,Z4957,Z1039,Z1039⟩,⟨Z1659,(R (R Z5790 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3876,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨Z1852,(R Z6805 u64 64),Z1852,Z1852⟩,⟨(R Z2678 u124 124),Z7606,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z593,Z4214,Z593,Z593⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨(R u106 Z2170 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨Z960,(R (R Z4559 u39 39) u103 103),Z960,Z960⟩,⟨(R u29 Z1506 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z281,Z3651,Z281,Z281⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z1751,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2525 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4070,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1287 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1905 109),Z6841,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),(R Z7671 u24 24),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4274,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨(R u106 Z2188 106),Z7086,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z4632 u39 39) u103 103),Z992,Z992⟩,⟨(R u29 Z1564 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3760,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,Z5061,Z1140,Z1140⟩,⟨(R Z1814 u103 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7508 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,⟨Z1336,Z5217,Z1336,Z1336⟩,⟨Z1961,(R Z6905 u24 24),Z1961,Z1961⟩,⟨(R u127 Z2831 127),Z7734,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z722,(R (R Z4339 u39 39) u103 103),Z722,Z722⟩,⟨(R u60 Z1428 60),Z5419,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2224,(R (R Z7192 u16 16) u80 80),Z2224,Z2224⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4433,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1464 u124 124),(R (R Z5456 u39 39) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2260,Z7307,Z2260,Z2260⟩⟩,⟨⟨Z181,Z3568,Z181,Z181⟩,⟨Z1025,Z4932,Z1025,Z1025⟩,⟨Z1637,(R (R Z5709 u39 39) u103 103),Z1637,Z1637⟩,⟨Z2472,(R (R Z7456 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z434 65),Z3824,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1186,Z5097,Z1186,Z1186⟩,⟨Z1835,(R (R Z6785 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z7546,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,Z4172,Z568,Z568⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R u120 Z2073 120),(R Z6974 u24 24),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z4515,Z929,Z929⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4967,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨(R u120 Z1236 120),Z5133,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1857,Z6812,Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z7636 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z600,Z4219,Z600,Z600⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨(R u106 Z2175 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R (R Z4591 u39 39) u103 103),Z969,Z969⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5560 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z291,Z3694,Z291,Z291⟩,⟨(R Z1119 u24 24),Z5007,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z1756 106),(R (R Z6309 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2529 49),Z7491,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,⟨Z1304,Z5197,Z1304,Z1304⟩,⟨Z1924,Z6849,Z1924,Z1924⟩,⟨Z2787,Z7688,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4284 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,Z5364,Z1416,Z1416⟩,⟨Z2199,Z7093,Z2199,Z2199⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z4907,Z999,Z999⟩,⟨(R u93 Z1581 93),Z5619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3764,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1145,Z5067,Z1145,Z1145⟩,⟨Z1819,(R Z6470 u24 24),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z7513,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,⟨Z1344,(R (R Z5227 u39 39) u103 103),Z1344,Z1344⟩,⟨Z1969,(R (R Z6933 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2871 120),Z7748,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4350,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5423 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,(R (R Z7200 u16 16) u80 80),Z2232,Z2232⟩,(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R Z4438 u39 39) u103 103),Z906,Z906⟩,⟨(R u29 Z1470 29),Z5468,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2270 106),Z7311,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R Z188 u72 72),Z3589,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1031,Z4941,Z1031,Z1031⟩,⟨Z1647,Z5720,Z1647,Z1647⟩,⟨Z2482,(R (R Z7461 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1193,(R (R Z5107 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1840,(R (R Z6789 u16 16) u80 80),Z1840,Z1840⟩,⟨Z2628,(R Z7551 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z579,Z4195,Z579,Z579⟩,⟨Z1374,(R (R Z5269 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6978 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z4521 u39 39) u103 103),Z933,Z933⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨(R u93 Z1076 93),Z4973,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,⟨(R u120 Z1245 120),Z5143,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1863,(R (R Z6828 u24 24) u64 64),Z1863,Z1863⟩,⟨(R u62 Z2743 62),(R Z7640 u24 24),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z611,(R (R Z4224 u39 39) u103 103),Z611,Z611⟩,⟨Z1402,Z5335,Z1402,Z1402⟩,⟨(R u106 Z2179 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z4601,Z981,Z981⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z295 u72 72),Z3721,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1125,(R (R Z5021 u39 39) u103 103),Z1125,Z1125⟩,⟨(R Z1786 u39 39),(R (R Z6321 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z7498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z525,(R (R Z4090 u39 39) u103 103),Z525,Z525⟩,⟨Z1315,Z5208,Z1315,Z1315⟩,⟨Z1943,Z6857,Z1943,Z1943⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z7699,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4318,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z5374 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,(R Z7109 u24 24),Z2212,Z2212⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3515,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1009,Z4912,Z1009,Z1009⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1161,Z5075,Z1161,Z1161⟩,⟨Z1823,(R (R Z6733 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z7518,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨Z1973,(R (R Z6937 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2875 120),Z7776,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4374,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1442,Z5432,Z1442,Z1442⟩,⟨Z2238,Z7254,Z2238,Z2238⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4391 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1451,Z5443,Z1451,Z1451⟩,⟨Z2247,(R (R Z7296 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨(R u8 Z158 8),Z3533,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1018,Z4922,Z1018,Z1018⟩,⟨Z1606,(R (R Z5672 u39 39) u103 103),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7447 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3810,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1173 u24 24),Z5083,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1828,(R (R Z6764 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z7524,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,(R (R Z4158 u39 39) u103 103),Z560,Z560⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨(R u8 Z2043 8),(R (R Z6942 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2880 120),(R Z7802 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z4452,Z922,Z922⟩,⟨(R u29 Z1477 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2279 106),(R Z7382 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1036,Z4954,Z1036,Z1036⟩,⟨(R Z1656 u80 80),(R (R Z5762 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2487 u80 80),(R (R Z7466 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z480,Z3873,Z480,Z480⟩,⟨Z1199,(R (R Z5119 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1849,Z6795,Z1849,Z1849⟩,⟨(R u120 Z2666 120),Z7580,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4207,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1385,(R (R Z5286 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u106 Z2164 106),(R (R Z7053 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z4534,Z954,Z954⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3645,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1091,Z4982,Z1091,Z1091⟩,⟨(R Z1737 u42 42),(R (R Z6174 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2521 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z502,Z4062,Z502,Z502⟩,⟨Z1278,Z5159,Z1278,Z1278⟩,⟨Z1868,(R Z6838 u64 64),Z1868,Z1868⟩,⟨(R u120 Z2764 120),(R Z7661 u24 24),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4262,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,Z5346,Z1409,Z1409⟩,⟨(R u106 Z2185 106),Z7082,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,(R (R Z4627 u39 39) u103 103),Z988,Z988⟩,⟨(R u29 Z1554 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3756,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1135,Z5058,Z1135,Z1135⟩,⟨Z1800,(R (R Z6338 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z7503 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z536,Z4099,Z536,Z536⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨Z1954,Z6890,Z1954,Z1954⟩,⟨(R u120 Z2820 120),(R Z7711 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4334,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R (R Z5391 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2220,(R (R Z7188 u16 16) u80 80),Z2220,Z2220⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1461 u124 124),Z5449,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2251,(R (R Z7301 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z175,Z3560,Z175,Z175⟩,⟨Z1022,Z4926,Z1022,Z1022⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5682 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2466,(R (R Z7453 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3820,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1180,Z5093,Z1180,Z1180⟩,⟨Z1832,(R (R Z6782 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z7532,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,Z4167,Z564,Z564⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨Z2067,(R Z6971 u24 24),Z2067,Z2067⟩,(R u120 Z2884 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z4484 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1486 93),Z5512,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z218,Z3617,Z218,Z218⟩,⟨Z1040,(R (R Z4958 u39 39) u103 103),Z1040,Z1040⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5791 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z486,Z3877,Z486,Z486⟩,⟨(R u120 Z1231 120),Z5129,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1853,(R Z6806 u24 24),Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z7612,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,Z4215,Z594,Z594⟩,⟨Z1391,Z5316,Z1391,Z1391⟩,⟨(R u106 Z2171 106),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u106 Z2982 106)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨Z962,(R (R Z4560 u39 39) u103 103),Z962,Z962⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5546,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7418 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z282,Z3656,Z282,Z282⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨(R u106 Z1752 106),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2526 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,⟨(R u93 Z1292 93),Z5178,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1906 109),Z6842,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),(R (R Z7672 u24 24) u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4278,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1413,Z5354,Z1413,Z1413⟩,⟨Z2189,Z7088,Z2189,Z2189⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4675,Z993,Z993⟩,⟨(R u29 Z1565 29),Z5611,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z340,Z3761,Z340,Z340⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨Z1815,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z7509 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,⟨Z1341,Z5222,Z1341,Z1341⟩,⟨Z1962,Z6907,Z1962,Z1962⟩,⟨(R u120 Z2868 120),Z7735,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z724,(R (R Z4340 u39 39) u103 103),Z724,Z724⟩,⟨(R u60 Z1429 60),Z5420,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2225,(R (R Z7195 u16 16) u80 80),Z2225,Z2225⟩,(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4434,Z883,Z883⟩,⟨(R Z1465 u124 124),Z5458,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2261 60),(R Z7308 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z182,Z3572,Z182,Z182⟩,⟨Z1026,Z4938,Z1026,Z1026⟩,⟨Z1641,Z5712,Z1641,Z1641⟩,⟨Z2473,(R (R Z7458 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z441 65),Z3825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,Z5103,Z1187,Z1187⟩,⟨Z1836,(R (R Z6786 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z7547,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,Z4190,Z569,Z569⟩,⟨Z1368,(R (R Z5260 u39 39) u103 103),Z1368,Z1368⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6975 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z4517,Z930,Z930⟩,⟨(R u93 Z1491 93),Z5522,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1056 29),Z4968,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5982 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3899,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1238,Z5138,Z1238,Z1238⟩,⟨Z1859,(R Z6817 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z7637 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z601,Z4220,Z601,Z601⟩,⟨Z1395,Z5328,Z1395,Z1395⟩,⟨(R u106 Z2176 106),(R (R Z7074 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R (R Z4592 u39 39) u103 103),Z970,Z970⟩,⟨(R u93 Z1527 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,⟨(R Z1121 u24 24),(R (R Z5013 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1757,(R (R Z6310 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u49 Z2530 49),Z7492,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,⟨Z1307,Z5198,Z1307,Z1307⟩,⟨Z1936,Z6850,Z1936,Z1936⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7691,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4290,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),(R (R Z5365 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R Z7106 u64 64),Z2209,Z2209⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z4908,Z1003,Z1003⟩,⟨(R u93 Z1582 93),Z5620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1146,Z5068,Z1146,Z1146⟩,⟨Z1820,(R (R Z6716 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z7515,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,⟨Z1345,Z5229,Z1345,Z1345⟩,⟨Z1970,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1970,Z1970⟩,⟨(R u120 Z2872 120),(R Z7758 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4351,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1433 60),Z5425,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2235,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2235,Z2235⟩,(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R (R Z4440 u39 39) u103 103),Z907,Z907⟩,⟨(R u29 Z1471 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2272 106),Z7314,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1032,Z4942,Z1032,Z1032⟩,⟨Z1650,(R (R Z5726 u39 39) u103 103),Z1650,Z1650⟩,⟨(R Z2483 u80 80),(R (R Z7462 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1195,Z5110,Z1195,Z1195⟩,⟨Z1844,(R (R Z6790 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u60 Z2648 60),Z7555,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z580,Z4198,Z580,Z580⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6979 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R (R Z4522 u39 39) u103 103),Z934,Z934⟩,⟨(R (R u93 Z1499 93) u125 125),Z5527,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u93 Z1077 93),Z4974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4051,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1248 u72 72),Z5148,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1864,Z6829,Z1864,Z1864⟩,⟨(R u62 Z2752 62),(R Z7641 u24 24),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4230,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1404,Z5341,Z1404,Z1404⟩,⟨(R u106 Z2180 106),(R (R Z7078 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z983,Z4602,Z983,Z983⟩,⟨(R u93 Z1532 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3733,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1127,Z5024,Z1127,Z1127⟩,⟨(R Z1788 u39 39),(R (R Z6322 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),Z7499,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z530,(R (R Z4091 u39 39) u103 103),Z530,Z530⟩,⟨Z1321,Z5209,Z1321,Z1321⟩,⟨Z1946,Z6863,Z1946,Z1946⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z7704 u64 64),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z695 u16 16),Z4322,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1421,Z5376,Z1421,Z1421⟩,⟨Z2213,(R (R Z7117 u24 24) u64 64),Z2213,Z2213⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3525,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R Z1010 u24 24),(R (R Z4913 u39 39) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5654,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2435,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z354 8),Z3794,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1167,Z5076,Z1167,Z1167⟩,⟨Z1824,(R Z6736 u24 24),Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z7519,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,⟨Z1349,Z5237,Z1349,Z1349⟩,⟨Z1974,(R (R Z6938 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2876 120),(R Z7781 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4378,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1444,Z5433,Z1444,Z1444⟩,⟨Z2239,(R Z7277 u64 64),Z2239,Z2239⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31913 ok31913)
