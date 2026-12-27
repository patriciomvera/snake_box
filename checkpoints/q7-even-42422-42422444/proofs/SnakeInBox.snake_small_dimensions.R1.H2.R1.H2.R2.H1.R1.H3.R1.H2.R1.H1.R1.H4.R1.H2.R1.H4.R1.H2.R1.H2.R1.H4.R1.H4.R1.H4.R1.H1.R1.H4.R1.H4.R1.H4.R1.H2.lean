import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s42845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 135255903944894) (lf 8191264186018032074788) (lf 90117)) (node (lf 1279039888305586188) (lf 954857688331354156) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576115739) (lf 8486340042399976734772) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 6124985642184786214924) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1122437) (lf 3211559) (lf 8781587028970692018232) (lf 1122437)) (node (lf 8338730055520019054755) (lf 1035930175722176523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 9150548933142830039098) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 7674674273965792755724) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288604689) (lf 3440973) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695749628042) (lf 1117015860944044043) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1103486371437723656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 7305739396888977145876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 963853893275631750) (lf 3449251) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447603) (lf 6715425576528734748700) (lf 103916265447603) (lf 103916265447603)) (node (lf 1513262256791076880) (lf 134703731245130) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040911023) (lf 7305631313796454940698) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597573) (lf 3227913) (lf 8781478932684030279718) (lf 1597573)) (node (lf 8117414157133615939724) (lf 918833285130780683) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 846779546229620890) (lf 9150548929844295155764) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2040033) (lf 6789077436038792790028) (lf 2040033) (lf 2040033))) (node (node (lf 42334217707533) (lf 3522861) (lf 8781587038866296668234) (lf 42334217707533)) (node (lf 12148056197) (lf 1053954472319729740) (lf 12148056197) (lf 12148056197)) (node (lf 13758931139) (lf 9150611993433217990732) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 6124994653782087483412) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 6715317487938654404632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920104516) (lf 1103489670777962516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 197920146923620) (lf 6789095455934860443670) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 10330428900450345598996) (lf 810731505138958360) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855654) (lf 8412670146501176623132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206673) (lf 7453151213295266594824) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 7453313352777456877594) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630585349) (lf 3490067) (lf 7305739408983605051434) (lf 4630585349)) (node (lf 53328528744465) (lf 1053941278180196404) (lf 53328528744465) (lf 53328528744465)) (node (lf 1432179320012849182) (lf 9150422830154240180278) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122610245066907) (lf 6272613637970259607564) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046280383705464964) (lf 3227961) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282355879) (lf 1117009265149542484) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 8412697199984778100822) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 6272613642368306118676) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980732527781374738436) (lf 3391845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 7527091320773662916632) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 1103503965234642976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071985919098699946) (lf 8191102048734865047574) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805780629) (lf 1026904284635267083) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 8264952087519248678956) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134419) (lf 7453205256490795139080) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7231862348606289805445) (lf 3293467) (lf 909831583300042800) (lf 7231862348606289805445)) (node (lf 1008894837687255184) (lf 1035927979182309430) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12819308705) (lf 8412697182392592056374) (lf 12819308705) (lf 12819308705)) (node (lf 14832803997) (lf 765688905688498188) (lf 14832803997) (lf 14832803997))) (node (node (lf 1433745) (lf 3457347) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 1026940571136852058) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356277897) (lf 8486529217773582450784) (lf 13356277897) (lf 13356277897)) (node (lf 1099008066820260036) (lf 6789149498030877360148) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7822230218758660702340) (lf 3244399) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 8412670144302153367576) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 1103489673193881656) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 7674737329858134196246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102814874558611) (lf 1026906483658555403) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 9150566939844758159404) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 8191120055436793167880) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905708437688) (lf 6789167521225479897124) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 7305676356389798494246) (lf 286727)) (node (lf 86322065875085) (lf 1008900883859898412) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 8265060178308352278580) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101255893) (lf 7010429357724455305228) (lf 15101255893) (lf 15101255893))) (node (node (lf 1138699) (lf 3326247) (lf 8191264200311683235902) (lf 1138699)) (node (lf 55528894275589) (lf 1116994971229945914) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 8486511182484352008250) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 7305793435686459179020) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10805715085) (lf 3211601) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 1117018060974129252) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 1103503963624030216) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941351) (lf 7305793440084505690132) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 5460866824533992112136) (lf 14027448525) (lf 14027448525)) (node (lf 15973843152) (lf 7453223280784909303834) (lf 15973843152) (lf 15973843152)))) (node (node (node (lf 1597575) (lf 3178765) (lf 7674755353052736733222) (lf 1597575)) (node (lf 2214846487) (lf 963869282075574283) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 8412724202890844700724) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 5903651734897633214476) (lf 1794139) (lf 1794139))) (node (node (lf 81000833945388945089052676) (lf 3260721) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 963886874261880843) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 9150548947436481200212) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 7453160227091591118868) (lf 15101206689) (lf 15101206689))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 6641602569237720039448) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 1103473178237517846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 6789122477532624715798) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 88520954929301) (lf 837753097467133963) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933443) (lf 6789077433839769534472) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 7453367395972985421850) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483200005) (lf 3227927) (lf 7305766430581369323562) (lf 2483200005)) (node (lf 10625756950164884652048) (lf 1116991672963498036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819325111) (lf 8633995060882726027318) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 7305631306099873546252) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 1008923973604081750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 8486511197877514797142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772442787) (lf 7305631310497920057364) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369121227842879504) (lf 8486322012608304431128) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854107422429315212) (lf 134701314867238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 7305676347593705472022) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805780617) (lf 1116976279532273688) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 7453340377673756033056) (lf 2040055) (lf 2040055)))) (node (node (node (lf 319495) (lf 3473693) (lf 999910174259494960) (lf 319495)) (node (lf 2886000675) (lf 1116992771199516683) (lf 2886000675) (lf 2886000675)) (node (lf 12752224416) (lf 8412724203990356328502) (lf 12752224416) (lf 12752224416)) (node (lf 53332690034775) (lf 7305676342096147333132) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 1117012562409111563) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712325) (lf 9150621011627589025888) (lf 1712325) (lf 1712325)) (node (lf 1892455) (lf 6789167512429386874900) (lf 1892455) (lf 1892455))) (node (node (lf 30238247673875) (lf 3342703) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 9150548914451132366872) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 1103490773108179006) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 7674755344256643710998) (lf 16040943791) (lf 16040943791))) (node (node (lf 837755303000948874) (lf 1053928084040663068) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 16711622839) (lf 9150593961442522431532) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 7453313342881852227592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1941725) (lf 765702103586127908) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 909818389160394790) (lf 286739)) (node (lf 121506840682645) (lf 1116987274648551468) (lf 121506840682645) (lf 121506840682645)) (node (lf 105016045559963) (lf 8265096207105371308084) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255833) (lf 7674512144379207122956) (lf 15101255833) (lf 15101255833))) (node (node (lf 614411) (lf 3260715) (lf 7674755370644922777670) (lf 614411)) (node (lf 11611185315) (lf 963882479772155980) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128323) (lf 9150639005135377612858) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338081) (lf 8781541968785162420236) (lf 6510338081) (lf 6510338081))) (node (node (lf 14027071633) (lf 3342673) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 1053968765970890854) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 1103472078054785036) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108016365720846502) (lf 7674755343157132083220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 18143619768329) (lf 3342721) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 7527091322972686172188) (lf 1499191) (lf 1499191)) (node (lf 1712333) (lf 7231754255613330292744) (lf 1712333) (lf 1712333)) (node (lf 974931) (lf 765696602269892634) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 3293453) (lf 936839988938145830) (lf 1335443)) (node (lf 4228112411) (lf 1008905279020367883) (lf 4228112411) (lf 4228112411)) (node (lf 1548445) (lf 8634103146174271488052) (lf 1548445) (lf 1548445)) (node (lf 1558297154224275482) (lf 693631311650439180) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112709673787525) (lf 3391797) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540137507) (lf 1008922871206674443) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369674949) (lf 8412724220483030745172) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 8633850929201975492632) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1103492969447112726) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7305649325995941199894) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954929289) (lf 954846689523597323) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107859607) (lf 8412724189696705167388) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 8781325793804024987656) (lf 6107586627) (lf 6107586627)) (node (lf 1108019663920054450) (lf 909811794104107034) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 7453376411968333201450) (lf 10000343173)) (node (lf 10805813401) (lf 954863182198259723) (lf 10805813401) (lf 10805813401)) (node (lf 1564855) (lf 9150539923744552026166) (lf 1564855) (lf 1564855)) (node (lf 15101305051) (lf 7453223273088327909388) (lf 15101305051) (lf 15101305051))) (node (node (lf 385035) (lf 3522875) (lf 385035) (lf 385035)) (node (lf 12416491657) (lf 1117010363385823239) (lf 12416491657) (lf 12416491657)) (node (lf 15503777987) (lf 9150621006130030886998) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 8781370836397368541204) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117110136316053) (lf 3342697) (lf 117110136316053) (lf 117110136316053)) (node (lf 167129056133136) (lf 8412553050711841521688) (lf 167129056133136) (lf 167129056133136)) (node (lf 5436465223) (lf 1103490771766001706) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 909809593067372566) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 810733704162213916) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8412634126500250615852) (lf 1515577) (lf 1515577)) (node (lf 186922681532436) (lf 7453232278088559411208) (lf 186922681532436) (lf 186922681532436)) (node (lf 2023639) (lf 8191264183819008819232) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 3211553) (lf 855785091249979448) (lf 1368199)) (node (lf 11476967587) (lf 954865384912748602) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 8781415867995595816972) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 1026943869671735392) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362498449544) (lf 9150639029324633423974) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029942616135) (lf 7453250299084138692628) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84022336846697872777953286) (lf 3424627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 8486511163792654336024) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972615) (lf 1103492972534120516) (lf 14966972615) (lf 14966972615)) (node (lf 1958095) (lf 936831192845123606) (lf 1958095) (lf 1958095))) (node (node (lf 1286173) (lf 810742494416699403) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 7527091336166825705524) (lf 16711622837) (lf 16711622837)) (node (lf 14430134423) (lf 7453376393276635529224) (lf 14430134423) (lf 14430134423)) (node (lf 16577847519) (lf 90166933192740) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 7453313359374526644262) (lf 1106053)) (node (lf 121506572181645) (lf 819754091852234763) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 9150539922645040398388) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843413) (lf 5682272791614206427148) (lf 1843413) (lf 1843413))) (node (node (lf 1663115) (lf 3391789) (lf 8781587036667273412678) (lf 1663115)) (node (lf 125906229436579) (lf 1026932874555457612) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953868503918561476612) (lf 8412724216084984234060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025212113) (lf 8781559983183671934988) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 1117021359509012586) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 1103490769752735756) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 5903651740395191353366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 31338296188949) (lf 702645106632753163) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772698647) (lf 8633895967397272535068) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 5682263782215928414216) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 7674611231267590848538) (lf 679987) (lf 679987)))) (node (node (node (lf 1089541) (lf 3244303) (lf 891806189405732906) (lf 1089541)) (node (lf 6375858207) (lf 1035926877187244043) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 9150639001836842729524) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 7453178237092054122508) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 95118293049477) (lf 3522869) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 1053958868151468043) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 7674539170375017906196) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 8264952076524132401176) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301325) (lf 1103492969715548186) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458690250) (lf 6789149499130388987926) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10268893321) (lf 981868290979348504) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 9150611967044938924060) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 7231817306008113594376) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 6789149504627947126816) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 8781559999676346351658) (lf 13221601413)) (node (lf 10805780625) (lf 1008906378532012043) (lf 10805780625) (lf 10805780625)) (node (lf 12819325103) (lf 8486466144289054965814) (lf 12819325103) (lf 12819325103)) (node (lf 15101305045) (lf 7305658327697637818380) (lf 15101305045) (lf 15101305045))) (node (node (lf 647215) (lf 3277119) (lf 647215) (lf 647215)) (node (lf 12349390984) (lf 1008926172358901850) (lf 12349390984) (lf 12349390984)) (node (lf 127008023109831) (lf 9150593986731289870426) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603336999258325028) (lf 7231862348601457147924) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 117110136283269) (lf 3457387) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 8412634115505134338072) (lf 3959857203) (lf 3959857203)) (node (lf 6375989323) (lf 134703462531120) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493627318350) (lf 855766399552307222) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 50031738740763) (lf 954848892238331932) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119897) (lf 9150539918246993887276) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832803989) (lf 765686706665242632) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 6272640672762163413028) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9739988966106397196292) (lf 3326241) (lf 8781541992974418231352) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 1008908580172857402) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 9150503897146556252218) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025195735) (lf 76972793659404) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5435957261) (lf 3244363) (lf 5435957261) (lf 5435957261)) (node (lf 6862972516324592599178) (lf 1053965467167572064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 1103473177297993736) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273252903) (lf 882786895388868628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387139475112869908) (lf 9150620972045170425880) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513262256791076940) (lf 1103496271203270726) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131407411994799) (lf 6125039693076896153626) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 837764098019508268) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 8633895980591412068404) (lf 2039993) (lf 2039993)) (node (lf 16577650839) (lf 5534689831825006821388) (lf 16577650839) (lf 16577650839)) (node (lf 16510730462) (lf 7305766427282834440228) (lf 16510730462) (lf 16510730462)))))) (node (node (node (node (node (lf 155653) (lf 991329) (lf 936838889426518052) (lf 155653)) (node (lf 88521223397525) (lf 963864887586111532) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8633913994989921583156) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 6272559594774731063308) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 10268844169) (lf 3227943) (lf 7453367415764194721854) (lf 10268844169)) (node (lf 1351717) (lf 1035930178205564986) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 828739304229896204) (lf 14967070935) (lf 14967070935))) (node (node (lf 5436088337) (lf 3457357) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1103489669972656136) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 7453313349478921994260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7896026202252887867526) (lf 3473785) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 7527082315773431414812) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791060496) (lf 134704133898320) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040960209) (lf 7453205266386399789082) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1138823) (lf 3260681) (lf 7453340380972290916390) (lf 1138823)) (node (lf 8117414155484147122316) (lf 918833289358835764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855786745484361882) (lf 8265123228703135580212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843353) (lf 7305586270103599759372) (lf 1843353) (lf 1843353))) (node (node (lf 42334217674757) (lf 3178801) (lf 999910174930747466) (lf 42334217674757)) (node (lf 15369412773) (lf 1117004866834595916) (lf 15369412773) (lf 15369412773)) (node (lf 14295802051) (lf 9150621000632472748108) (lf 14295802051) (lf 14295802051)) (node (lf 15101305041) (lf 6272568606372032331796) (lf 15101305041) (lf 15101305041))) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (node (lf 1062952877763625100) (lf 8412417942723020161048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1495239061920104460) (lf 1103492969312894996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925227) (lf 7453178242589612261398) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 819738704125280280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 8486457122796149047324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 7674674281662374150170) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 7453313361573549899818) (lf 1409392645)) (node (lf 10625473221738958618640) (lf 1116991671687872519) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1432179320012783646) (lf 7822338321638029361206) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610245001371) (lf 6789122472035066576908) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980976582794) (lf 3277113) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15503581351) (lf 981902372551442443) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 8486484176279750525014) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 720657307461222420) (lf 15504007363) (lf 15504007363))) (node (node (lf 83418980840614172431630340) (lf 3424613) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040452263) (lf 7822239225953552613400) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 1103475378200330276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941739) (lf 747680008495218710) (lf 1941739) (lf 1941739))) (node (node (lf 101715094446217) (lf 1026904287253135384) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 8486313016404165951532) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 891800691847594016) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3375389) (lf 909834881834975280) (lf 1105927)) (node (lf 1335331) (lf 1053942377423388726) (lf 1335331) (lf 1335331)) (node (lf 12685090977) (lf 8486484158687564480566) (lf 12685090977) (lf 12685090977)) (node (lf 14832738461) (lf 6789167508031340363788) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 1035947767908483083) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712327) (lf 8634103170363527299168) (lf 1712327) (lf 1712327)) (node (lf 1099008066820260004) (lf 7305658332095684329492) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7822230220957683957892) (lf 3260783) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 8634031073187070640152) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 1103490772705525816) (lf 14027448523) (lf 14027448523)) (node (lf 16040943847) (lf 8191246163922941165590) (lf 16040943847) (lf 16040943847))) (node (node (lf 120407060603027) (lf 1026906486276390940) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974297) (lf 8412724198492798189612) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 8781415865796572561416) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 7010528450110397169700) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 7453250308979743342630) (lf 155659)) (node (lf 103914386186389) (lf 1035922479140667403) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814563866) (lf 8486421107193269551156) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1761493) (lf 7231790286609372577804) (lf 1761493) (lf 1761493))) (node (node (lf 106507) (lf 3162411) (lf 909831585313407038) (lf 106507)) (node (lf 10773132750418740527108) (lf 1116994970222805003) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7453367388276404027404) (lf 1843297) (lf 1843297))) (node (node (lf 14026940557) (lf 3244369) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 1117018059967332363) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 134699302060040) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 7453367392674450538516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 8412526031313100505116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712335) (lf 5682227753418909384712) (lf 1712335) (lf 1712335)) (node (lf 1949904) (lf 6272640667264605274138) (lf 1949904) (lf 1949904)))) (node (node (node (lf 1204363) (lf 3195149) (lf 8191264187117543702566) (lf 1204363)) (node (lf 4228128799) (lf 981883680853491723) (lf 4228128799) (lf 4228128799)) (node (lf 12685107357) (lf 8486511179185817124916) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 6051225687487578062860) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3309873) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436549) (lf 981901273039798283) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714698912) (lf 5903651739295679725588) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14161207443) (lf 3440987) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 6715389545532692463640) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301387) (lf 1103475377260806166) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630363545428901930) (lf 7453205264187376533526) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 84122774184073) (lf 837753102903230488) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 9150548916650155622428) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107619411) (lf 7305586267904576503816) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7453376403172240179226) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 7453340383171314171946) (lf 4630683653)) (node (lf 10625756950164884619280) (lf 837769590141796363) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819325103) (lf 9150503894947532996662) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 7453205258689818394636) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 12416508069) (lf 1035945568885194763) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504854511622) (lf 8634085150467459645526) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8634112179769926238370) (lf 7453205263087864905748) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (node (lf 167129056133164) (lf 8633895965198249279512) (lf 167129056133164) (lf 167129056133164)) (node (lf 8707854109071898083468) (lf 1103483074916057126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 7453250300183650320406) (lf 1941733) (lf 1941733))) (node (node (lf 12416458905) (lf 1116976278524854283) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 9150404810258172526636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681647172) (lf 747672308155727880) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 7453367399271520305184) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3490077) (lf 111057654333488) (lf 581639)) (node (lf 3422871587) (lf 1116992772475125814) (lf 3422871587) (lf 3422871587)) (node (lf 12752191648) (lf 8486511180285328752694) (lf 12752191648) (lf 12752191648)) (node (lf 53332690034767) (lf 7453250294686092181516) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 90068884532267570048622602) (lf 1117012563684425818) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027366537) (lf 9150639026026098540640) (lf 14027366537) (lf 14027366537)) (node (lf 57731273482311) (lf 7010528441314304147476) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 8265123213309972791320) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 1103492972131467326) (lf 13893198023) (lf 13893198023)) (node (lf 1958119) (lf 8191264178321450680342) (lf 1958119) (lf 1958119))) (node (node (lf 981870491076804746) (lf 1116978478555529244) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416639129) (lf 9150611975841031946284) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248672278) (lf 7453340364479616499720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941693) (lf 8781415881189735350308) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7010591501604692099110) (lf 548883)) (node (lf 103914654638221) (lf 1116987273641295883) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 8412670159695316156468) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040023) (lf 8191020978444014092300) (lf 2040023) (lf 2040023))) (node (node (lf 1155211) (lf 3309867) (lf 8191264204709729747014) (lf 1155211)) (node (lf 12148056227) (lf 981896878281670732) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 9150539935839179931724) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510223393) (lf 7674755338759085572108) (lf 6510223393) (lf 6510223393))) (node (node (lf 936836693155217544) (lf 3375445) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 130303739125901) (lf 1117019160485757030) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058123378647646346) (lf 1103475376589717516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071983720075411622) (lf 8191264177221939052564) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 31338296188951) (lf 123154362793995) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772796967) (lf 7822239228152575868956) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 7305541231908302716936) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 6789167515727921758234) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 3326221) (lf 828755793683021866) (lf 1597587)) (node (lf 6375596059) (lf 1008905281906409524) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 9150611980239078457396) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 6789095450437302304780) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 1008922874092453972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 8486511196778003169364) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 693635709696950292) (lf 7181492323) (lf 7181492323))) (node (node (lf 1220629) (lf 3244383) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 9150359763266782461976) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 134700241584150) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411962027) (lf 7453223278585886048278) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 101715631349911) (lf 954846693215076376) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669479) (lf 8486511165991677591580) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586579) (lf 6125012661583527231496) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 8781559990880253329434) (lf 2040053) (lf 2040053)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 7674755355251759988778) (lf 11074084997)) (node (lf 10805813393) (lf 981884780365135883) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 8043744286519220420662) (lf 1564847) (lf 1564847)) (node (lf 14832853205) (lf 738667311682322444) (lf 14832853205) (lf 14832853205))) (node (node (lf 647179) (lf 3162431) (lf 647179) (lf 647179)) (node (lf 101166211170440) (lf 1117010364392734806) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430101703) (lf 9150639020528540401750) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727339076) (lf 6272631656766815633428) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 99516339626117) (lf 3359083) (lf 99516339626117) (lf 99516339626117)) (node (lf 167129056116752) (lf 9150422813661565763608) (lf 167129056116752) (lf 167129056116752)) (node (lf 6376005711) (lf 1103492970789290026) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 7453313350578433622038) (lf 15906676909) (lf 15906676909))) (node (node (lf 32437673631771) (lf 819740903416971292) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813337) (lf 8486421102795223040044) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295916741) (lf 7674593206973476683784) (lf 14295916741) (lf 14295916741)) (node (lf 2023607) (lf 909815092638990368) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1630343) (lf 3244321) (lf 7674728341350577111096) (lf 1630343)) (node (lf 12013838499) (lf 963872584167505978) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 855760899175481356) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1140957193) (lf 3342663) (lf 1140957193) (lf 1140957193)) (node (lf 129205167038635) (lf 1035951068658057312) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1103463281693196296) (lf 1663051) (lf 1663051)) (node (lf 61029942616103) (lf 7674611227969055965204) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 8634085116382599184408) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 1103503967650562116) (lf 16040714439) (lf 16040714439)) (node (lf 1958063) (lf 999881587628425238) (lf 1958063) (lf 1958063))) (node (node (lf 18143888236565) (lf 810742500255236140) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 8264961099116549947444) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 7674755336560062316552) (lf 14967038151) (lf 14967038151)) (node (lf 16577847487) (lf 7305739405685070168100) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7674674288259443916838) (lf 1138821)) (node (lf 6936696433977169445004) (lf 819754097556504628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221098) (lf 8043744285419708792884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101239449) (lf 6051207673089068548108) (lf 15101239449) (lf 15101239449))) (node (node (lf 1155085) (lf 3440941) (lf 8781650087062056714310) (lf 1155085)) (node (lf 12148121765) (lf 1035940071326973963) (lf 12148121765) (lf 12148121765)) (node (lf 11953940561512599404548) (lf 8486511192379956658252) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025212065) (lf 1071933684510949388) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (node (lf 1062952877763674276) (lf 1117021358502264843) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921869) (lf 1103472078591655956) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 6051225692985136201750) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 31337759285257) (lf 702645114081869848) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 9150404801462079504412) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843409) (lf 5903624711100845686792) (lf 1843409) (lf 1843409)) (node (lf 1666396739890462770) (lf 765696606027989018) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 872488965) (lf 3260687) (lf 909820588183650346) (lf 872488965)) (node (lf 1318945) (lf 1035926879670681652) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 7527109351664846848054) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 8191048000041778364428) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 112711552966797) (lf 3359031) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 1053958870366240852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9150621005030519259220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 8781343814799604269076) (lf 15772459235) (lf 15772459235))) (node (node (lf 29139004465157) (lf 3490145) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 8412526029114077249560) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 134700912214048) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690218) (lf 7010510428015306260502) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12416393367) (lf 1008889888475185176) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 9150620974244193681436) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 7453178234893030866952) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7453232291282698944544) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 891813885987192880) (lf 11074183301)) (node (lf 123705863905425) (lf 1008906381418037302) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292335) (lf 8634040096878999814198) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 7453232280287582666764) (lf 15101305037) (lf 15101305037))) (node (node (lf 81605370723245044590002182) (lf 3309887) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374600) (lf 1008926169741606923) (lf 12349374600) (lf 12349374600)) (node (lf 8486466157489704943750) (lf 9150612001129799385178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 7453223277486374420500) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 6641530511650192507012) (lf 3506539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 8486421091800106762264) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 134703730999344) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 7305793441184017317910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85231410240267290920763402) (lf 963856091493089308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405154423445291032) (lf 8265105209906579554348) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14295802005) (lf 7010528434717234380808) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188959098322862084) (lf 3195173) (lf 7674755362948341383224) (lf 1188959098322862084)) (node (lf 15235080355) (lf 1008908580441292858) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 8265096210403906191418) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 7231952416195958210572) (lf 15101321435) (lf 15101321435))) (node (node (lf 2214731785) (lf 3260747) (lf 2214731785) (lf 2214731785)) (node (lf 8633859947400709554314) (lf 1053965465221333003) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 1103475376321282056) (lf 58829979623499) (lf 58829979623499)) (node (lf 56631493189671) (lf 891794094777827348) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 118209782161559) (lf 3375481) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363446580124630417428) (lf 9150638986443679940632) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396644407632502292496) (lf 134703462809670) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040943823) (lf 6272613645666841002010) (lf 16040943823) (lf 16040943823))) (node (node (lf 1279039888305635348) (lf 918828891043889196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622809) (lf 9150404814656219037748) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 5682263784414951669772) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510730430) (lf 7453340379872779288612) (lf 16510730430) (lf 16510730430)))))) (node (node (node (node (node (lf 286725) (lf 25770786912) (lf 765703199339659302) (lf 286725)) (node (lf 88521223397517) (lf 981879286095626284) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 9150422829054728552500) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 666609713886167052) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1187977) (lf 3260711) (lf 7453376422963449479230) (lf 1187977)) (node (lf 55528894275619) (lf 1053944574500093963) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7305766414088694906892) (lf 14967070927) (lf 14967070927))) (node (node (lf 5436219409) (lf 3490125) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 1035953265466703883) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 1103490769484300296) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 7674674278363839266836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 963870386017198214) (lf 3506553) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101716973625493) (lf 7822230220953321111580) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 1103512764549021776) (lf 14027448525) (lf 14027448525)) (node (lf 15973843152) (lf 6272631660065350516762) (lf 15973843152) (lf 15973843152)))) (node (node (node (lf 1204359) (lf 3293449) (lf 7453367402570055188518) (lf 1204359)) (node (lf 8117414157133615890572) (lf 954862082686615563) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548475) (lf 8412697181293080428596) (lf 1548475) (lf 1548475)) (node (lf 2039961) (lf 7453160222693544607756) (lf 2039961) (lf 2039961))) (node (node (lf 42334217805837) (lf 3211569) (lf 1071967769371410506) (lf 42334217805837)) (node (lf 15369281669) (lf 1117004865827602443) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 9150639015030982262860) (lf 15369543875) (lf 15369543875)) (node (lf 15101304993) (lf 6789077440436839301140) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 8633778871607937433624) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 134700107366420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 6125039690877872898070) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10330428900450345598984) (lf 819738698689216523) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104703966975552176150) (lf 8634031075386093895708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 828747000811290650) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 7674674290458467172394) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 1116991672695062580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1432179319744348190) (lf 8265060179407863906358) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120410684874907) (lf 7010483400919983849484) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7527046286980775231620) (lf 3309881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503646887) (lf 1008923973335646294) (lf 15503646887) (lf 15503646887)) (node (lf 12027664488512300269574) (lf 9150566962934502342742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 6789122476433113088020) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8264961083723387158552) (lf 16040583343) (lf 16040583343)) (node (lf 8707800064226900869260) (lf 134701180649508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726117) (lf 765694403246637078) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268876937) (lf 1035911486507892760) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 9150395803058917769260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 909815090625511456) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3391773) (lf 909835981346619440) (lf 73735)) (node (lf 2617548835) (lf 1053942377691824182) (lf 2617548835) (lf 2617548835)) (node (lf 12752224440) (lf 8634058111277509328950) (lf 12752224440) (lf 12752224440)) (node (lf 8265136760400524181660) (lf 7010528436916257636364) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1433739) (lf 3227973) (lf 1433739) (lf 1433739)) (node (lf 58827831877675) (lf 1053962168901124186) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027382921) (lf 9150612004428334268512) (lf 14027382921) (lf 14027382921)) (node (lf 9003074083391570215076) (lf 7453232284685629177876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 9150539907251877609496) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 1103492971728814136) (lf 14027448519) (lf 14027448519)) (node (lf 1958123) (lf 891795196571336726) (lf 1958123) (lf 1958123))) (node (node (lf 120409073885339) (lf 1035913683047514123) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515703) (lf 8486511174787770613804) (lf 1515703) (lf 1515703)) (node (lf 65427317907527) (lf 909801896485978120) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007261) (lf 7305676355290286866468) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 286731) (lf 3227907) (lf 828753594659766310) (lf 286731)) (node (lf 103914386186381) (lf 1053936877918584843) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414162721943142426) (lf 8633995059783214399540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430150809) (lf 7305577262904345001996) (lf 14430150809) (lf 14430150809))) (node (node (lf 221195) (lf 3195179) (lf 7453376426261984362564) (lf 221195)) (node (lf 10773348923200854310916) (lf 1116994971498381370) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 9150611983537613340730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 7453376395475658784780) (lf 6510338129) (lf 6510338129))) (node (node (lf 10805715081) (lf 3260753) (lf 10805715081) (lf 10805715081)) (node (lf 1351104630041640972) (lf 1117018061242564708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 7674728321559367811092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 9150395794262824747036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206735) (lf 6124949611188743929864) (lf 15101206735) (lf 15101206735)) (node (lf 1933520) (lf 6789149501329412243482) (lf 1933520) (lf 1933520)))) (node (node (node (lf 1335435) (lf 3244301) (lf 909818391173873702) (lf 1335435)) (node (lf 6375612447) (lf 981883684142137396) (lf 6375612447) (lf 6375612447)) (node (lf 1548469) (lf 8634085131775761973300) (lf 1548469) (lf 1548469)) (node (lf 50033349713947) (lf 6125012663782550487052) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 81000834017453136398098442) (lf 3326257) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8412526040113556504708) (lf 981901276328181844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 8412697198885266473044) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683))) (node (node (lf 12013756563) (lf 3473755) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 6862963498122637312024) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323595) (lf 134700241125398) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 6272631657866327261206) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 101715094462613) (lf 918817891967762443) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 8412697168098940895260) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151171) (lf 7453160220494521352200) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 7674755346455666966554) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 7305793452179133595690) (lf 4630814725)) (node (lf 10625756950164750401552) (lf 837769595577647158) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564859) (lf 8265096208204882935862) (lf 1564859) (lf 1564859)) (node (lf 990912328639266970) (lf 6272631652368769122316) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647185) (lf 3473723) (lf 647185) (lf 647185)) (node (lf 11208532105) (lf 1035945571368353878) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 9150593984532266614870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3228009) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 9150404799263056248856) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 1103492970520854566) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 8191120063133374562326) (lf 1941709) (lf 1941709))) (node (node (lf 12416393353) (lf 1116976279800709144) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651826838) (lf 8264979109117012951084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922681647124) (lf 6789149491433807593480) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130743) (lf 7453376406470775062560) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122439) (lf 3522845) (lf 1071967769371164720) (lf 1122439)) (node (lf 6644097059) (lf 918836587893719098) (lf 6644097059) (lf 6644097059)) (node (lf 12617973920) (lf 8634085132875273601078) (lf 12617973920) (lf 12617973920)) (node (lf 53332690034719) (lf 7674611223571009454092) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 1026943869403299936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613961) (lf 9150621013826612281444) (lf 1613961) (lf 1613961)) (node (lf 57731273482279) (lf 7231889370199221420052) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 47832447000599) (lf 3359091) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 9150566928849641881624) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 1103503967247908926) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 909809595080851478) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983818403978) (lf 1116978477548142603) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515701) (lf 9150620983040286703660) (lf 1515701) (lf 1515701)) (node (lf 12618104419007622332438) (lf 7305793433487435923464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1810621) (lf 855774093315014692) (lf 1810621) (lf 1810621))))) (node (node (node (node (lf 548899) (lf 3293443) (lf 7231952430489609371686) (lf 548899)) (node (lf 121506840682637) (lf 1116987274916986924) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 8486457135990288580660) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761433) (lf 666609717644263436) (lf 1761433) (lf 1761433))) (node (node (lf 1269899) (lf 3326251) (lf 909835983359918150) (lf 1269899)) (node (lf 15369281699) (lf 1008918476045942860) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 8191264172823892541452) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 1117019159478976523) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 134699570036748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108012517094375590) (lf 8781559987581718446100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 31337759301641) (lf 126452897726475) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 7896026204447548293148) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206733) (lf 7453115184498247565320) (lf 15101206733) (lf 15101206733)) (node (lf 811091) (lf 7010528444612839030810) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 3162383) (lf 855777391849898026) (lf 1597603)) (node (lf 4228112407) (lf 1026919677798285323) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 8634112153373526245428) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 7010456379322219577356) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112710479126669) (lf 3473717) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 1026937269984591883) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 8634085149367948017748) (lf 15369543813) (lf 15369543813)) (node (lf 6913024067) (lf 7305604288900155785236) (lf 6913024067) (lf 6913024067))) (node (node (lf 29139004497941) (lf 3277151) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 6862999526919656341528) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 1103475377529241626) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411765419) (lf 738672809240461334) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805780631) (lf 963853888912556043) (lf 10805780631) (lf 10805780631)) (node (lf 135802102669463) (lf 8634085118581622439964) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 6272586614173472079880) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 936833391868379162) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 8191264189316566958122) (lf 10000375941)) (node (lf 123705863938193) (lf 981884783653765174) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309487) (lf 8265105215404137693238) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 6272640659568023879692) (lf 14832853197) (lf 14832853197))) (node (node (lf 385055) (lf 3211583) (lf 385055) (lf 385055)) (node (lf 12349391012) (lf 1117010363385823243) (lf 12349391012) (lf 12349391012)) (node (lf 15503843527) (lf 8412724223781565628506) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727339044) (lf 738671705970737172) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 117108525670533) (lf 3391851) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 7896125281440327368728) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 134702925594672) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 828744801788035094) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 837755301926486044) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 9150503889449974857772) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295916693) (lf 8191102041038283653128) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 8781559994178788212768) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122313) (lf 3277089) (lf 7453376419664914595896) (lf 1122313)) (node (lf 15235063971) (lf 981886979388424203) (lf 15235063971) (lf 15235063971)) (node (lf 6644342851) (lf 9150620988537844842550) (lf 6644342851) (lf 6644342851)) (node (lf 12913153249393488019486) (lf 891789696731316236) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 2214731789) (lf 3162443) (lf 2214731789) (lf 2214731789)) (node (lf 129205167055019) (lf 1035951066443415563) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 1103464381204840456) (lf 50033081294923) (lf 50033081294923)) (node (lf 65427989127239) (lf 828743699055116308) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 84023517546408279848181766) (lf 3506547) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339638464533) (lf 9150593950447406153752) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040845519) (lf 134703328591940) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 1071939182069088278) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143888236557) (lf 819749699509993516) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 8412535051706494795828) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 8191264170624869285896) (lf 14967038103) (lf 14967038103)) (node (lf 16577716415) (lf 7453313358275015016484) (lf 16577716415) (lf 16577716415))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8191183122324250886182) (lf 1204357)) (node (lf 8117288054694580748428) (lf 837768490630152203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221082) (lf 8265105214304626065460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040021) (lf 6272568601973985820684) (lf 2040021) (lf 2040021))) (node (node (lf 24740957921293) (lf 3457325) (lf 8191291228506517274698) (lf 24740957921293)) (node (lf 11611185285) (lf 1035940073810214988) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565910645915652) (lf 8634085144969901506636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321425) (lf 5682272796012252938260) (lf 15101321425) (lf 15101321425))) (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1062944631225090188) (lf 1117021359777448042) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 1103475377126588436) (lf 42336231399437) (lf 42336231399437)) (node (lf 197919140266084) (lf 6125012669280108625942) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 31338296188937) (lf 774702708119928856) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307680295) (lf 9150503880653881835548) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206673) (lf 6124985639985762959368) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 909811792090628122) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 93465468076074) (lf 1409359877)) (node (lf 53328528777241) (lf 1053941277911760948) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148511) (lf 8264979114614571089974) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 693631315408535564) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 6346382602072256233604) (lf 3408183) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282290339) (lf 1117009264881107028) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 9150639019429028773972) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 6051252713483388846100) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 8486313005409049673752) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 1103490771094913056) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 7305658333195195957270) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88520954912905) (lf 1008889885857349643) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 9150638988642703196188) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 6125039683181291503624) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7674593220167616217120) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 909828284765110320) (lf 13221666949)) (node (lf 15100813465) (lf 1026920777309929483) (lf 15100813465) (lf 15100813465)) (node (lf 12819341497) (lf 9150548930943806783542) (lf 12819341497) (lf 12819341497)) (node (lf 15101304989) (lf 747674510937079820) (lf 15101304989) (lf 15101304989))) (node (node (lf 1187979) (lf 3350935) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 1008926172627337306) (lf 1400875) (lf 1400875)) (node (lf 14027382981) (lf 9150621008329054142554) (lf 14027382981) (lf 14027382981)) (node (lf 125909316706469) (lf 7674584206371291693076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822122132367603810436) (lf 3539307) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 9150503878454858579992) (lf 3691405347) (lf 3691405347)) (node (lf 6375989319) (lf 134705073340464) (lf 6375989319) (lf 6375989319)) (node (lf 1648378493627121710) (lf 7453367393773962166294) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 85232590831888008332066826) (lf 981870490002604060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405189058262892568) (lf 9150548925446248644652) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9003002017000365523092) (lf 7305676339897124077576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121032761) (lf 7453232293481722200100) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1188963496369373188) (lf 3227941) (lf 8191264197013148352568) (lf 1188963496369373188)) (node (lf 12013887651) (lf 1026922976333217803) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 7305739392490930634764) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288473609) (lf 3342667) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695816810634) (lf 1053965467436007520) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 134699301601288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 909808493555744788) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118209782145171) (lf 3408249) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 8264916049926136627228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1513254010252525584) (lf 1103512763877933126) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040943791) (lf 720660605996105754) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279039888305635340) (lf 918828887084204043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622809) (lf 7527109350565335220276) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 5903624713299868942348) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510599358) (lf 7453376408669798318116) (lf 16510599358) (lf 16510599358)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 6789167522324991524902) (lf 548869)) (node (lf 121506840682651) (lf 1008900880973791243) (lf 121506840682651) (lf 121506840682651)) (node (lf 1414164371814629418) (lf 8043699249423435006004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798001593970114710) (lf 6789068428839538032652) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1253513) (lf 3309863) (lf 7674755366246876266558) (lf 1253513)) (node (lf 55528894341157) (lf 1053944576715079738) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 14967038159) (lf 7453340366678639755276) (lf 14967038159) (lf 14967038159))) (node (node (lf 9731940489) (lf 3178833) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 1053967664244621323) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 1103492968507588616) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941383) (lf 7453340371076686266388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 963870385950048390) (lf 3539321) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085573325) (lf 134705073422430) (lf 123709085573325) (lf 123709085573325)) (node (lf 1949932) (lf 738675004505620506) (lf 1949932) (lf 1949932)))) (node (node (node (lf 1335431) (lf 3326217) (lf 7453376409769309945894) (lf 1335431)) (node (lf 2214846491) (lf 954862086377865268) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 9150566944242804670516) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867253227672) (lf 675616916899020812) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229502117) (lf 1117004867103031372) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 8265105231896812109908) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 7010438369321756573716) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 9150287705672744402968) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920055308) (lf 1103469879702585366) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 6272613643467817746454) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10330428900450345582600) (lf 819738704393715736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730988573316399126) (lf 9150539909450900865052) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107603027) (lf 6272568599774962565128) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7453340374375221149722) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 828755796904312874) (lf 4630618117)) (node (lf 10625756950164884652056) (lf 1116991671687872523) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11732412989545260630046) (lf 8486421108292781178934) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 7231844329804901122060) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 139275) (lf 3359035) (lf 139275) (lf 139275)) (node (lf 127005875364007) (lf 1008923970718318603) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 8412724221582542372950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 7010483405318030360596) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (node (lf 1071961176664260774) (lf 8412535036313332006936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 1103492970386636836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 6789167513528898502678) (lf 15906726093) (lf 15906726093))) (node (node (lf 12416393365) (lf 1053925885017407512) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8043744303020015894674) (lf 7453223270889304653832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 7453313356075991760928) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3440925) (lf 936859778536783920) (lf 188423)) (node (lf 2885984291) (lf 1116992772206690358) (lf 2885984291) (lf 2885984291)) (node (lf 104466222612640) (lf 9150566945342316298294) (lf 104466222612640) (lf 104466222612640)) (node (lf 1826911) (lf 7231889365801174908940) (lf 1826911) (lf 1826911))) (node (node (lf 1695883) (lf 3342661) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 1117012563415990362) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630345) (lf 8634112177562782056544) (lf 1630345) (lf 1630345)) (node (lf 1099008066820014244) (lf 765693303735009300) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8265105198911463276568) (lf 12550856883) (lf 12550856883)) (node (lf 14966989007) (lf 1103489673596534846) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 8781541974282720559126) (lf 16040943823) (lf 16040943823))) (node (node (lf 120409073868947) (lf 1035913685531148316) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 8634085127377715462188) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 7305739390291907379208) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 7453250307880231714852) (lf 2007229) (lf 2007229))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 891803990382477350) (lf 548875)) (node (lf 88521223348365) (lf 1053936880133685292) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559979) (lf 9150503893848021368884) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843415) (lf 7453151215494289850380) (lf 1843415) (lf 1843415))) (node (node (lf 352267) (lf 3244331) (lf 7674755369545411149892) (lf 352267)) (node (lf 10773348927598900822020) (lf 954875280517398604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 891789699013197836) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14026940553) (lf 3293521) (lf 14026940553) (lf 14026940553)) (node (lf 103915460059301) (lf 1053968763756265483) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 1103466580496564236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1108016365720846534) (lf 7453376399873705295892) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 31337759301653) (lf 3383707) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 6863008536317934354460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 6272523563778688778248) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 7453232287984164061210) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3260685) (lf 8781559997477323096102) (lf 1597579)) (node (lf 2080595991) (lf 1008905281637974068) (lf 2080595991) (lf 2080595991)) (node (lf 1548461) (lf 9150593965840568942644) (lf 1548461) (lf 1548461)) (node (lf 1558297154224275530) (lf 6272586616372495335436) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 86321394720901) (lf 3375413) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 1008922873824018516) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 9150566961834990714964) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 8264916047727113371672) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 1103486372377247766) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245323) (lf 738672805482364950) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10268893333) (lf 918817896196046872) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 9150566931048665137180) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151123) (lf 675614717875765256) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 8191264180520473935898) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 7453367404769078444074) (lf 9463472261)) (node (lf 88521223381137) (lf 918834388870463542) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819292335) (lf 8634031089679745056822) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 7010501415318493364236) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 253963) (lf 3506491) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 1053959969877868630) (lf 12416508041) (lf 12416508041)) (node (lf 14430036163) (lf 9150611998930776129622) (lf 14430036163) (lf 14430036163)) (node (lf 57731139264581) (lf 8191075026037589147668) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117108525703317) (lf 3309929) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 8264979098121896673304) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465227) (lf 134701583302698) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 891795194289455126) (lf 1941677) (lf 1941677))) (node (node (lf 6789122479188201341064) (lf 774704907143184412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 9150422824656682041388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531270608053633044) (lf 7010510420318724866056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 7674755349754201849888) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 3178785) (lf 7453340390867895566392) (lf 1237127)) (node (lf 11208532131) (lf 954865381221548043) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 765688909446594572) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 927837190414745734) (lf 3260743) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 102816082665643) (lf 1026943867054456843) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712265) (lf 9150639028225121796196) (lf 1712265) (lf 1712265)) (node (lf 65428391796839) (lf 7305676346494193844244) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 47832446984211) (lf 3391859) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 8412724187497681911832) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 8781559988681230073878) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 1116978478823964700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 9150638997438796218412) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 7453367386077380771848) (lf 14430134471) (lf 14430134471)) (node (lf 134156258083004) (lf 909817289648767012) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305739406784581795878) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 819754097288069172) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 8634031088580233429044) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711868569) (lf 8781316788803793485836) (lf 16711868569) (lf 16711868569))) (node (node (lf 1400971) (lf 3375405) (lf 8781560015069509140550) (lf 1400971)) (node (lf 125905692565667) (lf 1026932871938015243) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021381) (lf 9150566957436944203852) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321437) (lf 909804097522712588) (lf 15101321437) (lf 15101321437))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 1117019160754192486) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1103489670241091596) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 936830093333495828) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 18143619751945) (lf 136348770959367) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638441930775) (lf 8264961085922410414108) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085556881) (lf 5534689829625983565832) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 7453250302382673575962) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 882798990016774186) (lf 7158066364012550996100)) (node (lf 6375596055) (lf 1026919680415924276) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 9150620987438333214772) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287405265141786) (lf 7305604284502109274124) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 112711552868493) (lf 3506485) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912192639614982) (lf 1035944469373550603) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 7453178241490100633620) (lf 6913024035) (lf 6913024035))) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 7527082313574408159256) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 134700509560858) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 747680004737122326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 101715094462601) (lf 981868287690473483) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 9150593952646429409308) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698586323) (lf 693629112627183624) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 7453223284083444187168) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 909820590197129258) (lf 11074117765)) (node (lf 15100813469) (lf 1008906381149601846) (lf 15100813469) (lf 15100813469)) (node (lf 12819325111) (lf 8412679167994082541622) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 6789149493632830849036) (lf 14832853149) (lf 14832853149))) (node (node (lf 647199) (lf 3244351) (lf 647199) (lf 647199)) (node (lf 11141415048) (lf 1117010364661170262) (lf 11141415048) (lf 11141415048)) (node (lf 15503909063) (lf 8486511200076538052698) (lf 15503909063) (lf 15503909063)) (node (lf 13134550210374361710628) (lf 6789140490831622602772) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 117110136348821) (lf 3441003) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 8265060162915189489688) (lf 3691421747) (lf 3691421747)) (node (lf 5302214727) (lf 134703328297008) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7453340372176197894166) (lf 1957999) (lf 1957999))) (node (node (lf 32437673615379) (lf 918820095219302428) (lf 32437673615379) (lf 32437673615379)) (node (lf 66524279136281) (lf 8265096202707324796972) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832804037) (lf 8781397851398063046664) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 936836690403262496) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9739988966106397196292) (lf 3293473) (lf 7674737348549831868472) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 981886982677020730) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 909804095509233676) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 3288473613) (lf 3195211) (lf 3288473613) (lf 3288473613)) (node (lf 129205167022243) (lf 1035951068926492768) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 1103469878763061256) (lf 58829174317131) (lf 58829174317131)) (node (lf 65427989127207) (lf 855765297221992468) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84023517546408279781031942) (lf 3539315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112869924) (lf 9150611964845915668504) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1712209) (lf 1103492972668338246) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 6051252716781923729434) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 15944730714125) (lf 837764092583575563) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 8486322028001467220020) (lf 1515673) (lf 1515673)) (node (lf 14430036119) (lf 8781559980984648679432) (lf 14430036119) (lf 14430036119)) (node (lf 16040845503) (lf 7674674287159932289060) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 828753597881057318) (lf 1335429)) (node (lf 8117414157133615939732) (lf 837768496066019380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844155546) (lf 8634040095779488186420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1745049) (lf 675616913140924428) (lf 1745049) (lf 1745049))) (node (node (lf 42333143965709) (lf 3506477) (lf 936859780147445834) (lf 42333143965709)) (node (lf 15369347237) (lf 1053954470104891403) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565911115702276) (lf 9150593979034708475980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321377) (lf 5903633724897170210836) (lf 15101321377) (lf 15101321377))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877763674252) (lf 6641530511643681980440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 134700106907668) (lf 44535388872717) (lf 44535388872717)) (node (lf 197920146923622) (lf 6272586621870053474326) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 10330320810210796666888) (lf 810731504870522904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307581975) (lf 8265096193911231774748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712273) (lf 6789068426640514777096) (lf 1712273) (lf 1712273)) (node (lf 2007267) (lf 7305739400187512029210) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 1071950177184907306) (lf 2483101701)) (node (lf 53328528777233) (lf 1053941275965161483) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732412989545260630046) (lf 8633913996089433210934) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7526974222789667537028) (lf 3424567) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15503515811) (lf 1117009263874179083) (lf 15503515811) (lf 15503515811)) (node (lf 56630151012419) (lf 8265123247394833252438) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789603) (lf 6125039689778361270292) (lf 15369789603) (lf 15369789603))) (node (node (lf 83417800140907063963435012) (lf 3375461) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 9150395792063801491480) (lf 16040452267) (lf 16040452267)) (node (lf 130305886822541) (lf 1103492970118201376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1062978719843958954) (lf 7453232285785140805654) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 101715631349909) (lf 1008889888743620632) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 6862999537914772619308) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134467) (lf 6789122469836043321352) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7305676353091263610912) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221798021) (lf 3277083) (lf 101162049536048) (lf 13221798021)) (node (lf 15100813457) (lf 1026920779927552054) (lf 15100813457) (lf 15100813457)) (node (lf 12819341473) (lf 8265123229802647207990) (lf 12819341473) (lf 12819341473)) (node (lf 14832804045) (lf 8781397853597086302220) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 1026940568519524363) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630405) (lf 9150639022727563657306) (lf 1630405) (lf 1630405)) (node (lf 130307497435301) (lf 6272640663966070390804) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230220957885309074) (lf 3162479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 8265096191712208519192) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 16442523696) (lf 7449731143) (lf 7449731143)) (node (lf 1648378493358686254) (lf 7453376400973216923670) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 8265123224305089069100) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 7453250292487068925960) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484920) (lf 765702099828031524) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1188963496839159814) (lf 3162407) (lf 909828286778523704) (lf 1188963496839159814)) (node (lf 15235113123) (lf 1026922978950807610) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 8265105217603160948794) (lf 14161584323) (lf 14161584323)) (node (lf 15101321423) (lf 7453313345080875483148) (lf 15101321423) (lf 15101321423))) (node (node (lf 5435957257) (lf 3375437) (lf 5435957257) (lf 5435957257)) (node (lf 8633913990596238000266) (lf 1117015861950873696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 1103483072902791176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118798886) (lf 936830091722620948) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 819738705199775878) (lf 3424633) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387139475112755220) (lf 9150359765465805717532) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396644407632502292496) (lf 1103496271471706186) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 6789122479731647971354) (lf 16040911055) (lf 16040911055))) (node (node (lf 1279038238836817932) (lf 918828891312324652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (node (lf 15973728446) (lf 7674755351953225105444) (lf 15973728446) (lf 15973728446)))))))
set_option maxRecDepth 524288 in
private def p42845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1948e25269860a0d22912c1912449499e41a80daa4cb0c9c931c82112f249864538350a4bf207403d525d8806110a8b2d1650569491692280da92df26344b7879a96c7029c5b18886a4b70ca41a8525992f2495e410807ea49f01949275255880610fa929c0fb24a3019403f524f807e01da926c19101f60ca48b8524b80ca010403c524981fa0d42923c68f0b0145c603291b3126e221c1598011000a45c28d9c065104a21348d951a5a34a0ae2922c83b2487259446c51778d1e036c8bb824aa303005c06d91811015490649b8892a30f025c8c3523f80de17d40c052398462023491c523d92f2239291dc11f23f923ce46e88f2a47310fc0ed923791b648d649b8860a29b453490452338aa24862918c83701b5460e20180db2306076a865c0db0b02432c41a4843807a019407d81f300f2210c09f51f3a3e6090a917c06501e6029c03c922da3e220b2915c11b02e10b9e20182e6a45316ac3348630a44f023c17348c9931a2322912c06501f608a41218171235221ca911c9651121488648888dd1065487e053921d91262d8e49b8830964b2c9409a813917492c965b1813d1649486e49b8814a2f345e41244929931a24a24bfc98112fd486641e80da922b263448a521786b20de290ac3590811484e19f8786a42309a48e8d1d122c1483e4bc888322c1483613482ed111a482e4c588a506a148261ac8376a40f476c43f520587ca1192901c10922b5210e421898b103d48062b480eea3ff041c8ce51fd80de0ebc0bf51e986b247a28fdc0db230222328fcc989111547de0c88076a3eb25e444151f390e647c64bc8820a3df07cc12151e180d247828f6c191048547ae03380db234e05da8f4c377228e1022463c98f118d203e441880f12c21d6a8f3c30523cb0ba48f1c88d235e0d328f0c03d00ed20ae4c5882a83b320d444580db03b20bb2404c88b1012228c1a551df8daa45a63cd9169127d477606d883523b720248ecc8a306a1475e02b80bca3ab0cb48af51d3811e01a413491bb23a30ba444091cf931622328d2d1a51105473612b846ca39701a48dd51c986160d328cec093009e02f240bc87f110e202440b881d11e246728e3c83901b5471606d883510722024407881d11da46768ce807aa38725e447651c190fe46ea8dfc4712376131c8dec887126e23c28ddc269056946e623b84c6a36f11dc2f384cca36b019c07e819501b620d441c8809101e207442491b380ee000c0b851b1814e0d2441591af931622928d6c0992357158c07751a3a346036a8d4c9791091469e42491a592f220e28d1c83b21be05c28d0c34f233f205c455519d800e131a8adc093041e456a8cdc989108d4666033803f01f606448cbc07722bb036c8ae881ca32b040406d88351012228c8c9c32d06a146464b2885ea31f0c0c1a4516da2da21fa8c6c22f02e1462e4c4887ea313262c42d518784e20c02474c98911d1461606d918390b646064c58836a2ff21bc122517d80d20acc8bdc24310fe2624437517981b645de8ae886e83db02540f65175823e05fa409c24310ea204c4548350a2e7212c4b28884a2e305c403b916f908e45b64c4881ca2d7262c4215169931e25b28b1c09722c5459e40b888692ab26344aa5165910e036c40b883ca2c70cf417e41ef812a07ba8b0c269056507be09381eea2bf0d2406d88a322bb262441a515b80aa02f28acc2a321e1455e04a81eea2ab1dac3fd5147a28e231a8a9c27904f61ec2887c4310cc6443a8a8c0b50a95453e0ea81faa29b25f4458c98d1161452e3dc835f0711452686c80369177263c45d5147931e22ba8a2c5a70b99450e0b683a292e325c43cd51418e9a44fe2cc8788a27b1734433c867122f260448b4927924e263c431513b8f921fea89cc16d103318c44948819124217aa89bc3f910ab1f243f0c7b30fc1206e40d8854a26b1fac3c351338e9a1e32898c631081224bc49e88cea25f244c896c98f124d44ae12f80eea25318c4893c79b125626044b851259226247e4c7891ea247107420f836d05f544861bc911f916e206c48d85cca23b444c3d8511b86f2446643388b3930222ca88bc25f08d144562d58630a22700c401986caa22309fc19f82faa21f094c05a8220a21b1f1c0b685eaa1871e7c861510b88621fba884c33d05f1441e19d82faa20b197c3a884b70a81440e2d285caa20309cc1388420a1ff107421090fd812e09c419e82fa861f09c418782f8a1f7113420e50f98c0617ec09850f78cb6098287ac3830246056a864c483219143ce04c856b09061452878c7b907da10b41c350ef869a21fc4c488a2a1db10a421050eb8ae2180c34450e986560d3c22188a321cf262446950e5885e1fba871c0e304c1438647790df92ca212a86ec42706c20e1a86dc0e701d600da86cc27304ea1ec286bc57501dd171e09285c6a1ab159c34450d3821a06c413050d18352047c0ae50cf8cb6152a866c57b11d2432e4c48906a19302642b5850c8d4f1a9c3f746998d321fba34dc2610d361fba863c09908fa14a42b1850c85330aac14c8036a18b198c21b87eea18710c4860c6630fdd42fe19f82fca17b09dc17c50bb89f61caa85cc97d128326344a050b78eaa42d632d87eea16713ec31a50b18e1642aa2cec59d01dd42be09781eaa15b16e42dd8036a15709dc19d82c8a15319a4853c5ab0c5d) (q (ReplayFast.packedGroup 6 0x7c40ed885f12ca224417682671fba0b44967923883b3041c195919d23ae0c0c8f1407f8576084481190611f4e412c6f58f570652023496a826901fa01fc0c8818d1f923c1c08491f680ff110c08d822f01fa09a4046832900d20764783807f0d3615fc7e4469b80aa35ac0498109037e456c05f83030eaa0ba44249089085e1a6a03fc1d91e0e03f403481f1041e3f2403f8835845e03f48f944db81fa01fa0ecc11b045e03f4134808d065201a401e91e1103a2624403884710fe076400b8173056a153423784bf0bbe421403984da888708bc07e8269011a0ca42218fc9242207c40f98f070aff47940c880fd065201a40498303060a3fec02b80bd018a037c071810b0a2e0e14843857f211220d44bc883901b6154484292570be6136e034807f09b6207437489892381495e01a8033055a44140b14835832201a492b457fa576154c34788351312241c2bf52118322046c117808d00d2077492c885c888703f4134808d06520424221818d1e0e47de8ad830323c9110e08d822f01fa09a4046832900d2110c1749259111d110e08480fd011a024c181830524063fec783805723c202f440e81f1131221640ee421185760844808900b1ba23e3c79f832b011e100c118811b23ee076c9088fbb032249cc446898b11aa110a939c0fd00ca023c19582ed000a498c03b521183e20cac084921123ad491634f8688a42322344c588d52421475e047809305da0bac133830323ae3f72424c88f111a25e44c58849106e4ba40b951f781fa0194201808f0656217442f897912ca208444882ed05d60014181924523ee3eea922c065240649cc77243f1823608c407e80650806023c19583f103be076c0f8924520564a8c0c88fbb02124b6a951c23101fa0194201832b2456211c4c4881d00ca023c8d9893711264a8c17652db8312234a922d24502ee213496e8446a48b19bc906d245088d0fc6032808f10ba217c4bc89651092224491582eb032206341818fbb24063b92108c2bb066a08441cf8f231ea236b47a5808d01fa100c9064211866a01a41088dbb1f3a3e5c79180fd011e09a411a924d22c245c47c18883031a25e475b888f24060c0c1744211866a01a404692ed04620cd481d8f4b1bbe493407e8fc125b645c4084904303120634778820f11a60fc410852e58bb60592469c69f04c10aee97282bb11a640448058dd11f1e396c195808f080603f418382eb111a262c45292e186560d3a908c32b0885234e1cf92e11e450aee972921125ca234c0468231057640448058e5b0656100c18382eb11b722344c588d524a90aee118808d00d20cd446d8de520763d4473b840304d2046c079803b05da223c4468979131620344248883106e005c0bb82bb01b64bce23784bf0bbe1ba42a692f1a0ca4bbe03984da91b70cd4034808d11b64bb6201826925d70bb4907888e91b708c47a58ddf249a03f47e083f182360cd40348231011a18a446d90550d3e0fc434485df088a05dc8d488d691b7046c19a80690462023422288d711b625e449b8849107a05dc974c66f01b54b9681190611f4e412c6f58e8706520234971c26901fa48de18391e491a74b9446992119f1e3e7471c8f9700d20cd404583072421234e972808d04624b8c118808d066a234c81d8f51080609a408d81df23b7488c17648d3866a08c491b80fd088a476c46943f180d215342b88575234a414437e905884233bc410892e718c90846327864b0b8a16f42db86a50422057c1f88626a46f08c40468ddf1b5a100c92a811b246e077a973c7650ffd4b969728f8f073e3c8a972c08d04624b84971d01120163cfc72d832b0806046c18381df05d6488e911885ea5c3023419a839f1ea236b47a58e2501fa100c134830725bf478c17652dd926e236a96dc33504624ac47a58ddf25b303f40ca9170a5630cd403482312562495291ad235110d4b5e3f68464a5ab408c8308deb1eae41bc19480fd032a4b4e11792d1873245c2967d2cf1e7e0e5c80c52cf873e0e547a948fd91ba23f2966c5910a814b2e4c4885896c70ca407b9161060e2d8a90dc0172436221a964c03309754b1e37c9164a58b00d425d51fba3f60bb2961c10506a142fe04b90bea5830c148af52bf80d20ad295ec4ef0f194aee082855301b520ee41d80daa5730c6c1688464a56f13b42a052b58ace03ba959c26505654ac690788d6908b259442252af80ca465a956c59b0f194aae1cf9160a55323a440e52a7a31223aa952c32b23b949be23b926ea543019495052a3800a01da950c19d00ee001415951a5a34a036a94fc32f22c123de4c588f68a230264288529d80ca036c41a8989103a01ec0029164a5371a3433952998a2e15f28d3c0db234e05ca476c0db106a20e44c48979103a23b403c800709894a4606d8835107226244bc881d11da4a4426245158132145294bc5770f194a562b38788a5270194948c00700f54a3e1cf9170a51b0bb400881daa51700ec05548d992ca2364221528981b620f449b89670ebd4a1e03d9285a3e2223a941c0fd0aae47128dcc54f00ca46e2940c065098d49fe2ae925ea4fb03f42ae86f9238949ee06d88351312241c2be5279a36649de49b88ab06a149d62cc80ee907f20fc06d525f81b620d44c4925ea4e7063403c527180ca06440b9526f8e4a1402936c68f219549ae8f8890aa38b) (ReplayFast.packedGroup 6 0x3f9c1329057020e024c7e081011f2e0234778811900920ad4181919d0182198c10f883d8fd64af225fc231011a01a4195806f036205fc08a811f097e39ac41e9043072a415c45582b923a31be48d7c4e720a122ae07b88878656481a41ecef1008603dc1688fe720ae099418582b4897f01bc0d8817f003a00ac0c28069065640ac10a8213097e09947f382d12086415c1ca84ef20a604141a888a7115625e449b8883107a0ae495d86f9235e415225fc06f036205fc00e811f022a00ac0c28069065612fc82183950566221c49b883d09de414c08292bb01b641542a891af8c06414225fcef1021a354c1688fe720ae01243f784ef20a6041415a83030e9a030215ac0690692457c4538979101a21f44418017051a0ad425f86d122fb4144270904e91b70cac047826911b645f48d78e391f060c1c1a7c2e9111a262c452834ea35f09a4047832b08060bb48e8888f12f2220c034832b235e458418383951cfd48ae08a811f216e487e90f81f503e6383a90fce4b03ee3b2a8e8c26923a20c1c18291f785a239428e8c1b70656023c20182ed111a262c452888f12f221f41a78e4b01ee476c0fb91d100a23b2a8edc08f08060bb44498937106242dc00180a6869f0cac1a751d183e2392c0fb8ecb023e056c1b983851f6e0114145517da3a211ac134808f06560b447c4830522fa0ba28e8c269011e01a4195840305da223c4bc888323a242dc08a811923b647dc908c39522c147de0378f03035605fa8edc06f036e05fa8e8c10704d207c48ce830322f946be446898b114a223c4bc888300d20cac8b083951f8e0d3e080834ea2fb22344c588a5111e25e4441806906560ad4970810502023f3c596cfd309ca1be47e648db84d2023c195806f036205fc08a8129023e108c8be8b2d11b638e2596c1b104d2023c1958403216e0bb4446898b114a4ac41ca8b2d1cfe07dc7814b2d85a2118c1f68319165a2efe18383051ca12cb61a48b2d177e03dc09a8e0ea2fb01bc0d8817f003a04a408f8115005600c40c28269065640ac0f88215042642dc8be82390bea3eba8becd3904d2023c034832b22fa3e841c4839522c2220c4bc888f05d20434181830501823e241568751095e13bc2a0517d84d2023c03482d11f123ec418291d305d21be44468fab1316180c27288371f5e4aec7d650b7811e08c420191db03b540ae086919d017e10bc3aa92b890970cac8058f8f011e08c4201884b1f7604044728e5b060e07d41758893126e20c443091f691cb040420182310656041c4729019216e0c0c8ce81f121aa0924121818903323b94277811f205248fc347902aa1ab023c43a887112ca262c448885b251942de195840302021a6e047869a91cb023c1688fdd04ce0c1496f487fa35e2232425c08f00de06c40bf80310056007408a8129023e3b944258e5b01ee0c1c02181f710bf487c175484b821a353442590d3233a02fc21790b6909704340478d4d03e2084c0ed885d10be25e44b288e511220bb41758015000a099c1818fdd01820b4428b8389055a1b34257849b204901fe03f887f204641847d3904b1eae0ca4046822f04d2212c7e4810121aa3a1c18381f505d2224c49b8831014e01147fd82d120de0e640c9917ca1ab3e9c4258fc9020209a4117808d0652041c908906f0732064c8be90d523a148467d3884b241f3f2404691e7020247428f3c30505a23fea8e8c26923830ca48f2484b823608bc046884b1d0e0ca4046826911b70c1c174888d131622948e8484b8652212c83782d111b63fec8458105060a421c8e984e50df24212425c269065201a41cc9161110a2594441884b12f205c4447818f05d23c1c181920291b709a419482d123ce3fea43fc87f1f3a404481d8f51011a08c4201833504d20e7c46d82ec90ff110c43f91c11f2e3d2c73580f7073e478e118808d00d20cac27784e720ae414c82885510df246928e0c32b011e09a48e08f231c4a100c176888d131622948f151f7814e000c0ed51e3860e474607b834ca3830e7c134808f00d20cac8e08e39060e47428e0c39f04d2023c034832b08064baa43fc32b20163e3c72d808f080603dc183869ba3c60baa2bfd02909ca409a221c32b03b201a434d8f971e960234118839f088615fc7e081010326410c16884ef09ce415c7f3905320a20994423c551258d15fe42391c10afd211e0c4804f020e024c821818f1de2083c90184ed09de02fc87b88398eaa15022bfc11b011a01a441c888710fe24dc4c4883d109a218445180db02ee15342ef857f03e20774314866f248a4152221c443108e2624451832b06a24706082915b89de414a41cc06905a24acc7f3469b86561a6c7918235073e20e4424915b02023e0a41cc269011e01a40839161110625e444782e906060c147c482d11f42064c0c788391f05456e1cf823504d201a419588491f06483c047810710e6223c12182e921ab07c4181919c909309a40478069020e45844438883126e25e4426888f02e20ba408b83031073456c75b469b84d2023c034832b08060bb4447888d12f2262c44188a50d360414955826900d20cac7b48f6d09ca0ad437c8f5e8d3701a41959161259e0e7c16892691e6515fe083918f2339110e1188069073e48aa0eccf8f03b20aee08284ef2051084635090d483b33cfc08d82312016100c047832b03b2))) (q (ReplayFast.packedGroup 6 0x19411380fd032e00f40f98076a21301a494f51078236019c8c650f5844e4a1a86ec097222142f604b9106a16f025c88450b180b643d2187c097061d143604c850c818b024c06240c181260302371c7b50dc50e2e3dc838a871b1ee41c650af80e242c2287c0990a1d144e04c8512859301c41644301812e0c0217cc09705f10bee04b82fa85fb025c17e50ab812e42f217fc09705fd06160378184830f01bc0c340bf812602fa05ec0930179030e04980c2830701bc0c1418180de0602370c7b50dc11b9e3da86e68dcb1ed437245dd8f6e17721c4c7b907110e3e3dc838e870f1ee41c3508b812a42ba0f5c09503d507a604a81e8835b06b491d50878f724372841c0712155224e027820f037a216a42fc07f10be3e3a446c53b0fdd220e18a87ee90bf041c049822f00ce40448058327011e0d3c8ee457f868a48021a7c06d0a9a03bc1a2902f0aaa157c2bf41b7864e036e04791e480ff01fc06d902320c206dc7e48fa7069e37ac42392bb1e0d211e11391e0869f06dc7e4904b20c20d3c8f3846a869f3e9c0808269011a47020dbc1b510963c1c7d381b71bd641840378185069e00f407e808d065201a42fb85f5210a49fc8444821906e0ab20dbc08d2096418403781b1030a08740db834f846617d4844421d865201a40668105210e13ac27290832116421437c91be836f01bc0d8818504d20ca403484ef0bee421c84288472115036e03f80db043a0d3c7ce9011207639dc0468231066a100c13482ed111e224c4bc8937110621848b081b720ba4b1c0bfc06f036605fa1a7c32b1042217c7c78e391f2e3e0c045830704d20d3a42fc23110be01a44468ddf1cd63f0407e803b03ea4784778807703124aca03bd1f300ed2236195806f04d22234915817e90bf0234195900b1ba23eec72d840301fa07d401d830710bd2086195884b10423bc47cb900b1bbe03f485b818924b142de80591db1bbd2086195808f10423e3c6dd92e31c712086047884b065601bc118840322ea09a4176888f12f220840bf81890366463a410c32b011e100c13482ed111e25e44108069022a42dc91180fd2416383c01d807aa44736840fb8d94a2eb023c72d8ee5060e04640fb82eb2446076a425c06f035245d210ec07f043a3e74808903b011a08c4201833504d20bb4447889312f224dc441886122c2417442592c79f8a4a1c77e81ad250e4acc77e5287811a04640f981da909701bc0d9817f003a0454094811f0846212a10ec0db00fe08747cb900b1bbe08c49438fc123c23bc495dc1af25654ae63638036a567047c955c06f02fd478607e819703e647cc8f05287a01603f41959287254706240d492591de14a363a387eea50f476c80552118efa0d1a8edc06f02fe047c778803d030a01a4118808d065603f42fb85f520a249fc82a51bb861a435645a889d92d6227210ec0db00fe087486a91db111a36ec7c19287035e3ada446c269011e0cac201921105da223c44689791316220c4529161237606b49248de8a3770cac8dd51db865637447c78fbb01fa08c4201888b035e3b9286ac06f21aa476c6dd8f83250e45d475b528781fa0cac939c19724b3498c8f051db80de48448ba91daa4ab0cac1a852118656023c134840305da223c4bc882100d2046485b81f31b8203f4905c03d00f5476e195808f04d2100c176888d131622948ddd2491b414356195806f1ba23e3c7dd80fd0462100c44591751dc9222e0cb81f321aa090a10ec08f0656036c03f821d04d2222c0c481b30352463c4bc888f05da100c6dd8eb71f42300c8b69160a31f0cac410888322c237a46018f02a2c301a49084c0381fa4782445c2690212023c195809300de05fc018801d022a04a408f8423109634e46dd8eb701fa00f442d82131116300c1748fa107120c0c1828395033603047c48b4b055a1d1c691c6bb0e7d300e69c885b042608546dd803d01fa09a4084808f0656024c44582e906060c1406088db1f112c963a1878c91b71fbc3a883ed0559222e034928690b7042404980bf017a12fc3aa8859885e0c6a425c1090126100c85b81f1017e02f413087550cb610bc3f787b90f6e1e7c691873f164a300a10ec109011e0cac06d807f1ba23e3c03280fd0462100c10e818903523b9401e811900ee20744c488591116076c0f891d6843b01bc10e817e906f1d443f7421d822a0074201823101fa3534084808f065608741338fdd097e07c40ed920b10b512fe0848093017e02f41308755062a42d210ec115003a100c047832b01260bb485b888d03e2262c05e88a5231d036e03f821d1f3a404481d808d0462100c034833504d20bb4447889312f224dc441886101b639dc0db82b51f8a03d40fa91db06123fbc1689161072a417215ac06f036205fa0dbc08d022a047c0ed81f71df9036e81d8335011a09a420182ed111a262c46a8837111e25e44418231056a3f1406d905d072a495206dc06900de06dc8dd906b0df2419427290670206036c2a990690c06061215ac04f012601bc0d8902b02fe07c408a90b6843b01fc195884b11b63e5c25f82b524b211aa10dc21d0fda086a92cc1b700de45d47358ef100863f047cb81f5020202348d8830b05a23f9a15acf9704620cac15a846aa48b06240d58ef1233b07cc40942b580de06dc8ba82b49157154c2ae905309ca414215ac04f05a2) (q (ReplayFast.packedGroup 6 0x223c8e7887d114a0a341a686d1020a4094275902880ff01fc1c881d9043a0fc27abd1d120ad3a1e3308d6b88620882472c32901ee0114136c30b22e9087603f81d904da0874735839111ca39ac6ef803b01ee0ca422148e581ee3e5c8f1904a8def37ac15c4443a4c20f368f8807a84db07641348329043a01fc1c8826d1c720c1c174888f23ea4422136c26906520f3417682e908060c1c743421d83b201fc1c8821d07e109ae0c89106843b08740ec807f0722110c7cb904b1bbe0234118826b1f8225ac8888f4b1de206bc1c8896b1e96047c02a904b1aa60ca4049826d033a410c91f90550dee0acc1328fe711ca4144443c98b20ad1bde4429243088909b61c8896b1e960ca437b82b3000a099413680768def0e444b58f4b01fa22148b38875104a090c927826d83e2221c7f3426b81fa0ca46b592a31aa60e444558ef11eae09b413582651fce015c25f81f10dee066c1f290428def00f408c80fd209608c4194809b1806207440f88252596462c8b5919f03ba0ae40a085a70dee225c18683488def205437b90569eaf354c4558ef1007a03f419482b31bd7459c412807a9ad7412c1188d5307223d2c8b88189031a3bc4455c055041e216a221c1d906520874034807f0722023c1348443115637ac7d38fc901fa25ac113884722123d5c783888122ce473c412921905d20c147fd81af023e01546b5809309b648fc844855d210a23940ce906e91cb047c03783b507560e140b085d50f6243642438036915709a419483912212220444291cf24860bb42018f8304561112443c11f00ae42c40ad8181070a1f641e3444384d20ca41c884431bd603f4884888122ce473c41282e90606480c783803d00f5110e1c8826906524424440918b239e228c1768403249236ea10ec1d900fe0e441f8821d03b201fc1c8844311ca3f0482581011f2e089c19492451f2e02340808227065201a4811830323fe07c4443801122b60234080822706a2229445188a9231224f443a81dd11561544124862920aa414434590ea910f04041948886a0470ca4034915f0692153445588a720aa47d415c86e920ae1be4828860325de00cc0c04887910e0aca472c8e51f4e3e0c0808887221123961348329221222048c591cf11460bb42018fc90202496a221c1d9043a01fc22183c52096483c7d3421d83b201fc1c8821d07e341847ce903b0662100c13482ed079b223c8fa82b2878b0f143d483cc843b013c04981d900fe0e4410e8f97209640ac109821507e2235619480cd020a414c27584e5209e415c460d05108e21be415c888ba37a131a1f8cd53020e013c118808d065201a41f8830301821a6c44690528d370d44451893d0aa246ba1f8c2310692228c8738444843b0764194807f072209a488488811112473c47982ed043a100c7d884e709da13bc7d58fa91f5a11c437c8551098d087619491092316228c10e835083b33e3c811900b2022100c19881d91cb60c1c07b869a83b33e3c811823120160cc4201901100fe0e4404981d91ba203f41f88f3f00de23947dd843f1116235c46a8ee51182473c02a811f05da0bac131801104ce0c0c01b92391fba07c48eb80c5021646341b98385203206741ed48e59f1e08c4201919911ca083c77248e59f1e100c11888e52333042419891d71122490c21f48e59f1e0464198840303e248e20ecc0931f1e408c8058331080640446a6807f07220764472804f1f7640ac44981f11dca046491c44db80ca136a445c2271115463e19391e4a31b008492b5175811646c25b1c08b16c545960349164a1ef01a48d24991820a15f24c7c0fb25412636048928293170ca493e481780d6205a4c4c22923310b9e04782e6930303fc2bd49798aa6491a4bbc09124dd25d62ac91b6908704644214973811648ba4b8c66321ed25b6114927092d708a492649698aa24a024b3c08b2515257e19791d280f7019403d407d80ca01f203cc06500f1076e04681da856701a415940ab811602aa174c08f05d1077604681dc83bf02340ef44c980d61322263c06b098d029e04580a689ff024427f44c580d61312266c06b0999132e03584ca856f01a415b42b980d20ae20bbc06702ed05ce033817282eb019c0ba417180ce05c227ec09109f902a604580a8815b022c05642ed811e0bb2280c0910a010bae04782ea92b326044b849239302248a45fc981117d214e4c08852928726044a14899931a2262432c98d10c920364bc880c929b25e44a648c192f2230243ec97910f924f64c49266900f262440348f59312257a46fc98911e9234646f88d09173237c45c48a191be2282436c8df10d9215e46f8856823b24f408e493b927a24ea497c93d125d249649e8924923724f448d4905927a2412435c93d10d511e64b5847892a725ac4ac494b92d6252a481c96b120525164b58944902b263c40a48dd931e254a402c8dd1009259646e896892a323744a8493991ba24e2488c8dd1221239e46e88e6926f24dc4b3494f926e253a462c937118924d64b2893491872594461487592ca21d2405c98b1015238e4c588e290f7262c43d4805932220123cdc9770f3523864ba879a908325cc3cd481592da1e6a23cc8e108f10476420811c802f205400b48119022005a406c80d002d202e4058016900f201c00b407781f6019403b5161880608c4198843ea223) (ReplayFast.packedGroup 6 0xe441e083b922120e2444483f1122200c486c857d030217f42a9907c9edb059c90182d10312475a772c26900d2023c596907f247204640c78f6d1dca012c2738f5f0df211c490dd21b239548e6034808f1d5208bc1cc910922ce139c90c85511e1d41fe83f8f53045e139c83a86f90aa24592596d07b1e22063c7b4480988c20b520e1c009064e01fc0e180cd020a03dc4048e931c96365459682d124763a5c91784eb11123a2c27288f31d1a1be4907c471098d2cb607b8269064e2efc72882e9111e47d4159839108c239fc91d821d1096383a404c1c3020a03340788009064e01fc04988091b823f3c0368b2d239622244b2875b0afe3f52404c10501e2002403f92391a0e37cc907805721d6202418180bd01820854446520f9a0e09a41938dc7060a0ba444791f505660e449248da1037e212c90752499b8e08742308de8a473013c08280f110120c0c18280c11a8e47fc10a8213009e030483785911afe1fba6a3c30323fe08541098d47111a3ffa404c8090011488e18b853b01812026134832710120ba218ec7d10ff1070e004826900fe070c18e8831a48a392a18ec26900d20c9c04792391b2a0c1c4af82e90dd2223c92091a923ea20c41598391063a212c6d6822f023605cc90c85df098615346f892ef08de11ec00b80471bdd0c766ca9223063a3682923c88511860f6a91cd2391fe948be086806d04d248ba922c307036d48ee73f91731c4948e6168810d00da09a4193808f231e0c1c73f8e9722e638941a888a723ea48be15991cb07221bcc37c82b51d323a34015922b868a15cc0774ff584d22cc60478fa7231e0c1c728431d8086029a18cc31d0fd60c620e1c0091fea01549158d3f1b82041c0e1922f23fe030410b82191662439c7db4b31860a4a34598522f84d20c0c0db41c3838606ac7e391731e5548ae134808f24060c0c8c7520f9bd245cc6d64ff5801209a47fa91e11b81482e2c8878ca3cf03bc1a28fd4a3cb09a48f1c327060a036a8f0c04f020e023c8c7830323fe46de0608663214710c410f4ff580123fd485150eb80ae042418a82130179428e0848fbb06060c146e38057017a084c10a8d0721d53fd68db81c900fe0024182830323fe084c10a8461064e3fd416a91731b020424837929723ad360602791ff042a084c034808f1b023db4410839107820ee4884838922ce0fc401890d9030217fc2fe9095214608cc8edc55d2431475e084804f23fe085410980c100da024c8df91c123a20ad40c08391089e177c88480ef111215342c284d311e642448e9c6f909954746018812907120ab28e0c4af0ea2430c37051bf9a6222347b44ff582123fd46b290e6a2e70e648849173220d46f61a280eea36f00247ddc269036d3b962768f5c8bd317a4492c92511c135368cd910683b321d4121400980123eec080807f03b237446a68101064e3b9480c819d2363498c9285089864e204a815d1f124a14096193808f0692463c45380051fbb47c403c4f3f844e07cc8154ee5a1123b940d68f3f038e0644080902506060c147ee8385233a46be0f891a5906a49428d0c10b0a6e030241ac1911069467602a816502b602f4062803102164414156502580aa04041939025233a001406d519d844e064403b5025864e04040c891991fba0e140f88165233a01e402085db20494676193810105d54666133803f05d24a1403c5089844e07cc0cb902b807a01da0ecc0091f76040403f81d91a9b396c0fa88a5860e0c9c0479175000a463a42fc749063d0d3e02282670577029c90e82e883b33eec0ec8189038a3eec0808227064e467477241d9809e041c049806d0202089c0ec8ee51f4e3f741a782ba897f07c48ff42bb9a9a0c9c0478351114624f4033806b1e7e409c08f8181099e17fc95587d9229107660808227064e07cc0ec90190332204a0ecc32705a2217c7ee400980fe076472d80f7060e0c9c0048ee503ee010c8ba40099cb6002415d8dd085d7468441242bb807603dc183832706920f3445341bd82220982004c2bb1fba06f4086805b01ee0c1c193808f0692463c4528009000a473c8ba82eb03e2074c130915f069e00ac30c815c890345bc03c42bb81ee0c1c19382ba8517084c10a87ee83b30a2c1c8807f20563b940ec8481020a03f481484ef1ba112060c483910212024c193808f097e374401e8079103a466c883908888ff120423f87b0a31b015c18b853f0181220e18b8882897f06241c881b11e7e019c117910721be0d3c41d41d983b240641c8902b1dca08747ee80570212353425f821322e30854873515b846624f2875c10921cf1fbc837c057062e1d34060502b9a9a0c9c901889311560c0c6e88189035203f479f822f2366441c92090df05d2208c002807883b30e446a683af037e3cfc77281d91ba203f40c6803d00f245bc883428b851637446a6902b20de3b940e088aaa0df41bc80c5089836a3cfa837c03d033603f49328078a0c30c9c1a8502b88c201fa0dfc1bf11553fee3e8867d0ff13f2645d88ae9f4f0c9c42fc3050577099c06d428b9a9a224c77281d920320a2c1098215043a3f744108f3f0576217a410c04f056a00c4094838907e20c5c3f743f182122084060421d864e0c14024821c8517353402781c910b50876133837505d20a2c43e888e83b30c9c1688fdd205a0c14133804905d2)))) (q (q (ReplayFast.packedGroup 6 0x9a483584611f8a089c081917f9ffe45928bcc5e702ed42262a6855520df03bc1a2906c9fff1bcc37c906d245641927e5c07f1f96402c7ff9052a04b24f48bf4fff820a3e5c046832900d2013c083806d01260b4482b8fe71ffe0c0c060851708c23f04113927b200315342aa80ef068a41627ffc26506520d34453887d23ea4afc37c905109c2413c02686d105193f2e7e58f8f1f5a09a408282d123c63e227e5c075039921160278269108a341c181859101812116027806d108a0c0c16a84a1817a08640608093094241bc2a044a1894212b42578fcb02c200c41564fcb828e0a4c01b4df781b6040411d800904d24782683c1011f75211608081b6839b036c004807f039a041c0858df30202089c0348327011e47742a985551bea1fdc6fb41cd80fe002406d81cd038e01fc00480db039a211408082271a0d351e18180bd0182085c10c888c9a0f3f2c6f98d0700aa47946e38315042e08646a38fba9f970154049826900d20c9c047894d243224f4920890705d2360618192990181351e181888d018125362a685510aaa37c46fb889580e646f2422c055044e0b442778093020209a40348327011e253444a8844929b04041939206912b01b40808327239625342a891e509ce3ff2422d219127a490448382e906060c1406092991ffd073644a8189039a041c6d081f31a8d073644a8189020208ec1348327039a36840f991e51b8e015c42281d9844e0762422c2e9060621120ecc1d911212256080822700d20c9c0478895020e042c6d08df303e6351c0c58dad075e06142fb85f51be237d42ae868f22f1351e08082272111225611d8269064e3f2c6a380930202089c1348069064e023c44791cf248247d491882b3072222542778da1031636b403781850bea36046fa85611bed22561348327111e47d4159839100d204040478227239e48c444a8da11be6062c2a98dad21ce37d244ac269064e223c8fa82b307222254488810105a2409476d8fff031625e4799900121cf17d40c2502584d204048f14fcb847609a41938fcb1a8f0ba418183051a8e13bc6e38057108b46dc05e4811908a20426a3c3030476351c6e380571fab02f40608663043e3f463f5878c9f9f1cfc35d86c90559351e11d804f23fe351c0604fcb8202089c44888751f9647bc6d04fcb84d2040411d91e0906311ec97741c38606030206dc00904d2070c07e80db233220c27e3c0fd1f753ede37492ef1d193cae047923681b7070c07e8009064e023c03f91991faa40947658fb71f8e036c0858fcf035a3cac1178069064e023c8e891dc9f6f023c8128ecb031201a40ca8f2b023e4aac0c0923f072217dc7e891091f9a08cc69fd16723b5036e8cc807f011e0c9c00481c301fa3f548128ecb1a7e03f419380db042e08647dd83051f6e1fbc8c68fcb0082110a06dc05501fa09a419380bd0606036a812c18900d200f40c6819b1e563f1c1d781850bee17d47e68fd1046649fa7ead1990386002403f91e71faa3f1c8b98f2b023e03f40d792ab072244248b3882524a13f5603481c7035a3cac08d822f1d263edc1c280fd064e023c873810b1f9e40940f89251103a466c965893d02e6077433785551fa9409607e919d06064092873cd3f062a085c10c90e6a45f0ffc0ed4315870a015c8ce80bf02ca0c5c18a92238cbe1fba8f3d199038603f4004832724b23b2a8e8c5550aa63f567ea87f71fa146660e1807f08c23f4a83fd0d905593f4e03a82d89edb01ec772d16d2211370609f8dc102813a4e07e8327060a4662404c26900d20c9c0478809060a3b6c08c8c03007a207440f918b23f2201c8b582b323960bb435a813f02821f142028dc1a41216a45dfc815115d202607e8269064e46641748edb111e47c460141c3801209a403f81c31012392c596c30701ee06da404c3271012033408280f71b2a3a4c2758e8b177e39fc74b84e5165a3a3444486f908e223cc2634bbf84d20c9c1688bbf1ca20ba4026888f10fa0a343688e96901309a440492451b29202640483271f760c1c74b8e7f240e2cb613482b3245e0e64712480985a23fd20e1c1c300120c9c03f88091b822cb406681051f9e13ac2728fcb1fa63f346b2c47111171be444591ca965b13bc0c48b2d1f8e041c027806d012609a41938fcf036e0c0c8ff80c10a2e351c6b28f2b023e4aac1c89109111224442be854d0aaa479a6b2c069011e08bc1cc910922ce139c90c85511f99351e331821f0fd64ada596c26905a2478c7db480983860624004807f021220240828b2d1a0e37cc4558da108c237a410e8dc700ae43ac42d821524461fba596c105021201fc049804f1a8e359418180c10b22480c168909f1eda2cb26b2c06d1ac9351e027810502123b9418183051a8e0302772c10900da04140498d6592be13bc4a6d09f0df21bcc848922b21412026084807f0386062400488091a0e22ac6d091e51b8e015c875885b042a3eec18180c108c237a40c78dad111a341c1938d65072225326c0c34501de15342ba9219046637d26b2d2ab030a04ac09491d10bf21d443d886dd0a812026084807f0012013c4048fbb060603042c8804f2406062487582d1064e3b940b38d811eda3594390894da40e4422390c2d107220f5c15a835123a2229c366894d0e41359602781090182145c8ff8215240643ac1688d651042) (q (ReplayFast.packedGroup 6 0x7c44094809820220249284845835e48fa404c1010652498a261c2270202023c19480691bd2130c0c48193033236b46d0811f2556060491f83910bee37d48848d3f1be1130e0808fa71b8e015c11391731b5a09b40f881f31b4210160d7834f823e4aac0ad839106e6491c884426d82020ca440941d98aa249ea0dbcdf7035a002406d8107038a21120d6c07f036e07648088f9d207639dc04684611f8a089c07a834f1bca262401d826d1dfa06b46838f5084db2624136434f9cee40441978f9d1f8a07d407a834f05a23fba1a7c309069d09b61e881f7023200ec0798269011a0cbc0348079103a207c8c591f9100e45ac88491cb05d20bb43e286b5061210146e041d9836e01fc004880903b204047cb826906523cac71c41d983b209b473584c3032e064477881ad1e95130e01d81f5044e01da15dc359080d09b6194826904da00ec15d426d908e383c0e388471c1e06b471281911d2639441c28329020202341138e25023609b40208e8b108e383c0c88e931ca246bc02d92e484db0644134806900f220748cd918b127a201c4b691cb0a9a11bc2ef84c31f6d076608081d91cd6377c0fa82d104da01147f348a58a3e02a2136c32905a209b47f341d983b234c44a688a51ae125366988039031209a4113808d020208ec1948069031622946ca8da1060e07d41a7804705d2371c6f791cf070a176c9188161005613a4089894d1be522967ae81f5020222927aed1f702020a0c7fa4d719b2a36b402181ad1b41076613483291ae20762799ce8d1e2b1be474b41d98202365418381f503b20ba26b8c26902020b445984d3184d2040419482bb1b2a47948fb42bb820207d418382ba901300240db88091f2e38e41348b2c901301fc06d84611f8100267c78009201506de03f8fcb036e40447ce903b1bca11847e289891012419c085898901f6089c046832f04d201a404983d1087234c403c881d103e4b2c8c591f9127a45ac88491cb05da15341ad87c51ae23d441d1806f035a22f40778efd12520d1408c81f3028241b440381dd0b5215843174d71811a341e08d8d069a63042c197826900720104831853701820c0c174902b111d341e197826900d201e440e919b231624f4403817325e6472a4c4c19703223bf40d68f50901303ec11388091ea206b479f8efc9013046c04688090082418c41a832f00d2466c8c5893d02e6472c2a685510bbe1ba4418906490130cbc134806900f220748cd918b127a201c0b991cb0a9a154423785df0dd24bc20dfd0890aa201cc83241b79f9601fc0db900b1aa63e5c6ef80690652023407e88091de206b47a5822f023606fc7e081911a0e414c4c48d311fcd351e10b87ee9a630e1402a81cd035a3d2c07e832900d2354c928881d103e466c49e88e302e634c41318015000a220c08580c1055a145c29b86cd0936413a698c5df0a9a462c03492bf0dd2130c82892ef09ba11bc8278041100d26260c8806904ca493c01f8989103a207c405854d2336462c2378173257e177c26086e925de4142683c1ad1e963e5c117808d1a0e15542a990590fee4152683c191127a20d640e9250901303f47cb808d065201a421c8119007a11847e0822703e6065c601881d103e208c965893d22d621d487a81dd027e05041228359080e169c33588cf125e18ba36fd0010aa201cc82841cd8216086429c80be836f06dc08591991f960f4403f8439236e073469c8dbb1ede3adc02a8d471a0d07360db810b236e04042bb919900fe073436f8055035a20240c88fbb060602f40608217043246fa404c1ad00aa042c2bb8d07060602f406081f1042e086429b853b237e040441a8d710fdd1b7e1138101021609a4193808f01261b7c0c4819703223aa403783af030a17d42fb8f131e1e15748b286fd0afe3c5236fc3d11012015c11d810b1f8e0c0c05e80c10a72428a0dbc1b7021246647e5807f062a1b7c6dd8d311d6e06b47918191112934c6078832724e51b7e0db8109062a466403f81cd1a621b7a41ac041106a01e2698c18911291b7e07882691faa01540d68895032234c48f18f331f760c0c8ce821704321b7c7ae804101e2469619384428dbf0e142ed816100620ab436f87eea33b0e148ce4fd5844e03c40348327011e3f5444a819703223aa41d781850bee177c787855125212256078832723610c5606d8f82836f0c548cc8fcb07a201fc21c8895036e36ec7b781c71d6d06de18a8895031246641e881cd036e015402b8808836f071c0808269036e0c0c05e81f10312469442381bb1d51469608091a49fab211c788489581b6072c7c14315a3323f2c1e8807f087246dc44a8d391b763dbc75b81ad1e4606441148e931f12479c18a4f6f84d20c9c0cb803d18063a4c40e881f1f12462c8fc916b00ae0acc8e582e905da1f1418191e906b602f420481f1119604fc45f8117074522568db919907a201fc0e68895003a015402b91fd1012065c0c88ea890133a4c40481f31db522567ea81ad044e04041348069064e023c04991ef03223da40db83030182145c93d854d0aa215547af88951edd47be1138fc7060602f48f3c1f10202494408091f2a3a31ecc3f74fd584763f1c1818fd4a36f01fc06d84611f053f2e2778fcaa1df0ca437990ef257d46660048f8e9f9701fc7e5901120ce024c036810721123e74046903b065e) (ReplayFast.packedGroup 6 0x4641c49109110222248b591cf11e601241748fef06060fc4835803121b23ffc0c085ff0bbe132c8324017801240ec0d6905d20223e748b98f51036201fc134808d065e050c73b81b701ae08cc834906b10120e4488488811112459c415916b239e23cc17681d303ae005c77e811f0302177c30191d320c9005e0348043002e0504054849109da418a0dbc1b1021a01b4046832f00d206dc1c891091112459c47992190a9a41ac0ec8181005608760df80ef20ce0d14272906d0abe41920ecc5df0386419c27584e520c6419423886f90991070e2a8855320ca180c83441b7821a01b4134808d065e01a415a884b0056045477e81f7008641ac7ff91cb22ca22040df882b22d6202c83380a9028213ac24890628287002481d81ad20ba40447ce91731ea206c4086807f00da09a4046832f00d2356c027889310b63bf40f88213042a046406d839107820ee488483891102459c8b591cf05d20c0c0a19219046641a40248fef07e200c486c85fd030101260248375027d050e049854d04d9036e0d8804f1ab6216c10a8213112606da004c1ad00fe002406d8f97208602340a181890386377c0ca819b1e963bc408f8181247e17dc82a90510466221a0e1c18920863e5c046832903863f0408082270332064c7788f4b023e0604955923f0bee0e4482a90510aba212487b41c3838603dc4468e6a8387410c7cb8329038639ac0ec80d7045e3d2c10e90570986128482944c389d61394460904e89430ca41a888a7115a47d448882b90afa1be428f917c83b339ac0ec8f96843b0ca41c882b51096007477881f7008623948ba8fe70606415c22f872083b30234194806909da413c27784e720a6414428f81d8838704341948093009e087427784e720ae414c82886df0df2128415c4143801206b406d90431f2e01fc2618fc1044e050c6ef81c31cd60d3e01d81f500ed070e0348329011a040411392d31e964444778834f20a620840e1434f823e06bc91f90550aa645da0e1c10102160d3c0f8824300ee21dc020919f209e0d2429b81c2869f042c05e80bf060614dc1a4904f114e0c560208fdc82873f047cb81431f2e3f040808329044e07d44094143a0860ca444a88d51e96089c080808d00d239ac049810702860c540d58ef103e6090c439886f23ea24f41a782b8862b410c0a18e6b009e041c194889511aa3d2c1138101011a408c18180bd03e2090c43991f51eae0ae20a1ce6b020e024c194889511aa3d2c036822702020234034843907220e4c18a81ab1de204640f9824310e621c443b886f23ea46248cf893d21ea0d242a6840701de23341a2889d20b20c340248142862b041c049806d044e0234955811f1de207cc121886f062a24f246ac399220d22561138101109a466c8cf886f0692090c18181f103ea47fc73544c3801206b406d84c301ee03f47358ddf111b087446a487ba57e005426348498df2415a261c1ad09860b62423c3c107721ec2147c3290de61d6a0a1c393073621ec8b5806904ca0dd414792bf1016050c35784930dfa16a423c8840908b0d1486b4821811a01a401c805500ae016403c8ef11fce413c40f811904ca0dd48b5887b1016050c249828e8987002406d8f97098608cc11790551e960ca440483911eae481c15c48098362439a261c4ef01b6130c004469b8e861cfa261d0531f2e023419480690d3512868c588a311122444202cd8106990d3e036854d01de0d1482c86f320ad0c562a686df01de414c1a2905909ca157c828421d9aa6224c027904307220e647a581b110b6084c10a81b790420b5206dc00904d22cb40048269011e0ca403481ad01b638e47d081b70312087418a8101033a064c0cc918f1b763c8c75b8303020e013c273811f018213bc7d5923f0a2e3eb42a88faf045a49ea10ec1891a720ca44558eb7033636ec27684ef09ce3ea47d68fb11f5615446b241b78012036c71c826900fe06dc11d8101043a08a41168f231f5e0d3c6dd8405023e2112202c1010652496475b434f80de3e9c7c48057011e463c1818093020e03048f081ab023e4aac250858504db116c077421d820209a4047918f060608746dd826d1d6e22544c4426d82020ca492c421d84d20404047918f06060ca44a691fe836f036c71c8f83001206b403f82d9036e04247d08d39009e224c75b821d1f1243ac136821d1f1243ac02780d70192042469c826906520e6488488811112473c48882e9060602f406082150a2e22342be8fac836f3e8469c8329036e224c4558dbb035203f49688f22836f3e8469c8eb7043a3e2402b834f020a03f46dd81b71f623c8c0d8885b042a220c8eb434f9d6e04247d08093011e0ca4034834f1b76300c40e918b127a44248e5854d07323c8c03780ef068a3ecc3798fb0869f3e8475b821d1f1243ac02b81091a7206dc136cf23036245c442d41b786520e6442440db811e00241948069035a036c0808227036e39fc1368189032606647128e0f023e4aac0c0923f072217dc74a91091a7e3a32136ce7f04d20404598822724760d3c6ca88471c1e016c13681f108090d3e73f923b04d2040459882270476014c13681f1243e06ac1a741b781b6089c080808f00120ca403481ad036e130c4048189032e06740c88f031ea6047c9558181247e0e442fb907d221234fc83a498980aa040419480bd129b))) (q (ReplayFast.packedGroup 6 0x2654044808d011e19240f28a8114161fe43ce90010815282e3b9877101de0954434c5a10d55104658a8af50b361042395c77301dd104658a8af51f8e18dc4ca80890d5608ec3958a3908221ffc3b9877122551cae58a8af50c6e0234045879d0f6a1fe4582876503fa2c3c43489531f51104621c8b1515ea3f1c31b8fcb15c61924046808b011e1fbc0fe841110c62a04463840a8b3b2c5457a86371f8e1edc39587fd1416279451c87ef0b3a117c355459d962a2bd431b872b0ff21dc43b9899501121672505cb1515ea18dc3db872b0ff21dc43b987fd08723f1c4ca808904aa1aac3c187ef1ffe3eca12ac25501dd1cae3d48b1515ea18dc7e38a0b13ca28e47c4872b0ffe1e2454d88ff118e3eea7c4cb1515ea3f1c31b895b120a2a6c4ae886d011a022c7f786aa9537024404585770b2a148c54d4a39811a0244045874d1f122a6c4ae895b10da241429181fd0aee08ec3554a0b8f6e022c04784310fde1d2c3a78f89160a282c4ae88a1061a0a0c1438a3902ae0e327ffc7b71ffd400658a8af51f8e3ffe46689531f12442a31bc08d0122199c33d867d15c62b2c2d586369feb04f40ff4fef847607f27eac8a106193f2e58a8af5011a02447a88635156e16ac3048aca9f8f023404886510cb22b8c7a88ab69f8b0bcc39d4fbb811a023c21c840b089a2a027dbc2f308353ece046808f0856102c5404fb182161e227d7c35908193eb613882fa9f5302440478f6e9f4f25fc4ab4f9d8fea10727c7c5670b391cae048808f0eae1d943954f5d92a63d747c4c091011e1d2c3a18b05161e3dbe358872c9ebb022c48180910f1a15dc2918a9b0b2a2bd458ac803226e2c527abc3f90fc11cae3958b0e9ea3169c31a4f3f80d223c48e19167238e003495f4f2b8122156c49e4f23812604240774e958caa1932749c059017d39fe288851508fa433a712c4771bef131c6fad2a900f537ce2b885fb1662190412a86889bdf044495a4de9865610fa6f2c0411b8f03f403d4dc18d821ce26d0c32b2419360632e82249ae301042638d65a55201e26adce990dfa3a326a9c04f017d34fe09382b49a63025433f867b01de00940f54d238b7a191a683c12703d1300e3aa8548966319048454b2d8d1226263e887fa8cf316f432886790c8d257e2fa8186929b03e4023851f015523963a28d2291ab07a40f6812f0c8d230640e807a8d931b2495c48ab9156154c2ae9090915742742a89092912b1c0438387b09127062491f488d8d961ec2443c6610fdd121e1d583b5090b121c24287b090ef23cc2624871811e0cc48c1485b82ba212e21a83869093023c198840323f5208632d8540902745b495f45398a72085405f480f82c21984110480992b224ac31747218cfe1b7e3b887f88d6b1bf43ad45fd8bee060a2d4d16d0565130e1af8386894315c4977449183ea090a23cc55312790fc63e8867d0ff90e6e01d851f00f20e4e91680a886eb209c4888580869f1d1c39f43338ef61fe210ec7430fdd076635d86e083af1d0c0e9c7650e79070e03780ee837f03cc01d8078836f0ccc8e341ad8c52077a0a1c4030462076a06dc4370e9e0c8203fc471098901263b380ee802f1d343f7400980fe06b400490111f3a40ec6ad905d00d20cbc0468017031201246f2819d032a066c7e28f511dfa22ac425811f1cee0e4491f818101e6442483485f722ce08cc8ed9064809340ec80881b7019a012406d8fc48093033481d8049028506de0c49011207609a4046832f20ba06dc7e282270332064c77e8f51023e48fc0c090690bee41ac83286f90aba45920dbd01103124174086834f1ea206dc2739065037e00ac15a81810722177c884888911e6074c26541bfa02201b4046832f037e08cc834884520d641b437c821c837f01b4134832f03ad06de036832f037e419c272906b20ca1be40db91cb005622240c088f303b106fe0e181bf005606021a7c08d065e01a41178399221213bc273916720ce48cc83241d7a2fe41aa024c189020e024c036903b04d2023419780691ab622ac77e811909da139c831906b20ca11c40258fff2435005e0048f9d207640440d6905d00fe005c6f291731ea201247e2822703ae0d3c73b41d7812603ec113806f011a0cbc0349251103a462c49e91090722075c08590671e7e070c77e811f030d075e0df81b720ce075c8324049809240ea10ec80f239501268b98f5100de0cbc02480f101fe03cc8338e770126075c832826d20da1bf48e5821d22ce083c4128efd007a01f2136c06f0afd0876197895f23960c0c8b380bd104a00e403e41d7865e137483590631ffe01048e5916d00f901268b98f5100de09a4046832f00d2494440e881f231620ac8b5910923960e441cd839310963bf408c803d100e1ad40248e7703ee050405485a90922210423c81d38df241aa024c09302123ffc83540178012005c7e29011207601fc02480cd01b7040c06d41b78a9a157c8374049a0223e747e28227009239dc0fa832f20d6139c83286f922f6472a024d011044e01b4134808d065e024c083906b1ffe45942a6821c802f002481d9011002e033402481439cee03e406dd06709d6418c19784e520d635948324049802e0334004903b035a41748088f9d22e63d440d8810d00fe01b4134832f1ab6024c027889310b6036c77e81f1042608541c883c10772) (q (ReplayFast.packedGroup 6 0x203e45c891c8b6b024c015801b012a203a0a8c15113de0fb452485b5056a230c50a480f901e086a461c0990126025c04a8617050e2c344728b1d05ca38bc1858f908c2f024c04b80951c563e141838f868b6b0fb45248a6b06b60f4404c801b012e00b41419209115e231c20684f7142a0ab417288e5163913de21884758126025c93743dd95d60e9e2db864c856b024c04b831882a305440f880930056006c04b809507ee0fb44e6815b149204d46fd8eb3060e3ac20a8ca6b06b628540a8843b087a0fdc50a8093012e0c644e68a15085e07c44cb809901260224015801b012e025414d831f02b629243a48755026a2c745538dfb1d6e3acc04f84f722bd05461e88093012e102446588b306320a0c904811d87da292204ec02b25560fdc8f191e51d8e49c4015818724921f44955861713de29ac575835b03aa1024467892f013a1e3c3c887c50c6a18c458b86670ff21d5c3ba8b1d24ce13ec50a8aa70eaa495a04ed1e324e24794763802b030e4aac30b89ef14d60d6c9248aeb03aa1024467886b013a07f411d8095012e024c7178099003611b471887eb085e10b450a830505ca38ac7e78b1c813b478c763802b030e4aac30b8a6b06b6059c93891e513de492457581d50812232c45f83a3119e21ac08e81fb013a04f43068ac0813b010c099802b030e4aac30b8189149210b41c783dd0536230c50a8823013a01e40158097012a11b415a8db7060e36d208ed1e31d8e00ac0c392ab0c2e29ac1ad927123ca27bc9248aeb03aa102446588b3047607e408e926102a22924216846c82a3024c04b837d05060c2418c8a14823b03d48f28ec70056061c955861713de07e48f18a6b06b6059c938924915d6075420488cb117e0e9c15788cf125e245c45988d1132e02640448097012a06ac2da8db51b760cbc134921d1492054456085a70b9e1e6c08e863108ea011c1168559230148761be828305a516d68f2921d01ea3b1c4f781f923c629ac1ad816724e200ac0c3924915d6075420488cb117e0e9c1d188b30fa24aac0c48089003600b401d8079103a208c46183dd06e60df41b881630b6a1ec435689590b6216cc8d752738cce1ff2938c4390056061c2fa85f90ff9495e2179256a4df1d3c18f526785ca1034394926592a62332922c9450da53b1e0158ec7248a10e495587ed25ae06cc23452618126025c04a8e2f1ef607e4758525b807638962ab8e24a48b479401592ab030e4914401861113bd49663f687e924af024c04b831ea48b478c9228ec6a49b075457252458056061c92487e903a6024c3f487ed012e0c7c01592ab030e026404a924514aa27d453281d505ca3e5c27d8a4f1006196c52d524582ce0d6c3e09245117a0e8c1e881b508d9492604c8095248f16f4341864ea48b02644648409080e200c0ea923b05ca2bf433c8ae4a477026450286791411074e04c809703a548e64018afca46f200c50451db85360c82763c02b2556061c30891e5244e478c01592ab03763b1c0c385f9036a183430885f508d610e43fc81d50eca1dac8fb835b0f821024465880315662bf457b85a70d662562763c02b2556061c308921b246539168ed8ec703ee391258ac7b9162948ce4018adc9fbb3f7443952279006277a90ec02b00361ee43db8162a437026404a920d8b7a19328fdc03b00f248b44b351e58056479495551f79006296a8f9c803146547be21891e784a2119a8f2c093012a06bc0da821aa3c700ac95581870c2e2a3430891dea3c31d943c451df900629ea8edc1f303ea38228ebc7d10ff9474e02c80c0a37f09f413f87b0a36f1ec413f8420a3633f2c21b80bea35f01a41328806a34f143c28a919d8caa40028ccc0910ab224f28c7c41703d1460e2de8a38a2ff1ac436c517da1060b5a8bdd0a301de025421051778a3614647054d659aca13128b9c111021238428b8c03b0a3602a2895c62b09f943b618390eca20f016c0b050ed814e487491350eb8e160b2286bd191105e02a2867d26b0af9428e04b833d01dd42763a3873a9b63045c08d8dfa8a7714ec3a780c09017202c40f4dad9b621c946d6509180ce469a844c05f006d41f62178755016e0c7a1a4c327069221fc913506f864e099c18282e8a0db157c37884c6a0d7049c0c35069882e42da833c44906ce106a831c6af0da941762d285cca0b31abc8ef504f829a0e22811c15120230fbc1c450018b7a19220b2c12103d1057e0b2801d02bd3ffe3a5878c9f97042c0604fc791720dda7ddc92d120614927d9c36108413e2648a89410da63d763ca85ca9c7716dc2ee4b15885a1fba1c5c35f07152c3e46e8896960b12dc3724af5a28e485a571c7d902f60f22565c2f321d92ade32a85090c8d2a6e32b8a389503237447f4a3983ca1922505c08d01223d442d389e59256245c2e6499591c6242231bc6bf0d7a00da2cec5b70c8d096e12d8f5d1259104621487ee84b7023404884110b46096c31a8ae284b72c5457a863708221e9c3fc87650ee21dcc7e3899501120234048808b011e170c2de85c525de2b2c2ce864b0a1e16543558f2301de38ec71b825b0bce060470c459d8b8a1e9c3fc87710ee61ff43228a0b01de07a42d084170d563c8c7354411962a2bd431b8fc7132a022404680910b3a2adc20889e51ea22b8c51c8a0b0ffd28e621c841113ca2c5457a86371f8e) (ReplayFast.packedGroup 6 0x28047158db6940729cc09dc3a7140a0fb44f983f7133a02544e7813b026a075474e816d1406200c3048a089c57026404a85a30b4e19345024dc58e9a49f2570c7b70fdd2b3e2d38a03100648ea539c3dd246d29c636a8a5f928a22d24edc0090cf227e246dc29f063119e6217847489f30d5c09a837888770d5c1bc413b8056006c1fb83ed02b500261fc811d013a002409d8a4c87bb10c4049809524390b7e099822282771f041e880990056006c04b83f707da26ac50f83570276056c4ea813506f222bc45b891f1236200c53d82df14e20e9c53b860914e605b42d585eb1d463aa43158eb285bf02642e6905d0b4e29cc33c8a76827710c42da825723bd00261fc811d013a024c04b809507ee0fb400484310b6a118412b813b23ee0b7c1fb83ed086216d423082570276039404c80930112025c01683dd09ea10ec27c830b1c3a0e7c72a44f99e8a0e7c802443b85920b3c21d44f58126025c81a830b1cc910ee3748231087613e47358e1d1cc2363c033898d01fa39a438584f51ce113e6374830b008a3d146ec903b00ce03cc71290390e1640fc27ac55b25110f761fb83ed086216d423082570276039404c8093012e00b41ee8fe31fb23cb47268fe71fbe08c421d82c9059e019c07b86e91b8a26347f2870b1fd63cac8ec43dd9006026404b8303003600b415688e50f6a0b2c21885b504ae1184049802b012a0f7446d8223152a05841d38f8687bb198c32b8f87152904ee18180990126006c04b802d05ca0f742018e730276393a1eec2e50606026400d8097005a38c430b813b9fda0ab2004c3ed07ee0c0c1e8809d01ba0264049802b0036025c016809502b60024230846304c204ec1ee82e509f213d47598e311366185c3db865905960ab446d8e3511ca029455044f58056006c0ad809303aa100c27a8e09060e3bda27cc2e506060264049801b012e00b450d89a714ca04d44728eb3055a297c20182871c9d0f7606e826108c61184015801b02b60c0c0498097005a02541ee8a1b134e04d468e8eb11c063b9c0ea80a5061629545278ed30ca2236a1eec02b0036056c0498097012a0b7c0ea928509ea380c18583dc89eb26cc1d389b9026a28b21eec3dd1dd63b4c1cf82cb1dbd0b7e7178f1f1f223e541cf830b1f160b2c7c2413b8126025c04a89d313a20d6c09d82df081a38bc7c888cb061622cc90442df8606026400d8097005a0b9471889e90c2e2394156413b933603741308099012e0fc44ed816d05be0b9420189e911ca04ea16fc0dd04c2026404b80951e96234c352864b1e9a18ac4ee413b93a20c0c049801b012e00b415689e3050e393c7f1400980560fdc00d83ed02b60fe408e83d1013a026404b80950276274c4e8899b0f820d6c16f84f505ca100c4f488e513c60a1c90488af11760e8c1d0880302da0abc4ef89db001219e44ee862d102a1ab434d44f5933600ac00d815b012e13d4751816d13b6183c91344f59336039c04c809713660e9c4ee84f51e4e05b430589da89eb062c7a5862b1e9a182c30c868885bf026404b809505be23944f482e51e3e3ac40c58f7a85bf2744181801b005a025415689e3050e3ab47bb818b1e3504ee01583f700360fb40ad8303013a02640498097005a025476082e502763acc7be8e191c52062c4e389a111ca0ab44e182871c5504ee1fc811d07ee0fb409d802b0036056c76082e50126100c0ea8e4508ba13d416f8a2c89eb026404a921b0c9a192c1d3927f159e168c3338abb14ca402c4e342df83aa00ac00d815b1d820b9418180990126025c016924d1372239409a82ad15c20a1c75e81f51bfd04ee015801b02b63b0417082df05ca02743f4813b03a648e209dc02b0036056c76080990126022404a8eb31366196432f8f7d1c7238647148db100ce08a40c589bf135e268411f813b09ea0e9c4dc44f589ea13e48c04f7d860e07e47be4eb3812602546fd83071d6538d670c8e2d073e38d291cd24d0ca248e2942c093012e39840fb8ee69ce70c241828e72a50710e4234528193ae0754549527f8132025c04a864d0c961eac3a087f708d13fb647292389c63024c04a8309060a38c2727ce4f060e3fb293ec099012649c62ca8546a4df1ac436a52618132025433d864a9d83025c930926f03ea07dc760526fa4c2024c04b8e0303e63902926d24d13d1487632e825704413e1e04c809714b62b747c38afca287200c54a4fd99fc63cb41cf8fd89d4f1ac41728728944f13ec31749d986b6450a1d3c099012a194c1d343dd87ba44942308ea69367276451389a1027a26ca513c137026a289a4ecc99b13a204e44ec51438f8e05b41ee83a2a24b3a746fc81f51d3d0f7675184031d3905463e39142823b0f445468a6b02a20f744f781d515d644943298ac1023a0d6c09e8379116e246c82e924915ad4496546815107ba27bc0ea8aeb14d60d6c1e88099012a486c325864d15ae199c2d185b71582402c4e683ef149204f41bc904b916e246c82e500b8f8e05b409b85eb224a17321eeca6b06b6024c04b843107ba49bc50a4f8785ca13ec8258f4b073e402a1eec43107a20264049802b003602541fb83ed139a29247c38223026605841bc87b7116a1fbc4a983dd23cb1d2c3a68743161a2a9c58e91e38d620b947e7c4fb0e593e1e330865715822bac763c5a71b6f04e489048c386f2))))) (q (q (q (ReplayFast.packedGroup 6 0x109483346cf915e22e440a89870d9e1f7a591cb8b16c22c8c09c8ba096c304d409e8b6097172cec5c5813718252cae59580a516412d265a4871b168d3b7e1ad81d5225107f6318892703f93af621287ee9d671dac758c7cf0ff13ab63ec87b09d531ac436947918f221e4c8904e838cba1aaa73dc7d308a21ff2739c7eb0fd23996110821f00aa0302730c6b90dc1393e48289469c8b1ac449f88dd0e4d38d621b875501760c7a718c4a5096a00da70cc01d2591371602c80c495c3401c80c872520412ab635886d506433f1c4a442a78126025c3a982a706410a6e14d8318949b19e409d483781260254128821a8c2f204c03d413b827600b407286170592280441b8a4d15192a0e04382da8c2f04ec41b8a8d0c2e1d2c3c68a4d8b36477a30bc00905b204ec41b8a8d149a27e430b8a8314021dac4ecc7cf09ca1c5a30bca7f05b2024c04b871b010e26ac1eb84f5a08e3a0c183905e827713d4310813a83a704dc82e413b89ea0f740e9813b001228544f7811d013a039404c8093012e00b404a8aa7014a185c1728b1d13b62bac0ea8e1905921b043ba87408c2f024c04b80951c5e07544ed8aea89eb074c1ad813b0012027404c8093012e20dc50a84f50f6e0e9c5758617154e280c58e82e509f63d2c7359043072e029420389ef119a10c433087ef12a6479230bc3a715d6285404c801b012e00b432f89d9163a23943a38b0d15c210c421689ef14920ab40ea82870c2d276650a82e50cbe0e9c57587b7142a0264049801b012e00b404a874d0fde1524218842d096e27bc52482ad161a07541438f8489eb04ec41b8ac109ea27645818a1503a6002404e809901261d342c885470caa198c57589ef03aa29cc1ad8097012a0b947cc8f931e3e1a341cb9130951f1f3c8aa4a5588721fea4ecc099012a168c2d38e9515d513d609d8837142a074c5018b1d05ca2a9c560835b001213d44ec87870fd61d2c2328b0d0872125435884070db2250c46549d985ca00243ab8a55061a02944f7843108ca10e43fb840713b223345758953217513d609d84f514e7280c58e44f582762a9c5608a1503a60024049802f0036025c17284f50f0e1d2c58684bb092a40dc1858e6694b710b41c344f5813a03940498097005a13d41858e631c3a0e6472a876b059113d604e80990126025c7308f45206640ec052839709f627bc27a8aeb0fee276252ac757112e237439486b30ed62c5a500c76b0f15276604c80950cae192a4e9c7cb0fc120de004885483a704ec004885514d504ee004813b100620dc0e989d314b627644ed8a5493b307540498097012a280c53282e51c5e029408e8a4e83a7002409d880313b220dc0e989df0cb239ca0e9c3a70f6e20dc50081d30cbe38d45018a8e83a720dc0e987ee94030e9c3a1874d151e0b945398e3114012a3e0498095249a2a840528aac83a71fac2168a8f03a6280c57e41d3812602546e281d3014a39ec556ce4f1c65074e0e98aa0951f025c04a82e51c6229cc54783d51f2637149404a8f9b8a288a539cadd03aa39124ecc0090276200c41b80990056006c04b809514e63aa44ec8a8f14062bf41728e4503aa2b7432687a1155a1fbc2168163146604f41ea8ee8955b024c017801b012e1d2c3a68af109762a5424a80a51ccd2a3e00492611b8a280c5008a8f249a0b947184a01812e02549408a0115420b947c94a0187aa0f5c51189af085a2802547c093012a39924ecc093012a2acc6e29261151e2ab405281d513b13a8e04c80931d453aa60048e7313bd3a8e3a392709ce7371493089d713ba39cc50189e89ce7026404b82e509f6410c3ee905694e7002409d8803106e026404b87ed14e6194432d8e7305ca38d44ee89d709f6410c1eb8a01133538d61728097012a38c49408e349c63024c04b80a51c62398a739c13b1006002441b8a730cb619443f48e729c3338cc70c83991c5939ce73981d313d139ce7398e7b83a64932739c009012602545018aa11ccb02944ecc9d91c9f1f7471e4a738fd200244ef8a730caa2b740ea8e4503a62bf2722c097012a0b9471acf930fba3e6a539c9df0012024c04b8a95014a29cc5018afd05ca38c63ee8e6e94e7277c54a80a515660264049802f0036025c04a8e631c660b9491c88e515e212ec24a8e7a906f10c41ee8a5b106e29cc128846c94e70f745598a5b06b61f0404c8097137e0f5c53987e90cc6195c54a8add0b4e38c457e82e509f6410a718c099012e239439f8af10d5a1254715c8e11b6f246c2e54a7387ba296c1ad87c108621f6c049802b00360254111813302c21ee45678af114e62acc358862724362b742d385cd12362382567c74b0fdd20de1ee84310132024c04b80950f6e0e9c3308add0442088c1288157137e0f5c56788e515fa0b9482184fb106e2a52567ca330036025c0168af1055a0a1c7f082e514e71fbc3a18afc94071d0c0e949f58ec61e1a09dd23713ea002409d83d513e610b41eb899d14030974236413b94e6273c401813b100628244ff89d903aa28144edc65124c1276604c8093012a38cc7d0851b0b363e8a09dca09023b196c6e24009813a0f441fc811d0012276c33c89f507ee0fb450189d90cc204ea4ecc9f3133a0d6c015801b012e0254500816102720de445788b71176246c4ec8acf0b99280e1f689f307ee26741ad83d11406) (q (ReplayFast.packedGroup 6 0x399c72684f1010e39bc0ad86d11c0617745914a07836a438a44dca210e9e226c4fe85170122022c04790bd157215dc3c185630a46143c47f8483140d4cde00f802105f603b42874ab994421d3c55c89fd0a2e0bec01a90558a1e414e2b7878a9f2f0bec55cc33f0f15281e38988dd04b61acc39649d98dfa205a067ca2110262ae4067810b0fd20424355889b0e9e0244045808f0e96276482a90531f821a3c5038a3f15dd276607090bd13b1033e3a789fd0a2e030402a804f018607c40638001019e0234048808f266e41547cb8ddf1de208147e0819700f24ce641188750d22091299bc5170182015c02790bd05ad2ae651089fd0a2e2ae4071810b020e143c23e848309e12ae64fe85170e9e474c0608021009e143c2b1856b09e128363f587e903ca19243d78420913727f4048808b011e28343a58b07050e0c3444f89050a4a125455c8619113618744018b1aa66302340478fae9f23038407182fb1d1700d4287481394423e44409808f0122022c73589fd0e9e145c063800101a240ec74581070886377a745c08b011e0244735808d1f2e000406780c3018207c41028209009e3f047788ddf032e01da409cf910e9e42f440980e113b30bec17e82710fd60234048808b13b238e473bc41708d2043416b49d9820e0b5a409ca210e9e42f47c8874b001a0344048808b26624c0c73b89d904e20ab417d8e9700a6017c19f8d951d163a646f286f31025276604580912606022474b82d700da4cd474c878b0de6276412d53358aea4cce19f80eea66327f428b87eb0186030400f82ff05f60cf419f9331083a1ea43fd5331840a11a27c8ca2113fa1d3c28b87eb018e0004068808d0116023c2b6850f0a2200d4010848b0906190c9988e2f0182041c7c884431b694cc6046808b217a0bfc17d80e1067a0cfc060841d1c7e38dc71687a915f71bf438c825a941b1d3c5064ab18f52106a54fc2870619226e4fe87e90122022c0478afb0e921d145038aef050e0c3444d8897113e22cc89689050a4a123c24a8ab12662177454f861f02662c044de83d906fd4cc604680910b4616dc31a8adaa65f095c7414fd583ca4c6254fc62115de125430e8ab093fb1d2c4fe874d152d27f63a689fc947f3ea41438fd512b927f63a7808b011e27f43a18287153e0c345878fa894630d9c1e34a218e8628fc3a58a351f52256c482809101161d3451085250e9e27c4047895d114228c4368830c94631d2c51a8743147e3ea44ab89430d621d3451086d3265e28c44019137148d4cbe24a861914494cb62288fa2a657109c20d48ed91da00040078d64a65324f400784c4a64f1aec3a286e2a64b03f440b532386c2109c20e4df78216030a40bcdf7102d1016485832d08094c863419000a63f12548bf531d997612546514f8b825e3e2a98dc06d020e21126a9c1071aa54c662db86488d8b1b1401b531788e6146427e50bd84ee42f21cac335072a43da026c04d0da2126a98ac12723f94c4e3a386c70a0e1ce296fc65d086e4b7a988c26f05914c3e179831aa1970cac08290caa61b016405e4fe38dfa3f8a43ec66304490a36416887d05194c2e3d0879d0c0d4c2610280bea60f169c2e553058b2a1e32351c64303d5103e35187ee861f103c18753038116024472d5301846e179c0b952ff8caa151a97ec1f901ea02a297dc7ab0bb94be637c832902023cfc266800f002a40da97bc39f12d54bd640e8078a5e70c2c05552f19272213a976c39121ed4bae039806f0f561e9430352e983223b22972c91d11720dfa971c26922c94b8652f86daa3970cbc8e552df8e9e1fba96dc42f06454b5647791c321be471c0058172a51f1ae43714717866a4a3a389c7170f4a1c4a969c75521c948ee0e5923a9ef308a47bc52d1801e1332967d041060e416a7c0d2cf1f0207dc72452cf83f207cc71b4acf8f6a2b3a964c5090e714b1e40189c8a5771d5405d854aa573099481b521b8f9e486a95bc0eb00524a7a951c47709f94a860f88242a53f1d343a1850e9bef00540028df6a52f1d2c370528b808201e424d928791c6207a942c6af0da54a06217846ca4ff055c130527d903a23a426252718ea64392930c7cd07d21f82926c7530fdd35c62388d70977f2efc1bb4f298642418a6cbc1931b2d36a60c58da89d8b3b140ce8191032e3a92762cf291d8a065474f4f29831a066c794523b81be48e62188260a46f0fe490ec07100da0b6290dc07300e21dac38b51f7889a47962128468a3bf195c3f75181a096485a8aac13920ce44864079216a1db1ae438a50c180e201bc22883c4a17704d489250678272417282fc82311de13140038078a07f1cd439b870e9bd308ac6f450378652459281ac19525a1205e40b92be85031eac3d78280a00b0c0417d83671fdb10a420e4feb8bee06e40c04fe3866e4afa7efc57b079b0f344854fd98a623f1e23e850c9f471f4c3fd4f9b865a03dc8e34f8b8c82455a430c403060e21840ed800300223e2a430c8612322490441782e7000a029a7ccc42b21813e5631581de9f170c9c8764f8780ce08dc90c4f8588c2118c20d4f7d8212081405e4f7789161ec20d4c1a903013d3632190c89e5701742ed84ba8bff04ac2ff81869e4f08240b24f1f846a05da78dc4370442360477bc12122ad3bae2b787310916143a5d0c95312592e2e46e88ae96c3) (ReplayFast.packedGroup 6 0x4fd29fbd3ed083507869fb81e0a803025401693b8a7ff226c96653fd83020f129fdc803148944ee3e4844d27ae4f8489d53f98c5e4fce0e893f2a7ef03a417d53f5883a107c04b93eca7e7199c9ab53f1812a025c20f53e18aea1a220f0c42b27da00dc0f093b8a6e310ac9b881e1085606049f053ef81c61a229f6c36d06de00da9f5c0950126088a891c41f083a025c3d49122a6af4d5c9eb53e9889a119a9f3c01f01814d0e9a18548a2471134891841f27cb0cfc3fd53e38f7e1f0462a53e186ce115c3e993bb079d4f7e34493dd8aea1fea9edc41b27b319143d853d7889a1ff29eac47d0a1d4f4e1ea83d916894f461298468a79f0f9c0c050ff8dc243fc373538788922d843ec83e5270d0b7e04d82dea79b47fc27853cb9256248c88653c988fa144a9e3c92312554f169558606a78708f40fd53c18e9e10429dfc0a522354ef63b78786a77742f420d53b98842107419e82fa968f0f541ec8b46a76f1edc3a6865f1d794ed604384f0a75f22cc4a1837d275e1b6288dc357026a0f4c88d81fea17342e43ef53b38d7e0a5437153b18e9639829c5d38b22fd4ebe24781330bb911561b3845508354eb632985b700be4eae02d85dca6db1d2c9b65175a2ea0bea9d4c74f0f114e9e1b384229b6f3aa46db8946a74b12549ca53998b4a33128a8c66322a13e4624a92fc91373e449cc874d113614429d1c1390b9945d635f9174a743158c9d04f89892a3e229d0c5950a214e7e0528200a73b00c417d539b821202f29ccce771f224d6694185109f233e449ac52b78b361e2a7c8c44d0e9a4adc3a787eb01321ffc558856f0ee63e440775397929e23c29cac13d26c245fa9afd35f128d4e4e1fb846ca7230b14389538f86ae1f1440a538d86ae0dda9c5ca5f06fd4e263da8ebca1ff1eb487f53678fae4d9a9c3d0bd1461230e4619066a70b07440fd53838b221e12190c3210db1393e2928e4f0db14d662129358a703015c062537f86ae0f541bb4f7789123dda9bed37d06f14d7624a935ca6fb4d7c45b537b814a14929bcc59b0f094dde3d087eea6eb195c0f28ebd0f4219229b9c42526e30d9c224841ca6df1e9c3245213a4260bea9b6c48b08fa1b829b5c057017d3b461ab8ed0a6d3297c1be5361928e252445c891b26c20df29b3c2c50e294d9601080bea6c70a7c18d53618f32173a9afc91b0ba14d7698f8e4f0a494d6e60c880318213b4614183769d773aec76881f51c2d4a0e2b19282a6b3113496c87fd0c7a4d5e3d48812a6ab158c287535388ae4d463e987fca69f125488147d58faa1c3a9a6c4130f614d2e241856b0a1d2ac655887fca69310bc2344927924e3d429a3c86720b94d163e887b0a68714542b1854aa68307ac07180330a294cfe4ab89431d514cf6019802102c14cee01891569ab712bc6ad53378b7e00da999c48b0a29451e8a382baa657246c4a347198f9e1c6298dc12703d54c5e4be88b1122a0de43cc85cc8b1f163c355530f839209823e5c7cb1ead4c0e2e087b0a5fb169c7a8912f0b954bce3578ce6a5cb041493d4927924e3fd296cc7fd25771e743f752838ade1e22905cfaf2363451c904518392b2255c396517584e21b9287dc35712b143ae2c884af09e1437697285d0a15709dc19d8300a0bf200c59f505584764a0a7efc0ff1fbd3c6e32e8f1a90c30cac4304871846221c2424c2311091414e07b917496c701a45b1504f81fe417a7cdc08b1f35408e19492d8a01715544c84fd581264c6a7cac749261d3c5602292f29d4708cc7ca453b821614ea452c0f911493a662d2900a9cef1d34905439b81f20e6a173c33105cd25e608189789ce3040492a49778aae25da4bac06b12e9210e0cb884292e700ec4b94e678ca63f5271fc54f262d38de21a904e9b2b010c97e4d5b8cc64aea57dc65b1d452ae60938fea947310b48114a21868643aa506c10b236127f632b91828a73042429c496781e6259a409c42521f51db61b0932a861f0cf418742a788660a9a0e6c0550399191639990dc81a70cec85540d19f224cdc06040c78e86031a067c0570559031e067808d011602443228e39011e39ac409874f217a4c0c06380ed05fa105c3ff809101161db42b98e9704b61be474640c7819e1914045808f012239ac3a790bd2606204c06880c70f063a6474b86f31d66096a068c08b019e023c04886451cd61d3c85e808d1c721fac07082fb05fa09c473b40c7811602440638e8d00e603443c540c78116023c0488e6b0e9e42f425e93030122022c0638d9500da03446ad871304b503460458091011e39ac0449332818f031c06980d10122022c78a881691ff144428785b708fa1772322ca2113fa145c32280e30a1e11f4241859f010a13c2322c6451137158c8294645819e023c04587e9144227f428b88130e9e191444d92b70e96022404885110a1e283401a802108fa03bc1568e671c9a28e42bb85231cde23fc36888c714fb4cc453e4a398ee61e2a44dc08d011642f444d80ed0ade15ac17d82fd006a09fc28981e50c9238b471f8e370f4e2bea44dc5110a1e00d42448a3905fd19160678a21102627f428b808b011e226c32287830ac639c4737850f090639a43788eb104b5191651089fd0a2e191401090548c8b033c510874f13fa145c829808b011e0234717874b0fd214442878645006a00cc23e8483055a))) (q (ReplayFast.packedGroup 6 0x4fc3678661085650042268813083642f4a1e82fb004e09c424b84690406177427682d6892f1e9c24b87fa8d8b1b0c3624e678e9a12b496644a7894e1772655c91110f12be610184689463250c459837f06ee04cc3cb94610bb91db622492048d9f0794215841d0f6e16dc73387f5236d0fbe1f68388871b0a4c150803683c312549af931e827f0784215813f07de28c46718cb1071a30a440881d103ca33543b686cf18d11db62d3844d08561f041ab8a8f19c21acc4ac93f91256326431886630e9a199c96c438d83c2338c21587b906c2204422681d103ca1db466a943f0b4e09c41c681330b9a244c896940d28f23262518c80307dd1b3e9c38a30892f1dc4a3843ef827e44ec0f0842b19ca32e467783ef1866204422681d103ca336c2d384971256245c2528b7723de2a3c1f38ced18e61acc3e290fa892f48a4a089421199d0fbe0f0913b19ca10ac1b08811089a50dc0e881e50eda2ddc66d943f0b4e09c4843838d07be04cc63991452796244c667912d0fa2504ca08413f885604fc3e89409092e0fbc3678811089a4f5c4c4809503a2199c3438cab270e2be45f38bc117be2f2435885a70f8244a257cd16915f251c28b4c6b128e22a3c5178ad914ae2bcc14385a70f820d5c38d916920c544a61ab9128903348842bd46cf827e125c3e8842b155e2acc36743ef827e502424b87d1227610ac6758be919b2501c226881127ae0fbc0e88667185e4e1c318828718de24ac1ab88b306ee0f442324497900604fc40c8cab2276113424b8bc528122f843e8842b10224f5c0e88667282224ac48b84a5166636de1fb8464892f206409f844d092e169c89d8cab0fa210ac40893d7270e262404a81d10cce1a1c318892b116636dc143846507a20ddc1ab8a6728e136de5229470892f44eca048aeb15ce1f44215849699971dac3c34caba8124dc2653c78f0da9315634387f89033200c40c4bbfa67e5172521c10523a9206609f87d1227610ac5608abd0d9f113424bd3d70ff61a1ca3843ef86c21ee4408844d27ae07443fd876d0cce1d5c9ed82dd0b4651745d08630827f10ac40881e5146204fc1f7849727c651fc3678ccb17b6307462a8cbf0d620a1c1ab83d50b4e2efa367d47f146204fc24b93e307de10ac40881e5089a169440c8a4318da1b3c54792f294871134215881103ca04fc1f7849728fe20642d28a3127c6074435886cf1792317c1438a8f18d61c6c8318db7289624fc2478c45225a198c3a686310cce4ffa367c35707aa205471586cf12f60ddc36887de903316946168a8f18561c6c6db944b091e3024331874d0b224ffca2a8540892f0fbc215881103ca04fc518844d227633ac5f48ccd280e31bc35887c728fe30bc143835711c2205448d88af20ce0ddca0e8b7487df10ac40881e5027e28c489d8cb5196e2f5c6538cab189a1ac49f185ab28fe3044143816f86ae0f545df413f946210ac40881e503a2113489d81f1100605bca3f813f07de33146698bdd18ba169c358828728a20d5c5478b6919a247bc3e283d1177d0fbe215881103ca07441f78bef19be31dc143922928a224ac5bd88b328510fbe2d286b107de19a4914942d12561254a328e7718950fbe2d28c670f8e0d5c71584951cee325a0b7c803195232f46578c510d6216ac9149477125647bca3283ef26b504fe6108c27148e290c61c8bfb0b4a19a491486b10f8e4f2ca1688191256124c24b816f122e256409f905ca8ff10ac40881e526e311341b0876d287e09c48784a31889a10ac3e9937107ce28c2a3ec28717b951ee2cf878aa8f31d347cc51398f8e44e2a3bcca9195e51345b2547589e63dbaa17d42f115d51ce3e3835711c144ee309913aa8e31dcca37d3d101dd51b627d93baa8d70d5c1e988c2a27710ac40881e522754cae995931e9f933f241bc546394be45fa9ddc7c70b56518a518c367277628c2a34c35707a604e41bc54678b464ebaa32c3570f8e2562a31d1272151517e331945ea8c3123c36c545f8e9a4742a2ec6b10e514356143830d21aa0dfa8dbd1b72771516e18688a1129151661438aaca8af22c442843f587ea2152a2ac56d0d1116162c29274a8a72e84393545186ae0f4c763542da85a5042a27c287271951362d593cb8cd24f2c9144485890a4bbaa25c4951b6d512602a8160a88f04e486e544582724df2a21c7c328831694715543f889a1db417d943d81da0cfca1dc9890d121ffaa1cc12b03054f1e9e390a8a86f0fbc71b54358ada1442a19c5bf0f6150c62b18510a85f44b4318542d9256245c983540ba81e479e02c8222a24716ac334910c918704e446150ff87a210e48f34811889a448a1aec56d0a1d04fe1ae8811027d12d61eb8b38894b04e48a241e1889a10ac56790ff096a1294a1681e0a1ff1134215874b159e502c87f542d8856502aa15c7710b161e12a14c35708560ddc1e8844d23cd509e1f38ae28fab135c3ea54258e964a3aa11c74b0dcd5086333941f8fa24f5aa0ec3d123dd4fce31793f30c69506e1289392a8330fdc8f753f989f6256449593f8a82f25f43ef53f9a7f242caa0ac9031231504e33393d6a823169c318540f843e088c08480c0a81b169c859540b840e11a2152c2a50dcd502634189fca8070d5c3e083a083c310ac20e841f28060db40f0540799b2169c65b54058dfa40daa01c0950046) (q (ReplayFast.packedGroup 6 0xdec45b891b0b9a168c2d38ad90fa20696341860683370d6440a416f86be43c2031c07100da0b6403183f707ca26ec0b68a5680c748dc57f87bf0bbe264c039807100de01b4031819b034a486c57982d905ae1c6c37686f907ee0f941f6828315da36ac7a7862714ae28bc25880fd056205bc7ad85af0b5a010440541a5997e069403783f71ea9069691b8aff197e1efc3ef897b123e3cec1ce81a50f320d6c2f5941314f1069690d8af31d4213040cd86fb1e760ac491b85df0c4e26ec57f8cbf0f7e1f7c4c2881b12fa22c44a0806f12de168c2d785ab15b2194c2f081a50dae03ec0d081330bba13a47b846d7932601bc03188c1101600f4020837b0dae28bc57682a31e6906964c9807300da018c2bb81a51182202c02086d715da12c427848c1807e46bc46045e180de01b46d741a581fe040c0d2439da4362bcc750819b0dfa1bec79d923715fe32fc3df87df12fa01bc7ba87f30fe23d647b9839d0bc225ba79dca57197e01bc1f28f549d4301cc0378f64997f0f4490e419b80e201bc0cd8f39246e2bfc038806f0fba3d0a0cdc3f700de01b40388da51a5248dc57f87bf0bbe03ac00c80271376189c0cd8f39274232fc09981971e823c94344923b0ca616dc1f687ef0bba12c416b874f0559066e4dd806f00da01c46d2923715fe037c0cd819d07b23a84792927f145d32fe037807300e23cf42ae923715fe26ec0368da50f7e264c03193a1007a065c79284611e7632fc11c80fd0656497a9d0d3a107da28ba9d0c3d11f920f9452b480b901601ea7e4c3571f920e929c3c74f0f0d4cfe05f83229f6f10a47db4fc58e923f12730c74b0962398273fc5110e9a4e8473f52d5867e46fc802504f8aa2413a961c32d2585408e1cc902297f3062c5fc48ab8cce22aa902c7432935468e216933e9f2b195c9c34e678cbe399a582c75116093c562148f949b4303dc78a4d658cae501a632c753294d06a608f81a8880b229c2024c5b80ce468a627c22b1b41151603392d48a8715143f48542987f001400a85571bea13125fcc22929192d2e0c8904f21be25b400980031ac91c86a50813e86cb0d942128721240a0d961b28619189d0d96390859b07de31941b2860f18b50fbe32894be86cb534431485a516961c8461f85cd20ce04cc09b8bf9173210b432e821f22ae0d941f74c3f8cce30fc3908913225a18c40ea8b99086211a4a6ac59b29a71fdc3c554d18b361c84a67c6ab299b1fa43c647818f9e1e043fd54cb8b56075431854c98dc24ecc71854c7827a485aa62c4330fdd2d2e3118b4aa40304449004a65a29e446490b4a638ff60cfc2cb841f025a07aa433c25f29811c86390869f04be299453187ff0e571dc4395472184ae2e6412e8b4b04be08ec5328a63089a530461f867f0e421e9c3e8886718b54e16281864690cf1864627813710ce4174632891d0ca2192443693848e43298c532825f0e425302433c5a7026e1734433914ea9871194a60c45301dd52fe33d86aaa7d310949f454bd81660c8a2a4c09301321522a5dc09501321932a5cc3c905960f3aa5bc7a70f5204c2a5ac107018152ce35e84ab0dc1473621891cc90c303dc430525b81e6496aa58c7ad0f4a0f22a57d189103d52b638487b09b0310c412b8d80a957169c2e754a98b6e16ec8ab54a78d7e0a5c37154a5844a08840909106a93301740b054338d7e40ca6dfc5bf09190aae3ec943285330aac14c4147886a08941108147293136a61da87b09b3f3b146df8da91b3d528e5c58728a94310aca00549f9172261c3ef549d895616e42ee549b8ec61ceaa4cc095006d523e04a8097084140ce3a586e29fc340cc7f0830b1cc54cee99d82f8849f0264a47414d886a053412782249d5b3cdc756540783c6501a756c5bd1d59525e9b6850ea92b0b9420348a5808e2292a49c27105fd524609392aaa60b33149828cd2a91f11f401b548d822e05ca455c5591155522e19e8300a8c7518c5e254898912143299bc06f02564cdc0c3548783020f2a14cc43505314e6632b85c503c64e64a40c35d0c994e6632b94110c92143c0f190daa3ab47549cc8cae85330a64a2a9480a90b1f5c79b87b0a9070c9c4c65481828e0e22a3fc03d00f151e61e5947782561ec2a31cc0505ca30e2981c7d92605518639f876905f1083610687eea8ab0d8c1b280369e6f0da479b51a180b24682a25c3ab0f6150fe2fc85f10f6150de2de94109e6f0dac01b4cbfa01e179c79b45cb92fa24542e593070b4a32fa476c06b11d91f363e69420a85b048c09287b0a8531d243f7542186d60f1aa0ec24f01dd504632b8646a8130d641ab8c3c909309a44244f1b8166088212ac25501de02cc78d54078b8a1922a00c65d0fdd4ffe22580eea7f31d2432e90e4a7cb10dc9f1c0b3063d4f2e015935aa5c34b841bb53bba0d6087a9c3c1e50c994dc65f68287186d45ee2c685a122f54da63588726a60b13ec64a438d8e9a4c121c3c38d070d4d6e00d816127d54cfe1f6846ca5e711341f851398b5644e296cc13f259b10ac12b9205889a11a28eac5a70b5632a22cbc45927ca106a2c3c5970b0e03ba8dbc6b30e512d1e5a38bf507ae2cea8b4c357277544eea318376a253200c61c46cf850e4da48bf44978e4e2e84319413f892e182c09f4497892e1b3c87dc7a9210f11349ef93d68d9f10ac0f28810892f) (ReplayFast.packedGroup 6 0xe9c575557f8b7a193aabed137162d55ee01a803306e155e62d584fb28ca255c39355778cc24bee2188ace960b197c25b92fb160951be21b946e91cb025c04c88e4aaeb1afc14b8b04aae71a0c18e55718fce11b2ab2d56518311bfe15786fe8a0b141439c556f8f461f9c3f180970126523c18f813aaadb15cc0e1556b889a114452655698fc61e32ab3c117046e05caab2c495181d558e3218688aac3099415b47978f2e0ddaaafd3a9027d55765b58b70aab701f4aacd2a91e81555e954807ca19b15448668f40aaab14c425d55538a6e3a4aaa8c6af271d553e11a948caa9b03fc925554b8a363f7aaa4c25d2725551e34386deaa8b2cfc1438b76aa872e9c09c8b8caa834aac01882c8aa7f1dcc3c3553d8f461f9ca47809caa770b0416c55398b3e1e32a9bcb79027230daa9ac7e50f42039ca5dd4bb0d11125e27d8496aa670d64a98c2e5081926ee3a189baaa5f0fb4232552d889a1094232552b88322cc49ed48878f6e10dc4434489891218fc28a542da85a00daa94c42f2a4f11442324a558eae2952a92c7750e1d548e02a80c496d7546c5b78ccb0e862dcc3a68b572a422cbc3b58a8f1d6626fc0319523119a11344a98b4f23c62dac342947b2981548e21c932d089a2d145a7835b292954863a78ccaaa3f0a7c3a992daaa3b0434130551b8e96332aa8cc5750ada3702a8bc7cf0eea1c42a8ac5bd2911300630c84ba97872f0c60082e51869418607e906084931a3c124551380ca03f4193883aaa231fa43f58220aa1f0bac927550d88a23e8c23582590e55542e3db86530fdd5426328865d03d5541e3f487ed063d52d602794b4a9f3015c7e54a278b56289a902c74905e6107c20d87ad025a1a8c39f4f7f8d824812721d4f91c8607dc7bf55058ea21b9aa81c52f00aa3f2a092c121024a1922a80c6610bb920862ca8820a9ff1d8c6e054fd812e0cfc90054fb8fce1f9410f54f983f2390aa7bc335057153d62188464a9e71be49fd54f18abe2762852c0f300f5425619f8300a05f0b740e88403083e31f2816c3e5058a0b52764d4c10ff93afe75f902d212a1bf48524ebf9d7e409c378902e9d7f1be437990969d6b3ad47064eaf9d5e380275acec903ea3ad2757ceaf03ea3afa721ce4303e638ca146cb0d142a0a1c5244045808a0c2c1468da0a0a700ec82954ef8062056a053c03b014d53b608d8172a9d746fc17c54e98ada190c7e354e79fba0932a72c62929c715b47e354e1a37e42daa6fc6f9102d537623b8557098d536e2b193d4a9b302945994e9d86b610226cbc1991b2d366674e81911b31365e11d8ec51b2e367aa6bc05f006e12ac4fd54d1877a0ec423546dd8dba27ea1a4c267060a0d22a5fc18b0326381aa57c08f064e4b02a53c8e71065526e0938180a82701440b054078ad6120c97753fb9e7e131c9d0c00f264b00548b2531988fa0d72987c74b0f0d36ae3a28daaa58f15843b052c5885e119242cc74f10b14ad62178db6a507142474a527f8ca219ec3245159827a10ea500c59b140138de1a1931097a71dac3874bd180be4b141564a3984a210c49c949ff8a9e15f24fdc05f0559130e26183f517a91c4e3a187868987130c5e9871b17a20a8c3a586e30f5a4562261c9fb13fe10b41f684650ed651ec3c5858b01de0d0438984e505b10f8e1f187d306be38dc21684c321e2114451c805b0792434423352738f561924326848b06b9497e2b6850ca477043498752298cbe152a90ec7d70d821c428d7d2830ece1ce28d5c42d0546130a8bcc425240211a28a5d08305a9442e1f391eea1e30f7c8a544c387be130a860c05f049d428634194369f3b15642a9856121413dd619493249ee70bd4177813e9ee3025408891aa9ecb019492f4f5b820a0d342be891111593d6601e811903e603ec0ee94af00f1013628c804c9eab043c03692b49e87025c19d80ee9e83155c23b84c49e7b0bf417c827f0e713cee09386a29e6b06cc1304ea188be1fba74fc23722f136be08585630a5e02fc010850c9b571aec39d4a1787ce43024ddc7650f0d268e3b2873a933f194c98c42b185620f444d1899f2182285a4cfc2b11346267c1e883d710aa29124d1c3d11376268c6d583d310aa27226d5c85514cd26ee1e890c08563018c158913710062b4a158d2370561264e825843a8563018c15892c68ddb1d3c87242b180c60ac49fd44c1887249ca190c2ad05ad0ac615886270dda0d5c260832102da26ec33087b708621fbc036807309e21e0c4c94321891e12c45848dab15fe0c826d5c07300e21ab4357871516252bfe038806d15e70a0c16b42b1856248dc031880314cd2bb6411807895b348f424d4ac58f521e9c0f28a9b08563e72557c1e508561072376c06310061bb24d1c3d507b2268a53cc7350a1d295e0ea92288ddb1bb491b8a448ddb1bb491b87d10c4e0fdc90e46eda46e1bb2517c66122151bb63e88ad30f3a01c40368019004e48741f283f714ce27240b682d71376198421887ef0e9e1bb24ddc9c900c6037c0378025003227ac0ad8261047a04d474f499380da01c416b8019004e1e1c9c386ed8e960ab236bcb090bd712c494b45e18fd61192260c80300c50e763e8807300de06962de81a480c7018c52b82b187ca4302031d21d197e018c562807300e201bc03686150c1626ec55782d705060fb4517813906ae)))) (q (q (ReplayFast.packedGroup 6 0x10ce33c87cb086627bc21885fb0276114495384648c03024c04b885e8bf727bc011802f00360254215844d27e910ce3e58a730f9617a44e683a1160608f406e81f104c2180404e8093012e025427d8aa70bf63dec3778427151a0b9450a84330eaa476a377c1f1139a00ac00d80951492056c09a8eaa8bf72734581823d01ba07c413086010c52039c015801b0c56075454684271492056c09a85fb1d9d18060f88099012600ac00d80951f06075490f8a8d084e056a2f4c61f0bd117ee2f986888bd302742f480e7005e3acc30a92ee8bd31f2c5018b1d15820274073802f005a199c2f492ef162e18042fd92490d662bac2d38c3f15ca2a9c27d8acd0c5e1bbc495895906aa1e1c3f1874b11192b963e58ac10bd20274073802f25de492457585a715ca30fe3e5809d01ce00bc977924915d6280c58e8b170d66199c3ab8acd1cee2a9a566c4fb28a618ba2f4c09d0bd2137c9d845e98cce1f2c5018b1d1582027425e8b0d0d621dac2f98ad70bd216945668a8c8bd312f456b85a50bd24cb45354ae58e9a4e0a2f4c7c706b617a2566c42707fa292453583570f8e17a23e5c09d01ce00bc3e5861325dd2a4618483071da90e8695b876b074129de212948e932f1d5486243a1813a039c017860f25dd027604e83a10faf0f84216952687430a6c04e437b8f521eb4387429b884e024c04b829b02750c8616282d8813b027403a837b0cf20c8404e91370cf22854524809706f62d84546835907ca01d400d802d162e0b6c14182ad11ca4c3c58e87570d660b9422892670e5211944ab895d086222cc45089ef06fa07dc1864321803600b43eb82c521da0c821bdc37b013a01d40728097005a02541fb83a105b20b2433c8f7f102204ea1d0c42f084a04ea1bdc09d226e2924535835700ca026404980890056006c4e692ab07a60dec4f7815b026a10ec45788bb2b060e842308a911d4a3c047038f03023629da1d0c4390132024c04a8997149e3b0489283a1243e08bc0c894831d850dee0f8809d226e292453589cd07a600ac955807501ca024c04b802d2b0610c42da846105b20b24374837b2082416c73e8327060e414a1bdc09d00ea0b6c1419137149227341e9809901260dec7a9925b1c410dee52489cd07a60d5c015818d02da0dec56b88b70c16246c560935b228a195c5754a9180ca02640498089012a3c847d08e331f3e05a453bc16d08ee03cc01d8c3f1015265e03a8997031a065c78c49979b323aaa46cc6b3074716ac9c743a18f8a0e841d186f925d11bae3339114813b1bac930809c8d7329dc1728ae488030b9453b84fb14d9027604e8401142a1ae458b88e5163a265c37580990126022404b809526e62a341728acd152236d46c78ddf1bba376407b86f10aae236411892a4959b027456682cd0e961bd2588c4eb0f192b3604e86eb07ca1d2c3c68e7b08a2119423583c508621a8486946b98dd6027435c93669523377437c8dc894c34b3c73e4a4f9f023ad2375c6eb013a100446dc44d02751bae375809c8deb13b437346eb8126025ca9288db02751006049809711b50276072802d013a100489b80870dea0b24ac18a4d0126006c04b802d084e1bac156874f08520c7a375c42714922734015801b05aa118421285b513de056c09a86ea8deb1dac277878a8dd7024c04a8ec11d5e3ad437c91cb0e3e254444445e3803600ac0ad92ab012602545278a9113ae26bc511816d2175100604e845101ba021c1f2846508d61fac21892ad04c10ff604b80950801027604b8095013a0ff4200c457274d0ff604e8df11b2600bc04b802d07fa1bd437c86f10dd649845868a8d14061b2c58e85e30802298446c8dc894c30b9433c8a1491b30e4404c80971bbe376c6f18557077a1fdc6d38de1023608bc2f3862b0cee4bc474f4401880223622f1c099012602546c58dbb2b0236e473b851d154d10063e98099012e100c2008cfb1bbe51744ab89590b4618b43d88aeb077649246d385e315ad236604b80951b92100c6d94871a4c22c321fed261162d02766f88d9301ca00b41648099012e02741fe8dd12b0e375c37881d716210ff601586f9162e298443885df030e215404c809707fa280c4e28b1102da36b46d348718df2184c566409d813a1be4abe409d81ca00b416480951b6600ac4388da52556027408c81af1b39027601580e5005a0b244388da5030e177c04e83ff012a36cc04c8dd111b21fdc6ea862b0466562a46cc02b01ca00b416488711b4a027421392ab00364e441568dc30c4a0a32438c0e5005a0b2404c8dd10aae024c6c680951b66025c6e4806b01ce022408d822f2b1a37543fb8dcf0662100c46c85df10e21a2431481df232220ec07b8dca90e31a7434f8dd31b7a03e40fa887091b3025c6e480951b66373c2018331045e02646e88f4111b223baac5c0991ba211dc2ab80951b66077cac5885cab1b02546d9822f0132374423b85570bce18ac33b89332b17470c26255898132025c34d55879b921c946eb558583ea0912ac1ca4d2a4b025c04a8fb29be337c45475391812e0254214841ea54f025c04a83e500123ece212841e9be337c43b59390884f025c04a84271f6537c62268a4c92eb25d49538ea29bdb1f3c36095249b2744dc0498d93013237c45018b1d2b0237b4278851d0b222a9aac0ce77005e006c55384bb09f6) (q (ReplayFast.packedGroup 6 0x4852500c3bd210637b485549ff886e02cc11249f38e9a39ca4f4c0ef0e56279e94a86de93cb1e3408782da93c73b6477683051df1277698882da93af03ec8f649d593aa0c241828e1e93ab386c1838f2e93a318143d849cf8b562b324e3d1771e1927164e28f110a3a38424e2c51f0a32383a4dcc32b1ec90f3607f83cd133526ce238906c935f03cc8fd49a780aa058a4cec0590f6a1edc23e9554933714644ff48db866e4a7242fd2210af920de84885451017004c26246b997e62f241438c688c5f169c4f2862e8bc704b40f443e38e861da43c3418f83aa44c204ecec51b3e365c6cd818f1b4500be26e86e0804719e42f183e323561ae47ff8023261e2394017809d1006025c5b087571cf611443b5869d221628cc53d8af715fa277c1ac87dd8d66075493346b980460fdc33c809d0d72200c504845104ba11aa35cc6790bc7236cac145b587ee2a0a261c15709850f8e1f18023003600b433c83f7055a2a0a2bcc5a70a93447c1be44c3886a10ce33093ea805f00bc1f1c02307c60a6a017c02f098615242198095003600ac0b18657012635aa27bc01b005a13dc1564549874e008c04e88030c362b72261c02304a200bc015801b02c60e9c011809d04ba48ca017c02f0af2492404e823b074e16d42a486790bc6200c5198ab315922a544ef8a090b4a04f489e84c28bc720dc01145b58132024c3a6859125fd15e604e9233005e152612e80228987029409e8200805f00bc219c023013a200c3118adc805f024c04a821b013a00bc40189db13bd00be76089c5012602542198725013a1f74401924909863aec3b5809501263b0433c80e701ca00bc01692ef149e276c57b8a090df20b947578a7b07fa0b22219c4330139130e0118093012a0fdc72144339006276c4f344278132025c04a841f08461fb43d7864c88031d442a443a18b4e04dc2e640238866468c011419980ca202a011c4330b6a10cc2f1809d012e066401183a113a23b0433c89f30802287c1728a4111ca3dfc51b871b147510062269524874310cc0cc8023085a43c414d41998866468c0cc42a785ca217a0ccc1990742178c219809d0056006c04b815b146e15e438d8f7f147506661d085e3086600ac00d88e50332056c2bc419983321d2c47283a10866027415386b9084e489c3a58400884f109c2198099012a266c2618a0f133a27e427d81d51f0608f42008a089337109c21980990126266c4d380a5135e26ac54384fb1c9608f42008a7a935f10cc049809503aa0b9471489c7047a10044f349a794da0b94550499b884e025c04a885f14da26bc0ea8f7b047a100454a485f8132024c04b8095014a39ac71784fb03aa2a1a35cc4270126025c4dc89dd1526281405286b91c8208f456e84018cb22c520ccc8e50742178c219802b003605742bc8427054e06644ee8a050d723b020ccc4330bc60e8400d802b02ba15e42138099012e10044cd89d513ae27a44e784fb05ca3bc47e0818b03323d2c82183e12555100621384330126025476089c51366100455d8aa1150e283c09b80a503aa37ea200c427080213ec2614579945a27445118a4109f627121d0c5910132024c2a184af003600ac3a685470cbe05743c2811d0a2e10cc04e87db012a0e844e284df0c4e293c2ef85571e82470c485885f137e2acc2bc8137134d217e401809c87431dac1d045e386e610cc04c802b0036178c1d3885f03e2056c4e289e31cce26ca4f1c5e30c32217c04e85e3003600ac1b981f102b610cc4f1880313cf027404b8afd11ca3dfc578871b15ed278e09a809d138a3b041d38093012a1c9475d880315ba19e427d876b14122a5457b82e50e9a15249db871b14fd26ce04e8097137226bc27d89c711ca26ca4e2c0990126025490f89e31f0607e471c485f8bc610cc04e8093012a217c10d88030c32277a42fc5e306e610cc049802b00360254743815a8bc70dcc219809d012600ac00d809502c2086c42f85e30742200c50089de9367270c7bf871b1389178e04c809703ae025421983730126006c0158161043626cc4f1885f013a1f6c2f186270bbe279c4018af115fa2acc0f084fb249219e41438bde93cf025404989e30132450c2c88543134e137c2a78a4f1e82470c48588030af1178e2198373003600ac0b08093012a086c4d989e31d820274017868b023a30042cd860f134e45dc2a78a990bc615e438d890b153a47d416291cb1d5d269e04980951d9a3ae40fa8e1090bf02741b984330126025400d802b02c2086c42f8373003600ac0b08ec11006269a4f1c0990126025490f8eb6934f3ffc33c874b11ca4ab42748afd14124a5c17287ad14ee29ea42fc74b10064ab44ef45498cbe12dc2a4443381ba10cc130885f0cf229dc09f87ad2b11217e06e84330cf204ec13087cb886217ba377c80315e1036e049809701b510ce2f48433013a00ac00d8097005a025433c8257055a056c37783ff2a4a4dcc230859b10be1f2c30c89b290bf217c4d083d5134d217e1ec83d714351f2e7828ed71dea3ba408283488ddf19e409d85fba55a1fac2f7c3e52a4d17a63a592ac88671f5c14d43a1813a279c38d89e2813b02741d087cb0bd210cc2f78aea828f0f7c22883c880470e9c0118093005e00ac00d802d02ba051c0b045ef874e026404a86270bde17cc32741478cae051a2dac4310b69) (ReplayFast.packedGroup 6 0x40c1cb804d05ce21348d492dd118a21cc50f83db04860d2c0468266869707fc43188c71f5e1102173c0111bfa08a403581710016099e41d832b1c0901360088dfd0206064c11488750d26092a008c011059a37fc1338e0d1c2a01346dc42679c0a043470a802300222a5455082670aca1e2a133c011059a37fc5438e0906563854011810d00da03bc7a182c11c0634fc18282671bf60d2c43f82e695430d0cab64a959bf200445438e09059e381c70283971b59222e1678e06802300442738e0c8023222c70984ed1c162a547008e150046043403686f908e2157426388f12386459c48591cb1c060cfc0088df9038648042b78e111c1e381415bc105133500467008e150df213b470584711116384c2ae84c711e2459c8e58e0311de437c54a80110732381c1688dff15423812008c2b700223a7a54ace1509de139c7088a951c192a1e1a0810d00da0b346ff8e15004636d40778e0d1b7615a4708804d809a2a1a6ddca951b7313bc7084db580da0434011834101de15946d9c5730f1536b611a832b09ce362407e819524f12a8619f8097021a01b4a7e8e11154203ba6d3c0230df21bcc706922b1c2d369619d8e03011e38141a18e1700ce0c9408285552511368e2f98e129b3f37e41de8e089b3b0c9c9344d9b825251da6ccc18903224aac6fc49b9846e08cc1168df91bf637f469f89b91b1105d6474919b1b320e441de83ad1bf2381c0ca81749b3342bc8418e0d0dd2132a6cbc55324d9364e2718e109b1f381c1658dfe9b1b1c8c1804d8b85a2381a67dc39107fe115c2208e08987f0ffc57bc1f103d12bd6115832b1279287e0478331238d263e8848e028edf03342a8854f0aa615547068e0f1c26385ca03876f1c0905e60dc8d89019a03640bd8189072205e470885510a9e15547068e0f1c2e137ca038e0b0dd21c2c9258c3f1c0105e60dc8d890a9a05ec0378d0d09c638342ae85570abe384c7078e170d3a05e404c86891c021f4c31f83bb06861ec450f80ee82f3035c06c817907222bdc7048af51bfa06ec703844511ae47c48fa898e987f45b415c4afd8652381257bc55d0abe384c3fb8e1695eb06d491f447f88fe4222572c0711a1a493c03c8dff007209bc020803708fe382a56ece07076237e2445c06d021a13b470584e709de383470884710aa238540118a950aea03bc192833f0686380c4458e00957706e491f4aa184ca0ca42a881050aea15bc7098e0f01222a846fe822d14da40da550c0910aa201ac55088f12386459c8e382b3046e08cc1c88df91a7e37ea550c477098e29b637c8e14937301ac7028105007e01ec40e88e9231626e4700832904ca29b41598e17072215d42b78e131c1e46647a082370466177c6fc906b1bf526e67028105007e01ec40e88e90a9a2a843748a2d1c2e15d42b78e131c1e02447a085df0bce37e40da954129360ef46fd8e09046226e2550d1b91c1e15bc5278e16932b04348b98d8912cb00fc54e471d8aba2594709404d88e215440118a950da23814082871d0df238041a18aa10ade383c4cd899500992a86086806d01dd2a7607f807a95330cac704471d8e3a131a54ace1714763812549c1050b012a1e2768e0a95070cfc2b787350a1e144401a863d06024f0417d471da72e1c7253fc08f25c529de00a8fe294db041419b94f09487382c4c8c52929b525962ab85511c1e384404c8f54921f190c879428f81921bcc8e5888912ca0a3c39187251c1e243c87948a78bee526a1a6c6f300460ca40348263001a005400282691c060cf417d83010606105c1a68dfb114e470c8f8906d00f638346c489911c261584119830e932301cc19e85711eaa428c708810d0aaa290c1138dfc851f008c194828f0aaa15847088e13132200141348e03067a3d542218d8893231bcc1949207257d1d6e3798329061e023c046800d1c0637ec87792bf082e0cf4181888905fa2594391875a861f0ca4034916524324ae48af826304d224dc6ff83031c061d6c1879069216e1c8c20993b891b71bcc30b88da921f035c0d98577121e45cc6fe8227045a29b2487c56b00e61bcc19490a31c06472c444918b12ca20743ad8723269614a47058de509ca36220d9c6f301ae0ca47088a3b1c1a01cc2b58483121e29dc70481b32146380c8e58889122225944c8875b0a2e1c8c2874a77847208c4536ce130c8637ea487c4830ad6432428a85170e4615f41478937121d06ce7088a3b1c1a120c2b580730de6035c0118329055e34345368dfb044e08bc1198dfd1bf2384c301863f0c72501c0d98181030a00741c8948505721b0444492731222145c4c841b3821a06cc16c4a6d8de6035c15786431c2608dc1168df91bfa049c536918f1c06472c539c88912ca1d7a536c10d01c2008ca0e931505b117fe70886e90652185c01180751a1a4a742a885550aa6383470b8e1300e61dbc6fe8113108a382497b85ff1bf1185e000800d0c2d1dbe2b880731c2a008c3b780ef1c2a04346c4870b1c021ba468687f71c1217fc6fc84df073e382ca7b916d1bc917fe26884d700461c0437480730bfe0e44a7b918b103a494403d81890072060409594848bff061c2ff81291129293e70a8a3ba5861bc41968551114623d43af4a2d9c0a0cb40828e1524ee288e4788825252641b250fc5991dd5286e2fa8e12941f06eca484a0595ea))) (q (ReplayFast.packedGroup 6 0x1534280847708e6383426f8e0a86a3153408a80310ae615d42b78e0d1c26383c3158ea308ee363211fc34b1c0201a40938dfb011a04a40268115006210e4118823f0b0a0d448c886050a9a15cc2ba856f107e38347098e0f11fa18ac7518477080619cc280460586a2464411f8585024e37ec21c834b1c0204ac09480311a1a181437488951c1a1ccc3828e028e6708c40268115006609a42018a7f2396077c2ab88810c52383c8e785150e460bb2382c7750e091816019823f0c0a16140938dfb009a08c41a58e01025204ac015802501de22a41a89243087200c4399870524ba380a399c0691a1a1c8c3f887b10e662122302c23f0b0a049c6fd808d009a08c41a58e0100d200cc094812b0056009407788a9107e23f41a89191087204540188d0d1c26258c707862b1d46100c70187050e661c8c3d8850108ee3834302844092c737ec4b189d18a2a143c32a864892c701a439187351093212470148a99a1a22a4709855d0ab2383470788fb8882365c4e848a9912238342a88e111152155c70748a98b321d941ae48918c0611021a8c23f009a161445483508b0b009401580f11b6a03bc2b48e10847f049c6fd823108720d2c7008129009a0454012802b0062385c2c280f11b6a03bc70885650ace158c7068e131c1e1bf4315823f12c623ec96389770ce71c8c3828e02847f36d470885671c26158c707862b019a464449a81dd0ce607c4345823f140e37f22c2ce17024e37ec118834b1c0201a4046804d112237248e391c30b0a177c2fb8e0d0dfa4c942664585824e37ec046804d04620d2c70080691b92486449b8dd91c2616146eec6f31c29161602692c70e4616126ecc34b1c02049c6fd808d0462372401984a11c1a1bf46ec83951c0d37666ec81bb030937661a58e010dfa049c6fd808d009a08c49764dc98252049c2b0855f0ab6384c7068e0f21f2501a448c7cf112116160938dfb046210e41a58e0100d204a402680310b0922463748e17024e37ec118843906963804034812b025201340188d0d0f621b042c2c7051c0609a4201889105da1c947078a7f00660094015854d0aaa143c2c28e109123023402681151122473c8c8923103be157c2ad86291c1a43cc707470586023fb417d434b86960ef41e1802500561c140788db501de38442b4856710011c163828e0d00d6049c6fd834b077a38241188129025634341e187b1072202340268dc91c2e3764708855124324b74118804d0062458421f8e0307fe1ccc84a4dd9824e37ec1a58391077a38243828e0d1b92385c012802b240253426e4c06b04620234026855f24324b74118804d08891c161a583bd025204ac68683c30f6205f4019870508824bbc2b88800869704ac09480311a1a0b241a58e0d0e1b1c1438687b086973434095812900620b243818e17024e37ec026834b1b9236245008dd90466384c2b38a2d1c21363628083ff1b19376668687031b92362470b855f0dd202348e24dc99c2e157c035808d002237f47028227232921fe8cf919286973434095812900620b243818e17004a00ac077834b1b12099c0878e10869700ac01280ef01e23434095812900620b243818e170abe1ba40938dfb011a01348e2802b004a03bc1138dfd145a45ca026c325069621fc70b80311b9201343b182c89bab52fc1678d8891b738448b9810f1bfa36240c89250809b0e446e480d501960454702832b1c120ef41d68df91c0e236c0268d8891b7065446d4a99806600c4510870b0e620dac54c4481807e12040b84a99a60611021a5c34b10fe385a211cdd502ed0d2e6e48325022a00c41a585730aea15bc7068e131c1e108c1648391153237e42f38e9f1bab43847a04a9980623724192842305923434093812b07860ef470492d51ba9108e3bf834b864a00c421183010695108e0158325004a3724019801d006234349f684230e060b2422b897595323812381c7032959108e019802b004a00749f683ff1b920c9408a8031025617140978df90a2a37ec7078dd90dd21c2c706842312ea376e3fb8e1288473fb485e84229bb30b2422b9005274d375e3fc87a50e71365e2b78731234d33ee1168d9695ef37f4078819104520e448d992dd19f62bdc46dc8db02e136c6411925095ef06441148115000636c457b80769bab0cc470143398aaa0ce48e34da986d604ac6d44dd3811e4b022a2c545098937464138dcf922225e26dac0ff020636d26e5c4e71b11372657e8e0091b745bc9284337866e236a6e1d1bf060106b6180851507fe06b26dec4e31c1936ee08080fd1b6b37f40088d889b5b0cb43af4da781fa493a69fc4db1c09013627384ef1c1a01347084aa18aa63d9254ac8a306a12a1e2af85551b263832500c0fd1c0923166c48e09065603ec4628dff007e543c18183051c0609dc857908305f6383437487351c4a383a1a8c3511c09231611d82cb08d521fe1968e04851f01cc01180ef21460d047018e011c0a023c1348da701fa0a3c81b486381fe3d9225ec70b088315cc97743db87b61ba4841834b8696380a1edce0508ee036426388f3104e12f406580231a1a0c9c71292511c0600e401f8277210637fc38487030596381c0ca8df914024cdc9a6434b864e3812173c54f08e613fa133ca4f1c0901362a880111bfa3814026890d0d262a4a0c9c06b002237f411481930aa2) (q (ReplayFast.packedGroup 6 0x37ec046822f058648648cf91931c090b0e17681771c020b0c012802b01e236d407785651c210d2e096812f0e1905de0bb80691bf20e7c1cc834b1c12381c114835188c237f21a5ce050696362414782ed0dd201346dd861725390d2e0bb80691bf20d2c0348df9002237f4114828f05da009401584d509ca02147088e1501de36d41a283411c2e38143ad8e00869738241cf839711163802147cdcb02ee0e440348df900620a3c0ca8191150e381c6fe8e1714420d2a147c28f019a4942147c07501ae15340348df9022a20748cd918b02e6177c2718e110a9e1dbc707828f1c02044c17686e902ee01a46fc8025073e472c70490a31c050bb66c9803305da4bbc6d18db500d237e411b85531b9600cc17692ef0bbe01a46fc804d022a0d440b9909121be0004576435182ee0e440348df9032a064426f8e071bfa382c0208337069738041cf834988c2382219bc04d2106380c0478f6485db05dc1c880691bf200c4076854d0ae215942b982c91c26384470b8e01046e36d427383371b1105de0348df900ce01340bb854d0ae215ac2b28e131c1e384411b80911b6a20fc48884df1336382a0bbc17721be208c2738d891c0a137c6f28e0a851f01a40188d0d0aaa154c70b8e1314422a641b5890f091204c211fcdc7000a0aca0bbc0691bf20bb4704817701ae08dc1178e131bf604b4097823f1c0217cc14741b38366385a147c04d0066343497786e9112a0ae45398e16847f0d0411f417780d237e4026811500660a3c0bb42ed80d237e40268115006608d478f828f82e2177c97786e909ce36240c884e31bfa38443b78db5051e3804385878a851f185c87b423f8056009407780691bf200cc6868237045208bc7098dfd1bf637cc096870d0be64bba0d6c85d23ea09a41cf82b280d3013408a80331a1a049c094812b1bf602340d6823f051e385c1a2833f068638147048e031c0236ec201806906960bb470688911c2623ec7078ea30ab24612176c1ad051e385c1a18e0105da0cfc7018269009a29b495f42ed835a0a3c70b83431c0201a40938dfb068a382419f8e03080609a47028dbb047e03b4046804d022a00cc44091f5239e46248e382ed03be155c3918348869706b41478e170686380419f8e0304d238146dd83451c1203b40938dfb025604a40268d0d0dd222547068733246a4afa147c28f1c090d2631485151c1d0a3e1a48e0d051e38040d680ed00660b0c2fb92ee86930d246c48065024e37ec6dd823f011a01342af9219233e36ec8c94349824e37ec0d6828f1c020d04704833b1c06100c6dd8349059a37fa147cdbb047e06b40938dfb011a01341478e130ac20d2c6c48ddd1b764ae453f8dff1c060cf470483951b150d365278db8869708fc19bc3371c290c3e0c49250851f2a1c0348dbb047e049c6fd808d009a48648cf828f1c120c3c6c480111ce237f2187c23f024e37ec046804d035a03b4019830f1c1a1bf487b83950722381c0dd90e6861f180c97786e925390a3e6dd875b1c2908fe0d680ed01c2049c6fd804d004a00ac06480d70466089c1188e131bfa382442280110682385c6c48e01036653c470641b3851e38520d6c02500560d2c700835101de03c43398e17069a383c0d68dfd0222381411f81b31c2908fe015802506a203bc0d68dfd22e619cc70b8e050aaa03c411f8e09069638040938dfb011a1ad418741ad8ce6385c015802506a203bc0d685550b3e38420d6c1271bf6089c35a834d1c1e19cc70b802b004a0d4407780f106963804034808d009a04540198031107648648c8893714fe1d84701872303591ad635a8e0d069a383c37485f7280d1ad63398e17005600941a880ef01e20d2c70081271bf6013437e855f0d690d363398e17005600941a880ef01e20d2c70081271bf601342ad834d1c1a1bf435ac6b51bfa089c9fd46b581e20044a788d88869b19cc70b855b005600941a880ef01e208fc704834b1c0204ac094804d0066343435a92ef0dd21f3c3d886c11c2a1d7c4b091f5257e0d3470246b58ce6385c2ad802b004a0d4407780f10696380403481271bf60234094804d0bbe43e470982330c5620ec49a86768ce700ac012835101de03c411f8e090696380403481271bf604ac094804d006634343f987f70f62384c11985011c1e466454a45018e6227421a8c34b1c0218141a88e030a9a01a40938dfb011a01343398e0d0ae215ac2b98e131c1e385c119862b0e4a20fc47e85008ce71ad4708834b1c0218141a88e030a9a01a40938dfb011a01343398e170aea15bc7098e0f046618ac41d8935253519ce134854d024e37ec0268fe30dfa222453f88f3046619cc70984770ada383a35ac60506a2380c2a680e3047e38241a58e01024e37ec026802b0aca09b42b38e0d1c2e384c37e823314fd18163028a011b1118160088dfd020238121a8c54d069638040938dfb009a0d4411982271c2637f42ba85710022385c70689d91b110d462a6834b1c0201a40938dfb011a013441d9219238e20fc8c89167238623f41a88e170c0a15ac70686fd14ee19ce2a684c68c0b049c6fd808d009a15341a58e0100d220ec8c8883f11fa0d4470b91c7238604540188e0f0c0a0c041ff8ea31c2615c470686fd08ee131a302ce0f1c2e1534046804d00d220fc47e9219126e1c8c280862b1c2615c435a8e0c8a03) (ReplayFast.packedGroup 6 0x380c834830322be381219bc1771c1a01a46fc816b1c020e7c19b83971c2e0bb4536804d02d643dc700439782d638040bb8e0d009a1bf487b839582ee38340b58e010dfa1d5c1478e13026237ec019808f0122096c7018e0f0ada190c28a87370e310cde0b58e01051e384c0988dfb02ee383401980ed066e023c0488e031c1e0cfc32185151c2e1cdc37e871904b50cde0b58e0100d237e4033804d238e47d419b8e17067e263a19bc1771c1a013437e82b882d70a3c709816b0676380c1a18e17011e01347028dbb00d237e403383411c1208d441f88fd072a24f4437921925ba471c8d480ed022a0cdc6fe8397212225b46ea4397846a177c344868b049605b42224395826237ec0bb8e0d0c52190c4bb8e0e866f05ac19d8e03011e01347028dbb00d237e403383411c1208d441f88fd0686385c076828f1c2604c46fd81771c1a0cdc2ef869f08c21a24707862912ed0cde0b58e051b7601a46fc83411c1208d419d8e03011e0d0c07680e1051e384c0988dfb009a0454848818911a61a7c0f18b2c82d70a3c70981311bf604bc09680691bf2013408a80311a1a0cdc0b583951c2e1c0c17682c9072247ac11a81ac872b11741ca416b872a05dc706816b04ce385a0b5c0691bf20e5c0b583950aee0a3c7098337026237ec097812d00ce0134012802b0062343438182ed0aea0b2449e80ef103a1fdc3e994b9079237fc167899502250e5e1ca828f1c260cdc0988dfb025e04b40348df9009a04540188d0d072e36240088dfd0452117470b870305da0b241c88c5a88bb05dc1338e0c872f05dc70680691bf2177c1ca828f1c260cdc0268115006211741cb82351c1205dc70687f7145a385a230c56d2ac511761478e13026237ec01980910002383c03c856d0c86143441386890a2e24441ccc68b0af50e5e0338c5b107e4abc1c888f3000e0b243748968872b0a3c7098337026237ec0348df900ce0134012802b1c2237bc2b38dfd01de08a40878d8903220e542ef869d0d12190c7078091127a207446d439582ee383402688ec866f009401580f11b6a03bc2b38e10851f04c46fd8667066e0e541c88031051e38041a082c91a1a04bc09687031d610cde7048337072b05dc706811500d237e474f884f11e608dc2f3804d1c0a13146dd800f23d50cde1478e0100d237e411b81771c1a179c0268391072e38147038dbb059e0b2c6c48dff007e01ec41383371eca23cc37492d0851f0a3c70242ed826237ec0198031011e024470182ed1c1d0a3e0348df9046e05dc70685e7051e36240088dfd25f238521a6c73521290d2e37e81de851f36ec0348df9046e05dc70685e7026237ec02680330062077c37e8e17051e023c0488e031c1e0cfc176c56f0e6a0c040f38514851f01a46fc804d046e40d470381771c1a179c08a909123d606441cf83491bf9077e79f93a1099906b63fb8e0882630a3c70b80691bf208bc04681771c1a019c0268e051b76077c41f88f3026215bc2ba8e0f1c2611dc2f384c4826338146dd80691bf208bc026808d00ce077c41f8939026238040d683991c0e0e7c704828f1c2e1fdc70981771c1a01a46fc85e7051e385c11780331a1a19dc33a86290c56383c28a850d0e5e118422e8dfd0fde1a3c2958e1083bf01a46fc81311c0206b41cf8e09051e385c0bb83951c1906b670281ad026238040bb8e0d00d237e4012802b03be15342a8871d01de45cc6c4896b1bf9077e70281df1c1236ec1478e1700d237e4117808d02ee3834026811523d60b0e2f38dda83bf06b46dd81311c0201a46fc822f011a019c02681df24324b7422241df82ee38340348df9004a00ac2a6855101de384408791731b124bdc6fe41ad9b760a3c70b81311c0201a46fc822f02ee38340268115006603b41a2833f1c12380c1cf8403035a0bb40ef85570c52383c3be8514851f18140bb8e0d0abe04c470086fd00d237e4117808d00ce013490c883f22ce23cc1478e05069a3f8c6c48015000a13340b69196851f05dc706855f00d237e4117804d011a04c470086fd21ed04c6302828f058601a46fc822f011a05dc706804d0696385c098833b0682380c70482ed072e381c1678e151b121bc48e241318696385c04680691bf208bc026806703a20a3c161883b21be05dc706811500620b241c8836b04ce47ac74f81311c22177c70985c5088f159c34e8688869702340348df9045e0134033828f058620ec86f921925ba05dc706811500620d0c16483911d3e384c3fb84451c110b0e0bb8e0d00d237e4012802b006215342af85511c2e38441a19201059203bc0878af71b110a3e0e8806902ee0a3c1a58e1105860d0430280691bf208bc04681771c1a019c0268025005615a407788db103a24f41cac55d1bb50d2e702860500d237e4117808d02ee3834033804d0aa24772176c0691bf20234117804d00ce486496e9160858738240e881771c1a01a46fc802500560a3c1a18585058615342a880ef1c2245cc46d810f1bfa20747028d89233609ac0c8839111890b0e034817703a20a3c1a185850dd237e4117808d1c1a019c0269219107e4b7447982c3098e11dc7079161088e380c1ff873521550b0e0348df9045e02340bb8e0d009a0e5c70382cf238a3622147d4b706f61c3c3d5813082ef01a46fc8067009a3434176828f02ee38043858e170696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a41168dfd22e62a7411f800710ee2222034c00301e201a20bbce05000a177c00180f101ba00446c48065009a05dc95587d9077a0eec704832b03663834134881d15ca224c0ce8e131bfa157422291732522000454e4269836638340088d891c0a01340bb92ab077a382419580050bbe000c078806511d248fc709855d088a4ca20d9c5f7000905de002833b0312000c07880111b1220d40dd800502f6177c0bb8e130022000c07081790dd227720bcc55d11d2132a0bbc04d12bd001600180f101ba00446c4804d030e06040c48e05000a38041de83c307763824195926315c900160028e0d14da381419480111b120014706804d030e06040bc800301e2205a002c04d0006004409884e30225000e02680031c1a0b3c00285711c2608b411b8dfd1bf20d240984005800638340088d89059e00146fc82351c1209a41178dfb012a01cc11b8e13108a06ca002c349057e38440018e0d1c0a05dc700832900223624026818703020e440c4834b103a462c15982b9000a1ba4a0388311c1e0f34705434b802234fc6c44349859e000c70683491bf208dc6d1434980060cee2fb8e0c859f0cec701809704d2000c70680731c0a05dc7008329002236246dd8065059e471c0488e0f0ad603bc19f8e1706921ba430b434982ee38046ee825a867709a470281771c020ca40088d891b76019404791c7059f00446c482bf1c2247c41638e0b0006137c70642c780822a7215fc0031b7909a60018e0d04d2384c2a98d9284d3000c70685f31b2600446c480d70006383470281771c02153c7078269280d000e02682bf01ae000c16385df030205e40c342bf802236247028dbb02ee380419482be858f000c03782cf0aae0b1c70742cf9c0a05dc70083291b7601a2163c2c71c2246b470281771c020ca40088d891b7653c470b8e15067e1be470191cb1112462c479881d0992001c6e340039c0a05dc7008329002236246dd8df92046381c16786e90676385c40b898d0aba383c709812f06960d241cf94f7110a462c86f881d1e3e000c6e3434b858e384435085df0422118431c84630396088c469433b8022362470281771c020ca46dd94f0859f37e470281771c020ca40088d891b7601941678e170dfa157c1a5825b22ca43dc49e800502da4bd2167cdf9058e384470281771c020ca40088d891c2a1be412d8f75131a262c7078e13025e0b3c70191cb231620746f284e91c150b3ea7e8735005239dc1ae42c79c0a05dc7008329002236246dd8551057f29b440b426780ca24f48e38f65252220748fa800524a205b4159417782ee0d0c70b8e0506a638442aa833b1c06023c1a08e09064a03940388dbb0022362402682bf1bfe09bc1338e0d059e384c1ca86e909ae0b1c0c38df9046a3692167c0111b1201940268239154224f401c8907059d0d4e0bb8e05064a0d0c70b833b1c060e5c6dd835323b223d43ae43538686385c19d8e03002236246dd855f1c1a13741a94397802236246dd87230e4a383c4c883539c1601048d242bf807e01ec412919f1b3905de0bb83531c1905de15f8e1100e215940bb80ee86a70afc70880711c2a38146dd80111b12008c07785691c2e21fc51142bf80e238146dd80111b12019470a802301de153415f845d1c1a28ec70b84890aea15bc1648e131c1e0e44222809106a637e41de92a51c110d4e2f384231e82000c479882715390afe0088d891c2a38146dd804d06a6383438585710ad6136470b8e131c1e0b1415f81870c0a0e5a1a9c6e9002236247028dbb1476385c2b787771c1e46e4478919f20c20d4c70183032179181611b8df88c0701041e6433787220cda295cd991bf90dd61ba8a9c866f558401f8dea859f00dc23d84831c16266c70742cd865a471a008c0111c09064e19b81e8802336e42738e0d0c06380416780111bfa14ac6fc94bf0452381c1668dbb1c2a008c0368a3b0326385c70486050d1e384c422846d0fd62792302c551049617fe6558a928a5700446fe86031c02013429581b925560ef47048e710bfe22b470689110aa22a4a301ce15009a180c6fc852b0c0a3fac70646058652154437c8a931216470c8fa887a8c070ca46dd8e15002237f411484e71c1a1544a7945ff809a16162fb81808a5700446fe804d0d1e2aec70944cd8aa2483a244ce170aea384c0358db50a9a09bc13b8dff1c060c9c6e980ed088a26e222ec5771b65111611b82391b3d0e5e0328091065a15349728f6522ee00e423d90da872b137c2f98e0b280e01041e68e0e866f0ffc6f4419d8322067456e42ed81e201ea147c27907760b22134c5771b7617fc70a41df8d761b920d6c1bb03024aac2f885f9289504c60da8180825f37f46c4812f02623812097c12f02ef008c70a413180e204c4700412f9bfa3624702812f0a9a03bc0988e010fee2bdc6c4812f03222312098d2f7035904be1a183451c024bdc704404d9a1a00cc0bb8e0d026237ec096812f009a15342af855d0aae385c7098e0f0c861454398816b8fe21ec2034ca6d03bd013630281771c1a01a46fc816b1c020a3c709804d04d208a411a8dfd1c1200443fb8d8929e2385a134c16b1c0205dc70683371c120bb419e83451c0a380c70b808f04d25012176c39705da0e5470b439782d6380419b8e0902ee3834536816b1c0204c46fd80691bf2019c026803114fe) (q (ReplayFast.packedGroup 6 0x4f5c3208812918b094c23648ad8e9654e2454c76b265921fe89b887e9127461c9f2487f90fe44a461646df8d0a1b7a448c1d10c99222e218950a910b0d6c0a84881a94a0c8a208c755082121fe43f862118723acc9568c350e961d3430c860f1862303460b8c1f0e361abc24a8881269d163e32d858e90ff1a7443f878c9103491448c487f8d3e1fac51e8a4108d2114c3fb8f8f0f1521ee3fb872b04be11aa43bc753085e4d8a2e8c13d0ba1205e09e81fa8dab1b5452f8816909b03bc342877b109a1fa46eb484d8c96191c46a87a727ad1d063ba8dc10e821d24069484982520dc241dc323063210a484a48358b36189a369c6bb095e4a5a1f5c6d313aa38721f0c3eb07c2057a418c16d0749120611e816d0901205e1ac837c83233ee479c81911b991e5e1a082c8839f52d40e7477f8e8e3e620efc74503bd1dbe1ad896e8ec315442be475f808e1264a5380a88ebb0a1c4a088b10f2e1b52364c1950f564a0a34dc6c90d351c262fa949a8e070b14384870322a60dc23adc55116951cde11482448e67065c7ac472586b24b8238ec7cf0cfe1dfc3fc4717895e5412382c71b1e511b4e04d89d51e5a0c2c7a24385870a441a35ac109018519de09e90dc8ceb1d9499641b183620f12339c7cf0ff91276368807d250e127231cc5630a19185e2ac912a8c0b2a742a8927c8b53088402a821e8acb016c02b82228a571ca4932840689b310bc3a7950a89af04840f544c98212122602a80be890304d41e981a128ae10ea23dcfa70fbd11e63b2898888c715bc7ec445d8e8e4b22222c79d25a5108e01a82f905fe0cfc98943db8a12075a1e6c04701ea07d486b81dc87871d3c4f943bd882e3e2a1ddd5090fdd0d2640183490fbd0ece3a690b487531d943fd42a5a9924ecc31b8e31054901263b48048873f12543694397885a05bc02d90f086931f041a48397265a317a1cbc3490f7e1f043dd8ffb0ff611446294395886e087a1a9d071208e100c7d243518e9e4ab21a4c76b06910d2e1ef846486931efc3de87c118c6335c661833b8cfa39ea197c74f0f190c3e019802102b50b3e04c856d01dd037e06f8e791ca60c1473742cd8f4e1ebc1e442c38f6a4932155c6c705550036038800c857f0cbc53f42b386b20a1ca9982e5153e07dc1be4277827a44842e8426b8f725312134c1d11f5d099e2749500849f123c141917e847f078463641b3a776073a0cec74905e61cfa0cac509069d064e08580bc82ef1d4c14f928e82eb154c11c893c82e30404166412f886211a206fc0df207a0c247f840df86160c1c7f440698a5e3f2c0109354809b040c23c4011885a43c2005c059049d001e29780c2800b1e8c3f74003800e25d4026839101be38040028df9002236240348dfd0322001c06c800301e23814089832d064e002c70b8e031c1a385484183db0dd21c247078d71207e290a026c0df1c0200146fc80111b1201a46fe8191000e000c078804d1c0a0c9c1958e031c1209dc928812f103a35346fd412f882e463c83491570cae27fa06fcafd000d01a60038e05065638241938e03065a385c1948e0101b203540028df9002236240058e0d00d22074161817480d3000c0088d891c0a001c1948e01000a37e40789251132a06546c7400b800e0cac70483271c060cb470b83291c02036406a80051bf2000c07880e301ba00446c4804d1a1a1c2c85783ad076e0efc7038485032a177c57281751039001e00180070016383403491730ede154c6d140698022000c08980071b7a002e0028df9000600442a8855f0aba45cc70b812f1c25001e00380111b1200146fc800b032a381c0c883508017000c0788e0524c60d2a003ce05000603c40088d8900ca00146fc8e09046a002c8e391f5127a20740038e01073e08fa003c007000a37e4704823500223624032800301e2002c49e881d00d2382c0b88039007e37fc137800301c2037c06e80111b12013416486e9006e093c23d8e0f131a38320b8c0051bf2382411a80111b12019400180f1001624f440e817680d300446c48041000603c40088d89009a0b1c03c91730a55002e00180111b1200040788442800f00146fc8e09046a000c07880df002236240268391000e3804034808f0122002c7018e0f04ee05c470590c11bfe064c8b98dfd032212020c9c0911c1e000c0468dfb001600041c880051bf200442bb811302ee20748cd8f1f0bbe137c7068e9f1c2605e634f846082ef00446c482ed000505c67028069011a37ec0058391000a37e411a800300223624026817722e637f40c88171244a21340f892dd032505de00180f124c600441638d8880d30e440028df9046a000c07880111b12019449e91c7103a21bc8d4817700d20b1c7054177800a37e411a800301e200446c48065009a45cc6fe8e0504d6313c6fd8c3f13ad01a60028df9046a00446c4800301e20e4406f80dd009a343470291b51c0e0ea41d9800d1bfe00fc7b2400d84de11fa003c0051bf2382411a800301e200446c48717072200146fc8e09046a000c07880111b1206446fe91731c0a001c70584df1c1a099c000800d0b52371a003c041058e3d9440e800d23160aca002c0050676001c40e81771c0200142ef85f51c2629b40bc40078022362400180f1009a001c18792aa800f38140bb8e01000a177c1c88a1b065200446c480030aba) (ReplayFast.packedGroup 6 0x284450bc301212a0cf43fd4a11803210dc4cb84751c6a1e7c3a68765140e0bc493a878893d72a7c4e4cb0f1edd231609c83d314850cce16e873a84d70cf479e833329c1075e0eb826b13451b5e14188588d37006446294c28a4304a48fe449988721022199c7a72912318c199400588520012058c0192506079c55b85090e86105c34d873d108a166405892fe88cf03146e2805703bd0f3e1b7836102b50e1e00c838687771954946439d88c21ce2158c4590efa1fea135c6c724bd09369eb879d0f4e11343ff842515624d5c0f386510c8e0eec3a68a82848f11448f741478eea3ac2075c41703d903a608f818080e7366c0c0407188e21262037c25d08cd01b63a68b4a80c7437c8274029843a04fa013c24d0192091a00cccbf003100964358200803348dc01288030031009607580e900520094013921b162601b43db861f0562186430589c9085a2b4c3e1806f13d6018c5678b1504d608742d187990b562c2494f8a1105f62c6457380710c9a24d454481d102ae0b94933840d0bba0044465848f14ce250c45f8ea902da1bcc1d2406f8d5a1abc36b406380da186490d8b130c162b4c3e1861f056210b44e487b701d201bc01389eb04d6087450882fb163201c454482e500c6051c533816d07da3d1a031c9eb162a1d3455187b7085a087458c802901d64a7c56983550f520d7c4b7806314ce24842ce8667221901c61b08b2c80db486c58980eb00e601b40148abd079e123c57f852116121ed4875874b252e2a8c0ec87ab0d5a1eb43d28b190a1e01c456985a500c60e7450b8a891d7a18ec4094a1795fe486c5898abd0a422c241e7848f252e01cc03690eb1546076458c802901d6143c0388627142e299c56985a50f861d2c37382830f5a1ab41ad8815115e244c904905d148a04cc2169010873b0094327941127ae07a2031cad300c603ac3448ae70ff219a43ab8acc80e31ab40398071073a4bac57386670b4e13ec56687571d7d14861e78abd092a148257fc3cf091e01cc036859b09e10f3e90d8b13079e148673b8aa2879f36ec48c89450a422c243a583ce8a431abc57f86d8879f36ec48c8953120601c403787b51b7215dc2748521252e30043d687a514ce11441e74db981d2009c197878514221d5c3b28b1905f61acc6dc4dbb957a440c9838ad3073a2b9a6dcc7270e5213ec1728ae715123af42268425083e18ec5584c01957a1f1498787570eca2c6435984fb0e522b9c16e839d15a61694715835506b62cb454449eb95a6018c07580250cc2194c4f581eb0d122b9c9ab8e7b0cd216ac5448edf14cd0066031806d00e6166c2788029003239dc7ff8c009b6b194c71d4db38aa213126d6c43701761d541914da5819201e26d1c22d04890ac630586190561367e0ab84352a021ebc1c4426b8e9e09aa1cfc6af073d3676359852a9b3312c40ec4d9784a63c6a17bc2f70841228602e91e6800b1d240028aca856724fc4a488c7114222e41594d938b6e422a6c7c7b1083253aa0c7c5ab031d3636342899e9b170fdc6c4c25908d928ee19e8a3a9a9b13cc85441cfa0d6073a69fc35b06b22fca686c72b29822622661c51b12cd32ae67182e5190d20e66a991ff0cb620e241bd0ab0635203e04a80ee8ba3029400145458ba204f4407400f906e003c2a24c638c7e15b4a444c5f8aaa36b2202c5550809316e27d862e98a742b42ee437b89a20dea627cc4f1ebe15647b14c4f8aba155c7b54c3f8b8a170c01b4c398aaa160261ac19d0ade3f12618cc31044e08bc7924c319ef23c7253cc56f14f130b604b9334983f02348ad4415882a178a60bc0fd05d63792606d14d0fbd2d2e3db9222965b113457ec42508352bde9e783ce95db226c2ce4ae580da0144a164a919522000a56ecbcb178a0f4c5994abb9cb2403c1839008954300f407d819700f12a662ae8a98953b023c19391c6953301fc0209556952b023c0458e68949f1d4c5278c651c610e7e24a935f073d15062a3930d0a812a1e2ce861f0a1e29fe18788fe94ef54643444a738fa619ec3fe4a6da93e485a531c56f0a1920ee14f94230f0e31949938fff131a20ea527ca4f0dc1297e019802102c5293e31b82a90dcd290e8909144902f08ec40b4a419482550c09b8135183129065b28b27027a2cfa19ac5e3223a07a2198c3350662401a407c80f06f928f62de93210bc64d1251dc7a90f461ebc6e14a2d8252061a49ac1e90c9923b611389348e831b043a0457f822215fa3bfc77f11d91cce1138732828f1f4c0a34a2388524812510c43127a1275e11489d69437023ca894a078e8646ba4b6c03112d9280621894bc90c308c443049f38aae4a8a222c65b088927762a8807e894f197c25348218e9a20824ecc3e52a511b76360951684eb09d436e49d5807642924d1c743134526e63a792da8b3b194c2ce44c9841e13224cdc20309ad07663a281d8932b1f44aa3498f8e8653fa4c6c10b2aa51016080840493171164531497786d651e24bac74328c125b600e939892d7114ca1e4811884a20424b4c3d52805258e0848e9292bf0424984493780b6452249ac0f52b0923f611794ec814f0c1c05342ab80de025c138811f00b600dc19e90b71f5a104c95982ab030123ee20b80e122ae4cec09089fe91e30cfc39a8fac910f1d3c44348ed827e1d547cc48db8872054246ac7af0f4e))) (q (ReplayFast.packedGroup 6 0x109473c4f53967a200c6448f530e362ec46588cc71dea30a27a9cbb3185632cc77a8cc89913321c38d8c889d533aa4774c7f71bdd31663de8c5883631d2c01186610bd612c40d887ab1dd218da7a5c3ed02ad3d162cd8bf784ae4cbca69812e969300345fb4b3d801a2d1c38d8b4907aa2cf25fbcc6b0e3631a25a4c00d168e1c6c5a483d917ed399e3a685910c16197c2568e670a96501c9e64ebb810e0fdc21a4d9fa3460fb491d843585b60b64988834306823aea0abc157086a367c1c484b30946366a425c5bd1aca4f120a9c43510960e3c0a98d9a9e87016c01b4f3f81c2112c73c4f3d85f63a1c0778f8502252e5e4018b969e6f13543444f2f8ed62a3c794c0231e4b114c791ce870f153c862268a8e9c270d6c7094c598f7e1f0462c4525a82a1492445c74d111520ee3a7883a9d9f3b3c18d4f1f827a4df259ec3d716793c76084831e829f0fdc0a7424d8eaa2d2a0e7c4250f9e1134408824d27ae2cc43fd414f8cc210c4306814f04a208940e7821e9e37042c9b54f19900631a2786c15f00053c1609e80029e070d5c2a44f0186b2152277cc46510ce11b277ad4c7027a412a62dc13918b53bb6088880e9ca71d2c22d8ed89c4319fc0774547816e151a6c4c25f26912bde57b83c69a471b8c775957288b7116c3b98fa28d5719f435546e38d06348a25cc3d9288d06c600e84b90dc652cc3da80230dc21eac3d28e52801b06c4006802307ca4c3c6c48fff068a15fc710846c9dd30524a8041b1801a008c1f2930f115a3ffc74f8465036248e423547678ece3f1a76cce870f193b5e22087849dab0d7444d4ecfa6d60c7a371c0230dce1b8c25c8636895312a494b4ecda502008c764d387065e15fc9624ec58f1a16262cc858901dd3b0e3598acc9d833714a5a80c3018a13c4a3d8eb980421102140c2810031194632887ee8edb10943b64e7984c211a2006c4510019388601187eb1fa21e1c2b48e789c330074060400d801a36261f2859b1d710036228800c8ae70a1c710400d801a0f94232846b1d7210c40de400d8c3e0f9c76080231d86113c74f8d890ae639dc043956905b213c416d83b7077e38640064ec39d8206c61f3846b1d8654ec1a181b09d87008c75c8dc308d53b063c58fa300463a7a1e2c99f0ada3ada0d4c1a907893afe27485dc9d7717843c34d89804603bc7e88d889d733f442324eb78b6e194c49ac9350242193275acb090f613abe01193bd01dd3ab621c812e9d5750dc683957e9d53008c077825f299d3a963a187630f093a8e129821e9d3f116c743c58b0b3e03ba0acc35f075e060408f8388829705640a54e798b4203ba739c7e90f0d394e49b85dc9c9716dc71c4e43857a0b62720ce7b0aea4cb2123c3e7048d383e70792168297052c01b4e3b8aea376a706c4511c1938e63db93ad20fd38ce21c852a8797047c1e5497792ee521a2a4c5a5027a1522718c25f08d938a68d882ba9c2310b4a97425d84ba3842712c4390ef3095c09747778eee1de40774a7f94fe0d725d0d1e31742289a0ebc7650e86075c1d44e17889a10943e98e7b1c2e4cb21cec7650e8611e41d492e70f521e941ce841c957b0ddc45a8953157a4e1a710c2e50d62478c27d895728ce460a70fc6b1119623344a1889d12a61b6454f8e1d8a3a1cb270dd3490eca11e497382112751385ea958b60912313cc4484e15961e1e32709c2e5230521ee73d932d07ca21ea517c7b7145d375e1f38dd69c230fdc2354029910e1edc330802894ef29dc759426b8fa21a0c3fe4029885600a20ebc26b03ad383e0ea942e9c1b0f9c2324e0b96260c62704c93f11ba5172703c5ab2aa138161728f6e9c07425418f4e0184a61a2461681e51f6537fe34380ee9bfb0c9c8034dfb88a204ec6e34223a2ae088a6fcd3df0ff937ce8ab8d6a9be3114c12a4801a2a60b243cb8343100137be88b872a9bdb1134212878d065e1f8c59888109bd31134a928a211bd234364ca8d0c9bd31134a928a211bd22b146f5c72b0ff537a6226952514421cac843943b0ffe1e942b38a072abd314e12e83f727d12cc659881eb06de4f6a33dc25f01dd093633d824c803300646294c2d803230b2407c019101d378e00c94c2987f006461f4937803224da527c019149d15fe00c857e90f7006443d42cf80320b3a362c0190d89012600c80489a1b00646864de1803246b2005c019001511fe00c847e9bbf00648604ddd803246f24f4c01913d1376e00c946e9bb30064a424637803218da6ebc0192a19375600c8ec89ba70064a6b4dcb803253f26e4c01927ed371e00c94c090cf00644334dc3803248026e0c0191ee11cae00c872a854b00641524dbd803245e26ddc0191d590a6600c82989b7300649ff4d9b803251522c3c0190b0d32fe00c917a98c7006479b425580320952600c01928e12c6600c93ec962b00648514b1380323c8a587c0191bdd211600c884481df00640774037803200da584c019215921363b282f303ae1fe21edc0190e9a1d94501850907b62c24178913f10992c263a687650a120f6c22e8f3d0f4a0cf41d44aff803210c432b87650e86280c10e879d0f3e1b7c1d487f90e725304321825329f6365c6b595030f112b9e35882e50a552b4e1d78184957b1d5c9b44ab78aa615ea551cf89282d2a26218945e94cf10e490a4a45932e1e746d68e3504e2) (q (ReplayFast.packedGroup 6 0x1e5c7a244d38f4a268a267d38123fe030c06282d701c2007c16444a782da389a246d0bf22c61fea216c4b31b69108e5488ed2881f012439d439f813203742c88540826f04dc1cf41d78eca075c3fc43f592fe1f7a1f9c74d0b2212b491443ed881e1a742968646871300cc4e84387991a0b945f5437b83ca195c2e1850b0c990d3e1848bee854732f432f8c7c85431b1c211834e853752d40e48224852732bc0ea8ba682af1d0c4ba873882971f5c1f6842d0536052c71882a082970fcc1f6814b0fa20fd40ab82928543119466b8dc685270fb40a5842d0f9e0a6c3bd843482970fb41bd829305420a6c1fa842d05460e1c0a58626870f0a8c1f683f502ae0a8c1fa862707da10b414d837b0a0e1dec1c384a3099e0e242538db50f5a10d426884f128621232267c03307da0a6c15082930f720e0c362843485470fb4216829b08ca0dec283829305420a8c3dc84cf006e366c2e09345222637b423644cf87da10b414d84650066133c2df92ab0c0e134c3fb947a8ef702147c08de282af055c31346878fa21dec62a450787da10b414d87b9043a3e0c59243f3810e0fb41f98434835306a4235434f8a0e0d3a1c7c4ed05b10dee1f6842d0f7205bc1c78a5b05361ea43d683630d0e2b9470882d50f2e1dac1bd468787da0b6a269cde309a61a1c3034b5796ae200c5ae4be7900631124e3c80317cd27164e289c71e153e0e739857f88da15fc2324ec99d924a027c0d0e308d9052e6cd814a9eff19648724e8190c63d940798e809ef73dec37986f920f13dee80b86f120413de619f82f88d4f097c39541bd8d4e06f2764c6791d913dd622989e89ee303841304e459c8a49ba7b1c03d0076000a5a5c0fb04952c163a88b4a8297052c1c4465f85ca2f62200cb05080212dc32f8751293a4d0c02b80192aea02f4071810b0a2a44127a9c5b71df211f43264f4b85060c327a2c3430ff53cfe3ca85ce8dc719543714ea98b4e3aa279ec7530f6a477a06dc0db297a03ba797c4b71b693be62db9481133d3b0617282ff1cdd356e2c88d5a8f270ddc3c987de8c6f05540a4863682ef05dc14f875322960c6a75bc4710c093ad60528ea385ca39ba6fdcdf71d81365e4018c2884ef00ac13b4c39889a37ea51dc42f1b2d1d6e0828c38814f03cc05345018f561402124c1030491130e07d875a82af130c0ab44f987a613e24b6c03312d912a635e84a8945b104c51d45b9877228b2253c5b9094d36f6035929087d30fa42324c01aa4a36f224ec431180100fe01f849c9cf303eca734dc9887240ba57ac10115e90136116804c8a03122c2804249845a092214cd3f11b91054e14c8152878b02dc19141659d6e143c0b283c49c73017425d46c58f9e1b121f9c29b23460fcc21684651bdb1dac7598453161e1e2a362c6c51d690e1e1f6842d0f5e16ec2dc83869b3f26243438dc69b3b095c32e8d81024235aa0d9c43107ee09440d94d9386b654c2673c71d1df132266a9917c98e336e413b4c57827a412c8ac4b71885e55225a4c5670ad21fe259ec7bf0f82315a41bc4b12845200630f815b006e128c00c41b18f821ef463840af815e06c42b9c59f065d06c60d880ae87d720dc16b4291803e0a4499f4347885e1d3c7674277885200cc00e8dc905de03ba0d8c74f00463d62057ccd704ee15cc0118f4b068e02142cf8f2f04ee15cc0d88fd128f6186409f86610f6e00341298a2102261fcc3fb80af07d61754a548ea287d7200483f82d6868f003479782770ae619840d8861f0c1631640118f451e9610c473b8dc7027e2cf40978c011ea60614077878b0b6e3afc09981550406480c3269355006a0bfc1568347055e200c5a48b7107d63f245e04b7196922dc438d8cc702da2dba5b8ccc902da2dc22b9c0230ae61f76456872b261d15ce66b800d1e5e37b46cf8ebb04ee399c0118f630fd636743058573089a204423486b51cf23cfc6c9808528f61f7484381eb0f5200c479e47dd8f6e2bb43f88e3927b60b5c1b682c88ae7003479782771d7637b46cf8f630fd2182c62c8cd71cce200c64487dd1a7e51ec3ab85730fd21edc2db8ce711fe16743268f6b8fe20cd2673c30f253e3ada3eec7dd19af162c3b8878a8fbb00347978ded1d763d8c3f580231b8e39e22b9c7dd0e3630ac5f28c9b19ae15cc6734f6380463d7ea9c8f598e561e1a3eecbb117c6338c66a87dd19c13d5635992669ea7371c573c72b287509de13b874b255a2b9a794c4df0c0d3ba639589889d5313ec7094ae784ee22b40118d0d0fb63aa4313427784ee2b9c2cd802308624cbc774878a95cf00347978ae71d5209dc09f84311e5236741e883ed100632245b78cc7196245546144f299e5e09dc7548ae7086204fc006871b1b3a0f441f68803191232cc6648b7122aa30aa6cec023086a1194042872b1e512b9e7978277027e008c686859f04a604bc3c584390eae2b9c8d18803001a32246718be319c232ac69f8d9c95cf3cbc13b813f001a1c6c8d188031912339c5f28d3f15cd3aa6797800d1d7509de13b8ded8b36008c3c58fd10ee61dc475442779e5e00343ed8e771d76367c7aa95690f161e343f482770c4e1f44a0f86831bd909de59e8f531006322413b8b23196230a45218cd51a4628f213bc71b176630ac6598c9b092a09da7aacf2f001a367c75d80230b3e162c6868dc71ea6) (ReplayFast.packedGroup 6 0x302237ac32312921ba437a8f8b015d1bd64a4832317e21bd41eb84a7166d1bd64a48323026e0a0c37a897d128249bc4fa887e92930c8c09b828318161c6c3579063127e25144c188c717e21f045c186f507ae2cdc629825d17fa10e41ad8e9d102a07440ea85a324fe301a37acbf10f821f7a191c4cf06461bd4433872510064f4a37ac8670dea1c962538eba8deb200c25ac4b517e50c8e19181370dea219c14188030e4a2a8c6359521094e2f24653955c8e4b200c382906306ae50244a48425089a22e46db837f026a2d1237ac323026e1bd44018725185627d4547952110fe113487e938117823ad45ff472590062fcc3e087248deb2dac30c813705061a9c95b887f24de251c3b5860f1236305479783ef0de92dae3de81370e4b0a0c36dd0b920c50c8e26783230db61c941ea83d91642186c5cb472586461b6c09b82830e4a2e5c1ab8b6b155a200c5da4b6b826e0a0c19186db0e4a2e5c1ab8705100627d45d94725826e0a0c3928aa386ae1f04a4f83768e4b0a0c3048b950f7e26ec5b58b988db704dc141872507aa0f645c98b971642125430886db172a2efc4a34725826e0a0c5518b7d0e4a2e5a5bec357271a2ab445a8ba5128a36aa551c13705062df45cb87c110062a8c5cf4b7d8e4a0d5c382938d116a251436d84951bc62e8a392cb93092a1c9436d8b8f128e4bcc48d934f17290c8e2678b7d17020f5c58f8b850c360c8a5c2c13705062e14401849517121b6c3088947170e2efe48d934e96fb2e043e08137050626ec43f8b6ba17249ba191c80317110c0618083228b9f12542e74b2f826a1efc53647d58d8237623bac7750fa929fe30f8c108a1b2e4409e8c42867b1d0c19e840e826f16fc09b85fb165e22a4253850d14fd2cbe2da8b2f0fa60f94a9689d908a217ec2df8137029619d4235848d0d6a200c5f18f8f19563f82597c5bf0bf604dc0d88a7f899e052c5a389e59b2e1f7c4be88b110063e6232fc3d507b22d0209bc1372a4204dc4ec874f191104de09b84cf937602ba253c3f72a5a22a43b58a4d094d04de2da8136894f44d46f69392826f200c25381370bf62dac1ec85fb11521dac54789f50f1611348b18df701be2df45e68bc9026a1f0453644a7900604dc2fd84a707ca11442f0846b13ca0982253ce2727a61f7c4be88b10eba2df459784f9179104de0a585fb026e1dac54789f50f1644d42268df70cbe037c71841378bf604dc401814b0bf630245c48a331782029425383e50eda11443e98e7b265a116c33a8bff25ae11ac2468a7f0eae21fc35a8b0f05ca39b47358519177d129e2fd814b17822e2460480a516722fcc267860b183a061425341378296200c6048b89182230ac09b8b389f332dbc5d884f918d13e3e5b783d918511f5636087d49f17052c60589f58e8627d2653c28707b204d43ae837f12fa22d43ef8945194d382e16e87290eae4e1a2fdc5fb10cd37be58a8e0a991310bc96d8c89063521a61e88ec88cf7560c33d846890cf0d442cd92b7255a3f443f488672b0637ba433c771089a1fdc09d8c3910ce21a22c6d1350f1616842c68c390ffe1a8423449db815e1a9e3a192ac87df276c95b86a70b360fba7a9c6531ea53be63298ef88a0315bc2804a878ca62a1a700c5751c0129fe2b68a7e8e07052c3814ded9bda2a3a7c4c14b20fd33ee0818cfa893b1dc424e4e179c2e4dca70fc2871c3d29de3a18a7682b305640c248fb91f603aa1e6c22707990a062ee806105013e1612c846a844b3bdc1124f83874e4f2a7c0d36f0ff136266c480ee94470bcc5118ab09eef1134177934916261dc457293a89e33200c1728bfe8a1b1f0478c419d833a30d42864f45a5024b14871810916293cf61f3844925893cde3db87491efd3cbe6058495182936ae24a86da98371f8c94f8ba9aaf63dda3b3c6bb0e8a1cfc3b38daa833716940cd46f5a60e440c60d8791175118de3d586372a0116fe2df84510b7e0f9416d85e10de9088e330801d02aa088a70cce191b39399612b865d08623992708ce111b69197e8b1865f05f93c2ea1093fc9be71a0c73d4d9d84ae19746ce8df2853710c48ef41b3853606ca4b5c96b05f90fd61fa88ca9da70d6c2064eb1886e3cf23c8c13d0f224c5c3ef4e7d8d06507a739c7d10e8138c64018bc09c4f1ef43e08c6a9c371094226839c9c230c3c0b245bfa8461d2ca12953f27660b242df4e09861639f2180c31b091203841804de38e861d8c9bc4c9b900626fa62acccf19b633bc5138ca08e1f1dac3874b1196da13ec5ae4ae58ad2159c3ff49259942336c27d8cee85eb116417a92108883501c220484d9c1249ba269c2f309a62132220c4410e79223686c888c8acb1594a0745418fa24284341854089ab1f1c4924147828e13543444aa79e32200c55340db8e9e036a553cc6b0f7a31345518c448e1f1f3c75887d51e6e1c3a3a0d1bf142d1c66229878089ab1dd436084d50ada1d0438c4a5b9006326a492c925224525fe70d876508a625d674393a89097212c62e87c318e9212e3e287c719a11f5e34487f888033cbc200479797ba029464a477ba1c61a22362c72b1ce5197e7b884688c8f07640574607996e125464f45c1a24631022dfcb1105ad0d061a08ee8870f0e1c67742a7963a27bc5468a15154e0a9c5754541a696212a296cbd9192602945d345078592)))) (q (q (ReplayFast.packedGroup 6 0x2834a7c83170d31121602b8a0d1e3614ec8ef40f781ee2a72194c0fd0652537a22fc54f0a3226021e5c10522be49ec181851729690f268cd88e90bce15744059300877f010403c954d01f63ef21dbc8830ac90dae3a890b485b701940358de6859b0c3c0ad8c6307950af6729801883c71f4c2288f0a81030f94548406192222a4a00cc87b24c2189c030808107ca1f4ca9384511292078c3f6880100320dac08f83c880331edc0408019057a033c551401989da0062030c3e50642018212ed545166501861f2806105b1033e3d3885a80c34984313825d07ca01844e38a8c80c30af41f280611d92276c16d406184ba117c3db83bf076e0af422483e5059a28bc33080cf00c21d2458480190f62128c36540cf857a0f9416d8e4b019d0b3622f87b721c609842428111059a0b6c27885d30946175ca14888c859b0b6c4fd84f084bb0f9416c92610c4e0f9496283e525ae097416682bd04460b6a12ec3e50302007415e82db258a0ab2123c031003a0ab20bdd0170aba407206fc14b10e209749308a5b07a2037c377817b08a2091c57194b106aa40cc94b8283091e18344e1880314662acc2a289de93872924560854513dd1bbe52d80df0f6a025404c83d108a2260c3a5846b25ae06d4564864c81bf498452d80df0dde2c32017c02f1ffd21c652d887101ba0f442288e7b08ca3ffc218846b0d420982438c14b01be296c4e18a3707b221c2440c437110118de25886370dc12bee2178af39e3a3b3a566c29f0b7d2b2e3348acc95933a841664aa7814a000c2e8d1ff27020b6a061cb3316ba057c52080c30ba22c9a36ace870da92a463a588ad151a11942359239010e54ec76c4a8d889e3b6240bc1d1102d285602b939a929310c4a9347858f7e1ef46644223855a27ec9d540cf855a033c11146d58e861e12300d119040110ce5de813d19790b1665d813d17750a360018a9106163b9a08ec5f1108d037e0a5811d14b6498404a82c526e62a344e680df163a19e43588a4900461b341468a150daa2524099813913de2b04218843281bf037c217860081bf052c01180930036025c01686cd142a0ab406f43e9889210941f44aa389da17724e3c7eb08d922863a18ed882ab19840aa88a12a0116ee33081ef030203a42dd8977a81654023e6c7cd27f910b60aa842c90b71eac3d789768b9f4cac2e743a98fa60ea43a18e9f23c10b16162801b0d9a0f4433c885a92930a1c4a442c587a21b3416280870c3e052c30a85b51cee3b24a9d8e8710b62f449da8eb90f1525d6589831e90b7052c04385b51c860ab2162c2c5010e0b621c5c35f10b60e2a08eca5b003600b443486cd02960ab408e8a5b12ea052c64d83d923e525d64ba886914b61b3400d802d02960ab408ec3dd023925d64ba8a5b10d2052c51c8615012a4dcc4018a09146629ec4ef8ac9138e2aca4baca5b0c1a0e9c0738974823b047409b4a6d87a2473252dc3d11407549c228932d08b611ac6e18fd084bb114412e49db80b60ab24e3c2871e01260e72089758d1239ea3bbc7772139103e3a1840e89670b9470f9532878f1e8c4cb4347809225d214ed28104b20d1a05cd48b21560f1a030c0b9053a0204259815500c1078e0188369057a521a0a2c01d03c60514a07478580921e124b4d0d9006d1bfe91689d488571d1c331842b26ee1bfa4a5c14b055d12d62c99150855f133c15784b507a2473419144b5855e252c40184b4929728e419144b5a7a612d2460c6852709165e218844d0b2e4f5c71d87fa91230cbc6e5938690cf1d3486146ff8a123e52157ce77055d1bf612b858f0b2a1d343c487f70ef11bd69f28db88b5f399470c9156855f0c8c21886cd10ce37a415787b70cc2221c517821d19ae1bd461c808528f61d5c3b587f70fe6306c2ce860b18b21f7c4be898312f625044aa894b0dfa1d7440185ae8dfb21fc358926f28ba0a0c5e186ff05ad1bd666b87b70862198410e88871bd229345478a2108d23ba424e943b18b21e2c2db82670266132410181551df200d417f82ad01be200c37a8bc0855f0c8c4338de9149a0abc3a78cd7065e54fc2cf8dc70df90abe19188671bd2293436689bb19ae224421c8dc7010a51ec3ab876b154e1f043ef897d12f625044aa88bb11821d744b489c7055e2bcc93748c19c6221fc78c945c91231f6c6f48a4d1472288477486268dfb560c74345058e8e012428243bb885e0eea1edce5d0dfa3a3a058ca030eca0f6c22e87ab0f4a02c41d4470591223dba36dc8591eee26e2191ce770645151e3aa865b15f643943d1879f0db50eee3aa86550a120eec3cf845d0ed201242c485468deb29b45e645af97ca2f245ed8e0717bd16b6212865b251a1e743d1844d1026165c9eb91171a61090612085af0b5a230236dc2f31f6e30d483e8db88cbf21ac0ff432382960c8a0cec36115960674286c03303d50c8e28683230cbe1c6c05789f514b5197e28686f5064604dc141865f06ae0f543828a5b13ea200c5568c9c8cbf14341918be68a1b276c37a8323026e0a0c36d850d07a2197c1ea8ec918a62e446248bc718762526159926e8a1b143436d86f5064604dc1418aa3026e0a0c6248aad06b23c8461d46db93ea143637a8323026e0a0c36d865f07aa314c6238c3b0d5e1b5430d850c8db71bd4191813705062a8c62387bd0db51bd619186f51006) (q (ReplayFast.packedGroup 6 0x9214ec27701de07ac1778fb2832b0a74012883b03290a765b58025032a1d4c5178cbb017231d47588cdd28a22de41288b172692114c743832e832b26ec5b58ced19e2065465d829d12ae1ac401282a10506382c42c42a1997602e463a835b054239dc98e42a1804a10bc05c8c75272a44ec5dd83d107a611b41288b78853b2dac45980b918ea51a4150419599e233b40ca8b6b004a136466e8ca309f61d3c05c8c7506b628bc5dd81d5053a4854206843905ba216a14ecbbb004a02e463a88cb119a22cc4a984f91ede2de416e83f7053906ce3db8f7e832b0094217824c804b0654651802501360fcc0d940258296009461b419596d62fb40ca8bbb014a00920fdc13509f208f43004025836606545dd83e719d2187c0fd8b79116e04d401241fb832a2eec05c8c7509f20a820d9c1b316d5009611e8024836732ec0ca8bbb017231d41b98357058a07ec668884b20ba16942a4891305064dc467681b31029100668685991ffd07ee0fd8ced162e0eee4568d0c83f7065405c8c7506ae0dcc9b881fb07750f9e05c8c75029630dc30c8cbb0c462de4a35860f19a10eee73b8ca283f7145c65d82c5263a0df49b088b70db2246c79f41b38d5a40ca0cacb6b032a1bf40ca8bed017231d40fd8ced036622cca2783d30c462de20d9c1fb077633441f3840119760dcc6769371194602e463a8357032a1974218934f123a22e4a34837d16f204cc0d94401832a197421887b704390f9e465819517da33c459192d9191d0eee0fd8ced06e64dc40ca83bb07ce32ec20080b918ea51a43088b78880322d445b894512363d7436c43e78c1206521ddc609263907ee0ca865d25f506560ca83bb19d9065605c8c75032a32ec5f681fb19e204fc64782e5029630dc1ab8e77194610c49b8931d1c3e1b3c89d82bb21fe54da1ddc0b918ea065465d814b186e10c43da874b23be3374a2882a19d762de20fdc1951976052c61b80b918ea2bfc66e945114722de20cac4310f6e198410e8bed1cee328c0a58c370cc233c409f8c8f03f610e405c8c7519d20d5c58b92fb093a33b44c486b1032a3344a368cdc83f702e463a835705ca101c70f92fb19d906565f682e5186e0d5c2db86b126e24ebc46589570e0a364a05cc0b9162e114424e932c81a70f9494040b9977602e4651819517da02943b68c8f029630dc1ac8b1703f622bc45b88c710d60a84069820103aa33742288a731bae33a411e8b7885432eec0a58c37162e04d46eb8b7883f706545f6876d191e052c61b835901be2c5c1bb82871ca633b20cacb171bae1db4647814b186e0d6405c8ca31776037c5bc8135242e22bc45b88c710d6034c0ea8cdd09b232ec8aa8df319a1034e24c81fa8173052c3b68c8f01be30dc069842f017233740368cbb058a290a05cc0d301722c5c1dd40d38eda323c61b8359080233b405c8bbb01be0a849b89209115e231c0ca82dd01a6482c20381d103aa10e466e86550a124a0c90687a70f5e171457b419581721db464780df07ce3374364819503a2341c8f4843907ca52c21f3c76d191e037c90488af225a02e43a38bbb03aa0f9c39f84f30c66199c73d43e781be1db46478bbb03aa47a421c9209116e21ac457912d11720d6405c87470d5a1eb42278b7907ce509ca588cd10882341c2d58f9f0c6217943cd444f8eda323c0ea813527861a9c6744401810202e606f876d191e33c40a58401017212346768b17089d12365f682e5186e4dc4a2e8b8b2411113e1f2838d152102e65dd8451029630dc05c8755085e1db464780df258a21649a483e7063e0a0c11d8b790136482409a860088031d5c99640b999e21db464780df162e0b7405c8c37091a10e422791630576162446588cd275222cc4a98757242e517409982c5080233b2246c7d30eda06a622d8e41142e12341389349162626e205cd0ab06be00441ef816f04e202e4a4587d9035107ee0fd81ff047602949a48bec840f04fc9a4820727812dae0a58c3696470d641728e25080d2c2607d902495f72c8c4a58a4095c72e6c09e8c509597154c2ac909e9593037c5a34aa38c86497a549c1c5151b176ca4c43ad875a420a211c5ab15950a36146842291cb007ca7741b7811e06da040c8e50d4e0202540c12f04a603ba52dc21b206528de8a39216941b36e40f28a3a8f3322c448a879893f704d411e8a6493df109422689bb0f1a1e1c234881115ca1dcc77649df8e9611349878fff2a7e30023ccc3790f324e8a4edc2e52946485a4e1c3f91d9125267b18078911b2e6c5e5939f189521c60c08dbb25552126139884886531574194485b95f64d22405c80b252e1af435d935509e1202e0ec934a900301ac0488557238d1b5608091c887170e2ca4c46cb827e0bf210dc8010d32014c02f802104e2086c2cd8f971d4a1d0c30786d4843709c4400869900b6015c36586ef1ee6086a36aced709e1086e04b86d5043641a409746d584a61b52400c7b50e962004a5086ca90031bbc3a8c1d909d23ffa377c13f29251b2e13882f907c6524a34cc27102960ab20bbc42f07a205da306c74f085e0c7c42c93a90e7a14bc78d45d7892a4c7c141832f270e21644dc85770eae0b7404d945d1502149a2e9c3f725011516143854486d71ed41b54565850e0d6435881d1295254cc9d788ca8a8b052c5fd44a396660b945a9431780ae) (ReplayFast.packedGroup 6 0x1d8448591c3099a1fdc7bd444f821a3ee4806808b023a406c078832b045649ea1e0c4ed03df0d3472b82ab202e37341e0811d203615440f743f38bbe27721e0c51700020d3472b811d2036146c80c851f202a2c9498c40e99cae373408e901b0aa203c411d80e904ea21cc48583c1202a0fcc2bd88ed0a2e146c220cf8d29d240621f9c11d0d26406a13fc0f11b2a02a44f9827e8783154428f857c869b000408381091b9a3ee413a9253023a406c00082ab02123ee4806881d104a23d48cf901f1ce2404c3fb90211ef6317a176c5df0bea130c79c42759f7209d46e642ab855603ae0758e5685d315542be42ab8002137c80a811d2036147c04d8d4b01c617cc2738dcd02260aac34f86890c06155480c9021280e18fc44a42ab823a406c0f7c0f1219e2752000c001024b047480d901d0d1e3ee408682d8815b1bfc4b34001a03a000480b80eb1cae02b47dc810d01ee10ac80c40f7821a373401d8125023a406c2a98fdf201a04346e6808b00d6047480d855301e2038c06e8d4b0a2e147c1c58eeb202a401c23e8fc7064e143c39180f7111e473c92091f124623e1c0df804d04663ce40c4805f1f1a049c43840f7860e0c9c03582e920de098c7ed8ddf058e03dc11982371f1a049c79c40ad811601ac08e901b19f6049408e901b0aa6403419583272026401c176890b1212470c47b882b015a406423b851b1e82185c27e85e71f1a18a479c841703dd02b608e901b01e2038439a838b1b423f6c1388fad069a0c0c20b82ab01590e2e28b851f14f211f480a40e980ea08ec08e901b01ba352c8e191f1037e06240c88197058a3b8408f80e90bbe1f642f889dd1b664054237805d0bb624dc1c54125a0424034045806b023a406c2a980f101c6352c196875b19f6242c48489071f7247c4415893d02ea307c086804d046e404c7c68dcd08563ce401d81bf2032049c1f981890a2e147c955949b202a0f04a8a90d91bbd03ae08382d8809b37344b28fda8003047480d901d0aa6000407590190906049472b81071b9a4034196832705da4084803890b14f247c4298804c824b407408e901b0aa60494419891105d9049680e800101d6406424180dd08823734086900d1f720cb41939021200e29e439a851721e636846ca86551fb63b8409282711e85110608e901b0aa60bb448582c7a3e22752155c1f51f1903ae08e901b0aa60bb4485890923e223dc415900d023a406c19583272026401c1558e5701d640544ea84e11b9903ae71f88a50c5218ac0f880eb1f190aae803811d2036352c08381091b9a3ee426d8965154206240c88fdb1dc20c44155404d858e4052000c11d203640742a980611cae041c08482ed1b9a01947dc811d2036154c07889070002307c0c48191114e3e32000c0651216241c8f8804d000201e2176c11d203603c42c04061823a406c80e855301e20bb47dc810d1b9a403401d807b00c2209a215cdcd0076047480d85532a950bb6045811d203640742a9842b05da0132215c11d203603c4483857b0a3e137c80a42ed80ca02146e6427f9dc205cc80c414d83723ce208ec10b021e395c6e6811d029a06fa0b9c1f103ea3e3409086a2829b04740a6902102223ee40858e5701e205f413f8ee109c605ca13fc82310ea07e4121417d845a08ac80e87f7202505ce80b882310ea20748cd811d029a40840878dcd00ca04447dc810b1cae4034078817d0aae05ec80c827f0bbe17d479c88fd02e63e3408a92a10d4509fe34e846109223e320bec81d11d247c40458af501ee404c803817d0bbe1fdc80e83c91e7206bc074417d898a01fc7a0846f202a40642948a78823b043c6e680650216395c01d808b02223ee480680dd1a9606240c88197058a3b84074811f0bbe17dc2fa901702f6407411682ed103a47c44748af501ee01fc2629013200e4054237811d04fe017401b414d821e37340858e57007604447dc80f1029a40740be807904eb06240c881970bea09d20bec4e3202e157c0a6901d201a0cb40878dcd00ca042c72b808b02223ee4078881d02fa24f41138f8c829b053480a900d021e3734032810b1cae04447dc8561045a3e6c203d1f11bc905f640f882b103a053480a900d065a043c6e680650216395c01d808b02223ee4078817d15ea24f480982291e72049c1f9851d2032190c79d81ef03e2029c20b900687e702ac054830703e2463c803417d8abe156c80b90190b263d320a6c4dd202e157c806832d021e3734032810b1cae00ec04581111f7203c40be814d1f3647c49578aa10312064413ac0e91dc105360888fb90216043c6a5822d0456089c114901d20263e3479c844720d61c2431d8641108e06bc22b8d07029a27fc13a82d282fb04447dc817d045a08a480e83e78bea3ce20bec4dd202e157c806832d021e3734032810b1cae00ec04581111f7203c406e8d4b1f3624f48f888a3255e2a840c48191058a1b5477085f10bf205f47ed85db21b211fc1c19498858b3ee46e68191032e4acc77042af9a4a1fba150c2af050e037c556400583ca00120cac42b027d02e6369876703b100960ca8c8f089a00949c382c5032a323c05c8cf10ed2300205cc757058a052c01280b905422de49a4874f186e0654647842f18ea2c5c24e8bbb107613e467688b50d62254c39482dd15e630042ca8f70858b0cbc01242a1a56a))) (q (ReplayFast.packedGroup 6 0x145c28d8fc72031017e007901d0002038c0708b131cae403402f8ee100c221740398303060e0f048038f8d046609f417c81f7023248ba039c061105a03840718b131cae04346e6803b00b6047480d80f1129a330c05590152032145c7e3406180be3b8407080e31626395c0868dcd001e407400091c323e206fc0c68f39025204c403b85df202e04947a080ea80bf016c007901d13363e34119800100be09cc07080e31626395c045810d1b9a00ec806811d2036003c80e855313aa3a0440f832b065a0c9c41590132042401c516841305f21cd41818cc32031017e07080e31626395c045810d1b9a00ec806811d2036003c80e855301e23f6c4ea8e810616207c1968327105640848038cc301560e2c80c405b8c52017c0308f8d00e6395c0fa81f71f723b8408680e900b60b4a074c0010c52017c0308f8d00e6395c0fb8ee10246003c4cf816280e7003c00087af0c52018432486550fda1fa44cf864f1f1a017c0f880dd02123ee40f98ee102460154a9189a707060d846cd83630a160c02030c05f03e2047480d800f203a154c000812d082a07a4809841906ce08e480380611cae041c0848dcd201a3ee450d868f10ea2d2c0c482c480c3000402f81f1025a07a420c9007011e10548098331001e407411c811d203603c40308dcd021a3ee4347807303f2092c770818900a20f3a030c11d2036003c80e85530076218a02fc06100bd01de09485f702610186007812480bf01dc7dc810d00be395c007901d01d20354030842b202e03ae07b901881d303c408e901b001e40742a9805f1cae01dc7dc810d1b9a403407580ad202a000433885df01d23ce42dc9013065608d2075c2c7126503a6007901d0bce113a056c51f1032229203bc00f203a047480d824900e7003c80e811d2036373c43c405f823a406c007901d0aa6000407881091f721a3c02f846b025208b42dc83b90bbe4aac3388189127221e4122405f823a406c007901d02123ee4347810701e23ce40c8873710e647c41a6400f8002003c02f8fb902e602b480a846f1b9a01cc020807701d602b480a811d00be11bc0398dcd077e207446f83691f72000480d81f501d23e3480c812d03d618a471f446f86d2017c7dc8001020e395c23781f503f23e3477085e300a207141e7446f815a405408e901b020e395c28f900d114a20cc488900b20421fdc02f846a86d302b480a805f023a406c0f88369020e403472b851f114a20cc488900b20421fdc235436983e202b480a8001001e017c7dc81731b9a01cc020807686bb077408d8f38815b02b40c3c4ed1b9905ce1158229202616e479c40e983f205ca056c05f1f7202b479c822900ea01cc0328001023a406c07884df202e1544074900d24a647c454e900704fa061c048808d20323e34096800a830f01d402f8fb909be405c8068065015a3ce4114811d20361544039925323e2061c80981710fee40820c3c07500be3ee426f9017201a047480d855100e6019457a881d069902b603a807300ca017c7dc800f0002047480d80f10b7204a40c3901306d202b4770803d09be01e480b881d0aa203a4005900d2032024457a40ad8002003c09481af030101ce02f800f00021eb43d48d4b031201cc0c8405f801e00043d687a91a9604346e680ad202a017c0c480731e72063434f8ee10bb609fe42a862680bf02b480a80dd01c603848068b131cae04346e680010f521ebc08e901b1a9606fc40e91f904fe145c28d901908fa2a8c1ae8f8d0e46017c4b981f71dc2048c02e8037126e09f47ed906f200d017e00080e101ba0c0c18583071fb6401c139805f16320be213fc1bf103e20ac01d80010f521ebc07880e101ba352c4d78da101520c0c18383c11fb607c48038f8d04e6017c7c482f903ee2c64255836114be3b82056c0dd01c603848068b131cae04346e680010f521ebc08e901b01e2352c28f827f1f1a02b41cd89af03ee0c0c1858ee11fb6048c02d89371f1211bc366928a815b03840718b131cae04346e680dd201a003c00087ad0f521ebc6a5818900e63ce40c6869f1dc24fbc09180ad06060c2c1838fdb200e09cc49b90b105f20dec37740ad823a406c28f80ac84ff03840718b131cae047480d851f201a04346e6800f0782259c41488df0d3e4fbc230862904fd0f0600087ad0f521ebc0708d4b06060c1c1e0427f9c7e4062007c47f001e17cc80b400f801e40540838e57008e047480d851f0bbe277447588f7105609fa23fc5df001e405408e901b1b9a17cc80b80411d6d003e08e901b001e1544227c4df202d0f066c79006869b494c6e6400f8bbe000408e901b001e17cc2fa90171e720d342768dcd05da413c7dc90df11fa3e341298414869b00041a6810d089e3ee21a6c1890002373413a818d1dc2048c02e85db04a605720b1c1f10296058a11acdcd0076022c0788f64801f404c0078fb9201a0cac1a68e57021a373401d808b01e217d479c82351ec9003e80985df000203c411583c11b9a403419585f30bea405c79c800f089f062c770814b02462a4a1e0c11d05da406a1a6c11d2036041c0848dcd1f720bb62f982ed202d0aae2a7901882e705cc770427f820e395c0868fb91b2a3b8407880a904fe07c40fa862903df135c7c640018002047480d80f10556405c0358551069a395c0f783c1202a147c2279013203e) (q (ReplayFast.packedGroup 6 0x3ce42f38063260101ce80f80232036373407f9017002a07c410782031cae3e3401d81bf103a207c965882b015245c428b901908fa3cac0a98a8d00e6045479c822f07920774a72901c808f00fc06a8dcd09ce405c0a5855102be07c41078e57008e014e28f805281ab0004130801503e2083c1cd8e56819f0f0c8e8407196b22d7438d8b5a807f00fc89980708193470c485900d020a1d82038c0710bb6405401f901b002a000430f860b16aa147c72b84c900aa4a040604071807e406c00a861f0c3a2d5c2ed90150bbe01c480b855100d6000428f8e57099201542448fb903e208247c6808d044e03240908dcc8193089c08180152a9a208c43a8693048901c630e861f0bb640542ea85c9002a00046a584e71b9a407c07f80412a9a008c40e881f104e4b2c471891100e2147c28c8e572032132402a84892192120c9a594071f7207c410481490c521f547c692ab044e0d72038c01516ba127c17480af0e3640843b18b5a807f176c80a80c9203211cc03885c9002a13bc30f861d1b9a407c01f8fdb1376406400a8d4b015e2d745bd851d09f6395c2428b6c819301c406489bb26a903262778dcd002a17242ed901500e2407c271901708e200fc7ed880b0c3e17642ea803502960c3c4438222815702bc01240718a2e172400a84ef0bb6373480a804109c6405c03888e7104e01e407e900c80b7052c15e8184802b005416c404d89de373200ac0e9002a033c02d8fb9031200043528260802b033c05590170aa2005402d8fb90312352c092868b025a05646e680c902b6033c0ac80c901aa352c00a812d0606220c80682eb00990566092868b019e02ac80b8551002a016c7dc81891a9604b46e680ff02b2056e90186b527363b8428b801d00b206342bd90151e72242c23881812386177c26241599a960054067812d1b9a03fc05590170aa201ac44190e502b63f6a096cd5325a647fa092c0cf00b63ee40c4800104c1033e05590170aa201ac00a805b1f7206246a581f1041e081410a8ee11f1a04640928dcd01fe063401e8f39025a05cc0b1901508e2062c80e81592026064426285df030a033c3e685dd0c4d064604688eb238646248e3833903ba0c94810862b162615bc80c4159807a084c0ac85df0c0905660498189030a056415e418b8bea078c8734173831208cc118901d2026114487341639b9a03fc0468d4b02c63a84809900d0656218a0b1c001231a14fc7ed91d302b70c4c80694af200d04b600a805b1f72083c77081251b9a1a2c01e80ab202e03fc2a88374824b005402d80ab023b3ee480b855100d615dc3c582050426085410782d5201a04147708f8d023207c46a58465076e3f5428b901d0466041a08dd0171e82132c80c84631ef502ae27382d880ef052c039c11f1519005600a838f2029014e07c885f0151005600a8dcd201a395c16380458a3e20b447c890b12ce36848058303060e3f6c810900704e223c419f82fb20321c8c17340159cae147c023807300a63f6c80f86d1201a3684022882d002a2b62039d01f0296395c28f8047091e03e42bb900d05aa01cc7c680770afa242441580ab06060c1c8038fff0d3101de2bb805b1f72062400085550aa2153c2a99021202e406480e84831546243c4b8872f0a9501ce011851f01f2016c7dc8189000201cc15b900b0b0615f480c90210d1615342a98ddd203a404c1678f71067e07c4430900680e7147c02380f91216242491e882b114a02ac0f881f706060c1c770900702be1a642e486cd093d016e0c4805b1b9a01cc79c818b1dc2139c276805109de405c80a901b08e215440a5810301ee3e3408d811d1cae07d428f80ad114a01dc1e6868f106618bc091d00d12220ada08ec0731e7206240c58ee100b6373402884ed202a13bc80d84e7202e11c40a5810301ee3e3408d808d0aa208a40338121020e047425f41218002145c060811da01a0b541e583111bf9041e046900d05aa0f2c2be832b064e24248099007231209c4188922f216d03de090815b02c207c410485c91cae01de28f875e80e70624039805b1b9a01dc074c4ef203501dea4d85df157213b43849017202a01dc80e407380b637340c4807309da405427784e72036407c80b80f1203a03a407540f1801a439a075c0f109ce405c03584ef20361544081812b09da40547c68ee103e6089c0468d4b203a1a3c0568e5701d6404c0c28847201a0b541e58327065a401c81083110c8903ae04680ea81e313b480a923f203a13bc273901b202e03a40c040eba1964032074c5df00ef27748e1890b12f101ce02d8dcd0312047c0a5941300c3182c0c0405b8476062403a819703223b8408f858500b5017e0a5815e80b701d411d827502f6405c0cb8ee10322047c07d81890302177c0a58a8d202a01046fa807e801f052c0b0400181ba00043d4805f1f72016c72b81071b9a01840f8800f0312065c1628ee106be0154166400f80b6395c0838dcd001e407402f8fb9023a406c6e8925280c34034007901d00be3ee408e901b0d1e154c2ff800f203a017c7dc811d0492406a02dc00f203a017c7dc811d20361a3c2a980f100c215ec4868875049201cc770805f1f72016c0f881f503dd018608e901b0a3e018480a4073823a406c007901d00be3ee4347855301e2010c0fc80ad202a018440c80a880c3016c08e901b01c6) (ReplayFast.packedGroup 6 0x3a479c8179203a08dc0078ee1022e019c045800b202a012c00a8001203603e408f8553202e15ac40784e7064a457403b411f8aa2004e98085e7109e23cc03f400b801e3b8400a800b1cae004c26f901709d2406c02180f903f207dc7dc8f8d09da37344a4881d01d23ce41e48179203903a60938130801711f40078ee1002a0004074853100b202fc0f884ed1b9a00f4274901b01fe01e440f916b001612ec2e4861f0282045c08c8f3929363e32005c059000214c405f91d318ca002c0928fd90cae047a092c4e9203613b426f90171b9a03fc03189610aa2407c02c80010a6202fc2b6856f1aca40847bd93c90e461d6208fc0010a62474c02c80bf08fa143c21b8d4b2851046e2b884830a2a432404c800109421b040778777162a1e02067d55900f1029e0078ee1022e046479c8f8d03722ae4a4d83f3202d010e053804300a7139c80b4043a036003c77080430aa2033c0299014819f13b4053d01b01f2003c7708043002a37341cd9015037e011440e88270a2e146c48890190026137c80b85510b021a2c067901d08c2538c7c68629014d033e00a897907923ee40678f3881ef003c77080150bbe17dcab38f3881d3137c80b80590a62000474991d308fa177c0078ee1002a13b4274860b1b9a406c80f84bb007a03fc2a88c6500f2018c005881d1216045447480e902363ce42fa8d64802711f42ef8099002a000404584df09da13a480b8dcd05b6406c80f80ff037e1544031881d121623a426284cb00263dec074856f1e7217d480e81c31bba0c940ba901281d3005482790df0aa223f49808f8d203a4a6455140a7801e3b840fb8119103a207c965882b014e077206ac00f1dc23e340fb8dcd007a019408c808d002a40541cd901b09c6405c2388973037e407c40e881f11d24b2c403882b20da098c053902103ba076c3c1862907fe0b849ac83e305f2401a053c00f1dc207dc000823304624074809856d162a029a067c1b503c60612056c52f015a395c416882f1056022c07a91a910ea03547c684e5019d035607a800f1dc207e400a82270485033e0078ee1019e190c22385df0bea2fe479c40cfa02e01ac000901d02f608b491883251bc101ce02680cf202e158c0078ee1002a000406a881d104623a443a807303e207e472b80bf1b5e26346fb80210c864054287901d02f611c41e484c51e72177c683906b1bc20bcc214845480e700542749015203e26cc810817d00e503560078aa11dc1033e0078ee1002a13bc6e6803d01f63f742778dcd01f6003c7708f8d044e07cc00a8242815b003c77085170a5e365472b4073a01a0404121405f8bbe179c02a949b1e7101562f3814c80a35534935845e807f501c36e890e801f00fc30c800f0c46017a007c03f0d1600540f880511cae015410782091f723e340468227015a4054067901b0206091443991f12a9a3734273800f202e3ce4035855100e5033e056901500a2395c1078fb904123e34113803f03e21a2c00a84ef1b9a03ec122831510e502b60288e57041e3ee41048f8d044e07c401f80ad09ba061c345801501f60914439887523e2033c7ed8da72019033e8d085371a960c4418b900d200e05ec50d40ad830e014472b820f1f7208247c68227007e1a2c00a81f12036040c122887323e2085c0008d4b249e3f6c8c6940080fb145c29882ab0af5014601f81f10d1601f480a80ad1b9a033c7dc80d5203603cc00a81bf00a2208c80e88751b45035603e84e92029029e80380a72019033e12b803e815b01f4276901480fb01f4043c0f901e6013480d407d83e200fc34580871e7201f427784e72036405c2a880ac80fb07c434580151b9a0e6c80d86a91f7201f439b4087807e07c43458015023e06bc91f901d001e37341cd901b0d523ee4116824500fb21cc8f881be801f18640074045837e03cc1c9403f808a01f472b803f03e200542778dcd12e60c0c806830b060e3f6c10d900680fb00fc03e8044807f3f4c6e6803f010e017a03ec0550a7607346a58d4680ef373400a807c80bb15d407740518206005401d81bf103e208c4158875015245c447685170881011e08180152056242a007c11f00a206ac0074045a03600540008047038207140d78fb91b9a3ce402e901709be405480f954d004620948f8919f00ee407480680451ce2395c8098055080a21148104077802a55344138911104621d4081868f0aa61cdc4c081f100ed017602381c11f7206bc79c8229038a3734032901b020618542a884c30bce407480f802300ba3e340468063238e4034000817106564084422901280c7373400a902a80bb407c6e6801508c2406481580230002200419280ef0aea4084196900c808f406c01f8015008e3ee4081805d202a018c6e684e700a2405c0a5847102be504c07b81f1023e30c41218873238621544ee85df0c4d01ce08180150e6e02b443c8e57122204842bd406380ba40547dc8103002a5534413891100c601dc039901d0d1e2ada03bc0010a2e147c2448e5680e700fc176827e80c7005402e90152a9a208c43a8fb9020600fc00081f10736395c10b820904323e3411382450d1e407417680cf0c4d01767dc805d00c601dc79c406389da373408180151b6207c443a89d680bb00fc02f4047a03600fc00a8001008e405402e84ed09be373480b807311a60574868901d022a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee40059019001e3b8400a803d01fe014403c9015104e24442bd85170a36258c72b40478bbe01147dc8013026206d4015805a8027405c0228fb900023ce402380130bce40740e488d303e20134277811d2035013672b84ef0085004e0098f390016406480b8f41001e3b8408b800b203211dc2ab80150002352c47588ef11ee437c27f930111fa553c391901d1f1a404c04a884515c20ef420b87f50e81011e79c9017001640640078ee1002a373401e8047009e3d02023cdcd00263ce480b85df0bce40740078ee1007a002c80c90170aae0054023901b01fe433c03c4047808a3ee480b800b203200041088629203e27cc01188f90e56470c7bd94dc8027003c7708f39022e002c80c90170aae01147dc80151a96145c023901b009a405428e8e5709de3734009901d0ace1a8402585df0d121214169404b809601fc027c8ef11e6437c4138da52919013679c804709d2406a023c517001640640228fb90a36146472b901500b2258c4af82151f1a08bc0078ee10016406480b855700d601147dc84ed1b9a00f40b14045808a013480d868f0016406400a804f202e011c80a805109ce3732027c04f008e4052027c00b203211dc022804d20361a3c0818559002a1464028857b1b9a242c02a91c31b65011e02680471cae011480d868f020608b400a800109da018c439890b009e0912026c045045a002c80c800f1dc2005427490150096013427784e31b9a405c07d807923e22002026c053009901562ef80450cce003c02f85e700aa021a029c0cb001e3b8427490150096011400a8079103a138c80b83c91e724034000832b064e0cb480990072042025c136404f83e201f47494045808a4072023c00f1dc207e40214045808a405c0059019001e3b840278053008e177c2fa8f4101aa3ce2029c00f1dc2013c80a804b00164064022901708ee155c00a868b0d3a1884311901b020614642bd890b238648f480f84cd09361ba4366882100e1013e0059019008a405c23b855700d6003c7708015000213a4276901b1b9a407c081803d00f2008c031881d11d2131c7bd8845202608ac50f8c2d200d011e0059019008a405c2ab806b012200540009015008e159c2778dcd203e03ec6b8924b00463dec40e817d017a24f2023c045202a002c80c901b0a32040c80b901f0ec2242c48491c311ee133471f8f7b0c524f82022c00b2032005426f901509c6406c2738dcd007f553409188268017003c770804f1f7200fc72b81f90086138c01f8e57009e3ee40078ee103f2010c0059015009600540398517015a01146e6403f80ce14bc80d804f1f7200fc80e868f0aa6014c80b81030a2e15ec27380471b9900fe0299017009e3ee40078ee10be600fc2738f8d1b9a1ccc314811a807f17cc01f4053809e3ee4033852f2036145c0298f8d011a089c05380770132000405ec32501dd029e2a8806b020649ea029c0670a6a14cc6a5820d00ee000404c805301de190c35181ed003a02f422c827680a7019c297901b001640542a8804f1f72040c28b800f1dc2005480e8053045a1a3c122857b03e6242c0238f8d2386373402f89dc80ef019c297901b0aa2013c7dc81030a2e003c77080150ada140c80e8053045a1a3c122857b03e207cc4838f8d07924c6c79c4067809e3ee400a80672036040c053856d00ed029e033901b009e3ee40059015001e3b8405380c90bbe17cc2fa90171e72154403f80d5a1c22fe2064c0a7009e3ee40078ee10192405c8648f4d0c52139c7c687331b990326053804f001e352c0648dcd1aa652d421b80d50d2e0e54a148643286903560648dcd296a354c053804f001e11841ca86570d110326033901b0aa2002c80a847100d6029c333804f1f72040c0078ee1009613cc00a954d1ae2207447492cb13ba1f0c064868b08c23e340468119044e07cc42181dd21ea201c85385ab06b21adc89340c9802a019c80d855100d6029c0278fb90132003c770800101de0c940648f8d0c862a8c28880330042122c02491571f8a0302064c08d044e07cc58440a7809e3ee4033901b0206005403bd01d045a1a3c029824503e2354c6e6804712f1014e0059015002a21cc8f8954d1b9a014c4378077002a002c80a887323e255346e691c3203a013c7dc800f13ba017c02a83c9010f03ac79c4067809e3ee42718072809f003c770800b202a012c0008d4b00ce395c02784e3202e13bc80f80a72042021c4d940a78a5e158c04c878300920a2c9b2850e810f373400a9556809f406c16c80671cae002c80a80990002013c2739017203e01ac2388551010e032405384c71ef615bc6ee9013201a04141958f5b06063df48ff8f8d03e208c408340878392019c72b804f09ce405c2a8806b203e145c4af8f8d011a0484119822f203a03c479c40778bbe002c80a88e92336277480b85f301ee4072033c00b202a019c2ef80770392021c80b84ef2036010c07c851f13ba15440f891c312160e64a8e408789ce01de033809b0016405400a8dcd01e601dc2f9901d01ee437c411924a80ef37342ef800b202a003c7708015202e252440e88e9233601fc06b817b291a0f9a033c00f00163b840338f8d03ee010c2778dcd202a012c00a804512e6145c18180d480cf022c0078ee1002a03a479c811702f2407411b80671b820c94271901702f6179c043909080cf) (q (ReplayFast.packedGroup 6 0x3e45138c5518961ac426a40f9925624b449189532246312c5e591e318e501463348077047a120403b813503e20dcc2d5861d0f6e03e408380511896383c70b8c78820f07c4513893110da08048a7888d014a385c5e740f98e4618a43a793590c521864305861d0c3e1edc37685d901f2312c27d8ecb0ef63c4a07cc679057903ae30e86b32a42009203bc6190c16187430f80f916ea2da40a5801900ee041c5bd84d9085e548412680250d6603aa083c0770c3e187407c84d9139a25fa03bc0f90c3a187c03b89bb16f501de30f861d01f2052c03b825d16ee2ccc00c8107164e18643058b6916ea1c8c3588e7700fa03ac086848f1ea61b640e88947056621ac5a98fef23ed04363918019164e01f40758db502660c3c0828ef9116e074432f40eb96ba1c8c5b680bd0b56108c8548757125651949968b4c80ef187c30e80f9020e052c4e6874b0bd620dc73084b11b3252cc73387ad0d7e4e047ff92130b16167c9aa80771c2203aa083c8870c3e03e430e89cd02062ddc0a5860b16d21864599866116ea1edc0148431043a2d4c5bd810d020e2db2086c6610f6e19a400b8ba116b9041e00c8b5306b21ac42db86cd1666128c12e8565275e19344ab9474820b0dfc1be80df06ae2d3207cc80301f1040e3a5863681f3186430f80f91b322dbc07fc675129503e630f8619137e03e45b785eb0f4a3ffc456858b1b8e37aa07cc61f0c32187402a860b16ce1efc05787df12fa25045b9894b24de0a0c4df816f057903de258864681e31bb45268f8905ae454c01b850709a21b0c5e940eb96f601f405e84a31cd500660758b3b003244dc59f40eb8bd22ce489b905e81d3196c208401992961b344d0880316720cec00c40d58eda252a067c0cf0ab2158484b40cfa126156c84d40cb8756060a064cbbd175e13ec5ce40bd96222dea056cbbd17562e345d78b9d2af22e6a053c8111499021e5718bfa80fb2d74a6c8b2680f309c490940779b722bf2039c54518e501c63f387a30841017e0a58a4901be0f447648063086a017c0868067a57a178466b8c3880bf11b423589c71fa244d41a287f3021e27a202cc0df02ed0136029804d00b201541e983d7029630ba02ac0df16ea4f4c0a58b3880a7013406f805300aa017c0338c6e80bf037c1ec805e80cf0f4406f89d3086a20f406f8055009a052c5f983d113a610d476487e10f4a1e9c029846d2a3a13b45449297188a31a435c80672a02004c277813903c22c946364067826613bc30e8b25047e004a02fc14b17e5015602a80df07a2052c02c805b14d6017c031cccb1bda271a02fc0df00b2052c02a805b07a229ac21a8cd7010a371c41e846480b7037c4a58b4680b30f4442a405582960f447ff80550fc21e94274929680ab037c02a880317f5015602980df07b229ac3ee405381be0f4402988551699014e06f804d10062d12026c04d14da01540298621164d0156310805500a601341c68b5c80ab21a4029804d00aa188459940558a2e014c53683d1014a052c2e886210c32013a029c14b14da037c191804d1592014c1ea838d026e2d0414f938116561864590815f1e0a2d0a029ce77009a29b458f80df06462b2409b829f2702014c4ef8b3480a72cdc14f8b29014a0a541ff89bb015e3b0443f405181be303c1e98c4a809f2904786404d8c1e052c027862107a201341e980511d922f12028c04d009e18841e98a6d008e0f4418186191482057c73b8aa7181d0136027804d0c42037c53583d119ce1fac665404f82960f5c1ec8a6d01be0c8c026951b17e901360a5804d01be013c1ec8a6d064617a45fa404f829601345368621008e037c012884b17f6317430c8c5103a6244c48e886d00a20d541ac804f188101462d28549102a0a0c35986af18ee4c9c639404f87a24fa440b8812809b188406f83d707a629b402383d1029630840b68619183229040af81d31d3224743338857086a052c1eb83d3008e037c1e88075033e08ec9408add23fe000c052858f181d011e02383d307ae052c5c6404781be2e6c1ec814b170101168418343059200c413d827903d2106c3f3816a8087123c323403f884a0bbc225841e802700fc00989c317ad00fe01f8cb700262f5c4a58acd196100fe01f876d18f500fe0098bd707fe00563a7842f08a239043e9845b0cea4d240d489748027004c33a8765226e4c3c65b894b1961004e89b8cb7002631ec3b6894b13be32c2009c14b18220d6465a82e507fe0c0c55980af054232c4729874b2a364c3c7ff8c4d2a7e32cc3ab90bf07aa1acc4ed8013208e14ac1fb843916be1ff409a8b0f025e2e7a002c6570009004e39187bb0f4a052c60883030f9232dc4a580af19621d2c81989ef0506303463d400f9dca2752005cd9f063900060078dcd0002002c80c801509c6137c80d803f2029003e2738001800213bc6e6800f1dc200f4023800b2032405c00a955a8003406c0008105201900060059019008e405c7a088f3104e000402281f10086395c80d800f1dc20054a3f811d1b9900060238013202e01147dc800b2032003c77080150002406c02690d31b9a00f407f80ce809b000480d8047202e002c80c8d4b0d1601340278e5701f2146c866404f9aa604b429e8838809b000480d800b2032405c2ab804d1b9900060228fb90d5201147dc8013000206d4130404d808a) (ReplayFast.packedGroup 6 0x2e2460485bf270202944ef804329263a8a087c11701be2fcc1eb8ebb1671041e08380b9021a043a083cc29022e252c3b68106822f546c61488a91295043e5e0813f0086252c6148bf310fe043ca8d8c2a821f1ed43e086b30e964704abb829b1812004c7548c22821b28cc7294107808630ac3de800d01be4cb43ab8015178219d443f847b1d4d040e6048c2f001a28cc33a887f08a24cb445487571856040c24784950026127409b8283109a391416e84fb16c2308c53f8e1082071abc0069285127e237433a932d10fe1d5c39482dd16c2010c00a82e5178103e606f894a81731d0c3da86bb14b60a6c05c40f793fe28ec09981d11409032650083190fd223eca8840a38f6a49c2026cea714aa5252021c0f90086321c05180f9187a01340a58bff28120322021c0f9187a01340a58bff2812010c64580c9819218945a7404381f230f4026814b17fe1f042df8ed11172261c02180f70fbd010e07c8c3d02962ffc026951b0b7e3b4445c898705063aec00980f9187a1f040a58bff169e12e402187de81f329ec075c3e51405032630e86130026230c63f404d82962ffc02683d50c4a322a051c94b1915027e1ed8e9a808f1e5c5d5404596662f1409c8bd8805301dc30c860b0c3a187c023804519b22bac662814b184e00a45d78481057a319a014c61d0296309c3058cc515d601dc30c861f0f6e19840818029110e10c466d8c8517c201b410e828706b2325c2dd8cdf12d6260c1728c671c3e0aec1e9816d087244ec7968f47093a1ffc24782d12876111c2b884f0808b027c4dd814b074e187c02285910b16167c54380a311a6371c8f2404589b2052c32985b70c32187c3db80c915da204422684251c2e2a3c56791f72a3a1e2c3f880451c960b5a064c78d0296187c3a6874b1c223d4c2db87b719ae1e2c9ea876b1ed61672051c61f0b2213a4708409f819210c444383a7020618740a580770c16187c15e80eb1b6a04cc07880a3199e31cc04f8c3281e32f145ee809f1795028e1d38cd701f20f440758db50c3a052c30f860b057a2bfc30c80290ca616dc0788c7717f6310417286b11462255c05140f1874e03ac6da813311162bfc21885b7110e1864014861d0296194c03b860b01e205b404f805f180a518c43f835b0d62028c4ab8853117e06840a8823b1d5903e6218869a81e3194c2db8c951842320466983d314624e2c17286b112ae387486a40c9910e0e9c081861d0296182c30f82bd00e60324610947d199d01ce0398bca81d7052c30f83a70c160af407540c987220324075c4ad09d213b42db842d0c3200a41d381030ca61edc57f896d0f1603c43f9849c819301dc30e814b0c3236d409984310192027c61740c99b6a04cc3e3807702da221c30e814b074e040c30c80290ca616dc2188a2f15fe031c04f805f18663014a31887f0d620d6c051895710a622fc4ac81a1034609041d240a388621cb439484f30eae19347928af8813f0d5c1e9816d06f222bc45b88bb1036054482a81a0808f39dc0234051a78e448a023c60b0c3a187c0238051013e028c1b989bb18ee2c7415e40a3829621fc33a8bfa813f01dc30c860b0c3a028c0a5887f18421d0c3b285ab1c36027c1ad8c04814701dc1e986290c1618744dd8b1d19a619a4891848112422ef445889290206221c9c68c55050e2fba050c0a503f5027e89184d512421ab44948d4d0e710146023862900ee1864305861d199a33ac2d58d9919ca0144637814b185e0f4c53b8ce90d5e4e3c45784f9289e2edc4438be880a3186430e8b030751011e03b86190c1618740238c9f199a13ec2d5809f00a231bc0a58c2f01421d5c3b589cf0e4e33a433389530f864d4c4208359191502863e98fa30ff210e422b86671916429c1ac818f12622edc4688887292a2fa2028c14b00a230ba04fc6190c3a1ab435885eb19c901461ab83d30f8e16ac27d9579101225bc3ab8667117a236c3ff40478e4618a403b860b0c3a187c3db8047260a32540a58c2100a231741e980c90cce1a34348866b0cda3acc012884b0d6602845ee874f110e10bc3768bab26b2176409a81fb1dfa3c447658a65013e162c2cf8af3162a43a478340a186ae18743058ad115aa03ac45a88af1206254c40a85230e4e1cb42d985b101460284171880d036d032630e860b008e187c314872300a2317498286190192548438786ad01f10326305861d008e052c610861f0c521c8c0288c5d06ae4c14012884b0d6620242d180c90eae4e1c07cc60b0c3a052c610872317ba03ac45a88af12a644b4396863305ca07444088c8081d701dc1e9861d0c162b5c27c944f1756040c66740c980ee182c30e814b1842187c314872300a231741e98c95260a1c9c24b895703a222cc27c843b175604cc3308431110e25da028c14b15ae0af2023c0770c3a011c33485ab0296303c513892b1246448c5fd932d11521d5c7618024808f014433485ab0c3218740238029089a2e745478a27004a24ac3598ec328ca1d5c9968b9a808f19a431480770c32182c30e80c9008e31e4513892b1246260c2e040c993062932023c35900a216ac03b861d008e221c00a80eb09aa2e6a023c35900a219a4391862900ee187407c8047173a03245bf8a2705ca24ac49688b312a60ddc7b78283106e2ee207cc6690b561c8c31480770c32182c30e81031306))) (q (ReplayFast.packedGroup 6 0x22c0478467005e4db40ba81810c7a38ba0bac02f0e6a4c3a017c0b908ce16fc35d874b131e1ce412d8e37005e067a03cc74b028205d403c85be82eb01440578091011e415a0a0d36d028102062f487b526e6020422482070e9610949a48f3d037a1e320b8c97d02e205d400a85bf13ee2264045808f1e9505d60a585e900a225f4464933102e905c646488b1011a023c0a5817126623b4c50c41718296014450e8a4b26fe05be14185be823f3d4453a410d811a02445128f51145503de43f93311509004636680df00a20234045808f01aa27dc99889f1072e0f7c0b780110d32398c7938f9281cb284426940978a5e3f2a038cf5115690146028862100a206940b88071163601447d4895b012e284c21780e503662afa04bc1a3035101c60d4809713da01c4509808d0116023c1b980c701ee10945459331119a233c44e890310d62a7c7fa8b0b157e047c7a581de81ef01c450980f7012e27b4028808d0122022c3f786510cb22ba44938abe81ef022c04787b90fc61edc3f387b5148e2afc58580e5113e2a7a038c09713da0144045808f085e3cdc3a48abf01ca233c07b8a8b0a8e0bcc08686510f7201c46898a4703ce269c09e8d1c821b2a944f6808d0122022c5748f51126221b47fa8a47033a3c5435686bb05062c2c24a8e4e81ef10bc046808f2662102c2068a4708720d6c1a58a6881cb025c4f68051011a0244045886b125e3fd47a88a4715d21ee43284097821a01440d78b1b27f21e7c0a58a47012e10e432e825701124a041e88a07036e2a2c07b80e501dd06de3a482f30de906be0a58a47021a025c028865d04ae10c40d78b0b1f52257446893311516112c376874f0f4632fc74187f70f1106be2f48050821b284c0868b1b00a2052c52381a3034b17a458541a38116023c51f410d8d4e014204bc77900a30234048808b012e04340288ae90346272c0d28abf1ea224c443681af1516052c2268a471fea50644f641af8122023404b810d00a22ba40d28abf1ea224c446893310353052c52341a5812e043402881a30c3e272a0d1c10d012e0144574814b148e031c0d18abf035208f40d241a9812e04340288ae90296291c0d18abf018e0234045860b15aa16ac33481fd034b28bc4f64051829618940d481af00a218744d84051835e06dc028861d0c260692028c93111a24cc4048861d0c2629bc55483e900a229420dbc61d144906be0d780190122184c9308a2900a228620d7c091011a3d4449888d11256245c97e848f125e282c2d387b3094a04f499889a913320fa43bf89a5135a3e444e08613252e26d43569472835306a43098ac2835318944db805f145606a430e8aaa8357031c51741a9a0ce455448e8a7511720fa4a348a52834b02340488f5121522aa2086c09716022b6c3098ac70b560234048814b0c6a043449888d12662010c1f48a590f9254b49eb83fb0cce44e44de41a38272282a04fc25b011a022c047809f034638b472a8e5915061bc472f409f84b6067c046808b011e38f47378a83013d068e04586f30df23a4439a8a94833f02440458f331cb505c60a580c681f3079432b843101120234048808b011e3af49ba87a31a6a34e4687856d02e229e47d84097811a022c0a59137148e03e45459331119a233c44e890310d6025c4f68ff503fe031c55f81331b6a047c3db865321ca284a08fc48f0122022c0478a9f16164dec25b8aa4812f052c52380f915164cc44668953012e2c2c7d48aff1635025e218814b0f6a025a07cc14b084a113446a8e7d15aa03e44f68ac515361fec08f91f681f3291c046808b018e542c55f813d268e3fd204bc0c723bd019e401814b020e03e4143894b001a1d744be800d01be1f7c3c9878f14e1018e2258f7123c9006e7648067012e067c031802d00362934156902c833f3ffc27593b080c7018c033409780ce0c84526806280cf019c21a805f010b3b2422880971405019e764808500cd017e1e8819f07a60f5c42a805e833f062402941918e9e3dd20c6c019242e054a0aec15d020d062e3e8842f283e113434193f1131637fc12c91f6830f0a64286841e83031cec531873e82fb05e4729417b8d063aac0d241778d7a36fa04bc0230126025c04a817682f30ff40118093012e025406f84510cf24a9c0bbc35309ea27e20bac803020d05ce3b58f2281bb038406e88a080171a1c3e88dd500161df46ff41719b7210720b5d43901961ec201fc657007e27f43408a0c82c710942108521083d00269f88008814f0254053415da42e010a0add44d00a218b426a41598e561e2205cc74b0f6a02e43904153935605645a8913702a505660ac913716a5056640185e90085054e5a98803008621ec4a5414d9c3604fa0a0ce771da90396072833c825b562420740078216001a065c1290195049632a88c082472cc40f641218cb60fb208fc2571c01036e21b80da823b04f42d381d51c1e1304502403f93fa1a040f2803f1bb5020e21a80830e55046e3599442822f00742b4842f269209dc29c8e02821f1e440094107821a30bc0838acd185227644a5410d9386041e0819137185d040e3ed8107021a30a41918e77020504363a8811b015e21fc08781071712045c61587bd1782277ca0b895511921acc3de8043021a34fc172840d12de1cb40e881d50b4613cc74a8c2282372f0443f80af020e) (q (ReplayFast.packedGroup 6 0x52c00c803f164e2d9403e8283274a0b0c5bb407d80b22ccc03e80850102026c4dc40858aee0cba040c059166610bc4dd8b7b16ba2d9429389010586250c2eb8b7680fb2d745b2848f092a508c5bb405996ba052c01f815f14822c9c01889bb06060294061804f01c237146fb9381018a007c17d89e30a323b7477f83051de500fe0188b65011226ec5bd814b003210c401f8b33027e054c1ac8e7716ba02f432b92fb16ee097424a84b3010a1b3c0e882de807f00c44dd803f1ab63ac405e403f96ee10c40188b6513761d3c02c8947120a00fc16e8e35063e2d7405e809b092a477c29385772ad100fe5bb8059128e246c49f88c7006213cc5b289bb029600644e6807d16ba02f49a7865716d200fc906826902a501f63a78e350cc602ec448888080b300c42798b6513762dec2eb8b5d0cc602ec6d6824f180500c60448b6513762dec03e808d05ba01640188de916ee29147b78b5d12ae250c2eb4059811a0b7403e8b6513762dec0a58019164e29040488b772a36016401286b30e5a255c4599159031a02045a64091811a0b7403e8b6513762dec0a58019139a3dbc4ab88b31286245c08285d720ba0a0c5ae8b69137202dc68640318e9e26ec4e688ad149e00c419787870b1631c484a408d80fa1b5c03e887700fa2d945bb842f0e9e0c7c4dd8b7b029600644e689d92a422d3401283570f8a2af41e892811d9a042482c8d0d0b4a2da203ec08913762dec0468091094604fc73b807c81230234599814b013e024412e830b137640cc9878fff284619144c8903a8123052c00c89bb16f603040a98359012202e4060c09f13762dec0a58019011204fc520815f1db6041445a89531ede05045bb409f93762dec0a5801901122d94141809f027e290408288b5116e254c48d872d0f2a173204fc283013e02e60a5801902a60d644dd8b7b2a360094359872d12ae257445988d1020a0ddc15d8a4107a210e496b92fa813f052c00c815306b20a0c4dd8b7b01232ddc7b7895712ba22cc468810506ee0aec52083d1087253d2046cb3313762dec0a58019011a0a0c04f84a313d602445bb409f9376052c044813f009e28548fb409193762dec186889711ba1cb4359951b004902360468091029600644dd8b7b1666022409f84a313d62ddc3a68867095e26ec5bd8b33013e1b9418689c916ed02464dd8b7b011a2d940a58b5d012202e406085130cae4bec5bb825d26b903064dd8b7b011204fc5ae815308622ccc0a5801900424cf406080e30a22195ca0781d109664bec5bb40b99376022405c8b7b027e128c0a58e4d04ba3ffc2b19496817304fc36582ff01da3a2a048c9bb16f60224046813f0946052c0488e511cd60974a1982fe812326ec5bd8089011a04fc25180911fce052c12e8fff2342508a048c13f0d960bfc07093e6811b2ccc4dd8b7b029629040af804f011a128c04880c3018a038c010850f1db60c1477e40918296057c52080910a6a14cc05c938904b902e668d8ebc811b052c0278a411666006404680910a62027c8dd8104813f052ca82825c8123052c0af8a411db6023e38b825c811b052c0af8a411376030c06280e101c6007c01082fb0a1e3bc2044c14b0bd202241a8825c811317a45bb814b00320234593838d16ba26ec5bd93a5011102362f48619011a04cc5bb82570cba0e345ae89bb16f62d9424a808f013635ac0e883ef16da52ac897940c811f02341c6814b267a38e45bb8b5d16ca1254099825703e21a2c4dd808f12da5124a0981611c8e364401c8e78811f2d744dd8b6d017a1494a55408d93762dec5bb82570cba10c41c68b5d1b02087c04d81d10c322d941f78b6d017a022e24a8fbb2819022630c8b64810b2ccc251945b263d01b66078b8d014a2f12028cf71161d00be0a48b1905ee00da008c02f00a201b44a58a5d0f82021400884cf0fbd00be01780511ffe4c3c56685bf011202bc006864713ea431c26e91a104b638dc0cf40899ffe2b342df930f0122022c047808929f239bc4788e9681134c3c7ff85690e964ecc566802f0122023c25489bb0a2a484c82b408580a229741ea814b146900be73b806d005d01e606f876d00e30f94042406d811203aa017c051129600bc028880307de2bba017c05101121ed4456874b0b7e0a6c9b58acd1ffe4c3c14a82a5006601b405786470d7627d401784dd02ae38dc04f406d8122022c0478e9714f239ba008c97d00f201b40a588c900e21edc26c8653002204340638ebc80232554464889900a2022c047894b1f5200440338a9f0d4e21fa038c8c910ca01c40468051129623244aa8fa90cea03da046c0d500a101c6044808d0122022c0478a35021a2ad473b8ff513c2195c0f280c71d7a343c9ba80f90f4634e469a856d06f62abc0688db906222802036c97d125201440468091029601b405c876d129601c456f406d92fa2324494895502960144036811f01fe252a08fc08d011e2b7c0868b07276e2a5c85987951f9d03fe4aa88c91f521db407b406d92fa052c0368283116219d4028894b14ba4dfc51a406d92aa24a4464805100da04347d480ff01ed043653e8a34817324a4464808d0122043405c9331023d02e649488c914de4cc4086406d80a203542128051011a024456f8f51156a01b40d5813680f305c43b68acd00f239dc017c6bb01721ed43a58ebd011a) (ReplayFast.packedGroup 6 0x50ac61c8deb02961e943e987c9206617ac6138baf18ce33141418f03195d00d63a5942b115a30e42f487b51d7a0534a928e771a1a199484387a50bd5003e01a9233001e4c3c00788ad0e55015e3a5942b115a028c33c9387065e31946e38117149d003e01a80791296003a01ac59b17ee00d401cce77026d00d63078283007200d44a5805381be01c201cc283006a17a40a58c83184a2eb466083590c32152465640358bd2052c267876d1296318461283d526fe22e44c3834880570384071825480432dc4018400f90063352006c1390f31001e00383090616353a003cd43060e3512000c001011e00342ae86670ab20084271802b07ca157433385590042138c01581bb060600d400787310072014c8fe818302fe17c402b87b108d21fb41c08a0f0376060c3339001218e00e48fe817f00ae17c404c80750606058c09783711092001c472915303be0a3414083f915f5015e3f3846880a70c0c00e81290256025c02b87b0807306ec030400f8aba199c2a685590042138c01581bb001e1e9c1da85f9141e0e240c1400f8aba199c2ac802109c60c0c015803500d2015c0dd800f0686014c1d8850102d617c4a1f8129016e0a3a007c6670aba156401084e300560c0c01a806900ae06ec007803902d650fc09481ac807336a40d6400f8aba199c2ac802109c60c0c015803500d22aec4c880cd0a02283c1c8808d0072003c81c408d9cd23a240208f6c8073199c2ae8559004214040938eeb0a2e122c3d584e300560c0c01a806900ae26440dd8099019a00ec18583071fca413449b90d91bca3bbc01b881f011a00e441580b9015204440f88260807300e42ae86670a9a156401084e300561404507839103764c54a4d93331dd61eac181803500d2015c34586a90c12048405c809b04160f8204dc55d13220c0c03480d701b2026c0f88d0707fe027c73a808d1df5027e04f843f11ae47c45508de51e11026e73c81971df63bbc0018b631dc5015e68c8d51060e356201ac33f0e6a0bec01a8e7714f100ae181905b00561cd447880691c123fca015d05b06064104530830501763fca010c02109c641d2010c1bb09c64194010802b003a0454094812b024e3eac02b8061876a17e40c240579aee0c0c3d8864520a20c1c746810b2342064c136908d03e242140a1840710b9008627190651aee06ec18191fd210a008403080572936032c09881831f563f341c883b1076a409c88892b11e1e41441c286451ffa1ec418585c71d1a0734325405789c641946bb83030be217e404d9051060e0c147468ffd0126015c4b4409b89c635dc32281ac80c3138c181860b037647f48428d772936032c09881831f563f341c883b1076a409c88892b11e1e41442ea93d8804306ec03084e30606026c2f885f90042414432284e91b7d00860108d7706060c1c1828e8d1ffa46840bb8f888137008401a81bb23fa4214a4d813103063eac7e683910762409c88892b11e1e41440b093231ef100363898001011e199c2b0855d017a026c2a6800d20f203042c8850e818300cc24581ac817b138c067409b89c635f2047c0010aba158404784e31ecd023e0008667011e138c627408f800215740478f4f060602f2047c4e3000300042a9855d1ec215647b48b25001b39dc9a54001860615742a986670182000483b81bb001a2b4c9a88184801b22ac0dd85530aba35e4333800d141e1404a1f8129255500361d79350800303042ac8553019a03642fb84df001a41ec8398483280e010425e86e9000201ec40e918b257e472c132904511e23fda006c4df0bee15642a980cd01b215340dd809b0dd21c1c380870b001a35fc847902902d601041c886f6801b15342a985590136134438585f70376526c06c8667018643cc4e88629133e06140958131001a03147eb808f070a3c5c3998fb4818b0e4437482b911122544048400d801a40c2061c54d0aa615643b1809a818315642ae85530ac215343338d8521023e7484c81bb013617dc241949b019603044e8870d243a0612060c7a70f5650e41d88710817b02f47a4873511e201a4798830b1c4502f61818307060a388c79880bb80ae025a046c197011902e618186451f7e3f347e183071dd614bc72440b791361c0a04fc303013e3a1404b806900ae1cd47fc83052091027e181830b060e3fe44789048813717dc0dd940725de35fc01984870bf902463748763015e1c7a047d49b0aa603343338acb1b0640c480194070a021ba4383833702d5023607a81f9045a4ce455040538762283a00cc05300620f540a580188113337c5de8c912996334a042c56701dd02061f78ce480fb188c0184077a7e20a7202cc6a50dd900fe0f681eb003a061a018c0770296006401f8a4100b201f4018891d11720414141808e806301640a5803f148200c42798b6520ba2da4371914516d901f60a5803f14822d9400c807d0506041445b891b20ba2da402c8755006213cc4e68d0d016e166497f854316da123ca55407d80b2052c01f8a4116ca022400c89cd10b226e47a286db016e0f440a98d0d23022da202cc08100fa1fa402c8b33085e00fc4dd89b90db6354c1f5408180fa1f9402c8b3313762dec5ae8031017a052c00c803f164e29045b289cd05064e940828b77116e0aa414b891b187e41745b488771cfa39ca03ec059166610bc4dd8b7b16ba)))) (q (q (ReplayFast.packedGroup 6 0x31a45b78043110a331a06aca39007103362298b49230e4f946e340c78072265c3ce875524ae0f1c2cb8a448163041c66a8c9916de338c62d8012801302c401c80a9019a094c21884650012031a066c0b1025e00e2064d3dd0ff902c6058844d015200e412980c9149a371a064c0390162094c07380c6816300e404980b101c6031e39593a8818710c41128d6a812710c404a809324b20882058c039086200d46e3846d0166044c16880c8805700e4218803507ba095c058802b265e19fc8fb8df108d100ae01c80b104ae0f7401a869d23ee00ac0618b491ba9030e01c80b10f3a4b7a058c039006a02c43bc844d1b3a16bc08594d5265d02c601c8257006a04bc1ee8453089a161c6ce932f016a3882054c7cb007300e433a8035015200e406180c71d7602c2063c775028d030e31180b181621a9c01c40b18296016c4a5803913ea133c0d889e4807302a402980c3016202a44a581b10072052c14180af01a1030e05880af006a003c0a580c3129606c473b81370506186475d894b0fb6016c57d87df12fa22c448a837f228a304a061c0a900a502c654784510e3202a43b58a4d1e4502a6054814b006a02c440881eb048e00e2058d52d1c361db4054844d084a00d40a585ad026e091c16582f503d619ec33f9356815300d4197844d084a2b942cf807680e3113460040678e3a1c6422695251b1100d60a580c700e2030c03383a709b202a43f887731c9600d409b40a980e202c434180c7265a252c59e80c3019a0fbc0a58803020e010c6348bb1198e02a41ea8b2f050616d45b740b18e2602ba033c0c300e21a0c06680c707de052c0588137099e0a0c033801501a9019e06180b1026e0a0c26783ef00e21a0c06680c70296035c3fb876b1006041c02180670f0a303439583d11f0a016a06bc0c7018602c409b814b0506133c1f780710d06033499680d592962cf4068c803015302a408340b187de030c0388683019a031c0a580b1265a252c401810718d2010c0098bb1198e0f5477a40b180e21d3432a80c3019a1a1405880d1073e1dcc01a40d18e9a10bc23a92bb01961cac3b980cfa0fa461c1e240cb8ff645046e340c38862052c51c80cb0bde01c434280d104a6371c11d80cd1296031c3418aff015e033c59e87df130a24ec4be88b10cae0fbc24e87fb0f4e030c33383ef02961e2c2bb8ebf0d2a041c009800d16dd03460a584311472032c038812f08a61fdc79140c38266030a067c0c7029628e402d40cb8cae3e0a038c0cb15fe39ec4a580c7019603341f7814b1006041c63480b10e861d9497383d5026e1fe421c82830f4a0ccc03840cb9cf6252c06680c707de052c05780cb1006041c5788c6909b20f5400980cf0f222ec2067c74f085e195c95d87fd0dbe114c0c8889301b5032e73d80cd0276032c06781d1015e252c06383ef0296200c0818c6917c6338c02183d50f820fd4a9940cf8cae19247c0864b0f4e170c2b787fd0a1e443c6e340cb819a052c06380cf026e091c0f480ca815331a40548042819f032c06787570ffe1fe48a087a7024a30e2065c14b1cf6252c06380af07de267c40181031762032c63440cf9d6639ec066894b018e0fbc0a581d1100633845f18ce3008634fc7aa40cd87de109422680d101ae04fc0668ab10ffe0cfc7d68038819b034406b881107de04fc73e80d5018e113421384250bde252c59e814b0d0a190c067805b23ca018c3ef8b13161e25f445880cd01b204dc79187f11c950366256854281af113421283ef07390356226842507de0352068c44d084a0fbc06880d5873a02ba068c44d256a10942f78e7d018e0fbc0a584d900b6252c59e87df12fa22c4066c803020e2dbc009946918d1031e06380cd019f0fdca9640cd818e05f43a58a4d0105032e1ea810e81070fdca8d80830f0d031e3da80cb0536031c3ed83ef23821d140628626819716fc06387b507de1f6c3138df31cfa1a0c2de80cd147a1fa406540cd9cee55cc3e88e7d1a463bac0bd84e32999032e3e887b502961b843d888491e51006602f8018818f194c051809a818b37cc2a040c390060572060c01322aa010a05ec7c30335027e04f94bb1eb102ee7678291212902e665e80250d66324c65e8fcf195d02de5ee811b17dd02a61ea8c0c813f1dc44f3409b89621d2c51787510f6a026c32985b71b6a3af449a936d1cee059204dc5e901321d443a591750136027c0be813b0775027e9878771013e22b461c409f813e17a46fc409f8f4a4a5a04dc03f21f62cb204cc0ed08a61dcca1d40679412019c5784097865e370c9c3408f8c1e2b0468680dd158234341818cbd007e31f4151808f119a254c04b80250ed651ea04bccbd012e10e40a58c1906b22b0468686b30a561d5ca3d409793122a3c3ab91b70049023e0a58c1906b22b0468680e1132a5254a99843904d62a04149403f8fa21094408844d1cfa04fc4c581eb273a00fa008c0111b790236008819880f3004441f40758022471a038c1071c52010a034c3f70061018609e8578806b1d34762400f9376003c01a8061226e336c0a58c270e9e2f84143874d192e337c0148caf092a4c7c0349361198a04e430a803080d34cac9a74061801e44dc3c38aeb0f1a167c39540579d7600c201ac0350cf225fc02b4035806a01840bc813a80c322b403086c525f501864568d0d0e96) (q (ReplayFast.packedGroup 6 0x15e0dd8cff00ae06d4ab84007800e345468883051a2501ce07e80f31a2901b637c802480b31f9c2bf40578f72017c3da87b300b600c202ac25701a5011e023800900aa2ef402b8009029621fc1fb952d19220d6430a8cd30a920a0c2da4057829621fc004805508662ef467580470062017c006823d10a206840d38057050e0a141448bef13b231dc1ab81fb02d23c7c07984930119015e33b84951cee329202ac0131ead011e00491371979010e1b682f6800b001407240218e9e10dc9f189e8802700843a1876526f2004a01ac91f11760d5c1d1816d074a1bec2f64021806a1f243e980090f9e0094021803300260fbc3e891d50f7639dc0078055004233bc6398ccf124a0d5ca32918312564fcc1c34021802601543e487d300120fbc0218e770b3600d43e891d50042052c02b807306ca312c2e78047010d015e3e78e770f9200240128033271e244c95b83ef001e166c3e980090fa21f240a587570fe2188c9978031074202b202ac59b0f3a10bc9d487f300b211a201ac7c90fa600243e78025008600cc3e8801307de4754010814b0f761ea45fd8c33184e21fc2cd8e77008e0d440a58c0f09f62f140368e13011600d46024047a65e095c3fa812e808717a40094021802617a400983ef02961f243e987cf0fa21eec004802523aa30646548c5119721abc1ab896f11c2210445e892f12a6010c0108cbd18320d5c657842f16e211140188c930172017c0a88dc92165010e3e487cf0012009400983ef195e1f4c62887d11952052c60c8cb90d5e0e8c4578bd9289e017c03e402182961f243e8801307de002460c87d318a232bc65c87cf004a1abc65483a3115e1e749fc8ba709f20082009c009002500ae51c8030802739dc01587c90fa6004c62887c90fa6312c0218c730fa231743e780250f4a4a5c3a8848f18ee440c3598913017a277c62040438fa21f243e98c5d0f9e009436686af092a4d3c48c8913128a02f436c8c4105061b6c03940138f921f440218ccd00261f3c01287a5008e339494b8751091e33ac3598054808f1f2402187d1199a004c01583570f9e009435786072885010e3e4802b0086011c3e987cf0fa2015c5d38a390c4d015e240805680bb002c8fb40558b4a00ac1ab87bb1c55010e3e48047005651ac021405180164fa2023c02b0f921f443d28ca9008e1f243e787d306ae3aec01880192889011e64a848f092a4a5c667404380621f4c3e78eba806b074440940338d5e1acc677402b8f92052c60c87d118421f4c5fd87cf004a1eec3d28033005630cc3a58751252e21fc24786b328820d6c4f78c048057052c3e480330fa21f3c3e987bb006a00ac70d8c048057052c3dd87c90fa21f3c3e98033006a00943578c19184216945fd810706b62564715892b0056559201ac0250d5e306461085a517f600d4602835b1c5600e673b9564806b04fc73b8dfb00da3aec02740338f92052c524874f1ebd00ae3a687d10f92052c61087a50eca117439c8d4d184d007663b8cd30866264a005c44d001610946db400b889a5494212800b07de095c12f801d27ae1fec4c5805c803b002c12b913700120fbc4dd844d0eda4bcc12f8031084a052c3d4881309ae07ac00e8033017e144c30c8a41009e00ac03b951f15ca12ec4e28c0f18963254a358c92805700240a5852d00da011ca3580f1189602945cd400b805644dc3058009001500ae2269525137600ac01f941f1bd20144197402ba26e189a005c0290c4d00260048acd1cee00242f480350012002c3a5809902fa04ec76c400b80161134a9293d70ff600ac01c813f056247dc129805c807300242df802b001611343fd93d72a4a1ed421280350296048c409881122020dbc3a28ebd0cca374c0ec402b801611340649525084a00d4966898b01de097c8fb400b801217a400487510fa61eec004814b015e200c05381070016010c015816f181900ae004874b0fb6017c04180548017002404d8803002600d404c874b0fa202bc3dd87a92a5a2cb41e891750fbe123c2e54009805602a401c8431006a052c004800b027e02c4a0d894b1006041c66a8c690086004c4628b6e8163052c00480b1001600d4054894b005600e409f896b015e1edc0a7805b016602d44018cd519c632645f184fb1956415a05ac14b1752144a059c00b015e00ac054894b006a052c3dd87d10f9e200c3ef810719aa31a46718cc719c223644bd40b1806a00e4218802b0012002c09f8663012602a409d80990b121cac00b87e30f11024e2188253221e02d477b887c801700e4049866308624a343ce8747218600ac01a80b1089a54940978253001502c601c80930cc610c4946879d0e8e430c004802b015200d409d800b04a602d4061400b8016012428287d681270024049814b005602a44a58039006a200c0838cd518d2053451c81d700862dbc3db88c50025024e01580a9129600e4218814b0f3a1f4406a805b1006041c5b78cc7029a087433080c0801326ec004802b0152252c01c80350296031c06a80d101ae02c42298b490126094c6e384f71bdd024e5a48453012603bc05980c30fd2033450040b182962b943fe86670d12182c40180b081af00ac6f4803881a300ac01c8de9007202a401580d50296016c05787bb0fbe25ec45d87d10012252c01a80d105060ad406b843915ca288457340d79006) (ReplayFast.packedGroup 6 0x75401386670cfa00ba013c14b18660d643918003001e39ec75991d718e6009421c87c50d664854465802712b1000e4ca87d10296000c2de86831cfa37cc759804b248e00048d3402f99ca18a40a58c33005e11340318e77151e00fc3b68925004a333c639803322d100be0a58c330c5202646778b0d191a0d64017874d000a2ee40ea8041004a00cc01b8ccf1a1a45043ab926717d610bc06740378b5600dc88a4041829630cc1ac8b0d151e1f3c3b584390196063c4ca8cce805f18a404c8b0d005e05cc012402f829630cc64683590c5200cc0178ccf18aa16ac01bc7c3224d00be0198629124a052c6198c8d06b233bc0178757265a31cc3e28027101100be6508ec3004f169c3058cb88007009c0028002804f10c40a58041000628e402a4003807610c432b8b0d004e32340f2813f06f6010c0018251028a16a401b40038862339432b8031161a000c2db8065191a06540f2813f02aa503c1bd802e80cb0014013405580aa30cc63980310c3232e4a35860f199d015602a84310cba00f4020800c804f00341ff8431007a198432b801300d90036006865d07de095c8fb8c8d0b5e009c2d086ab199d009e218800d00ca0fbc49282570d1633bc5f581f107fe0b942d780e101c60bf4236851107a23f040358027100a21e2006c029001901ae3f4814b186610c403581d1043e0f0c0998a21087228da035c14b18660d647d788cb117e1f2c63988db025d003667284310006506c5bb40039cee000a002c6630862005a001c68b031232e40a58c33004604e40018005191a290c8aa800f199e55cc3b280c4800732e40c4814b004630cc5f5800d10a204e46508bb902be029411e80a10006068463991ff0d6a059c1f2809c800b001409f4063961a11340038de926922ee40358063012d001e2268429000e002c234406b83e201ac65c8425029638340c5952d186631cc66783d118ad01ae212824d0016174a01dc42f0e9e01aa002c00517d60c0c0a68743007500060008ba880e7000414d40178002005a036c00103ad01ae00091de80cb0004a00405b8002073a02cc0011c2d015e00086ec8097000419a404180020eca01ec001043900ee00094a0807300049e0402d80021fba015c7c71061008e02d805f0061007e6198c7319ca333c2408bb88023017c015400781d2000600087e32579000600f801100021f9499087e30f1a167c73b87a300221f9c20e8001000e1ed43d987b9001211e4774847505ae13dc15340018f3a00043f387e32ad2166ca9a801f0ff61dcc70a8468803f00043f187f70f0d004600080110c86025400f859f0b360264042401f8022007c4ce80010c8602543f18b2502b250d425a9340803f1f9c3f1802d0046007c18f402d80020044321856d08c2166c5928e7e80470004008864309e6199c3d987b70f721854004800f00462f64022862e80471edc00884f30002199c0e88643001e1ecc30a800900621ed43dc808f25fa18bc09c803918650046008801f812a00043f1878d0f0e167c19f8084802300443cf879d000e1c543d987e30e7e007c6828cf9005a342a00fc01f09d255a200fd56900021f9c3d180110f3e1e7400387150fc61cfc03687f70836008c04a87b30b3e0214192801f1ab2357c6a4802d8df202aa011c03d008200ec6908f271a2d007e07e8442800f1edcab485910f6a1e7c3ce87e70f661f8c3dc8023001200b466585072106009400f826f13460c6c7e5800717962f645ea8beb178a0d5c24a80b6805b008cab4859b0b3e00043cf879d0d061c3c283802d06823a1a011d5690582164400087e50f461f9c3d987b70fc61ee400489bb00463b6430a8683291e11d49e582a680471f94000859b0b3e1f8c3ce87a1013d004627195688003016402b95690f661edc3f1859f09c613a43c380011aba35cc6c380fd1bca008c412919f00224c2c41a81cb1a8239c403e8d6c8023357403592551ad900063f1878709d2138c2c8859b0b3e0f443d987b7009620d42ef930b02ce01ac0008d571ab2355402084710aba08e426288eb11e64624413807b01f601cc69d8f351b9613240f882051a9e347c69b84030232076a000c0010aba00446b3807f25523792008c55d01fa08e41958010800303f40328d6f1ad2379411c832b23e2305c000807480971f8c3c384e909c606240dd81c7039601dc02584db004620948cf894f012201e469e8e711ad201f61a28e8680f3136c412919f23e2207407e80650aba0ca41e48d291a4e08b47388a9d1a5e0eb4695404b8fca1f9c3f18d7b1aea34cc02582ae80ef355c6ac8d2d1a3e012e2ae85e7009501b63f1878680d70ebca9e826c80b355a402c9571036a166cab881110fce1f943db87e30f7209849e5807880b355a403595690fc601b43c380591b0d01b603695690fc61e1c02c8d3280db55a403685e70fc6138c3c38d7b00b3008c02c406daad2015c3f1806d031201dc06f956f00f301643c3407789c613a46b18a991ac101b63d987b71069015e684805719ea08dcab487b30f6e01b441a818909c613a46828d030bce157403f88ef21be523467981c1038e55c2036c0572ad201ae271930a80af342467e95690f661edc3f18057106a177c2fb8d0500d615742cf858b09d21e1c6858d03004601fc13688f31a020cac11c8079020233dc6e18eaf00920d0c057806d19f1))) (q (q (ReplayFast.packedGroup 5 0x2400b8b1d1ca50006004814b10fe0d641ff8011000e33ac00b8bbd163a017c09a89fb06f2003c45b886b278607447298009000e33ac0088bbd029621fc63b848119a61f44ab98683248e46742b780010a1d001e004814b10fe00445de83ef001e002c006803100be04d41bf88af225a001c3048cd30b56007c648808903aa199c8f48e7b087231dc33987c7006a009200fc009002e001c32c80a317de00340188011177a052c43f84250eda20441b58c7703a24efc65240078012052c43f8011177a0034018805f001604d41bf88b7123632f400381d319224bcc669400d8012052c43f8b1d10f631dc1ab861b0012002c1f7800f029621fc0088bbd00c232f2005c00900222ef41f7800f029621fc005801f192207543088cd30c3632f4219801320ba244c89688c714ce003200fcc530017002400b8031003e3244212844d06d6002c8f2401f8012052c43f8011177a04d402f83ef001e005c0ea9217000e22bc45b8659118e21ac0518faf069e07fa00bc00900222ef40a5887f000600841438bef085e007c5b883ef002e00c4011800f192204d40ea8a6520aa2812010c009163a00a4004802107de003c0088bbd002e32440ea814b10fe2c7443d8c7706ae000c0188023026a13e488d800723d2482c53288af01ea182421e912d1176334c044802b0b5619bcaa882be802f002458e887b18ee0fbc007800300222ef40a5887f084a11349798cd30b5600bc01884f9115e554400b402f87ee01ba014cdd70e49009e38c81728043002400880030036011a00fc009029621fc0088bbd0006011c6758b1d085e182c4ec8cd318ee0d5c2408031256a362c21c8453089a03bc648801f0812233c4978a5709b2003a00fc1d103aa36340074017804a019c02d400780120fbc007814b10fe00445de800719790046004801b197a28e400480050022052c43f801719220d640188ec71186003c0628cd28037002401440118012004200bcde90cba00e496c400d80120fc43fe86eb19a5001e009811c800726ec0018007086200343318016800733bc00180070296006c454876b094e163400f803080372ee400a8cef0006333c0a58b0d004a1acc010801b16ee375c75d4021829630cc1fb83e5006231cc24084f9010222bc1d1800e802b39dc02e4007885e015c00a844d000e37a48fb8a23001633bc32a93b70006004c6fc401593760054639814b1866015c6778003199e54840108cb928d63aec5bb4021999e194c32c800f19ca19a401740038e462c343e889951a1a03840018033191a009c049800d0042461c06d40339a1a0384979941f007e47dc3a78e14804f2ee43918003001e) (ReplayFast.packedGroup 4 0x52c013801f0032000c016802f00860d640a587250089010e24a8e7700850116017804526f900661ac802f0022009c01286b302961d2c9878fff01061d5c0188019008a51a48aa945126fa22d4006800f091e254c20080730dce1c9c02194f90a3a013a01ec35906ae007200bc35700060a1c00080232276125400d801680771fe43fe87571c65009e547956b004d00b675d8022801300240008573005a0bc433c8346805b15cc2178009000200f433c874f009204b430693a90e7a1b1c01d86630c71002673b93870e460cbc21786790e9e162c2cf8dc72692002457980bb05de01c2004c42f005a08546e59506800700240014031801200c202ac00901e101160048044809f0024027402580120092028c00928c5012e0048c20808f0024625404380122f52020c009181d00fe0048c94807300245bf40378012301201ac00917f500ce0048c18805f00245ec402980122fa2010c00918f1007e0048bce803b00246204017801231f2008c009179500360048bdc801700245e2400780122e32000c009029621fc0088007000232440058cbd2a5a0f44006803f00b20072006cacd002d002e00b8acd001200046488017084a2c1402880070c16334c6758011177a052c43f805918ee120403440018012002c0008031002e2c743a580828017)) (q (ReplayFast.packedGroup 3 0x16943b78921221a3aec0184005804e00943e286b30296169c7098edf09f6001c00280408007002409d8027004a1acc391814b0bf6006401e80030052004466b8e771d7600c4305800d02b6120400780390b6e194c21880550266099c47f878b28221fdc24e4003804e3aec00480190136000c143803d0e46052c01380250062008ca2c8377227622d4457889d12a622ec73b801705ca00747028ea7153e1f4428e86f3007e00ac0234019801204ec391814b00260064392803100be00b4001801d1cee005a00ec287241222d44578953118e007a00bc01d002e0082016cfff115a343441a401f86b2013200cc0090276) (ReplayFast.packedGroup 1 0x2a014c89b800313760002001c14b004e009439186b30012000c01a8037001601443e2835b0036004c019803b0cce001400786830096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42845 : (runProg 6 (evenMask 217) (s42845,get4 s42845 0) p42845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3263 u125 125) 127),Z7554,(R u1 Z4 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z4216,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1459,Z5335,Z1459,Z1459⟩,⟨Z2232,Z6888,Z2232,Z2232⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3500,Z7762,(R u100 (R u84 Z183 84) 100)⟩,⟨Z859,Z4403,Z859,Z859⟩,⟨(R u65 Z1695 65),Z5557,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z6996,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z342 7),Z3674,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1075,Z4667,Z1075,Z1075⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨Z2651,Z7130,Z2651,Z2651⟩⟩,⟨⟨(R Z541 u79 79),Z3861,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1315,Z4937,Z1315,Z1315⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6666 u116 116),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u127 Z2869 127),Z7300,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3353,Z7596,(R u65 Z23 65)⟩,⟨Z702,Z4271,Z702,Z702⟩,⟨(R Z1498 u125 125),Z5388,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6907,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩⟩,⟨⟨Z263,Z3534,Z7836,Z263⟩,⟨(R u84 Z904 84),Z4540,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1739 100),Z5741,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2489,Z7040,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z418 65),Z3718,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1127,Z4736,Z1127,Z1127⟩,⟨(R (R Z1945 u46 46) u54 54),Z6138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7178,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R Z569 u44 44),Z3988,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨(R u120 Z2076 120),Z6742,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2952 121),Z7356,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3408,Z7645,(R u1 Z39 1)⟩,⟨Z776,Z4300,Z776,Z776⟩,⟨(R (R Z1576 u32 32) u63 63),Z5429,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2334,Z6934,Z2334,Z2334⟩⟩,⟨⟨Z296,Z3583,Z296,Z296⟩,⟨(R u84 Z948 84),Z4584,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,Z5790,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z7070,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z462,Z3776,Z462,Z462⟩,⟨(R u71 Z1172 71),Z4802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1971,Z6338,Z1971,Z1971⟩,⟨(R Z2771 u125 125),Z7224,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u108 Z585 108),Z4027,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1386,Z5201,Z1386,Z1386⟩,⟨(R u121 Z2125 121),Z6787,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z87,Z3447,(R Z7699 u88 88),Z87⟩,⟨(R Z806 u79 79),Z4352,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u96 Z1638 96),Z5482,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2393 126),(R Z6971 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3627,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1028,Z4628,Z1028,Z1028⟩,⟨(R u100 Z1848 100),Z5838,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2607 u116 116),Z7097,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z490,Z3821,Z490,Z490⟩,⟨(R u121 Z1268 121),Z4862,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z6538,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u63 63),Z7273,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,⟨(R u84 Z1422 84),Z5290,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2200,Z6826,Z2200,Z2200⟩,⟨(R (R Z3119 u116 116) u128 128),Z7502,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3318,Z7571,(R u1 Z10 1)⟩,⟨Z683,Z4228,Z683,Z683⟩,⟨(R (R Z1470 u30 30) u61 61),Z5366,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2269 108),Z6892,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z194,Z3506,Z7784,Z194⟩,⟨Z884,Z4414,Z884,Z884⟩,⟨(R u65 Z1703 65),Z5567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u79 79),Z7009,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 Z362 71),Z3690,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,Z4686,Z1082,Z1082⟩,⟨Z1905,Z6018,Z1905,Z1905⟩,⟨Z2657,Z7145,Z2657,Z2657⟩⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,⟨Z1337,Z4945,Z1337,Z1337⟩,⟨(R u120 Z2059 120),Z6713,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z7314,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z7618,(R u65 Z27 65)⟩,⟨(R u7 Z710 7),Z4279,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z5397,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6917,Z2295,Z2295⟩⟩,⟨⟨Z269,Z3548,Z269,Z269⟩,⟨Z909,Z4555,Z909,Z909⟩,⟨Z1744,Z5759,Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z7047,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z427 65),Z3735,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),Z4768,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),Z7192,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z573,Z3995,Z573,Z573⟩,⟨Z1369,Z5021,Z1369,Z1369⟩,⟨(R u57 Z2091 57),Z6754,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z7371,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,Z7653,(R u1 Z43 1)⟩,⟨(R Z782 u32 32),Z4308,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1580 96),Z5460,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2344 u125 125),Z6939,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3591,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,Z4596,Z969,Z969⟩,⟨(R Z1789 u36 36),Z5797,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2551 121),Z7075,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z473,Z3783,Z473,Z473⟩,⟨(R (R Z1203 u20 20) u32 32),Z4808,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1975,(R Z6406 u88 88),Z1975,Z1975⟩,⟨(R u126 Z2807 126),Z7231,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4042,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨Z2136,Z6806,Z2136,Z2136⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7455,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3455,(R Z7720 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5488,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2402,Z6975,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z328 71),Z3642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,Z4643,Z1046,Z1046⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5845,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2613,Z7108,Z2613,Z2613⟩⟩,⟨⟨Z496,Z3825,Z496,Z496⟩,⟨(R u121 Z1276 121),Z4874,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),Z6574,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2855 120),Z7278,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z646 u79 79),Z4108,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u96 Z1427 96),Z5296,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2210 u44 44),Z6842,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3207 126),(R Z7510 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R Z7582 u88 88),(R u1 Z15 1)⟩,⟨Z691,Z4246,Z691,Z691⟩,⟨Z1476,Z5375,Z1476,Z1476⟩,⟨(R u108 Z2275 108),Z6896,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3522,Z7818,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),Z4520,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1717,Z5582,Z1717,Z1717⟩,⟨(R u64 Z2464 64),Z7021,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3696,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨Z1921,Z6046,Z1921,Z1921⟩,⟨(R Z2661 u116 116),Z7158,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z551,Z3892,Z551,Z551⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6723,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u57 Z2940 57),(R Z7332 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7625 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z719 7),Z4287,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5404,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6921 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z286,Z3564,Z286,Z286⟩,⟨Z932,Z4563,Z932,Z932⟩,⟨(R u100 Z1752 100),Z5768,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z436,Z3741,Z436,Z436⟩,⟨(R u7 Z1143 7),Z4780,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6210,Z1957,Z1957⟩,⟨Z2757,Z7208,Z2757,Z2757⟩⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,⟨Z1375,Z5036,Z1375,Z1375⟩,⟨(R u57 Z2100 57),Z6763,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7386 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,Z7667,(R u65 Z63 65)⟩,⟨(R u96 Z796 96),Z4331,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5471,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u126 Z2377 126),Z6953,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3596,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),Z4613,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1794 100),Z5809,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z7081,Z2576,Z2576⟩⟩,⟨⟨Z482,Z3800,Z482,Z482⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z4820,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1984 7),Z6466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R Z7242 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6812,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7476,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R Z7739 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4384,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z6981,Z2423,Z2423⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨Z1053,Z4652,Z1053,Z1053⟩,⟨(R (R u100 Z1867 100) u116 116),Z5864,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2619,Z7112,Z2619,Z2619⟩⟩,⟨⟨Z514,Z3837,Z514,Z514⟩,⟨Z1282,Z4884,Z1282,Z1282⟩,⟨(R u71 Z2021 71),Z6606,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7285 u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z652,Z4191,Z652,Z652⟩,⟨(R u96 Z1433 96),Z5316,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u108 Z2219 108),Z6863,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3254 127),(R (R Z7520 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,Z7591,(R u65 Z19 65)⟩,⟨Z696,Z4255,Z696,Z696⟩,⟨Z1490,Z5380,Z1490,Z1490⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6901,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3528,Z7826,(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,Z4532,Z899,Z899⟩,⟨(R Z1734 u36 36),Z5732,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2482,Z7026,Z2482,Z2482⟩⟩,⟨⟨(R u1 Z392 1),Z3712,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1123 u88 88),Z4714,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨Z2665,Z7173,Z2665,Z2665⟩⟩,⟨⟨Z558,Z3975,Z558,Z558⟩,⟨Z1349,Z4962,Z1349,Z1349⟩,⟨(R u120 Z2072 120),Z6732,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R Z7636 u88 88),Z35⟩,⟨(R u7 Z725 7),Z4295,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨Z2323,Z6926,Z2323,Z2323⟩⟩,⟨⟨Z290,Z3570,Z290,Z290⟩,⟨(R Z942 u20 20),Z4575,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z7063,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z456,Z3757,Z456,Z456⟩,⟨(R u7 Z1149 7),Z4792,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1965,Z6270,Z1965,Z1965⟩,⟨(R Z2766 u125 125),Z7217,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u108 Z581 108),Z4020,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1379,Z5045,Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z6771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7413,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,Z7677,(R u65 Z68 65)⟩,⟨(R u96 Z801 96),Z4343,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u127 Z1594 127),Z5476,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2386 126),Z6964,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3610,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z4622,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1808,Z5821,Z1808,Z1808⟩,⟨(R (R Z2585 u54 54) u58 58),Z7087,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z486,Z3806,Z486,Z486⟩,⟨(R u57 Z1242 57),Z4853,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1992 7),(R Z6506 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2846 u56 56) u63 63),(R Z7263 u116 116),(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,⟨Z1410,Z5275,Z1410,Z1410⟩,⟨(R u108 Z2175 108),(R Z6818 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3060 121),Z7489,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3475,Z7753,(R Z163 u36 36)⟩,⟨(R u65 Z851 65),Z4394,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z5540,Z1680,Z1680⟩,⟨Z2428,(R (R Z6990 u88 88) u116 116),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z338 7),Z3665,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1070,Z4658,Z1070,Z1070⟩,⟨Z1876,Z5978,Z1876,Z1876⟩,⟨Z2623,(R Z7120 u88 88),Z2623,Z2623⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨(R (R Z1311 u30 30) u58 58),Z4896,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6634,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z2864,Z7294,Z2864,Z2864⟩⟩,⟨⟨Z663,Z4200,Z663,Z663⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5323,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 Z2225 108),Z6884,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7532,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u62 Z3276 62) 64),(R Z7559 u116 116),(R u1 Z5 1)⟩,⟨Z679,Z4220,Z679,Z679⟩,⟨Z1461,Z5336,Z1461,Z1461⟩,⟨Z2233,Z6889,Z2233,Z2233⟩⟩,⟨⟨(R u84 Z184 84),Z3501,Z7770,(R u84 Z184 84)⟩,⟨Z864,Z4404,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),(R Z6999 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3675,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,Z4668,Z1076,Z1076⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨Z2652,Z7131,Z2652,Z2652⟩⟩,⟨⟨Z543,Z3862,Z543,Z543⟩,⟨Z1322,Z4941,Z1322,Z1322⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6682 u116 116),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u120 Z2907 120),Z7301,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3355,Z7599,(R u65 Z24 65)⟩,⟨Z703,Z4272,Z703,Z703⟩,⟨(R Z1499 u125 125),Z5390,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6910,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩⟩,⟨⟨Z266,Z3545,(R Z7840 u116 116),Z266⟩,⟨(R u84 Z905 84),Z4546,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1740 100),Z5745,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2491 108),Z7041,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u65 Z421 65),Z3719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1128 u88 88),Z4745,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6146,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2719,Z7182,Z2719,Z2719⟩⟩,⟨⟨(R Z570 u44 44),Z3990,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7357,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7646,(R u1 Z40 1)⟩,⟨(R Z779 u32 32),Z4305,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5454,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2336,Z6936,Z2336,Z2336⟩⟩,⟨⟨Z297,Z3585,Z297,Z297⟩,⟨(R u84 Z950 84),Z4591,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,Z5791,Z1782,Z1782⟩,⟨(R u121 Z2547 121),(R Z7071 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z464,Z3778,Z464,Z464⟩,⟨(R u71 Z1174 71),Z4803,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1972,Z6354,Z1972,Z1972⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7225 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z586,Z4028,Z586,Z586⟩,⟨Z1387,Z5203,Z1387,Z1387⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7437 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7706 u88 88),Z88⟩,⟨Z811,Z4354,Z811,Z811⟩,⟨(R u96 Z1644 96),Z5483,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u126 Z2394 126),Z6972,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3633,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1030,Z4631,Z1030,Z1030⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5839,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2608 u116 116),Z7100,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z491,Z3822,Z491,Z491⟩,⟨(R u121 Z1270 121),Z4864,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2007 71),Z6542,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2852 120),Z7275,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z632,Z4100,Z632,Z632⟩,⟨Z1423,Z5292,Z1423,Z1423⟩,⟨Z2204,Z6828,Z2204,Z2204⟩,⟨(R u126 Z3204 126),Z7503,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7572,(R u1 Z12 1)⟩,⟨Z684,Z4235,Z684,Z684⟩,⟨(R (R Z1471 u30 30) u61 61),Z5368,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6893,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3517,(R Z7785 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),Z4415,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7010,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z364 71),Z3691,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z4687,Z1088,Z1088⟩,⟨Z1914,(R Z6022 u116 116),Z1914,Z1914⟩,⟨Z2658,Z7146,Z2658,Z2658⟩⟩,⟨⟨Z547,Z3868,Z547,Z547⟩,⟨Z1338,Z4946,Z1338,Z1338⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6715,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z7320,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7620,(R u65 Z28 65)⟩,⟨(R u7 Z713 7),Z4283,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1536 126),Z5398,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6918,Z2310,Z2310⟩⟩,⟨⟨Z270,Z3550,Z270,Z270⟩,⟨Z910,Z4559,Z910,Z910⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R Z2504 u128 128),Z7053,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3737,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),Z4769,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1952,Z6186,Z1952,Z1952⟩,⟨(R (R Z2743 u54 54) u61 61),Z7196,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z574,Z3996,Z574,Z574⟩,⟨Z1370,Z5027,Z1370,Z1370⟩,⟨(R u57 Z2095 57),Z6757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7377,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z7654,(R u1 Z44 1)⟩,⟨(R Z783 u32 32),Z4315,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1581 96),Z5462,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2345 u125 125),Z6940,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3593,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z998 84),Z4603,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1790 u36 36),Z5798,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2556,Z7076,Z2556,Z2556⟩⟩,⟨⟨Z476,Z3789,Z476,Z476⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z4809,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7232,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4043,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1391,Z5220,Z1391,Z1391⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6807 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7462,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3456,(R (R Z7721 u88 88) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z825 1),Z4364,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5489,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2403,Z6976,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z329 71),Z3644,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1047,Z4644,Z1047,Z1047⟩,⟨(R u100 Z1857 100),Z5848,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2616,Z7109,Z2616,Z2616⟩⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,⟨(R u121 Z1277 121),Z4876,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),Z6578,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7280,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z647 u79 79),Z4114,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1428 84),Z5301,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2212 u44 44),Z6850,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3208 126),Z7511,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,Z7588,(R u1 Z16 1)⟩,⟨Z692,Z4247,Z692,Z692⟩,⟨Z1484,Z5376,Z1484,Z1484⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6898,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3524,Z7820,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),Z4524,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,Z5715,Z1720,Z1720⟩,⟨(R u64 Z2474 64),Z7022,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z386 u88 88),Z3707,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1112,Z4702,Z1112,Z1112⟩,⟨Z1922,Z6054,Z1922,Z1922⟩,⟨(R Z2662 u116 116),Z7160,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z552,Z3947,Z552,Z552⟩,⟨Z1343,Z4956,Z1343,Z1343⟩,⟨(R u100 Z2069 100),Z6724,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2941 57),Z7333,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7633 u88 88),(R u65 Z32 65)⟩,⟨(R u7 Z720 7),Z4288,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5406,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6922,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3566,Z287,Z287⟩,⟨(R Z938 u20 20),Z4564,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1753 100),Z5769,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),(R Z7057 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z440,Z3753,Z440,Z440⟩,⟨(R u7 Z1145 7),Z4782,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,(R Z6226 u116 116),Z1959,Z1959⟩,⟨Z2758,Z7209,Z2758,Z2758⟩⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,⟨Z1376,Z5037,Z1376,Z1376⟩,⟨(R u57 Z2102 57),Z6766,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7387,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7673,(R u65 Z64 65)⟩,⟨(R u96 Z798 96),Z4339,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5473,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u126 Z2380 126),(R Z6957 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3606,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4614,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u100 Z1796 100),Z5812,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7083,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z483,Z3801,Z483,Z483⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z4824,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1986 7),Z6470,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z7251,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,⟨Z1397,Z5263,Z1397,Z1397⟩,⟨(R u108 Z2164 108),Z6813,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7477 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3471,Z7743,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4388,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u63 63),(R Z6983 u88 88),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z3651,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1058,Z4654,Z1058,Z1058⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨Z2620,Z7113,Z2620,Z2620⟩⟩,⟨⟨Z515,Z3839,Z515,Z515⟩,⟨Z1288,Z4885,Z1288,Z1288⟩,⟨(R u71 Z2022 71),Z6618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7290 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z653,Z4192,Z653,Z653⟩,⟨(R u84 Z1434 84),Z5320,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2220 108),Z6869,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3255 127),Z7524,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7592,(R u65 Z20 65)⟩,⟨Z699,Z4256,Z699,Z699⟩,⟨(R Z1495 u125 125),Z5382,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2281 108),Z6903,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z247,Z3530,Z7831,Z247⟩,⟨(R u84 Z901 84),Z4535,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1735 u36 36),Z5733,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2484,(R Z7036 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u1 Z398 1),Z3713,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1124 u88 88),Z4715,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨Z2668,Z7174,Z2668,Z2668⟩⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,⟨Z1350,Z4964,Z1350,Z1350⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6733,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7341 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R Z7637 u88 88),(R u1 Z36 1)⟩,⟨Z758,Z4296,Z758,Z758⟩,⟨Z1564,Z5420,Z1564,Z1564⟩,⟨Z2325,Z6929,Z2325,Z2325⟩⟩,⟨⟨Z293,Z3572,Z293,Z293⟩,⟨Z943,Z4576,Z943,Z943⟩,⟨Z1763,Z5781,Z1763,Z1763⟩,⟨(R u121 Z2538 121),Z7067,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z457,Z3762,Z457,Z457⟩,⟨(R u71 Z1167 71),Z4793,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,(R Z6306 u88 88),Z1966,Z1966⟩,⟨(R Z2767 u125 125),Z7218,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u108 Z582 108),Z4022,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7417,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,(R Z7690 u88 88),(R u65 Z69 65)⟩,⟨Z802,Z4344,Z802,Z802⟩,⟨(R u127 Z1597 127),Z5477,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2388 126),Z6965,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3611,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z4623,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z7089,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z487,Z3808,Z487,Z487⟩,⟨(R u57 Z1248 57),Z4854,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),(R Z6510 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u56 56),Z7265,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z620,Z4088,Z620,Z620⟩,⟨(R (R Z1415 u20 20) u32 32),Z5278,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 Z2177 108),Z6820,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z7491,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3489,Z7754,(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z853 65),Z4396,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z5544,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2430 127),Z6993,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1072,Z4659,Z1072,Z1072⟩,⟨Z1879,Z5982,Z1879,Z1879⟩,⟨Z2629,(R Z7121 u88 88),Z2629,Z2629⟩⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,⟨(R Z1312 u58 58),Z4899,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2052 u36 36),(R Z6646 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2865 127),Z7295,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4210,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1439 96),Z5325,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7533,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R Z7567 u88 88),(R u1 Z6 1)⟩,⟨Z680,Z4224,Z680,Z680⟩,⟨Z1464,Z5338,Z1464,Z1464⟩,⟨Z2235,(R Z6890 u88 88),Z2235,Z2235⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3503,Z7776,(R u100 (R u84 Z186 84) 100)⟩,⟨Z873,Z4407,Z873,Z873⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2441 127),Z7002,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3677,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,Z4675,Z1077,Z1077⟩,⟨Z1900,Z6002,Z1900,Z1900⟩,⟨Z2655,Z7132,Z2655,Z2655⟩⟩,⟨⟨(R Z544 u79 79),Z3863,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1328,Z4942,Z1328,Z1328⟩,⟨(R u100 Z2057 100),Z6686,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7308,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,Z7606,(R u65 Z25 65)⟩,⟨Z704,Z4275,Z704,Z704⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5391,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6911,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩⟩,⟨⟨Z267,Z3546,(R Z7842 u116 116),Z267⟩,⟨(R u84 Z906 84),Z4547,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1741 100),Z5748,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u108 Z2493 108),Z7043,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z422 65),Z3722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z4747,Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6162 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z7189,Z2735,Z2735⟩⟩,⟨⟨(R Z571 u44 44),Z3991,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1365,Z5017,Z1365,Z1365⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7360 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7647,(R u1 Z41 1)⟩,⟨Z780,Z4306,Z780,Z780⟩,⟨(R (R Z1578 u32 32) u63 63),Z5457,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2339,Z6937,Z2339,Z2339⟩⟩,⟨⟨Z298,Z3586,Z298,Z298⟩,⟨(R u84 Z952 84),Z4594,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1787 u36 36),Z5794,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),Z7072,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z467,Z3780,Z467,Z467⟩,⟨(R u71 Z1175 71),Z4806,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1973,(R Z6358 u88 88),Z1973,Z1973⟩,⟨(R u126 Z2803 126),(R Z7227 u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4032,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1388,Z5206,Z1388,Z1388⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7438 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3452,(R Z7712 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4356,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5484,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2396,Z6973,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z325 71),Z3635,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1032,Z4636,Z1032,Z1032⟩,⟨(R u100 Z1851 100),Z5841,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2611,Z7101,Z2611,Z2611⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨(R u121 Z1271 121),Z4866,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2010 71),Z6546,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7276 u116 116),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z635,Z4103,Z635,Z635⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5293,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2206,(R Z6833 u88 88),Z2206,Z2206⟩,⟨(R u126 Z3205 126),Z7505,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3321,(R Z7578 u88 88),(R u1 Z13 1)⟩,⟨Z686,Z4239,Z686,Z686⟩,⟨(R (R Z1472 u30 30) u61 61),Z5369,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2272 108),Z6894,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3519,Z7797,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),Z4416,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨(R u64 Z2462 64),Z7016,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3692,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4688,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨Z2659,Z7147,Z2659,Z2659⟩⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,⟨Z1339,Z4950,Z1339,Z1339⟩,⟨(R u120 Z2064 120),Z6718,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z7322,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7621 u116 116),(R u65 Z29 65)⟩,⟨(R u7 Z714 7),Z4284,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5399,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2313,Z6919,Z2313,Z2313⟩⟩,⟨⟨Z271,Z3551,Z271,Z271⟩,⟨Z915,Z4560,Z915,Z915⟩,⟨(R u100 Z1749 100),Z5762,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z7054,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z430 65),Z3738,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z4770,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1953,(R Z6190 u88 88),Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),Z7203,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z575,Z4007,Z575,Z575⟩,⟨Z1372,Z5030,Z1372,Z1372⟩,⟨(R u57 Z2097 57),Z6758,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),Z7383,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,Z7660,(R u1 Z45 1)⟩,⟨(R Z784 u32 32),Z4316,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5466,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2346 u125 125),Z6947,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),Z4604,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z5800,Z1791,Z1791⟩,⟨Z2560,Z7077,Z2560,Z2560⟩⟩,⟨⟨Z478,Z3795,Z478,Z478⟩,⟨(R (R Z1205 u20 20) u56 56),Z4811,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7235,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4044,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1392,Z5228,Z1392,Z1392⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6808,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7468,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3458,(R Z7722 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z827 1),Z4380,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5490,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2405,Z6977,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z332 71),Z3645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1049,Z4650,Z1049,Z1049⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5855,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2617,Z7110,Z2617,Z2617⟩⟩,⟨⟨Z503,Z3833,Z503,Z503⟩,⟨(R u121 Z1279 121),Z4881,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),Z6590,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),(R Z7281 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z649 u79 79),Z4115,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5305,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2213 u44 44),Z6856,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3209 126),(R Z7513 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,Z7589,(R u1 Z17 1)⟩,⟨Z693,Z4248,Z693,Z693⟩,⟨Z1485,Z5377,Z1485,Z1485⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6899 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3525,(R Z7821 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),Z4528,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R (R Z2476 u44 44) u46 46),Z7024,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨Z387,Z3708,Z387,Z387⟩,⟨Z1119,Z4703,Z1119,Z1119⟩,⟨Z1923,(R Z6058 u88 88),Z1923,Z1923⟩,⟨(R Z2663 u116 116),Z7162,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z554,Z3955,Z554,Z554⟩,⟨Z1346,Z4957,Z1346,Z1346⟩,⟨(R u120 Z2070 120),Z6725,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2945 57),Z7334,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R Z7634 u88 88),(R u65 Z33 65)⟩,⟨(R u7 Z722 7),Z4291,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),Z5408,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6923,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z288,Z3568,Z288,Z288⟩,⟨(R Z940 u20 20),Z4567,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1754 100),Z5770,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2521 57),Z7061,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z452,Z3754,Z452,Z452⟩,⟨(R u7 Z1146 7),Z4785,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6246,Z1960,Z1960⟩,⟨Z2761,(R Z7213 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u108 Z579 108),Z4015,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1377,Z5038,Z1377,Z1377⟩,⟨(R u121 Z2112 121),Z6767,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7390 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,Z7675,(R u65 Z66 65)⟩,⟨Z799,Z4340,Z799,Z799⟩,⟨Z1590,Z5474,Z1590,Z1590⟩,⟨(R u126 Z2382 126),Z6959,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3608,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4615,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u100 Z1797 100),Z5817,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7084 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z484,Z3803,Z484,Z484⟩,⟨Z1235,Z4850,Z1235,Z1235⟩,⟨(R u7 Z1987 7),(R Z6498 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R Z7255 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,⟨Z1398,Z5266,Z1398,Z1398⟩,⟨(R u108 Z2166 108),Z6815,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3058 121),Z7478,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z141,Z3472,Z7748,Z141⟩,⟨(R u65 Z847 65),Z4391,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1669 1),Z5501,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2426 u63 63),(R Z6985 u88 88),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z3661,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1064,Z4655,Z1064,Z1064⟩,⟨Z1873,Z5962,Z1873,Z1873⟩,⟨Z2621,(R Z7118 u88 88),Z2621,Z2621⟩⟩,⟨⟨Z518,Z3840,Z518,Z518⟩,⟨Z1302,Z4887,Z1302,Z1302⟩,⟨(R u71 Z2023 71),(R Z6622 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2862 127),(R Z7292 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z654,Z4196,Z654,Z654⟩,⟨(R u84 Z1435 84),Z5321,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2222 108),Z6871,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3256 127),Z7525,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7594,(R u65 Z21 65)⟩,⟨Z700,Z4259,Z700,Z700⟩,⟨(R Z1496 u125 125),Z5383,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6905,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩⟩,⟨⟨Z261,Z3531,Z7834,Z261⟩,⟨(R u84 Z902 84),Z4536,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1736 u36 36),Z5734,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u108 Z2485 108),Z7037,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z410,Z3715,Z410,Z410⟩,⟨(R Z1125 u88 88),Z4716,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1931,Z6122,Z1931,Z1931⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7175,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z563,Z3984,Z563,Z563⟩,⟨Z1352,Z5010,Z1352,Z1352⟩,⟨(R u100 Z2074 100),Z6735,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2949 121),(R Z7347 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R (R Z7641 u88 88) u116 116),(R u1 Z37 1)⟩,⟨Z771,Z4298,Z771,Z771⟩,⟨Z1565,Z5424,Z1565,Z1565⟩,⟨Z2330,(R Z6930 u116 116),Z2330,Z2330⟩⟩,⟨⟨Z294,Z3574,Z294,Z294⟩,⟨(R u84 Z945 84),Z4582,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z7068,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u71 Z1169 71),Z4794,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,Z6322,Z1968,Z1968⟩,⟨(R Z2769 u125 125),Z7220,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z583,Z4023,Z583,Z583⟩,⟨Z1384,Z5052,Z1384,Z1384⟩,⟨(R u121 Z2121 121),Z6780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z7418,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R Z7691 u88 88),(R u65 Z70 65)⟩,⟨(R u96 Z803 96),Z4347,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1633 96),Z5479,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2390 126),(R Z6969 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3613,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z4624,Z1023,Z1023⟩,⟨(R u100 Z1845 100),Z5830,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2596,Z7090,Z2596,Z2596⟩⟩,⟨⟨Z488,Z3809,Z488,Z488⟩,⟨(R u57 Z1250 57),Z4857,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1995 7),(R Z6522 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7266,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨(R (R Z1420 u20 20) u32 32),Z5283,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2187,Z6822,Z2187,Z2187⟩,⟨(R u64 Z3089 64),Z7495,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3491,Z7756,(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z854 65),Z4399,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2433 127),Z6994,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3670,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1073,Z4660,Z1073,Z1073⟩,⟨Z1893,(R Z5986 u88 88),Z1893,Z1893⟩,⟨Z2632,(R Z7122 u88 88),Z2632,Z2632⟩⟩,⟨⟨Z535,Z3859,Z535,Z535⟩,⟨(R (R Z1313 u30 30) u58 58),Z4930,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6650,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u127 Z2866 127),(R Z7296 u88 88),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4211,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1440 84),Z5329,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2228,Z6886,Z2228,Z2228⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7546,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z7568,(R u1 Z7 1)⟩,⟨Z682,Z4227,Z682,Z682⟩,⟨(R (R Z1469 u30 30) u61 61),Z5365,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2241,Z6891,Z2241,Z2241⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3505,Z7782,(R u100 (R u84 Z187 84) 100)⟩,⟨Z882,Z4408,Z882,Z882⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2444 127),Z7003,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3689,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,Z4679,Z1079,Z1079⟩,⟨Z1903,Z6006,Z1903,Z1903⟩,⟨Z2656,Z7139,Z2656,Z2656⟩⟩,⟨⟨(R Z545 u79 79),Z3864,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1336,Z4943,Z1336,Z1336⟩,⟨Z2058,(R Z6702 u116 116),Z2058,Z2058⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R Z7309 u88 88),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,Z7612,(R u65 Z26 65)⟩,⟨(R u7 Z707 7),Z4276,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),Z5395,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2291 108),(R Z6915 u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩⟩,⟨⟨Z268,Z3547,Z268,Z268⟩,⟨Z908,Z4548,Z908,Z908⟩,⟨Z1743,Z5754,Z1743,Z1743⟩,⟨Z2495,Z7044,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z424 65),Z3733,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z4749,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6174,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7190,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z572 u44 44),Z3992,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1367,Z5019,Z1367,Z1367⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7364,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R Z7650 u116 116),(R u1 Z42 1)⟩,⟨(R Z781 u32 32),Z4307,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1579 u63 63),Z5459,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2342 u125 125),Z6938,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3589,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z961,Z4595,Z961,Z961⟩,⟨(R Z1788 u36 36),Z5796,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2550 121),Z7073,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z472,Z3782,Z472,Z472⟩,⟨(R Z1177 u88 88),Z4807,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨(R u126 Z2806 126),Z7228,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4036,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2131,Z6800,Z2131,Z2131⟩,⟨(R u57 Z3034 57),Z7447,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3454,(R Z7718 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),Z4362,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5486,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2401,Z6974,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z326 71),Z3641,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,Z4642,Z1044,Z1044⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5843,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2612 u116 116),(R Z7107 u88 88),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z493,Z3824,Z493,Z493⟩,⟨(R u121 Z1274 121),Z4869,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2012 71),Z6570,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2854 120),Z7277,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,⟨(R u96 Z1426 96),Z5294,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2207,Z6841,Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z7506,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3322,(R Z7581 u88 88),(R u1 Z14 1)⟩,⟨Z689,Z4240,Z689,Z689⟩,⟨Z1475,Z5371,Z1475,Z1475⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6895,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3521,Z7803,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z888 u20 20),Z4516,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2463,(R Z7020 u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z367 71),Z3694,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1107,Z4695,Z1107,Z1107⟩,⟨Z1920,Z6038,Z1920,Z1920⟩,⟨(R Z2660 u116 116),Z7152,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z549,Z3881,Z549,Z549⟩,⟨Z1340,Z4952,Z1340,Z1340⟩,⟨(R u100 Z2067 100),Z6719,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2939 57),Z7326,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7622,(R u65 Z30 65)⟩,⟨(R u7 Z716 7),Z4286,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5401,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6920,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z284,Z3563,Z284,Z284⟩,⟨Z917,Z4562,Z917,Z917⟩,⟨(R u100 Z1750 100),Z5766,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3739,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z4777,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,Z6198,Z1954,Z1954⟩,⟨Z2748,(R Z7204 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u108 Z576 108),Z4008,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1373,Z5034,Z1373,Z1373⟩,⟨(R u57 Z2099 57),(R Z6762 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),Z7385,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,Z7661,(R u65 Z62 65)⟩,⟨Z795,Z4328,Z795,Z795⟩,⟨(R u96 Z1584 96),Z5469,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2347 u125 125),Z6950,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3595,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),Z4608,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1793 100),Z5805,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2563,Z7079,Z2563,Z2563⟩⟩,⟨⟨Z479,Z3799,Z479,Z479⟩,⟨(R (R Z1206 u32 32) u56 56),Z4819,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1981 7),(R Z6450 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7241 u88 88),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z593,Z4056,Z593,Z593⟩,⟨Z1393,Z5233,Z1393,Z1393⟩,⟨(R (R Z2161 u46 46) u58 58),Z6809,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7474,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,Z7735,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),Z4383,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨Z2412,(R Z6980 u116 116),Z2412,Z2412⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3647,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1051,Z4651,Z1051,Z1051⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5858,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2618,Z7111,Z2618,Z2618⟩⟩,⟨⟨Z509,Z3835,Z509,Z509⟩,⟨(R u121 Z1280 121),Z4883,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),Z7282,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z651 u79 79),Z4116,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1432 96),Z5308,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u108 Z2217 108),Z6857,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7516 u88 88),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7590,(R u1 Z18 1)⟩,⟨Z695,Z4254,Z695,Z695⟩,⟨Z1487,Z5378,Z1487,Z1487⟩,⟨(R u108 Z2278 108),Z6900,(R u108 Z2278 108),(R u108 Z2278 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3527,Z7822,(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,Z4531,Z897,Z897⟩,⟨Z1732,Z5730,Z1732,Z1732⟩,⟨(R u108 Z2481 108),(R Z7025 u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u1 Z389 1),Z3710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R Z2664 u116 116),(R Z7165 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,⟨Z1347,Z4959,Z1347,Z1347⟩,⟨Z2071,Z6731,Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z7337,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R Z7635 u88 88),(R u65 Z34 65)⟩,⟨(R u7 Z723 7),Z4292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),Z5410,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2321 u61 61),Z6925,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z289,Z3569,Z289,Z289⟩,⟨(R Z941 u20 20),Z4571,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z7062,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,⟨(R u7 Z1148 7),Z4788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,(R Z6250 u88 88),Z1963,Z1963⟩,⟨Z2764,(R Z7216 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,⟨Z1378,Z5040,Z1378,Z1378⟩,⟨(R u121 Z2115 121),(R Z6768 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7405,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R Z7676 u116 116),(R u65 Z67 65)⟩,⟨(R u96 Z800 96),Z4342,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u127 Z1592 127),Z5475,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2384 126),Z6961,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3609,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z4616,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u100 Z1799 100),Z5818,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2584 u58 58),Z7085,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z485,Z3805,Z485,Z485⟩,⟨(R u57 Z1239 57),Z4852,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1990 7),(R Z6502 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7259,Z2825,Z2825⟩⟩,⟨⟨Z611,Z4080,Z611,Z611⟩,⟨Z1404,Z5270,Z1404,Z1404⟩,⟨(R u108 Z2173 108),Z6817,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3059 121),(R Z7481 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3473,Z7749,(R Z162 u20 20)⟩,⟨(R u65 Z849 65),Z4392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u63 63),(R Z6986 u88 88),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z3663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1067,Z4656,Z1067,Z1067⟩,⟨Z1874,Z5970,Z1874,Z1874⟩,⟨Z2622,(R Z7119 u88 88),Z2622,Z2622⟩⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,⟨(R (R Z1310 u30 30) u58 58),Z4892,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨Z2863,Z7293,Z2863,Z2863⟩⟩,⟨⟨Z657,Z4199,Z657,Z657⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5322,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u108 Z2224 108),Z6873,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3257 127),Z7526,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z7595 u116 116),(R u65 Z22 65)⟩,⟨Z701,Z4260,Z701,Z701⟩,⟨(R Z1497 u125 125),Z5386,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6906 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩⟩,⟨⟨Z262,Z3533,(R Z7835 u116 116),Z262⟩,⟨(R u84 Z903 84),Z4539,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1738 u36 36),Z5736,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2487 108),Z7038,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1126 u88 88),Z4735,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1937,(R Z6126 u88 88),Z1937,Z1937⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7176,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R Z568 u44 44),Z3986,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1358,Z5014,Z1358,Z1358⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6738,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u121 Z2951 121),Z7355,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7642 u88 88),(R u1 Z38 1)⟩,⟨Z773,Z4299,Z773,Z773⟩,⟨(R Z1574 u32 32),Z5427,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2332,Z6931,Z2332,Z2332⟩⟩,⟨⟨Z295,Z3575,Z295,Z295⟩,⟨(R u84 Z947 84),Z4583,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1777,Z5789,Z1777,Z1777⟩,⟨(R u121 Z2542 121),Z7069,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z461,Z3775,Z461,Z461⟩,⟨(R u71 Z1171 71),Z4797,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1969,Z6326,Z1969,Z1969⟩,⟨(R Z2770 u125 125),Z7221,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z584,Z4024,Z584,Z584⟩,⟨Z1385,Z5194,Z1385,Z1385⟩,⟨(R u121 Z2123 121),Z6783,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7427,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3446,(R (R Z7695 u88 88) u116 116),(R u65 Z71 65)⟩,⟨(R u96 Z804 96),Z4348,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1635 96),Z5481,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2391 126),Z6970,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,Z4627,Z1025,Z1025⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5833,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2605,Z7095,Z2605,Z2605⟩⟩,⟨⟨Z489,Z3818,Z489,Z489⟩,⟨(R u121 Z1265 121),Z4861,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),(R (R Z6526 u88 88) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7272,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,⟨(R u96 Z1421 96),Z5285,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2189,Z6823,Z2189,Z2189⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7501 u88 88),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3498,(R Z7757 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z856 65),Z4400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z5552,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2435 127),Z6995,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3671,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1074,Z4666,Z1074,Z1074⟩,⟨Z1894,Z5990,Z1894,Z1894⟩,⟨Z2635,(R Z7123 u88 88),Z2635,Z2635⟩⟩,⟨⟨(R Z540 u79 79),Z3860,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1314 u30 30) u58 58),Z4935,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z6654,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 Z2868 127),Z7297,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4212,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨Z2230,Z6887,Z2230,Z2230⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7552,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42845 ok42845)
