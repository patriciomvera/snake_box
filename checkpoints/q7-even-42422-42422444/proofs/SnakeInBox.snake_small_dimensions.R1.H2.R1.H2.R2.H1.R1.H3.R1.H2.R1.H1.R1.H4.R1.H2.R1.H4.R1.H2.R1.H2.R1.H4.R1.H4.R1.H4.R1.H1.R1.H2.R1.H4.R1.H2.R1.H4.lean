import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 7969660049559096819724) (lf 90117)) (node (lf 55528894341157) (lf 9150287705672744402968) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 7527091336166825705524) (lf 14027366537) (lf 14027366537)) (node (lf 6778560549) (lf 9371972930014716657754) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707908) (lf 3227975) (lf 7969885233938512265236) (lf 918828892453707908)) (node (lf 128655344099490) (lf 8634031073187070640152) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449731143) (lf 9150666023434607001652) (lf 7449731143) (lf 7449731143)) (node (lf 2040041) (lf 1130484879725854732) (lf 2040041) (lf 2040041))) (node (node (lf 10256632912558071889926) (lf 3424633) (lf 7969849215037097885734) (lf 10256632912558071889926)) (node (lf 134152566636692) (lf 8043600157037493141532) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 8633995063081749282874) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731804368) (lf 1130525562596212762) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 18143888236565) (lf 837769590141796363) (lf 18143888236565) (lf 18143888236565)) (node (lf 140750240481440) (lf 7822239236948668891180) (lf 140750240481440) (lf 140750240481440)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 1130517868967493702) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3522845) (lf 8559982881516640485388) (lf 1597603)) (node (lf 125906229502117) (lf 7527082313574408159256) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 8043699249423435006004) (lf 50032947060803) (lf 50032947060803)) (node (lf 56631493189671) (lf 8634112177562782056544) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 3490133) (lf 8560036930209727168534) (lf 5436088337)) (node (lf 95119165653132) (lf 8855419023669752184856) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933443) (lf 8633995060882726027318) (lf 5704933443) (lf 5704933443)) (node (lf 876645) (lf 1103503963892465676) (lf 876645) (lf 876645))) (node (node (lf 13745439023113) (lf 819738698689216523) (lf 8191291214212866113584) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 8634031075386093895708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 8486529196882861523002) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023651) (lf 1130534359092019232) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 1035940071326973963) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 8634103163766457532500) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204310388927) (lf 5460866824533992112136) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 7969876222341210996748) (lf 13221666949)) (node (lf 11208532105) (lf 8264961083723387158552) (lf 11208532105) (lf 11208532105)) (node (lf 128657491845314) (lf 9371900851529957670964) (lf 128657491845314) (lf 128657491845314)) (node (lf 8781695141208057757862) (lf 9371999957110039068772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1220629) (lf 3408225) (lf 8781695096670051434518) (lf 1220629)) (node (lf 11216124826914795126800) (lf 9150620972045170425880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 9150548930943806783542) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324303) (lf 1130517865612050452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520954929301) (lf 819740897712504843) (lf 8191327260602071187536) (lf 88520954929301)) (node (lf 105015911276715) (lf 8855446047466539712540) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930329) (lf 8634031101774372962380) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 1130517866820010022) (lf 8121147495) (lf 8121147495))) (node (node (lf 1827007) (lf 1053962166686400523) (lf 1827007) (lf 1827007)) (node (lf 15369674949) (lf 8265105209906579554348) (lf 15369674949) (lf 15369674949)) (node (lf 123709622460577) (lf 8855419057754612645974) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105569) (lf 7969687068957837836296) (lf 2105569) (lf 2105569)))) (node (node (node (lf 221195) (lf 3391803) (lf 6125057704176870785044) (lf 221195)) (node (lf 32438747504683) (lf 9150422813661565763608) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 8634085131775761973300) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257893) (lf 1130488177992351752) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108525703317) (lf 3457387) (lf 7969876233336327274528) (lf 117108525703317)) (node (lf 12148170899) (lf 8412490002516081475612) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 8855464076158700388406) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654017663206) (lf 1130522263792844822) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10404224881745549475850) (lf 1035922479140667403) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564859) (lf 9372026939125384740892) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675210) (lf 9150593979034708475980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1130514568956166192) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150593961442522431532) (lf 15503777987) (lf 15503777987)) (node (lf 15504023779) (lf 8855491115348650704982) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 8191327221019652587528) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 5903633720499123699724) (lf 155659)) (node (lf 12148056227) (lf 6862963498122637312024) (lf 12148056227) (lf 12148056227)) (node (lf 15638143185) (lf 8264961099116549947444) (lf 15638143185) (lf 15638143185)) (node (lf 1099005867797004484) (lf 9371981937213971415130) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 385035) (lf 3162443) (lf 8191327227616722354196) (lf 385035)) (node (lf 3288703019) (lf 8043744270026546003992) (lf 3288703019) (lf 3288703019)) (node (lf 53331750395921) (lf 8043618185729653817398) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960491) (lf 1130491476795719692) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3187075) (lf 8191327237512327004198) (lf 10268893331)) (node (lf 4228309015) (lf 8633895967397272535068) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882133) (lf 8043744288718243676218) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153054011328954544) (lf 1130494776672829472) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10477894764999764770828) (lf 1026920777309929483) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 8412535047308448284716) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 9371909876321398472788) (lf 69825364451415) (lf 69825364451415)) (node (lf 2105589) (lf 1130517869235929162) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 8560027917512914272268) (lf 1409359877)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8633995059783214399540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118569510) (lf 8855491120846208843872) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812111379) (lf 3424599) (lf 7969849206241004863510) (lf 1812111379)) (node (lf 4228259887) (lf 8486511163792654336024) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 7896161326730020814902) (lf 14430150867) (lf 14430150867)) (node (lf 925773) (lf 1130488178797658132) (lf 925773) (lf 925773))) (node (node (lf 48930482233367) (lf 954846689523597323) (lf 8560262132181328658494) (lf 48930482233367)) (node (lf 8120623157) (lf 8412679153700431380508) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509721) (lf 9371972912422530613306) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 990879889489084556) (lf 1035944469373550603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868503918561476612) (lf 8486421102795223040044) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1144037465621479638) (lf 8634112170965712289876) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099733975230) (lf 7453115184498247565320) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3309873) (lf 7969903243938975268876) (lf 188423)) (node (lf 15637733513) (lf 8855256894083166552088) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 8634040095779488186420) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 8855491124144743727206) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3539297) (lf 7969714100451206758426) (lf 46731190542357)) (node (lf 16174686381) (lf 9371999915328597213208) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 8486484158687564480566) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 110620845065368920025317422) (lf 1130534358286712852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 119307817394325) (lf 1053928081825431563) (lf 8781650096957661364312) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 8634103132980131954716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909905947) (lf 8412679180088710447180) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523800663) (lf 1130500274902138922) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528777233) (lf 1035951066443415563) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 8855401020266358947884) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 8486511197877514797142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 8191075019440519381000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 3162431) (lf 8191102047635353419796) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8043699234030272217112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8486529193584326639668) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016103) (lf 1130496974085505032) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626117) (lf 3244399) (lf 8191327234213792120864) (lf 99516339626117)) (node (lf 12550824099) (lf 6715425576528734748700) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8855473083357955145782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 1130491477735243802) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537361555) (lf 837768490630152203) (lf 10537361555) (lf 10537361555)) (node (lf 2089151) (lf 7822230229749414133804) (lf 2089151) (lf 2089151)) (node (lf 9224371956382669815962) (lf 9150611993433217990732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 3422871587) (lf 1117024657037197323) (lf 3422871587) (lf 3422871587)) (node (lf 14027382981) (lf 8855464070661142249516) (lf 14027382981) (lf 14027382981)) (node (lf 15772475619) (lf 9372026971011221946454) (lf 15772475619) (lf 15772475619)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 7674521151578461880332) (lf 548883)) (node (lf 125906229436579) (lf 8043555118842196099096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044953874766020804) (lf 8855256909476329340980) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1099005867796758692) (lf 9150666044325327929434) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1140957193) (lf 3178833) (lf 8781650059574266019860) (lf 1140957193)) (node (lf 3020201997) (lf 8634040080386325397528) (lf 3020201997) (lf 3020201997)) (node (lf 15101206733) (lf 8855274924974350483510) (lf 15101206733) (lf 15101206733)) (node (lf 131407411962059) (lf 1130496974353940492) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14429659287) (lf 3383707) (lf 7969786166841337839658) (lf 14429659287)) (node (lf 105015642841239) (lf 8855274910680699322396) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 8486484160886587736122) (lf 66526426882073) (lf 66526426882073)) (node (lf 679987) (lf 1130511269347491872) (lf 679987) (lf 679987))) (node (node (lf 1279039888305586188) (lf 1116992771199516683) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 9371765739143089799212) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668993614) (lf 8855419056655101018196) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 2089087) (lf 1130534361910591562) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 8560036924712169029644) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 8855247886883911794712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 7896161325630509187124) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 9372026976508780085344) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403094675) (lf 3391835) (lf 7453376400973216923670) (lf 10403094675)) (node (lf 7449468971) (lf 9371954879332323426328) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 8634031089679745056822) (lf 14698602707) (lf 14698602707)) (node (lf 630829) (lf 1103475377126588436) (lf 630829) (lf 630829))) (node (node (lf 2214797333) (lf 1026904284635267083) (lf 8191327254005001420868) (lf 2214797333)) (node (lf 171531867439128) (lf 8412697168098940895260) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101272277) (lf 9371981919621785370682) (lf 15101272277) (lf 15101272277)) (node (lf 1728691) (lf 1130531060825522212) (lf 1728691) (lf 1728691))) (node (node (lf 1319063) (lf 1144030862041055243) (lf 1319063) (lf 1319063)) (node (lf 14295802051) (lf 9371864818334892130348) (lf 14295802051) (lf 14295802051)) (node (lf 53332689952801) (lf 8855491114249139077204) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067249) (lf 6124985639985762959368) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9739988966106397196292) (lf 3424565) (lf 8781695091172493295628) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 7822257240352062128152) (lf 15637815433) (lf 15637815433)) (node (lf 12248998395249496195084) (lf 8265123228703135580212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642341) (lf 9372026979807314968678) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321931657363) (lf 3457383) (lf 7969759136447480545306) (lf 86321931657363)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 9371927874227233570870) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 1130494776001740822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 972861642219094152) (lf 819749693805658123) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705591) (lf 8634112140179386712092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224209946) (lf 9371909871923351961676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813401) (lf 1035953265466703883) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 8412697176895033917484) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95118293049477) (lf 3309887) (lf 8560054943508725055508) (lf 95118293049477)) (node (lf 102815948431523) (lf 8633995044390051610648) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 9371972909123995729972) (lf 5436465227) (lf 5436465227)) (node (lf 16175145189) (lf 1130514566271811592) (lf 16175145189) (lf 16175145189))) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 8560054952304818077732) (lf 6641530511650192507012)) (node (lf 3557187621) (lf 8412526031313100505116) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 9150639002936354357302) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584161841) (lf 1130500273828397082) (lf 7584161841) (lf 7584161841))) (node (node (lf 120407060603027) (lf 981883680853491723) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 8412526040109193527340) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 9150621000632472748108) (lf 14832853149) (lf 14832853149)) (node (lf 136905775456473) (lf 1130517868430622782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15235063971) (lf 6715317487938654404632) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 8855473077860397006892) (lf 14564335815) (lf 14564335815)) (node (lf 15772442787) (lf 8634085152666482901082) (lf 15772442787) (lf 15772442787)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 7010456379322219577356) (lf 1335429)) (node (lf 12148056197) (lf 8855211858086892765208) (lf 12148056197) (lf 12148056197)) (node (lf 1044953874766020744) (lf 8412553066105004310580) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61029942616135) (lf 8634103170363527299168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3375445) (lf 7969714098252183502870) (lf 2214731785)) (node (lf 97318390243469) (lf 8265123213309972791320) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430988) (lf 8043699250522946633782) (lf 131956429430988) (lf 131956429430988)) (node (lf 1126030764498763946) (lf 1130512367516958732) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 14429905047) (lf 3506559) (lf 8191327239711350259754) (lf 14429905047)) (node (lf 135801968320663) (lf 9371864809538799108124) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 9371927876426256826426) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007267) (lf 1130522264463933472) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 1026922976333217803) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 8633913990591875072044) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 8634085149367948017748) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884563509310) (lf 1130525566756962392) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7969759128750899150860) (lf 10000375941)) (node (lf 15503515811) (lf 7527091320773662916632) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 8486457135990288580660) (lf 119860459299010) (lf 119860459299010)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013723795) (lf 3539291) (lf 8191327228716233981974) (lf 12013723795)) (node (lf 1450033) (lf 9150611964845915668504) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8265105215404137693238) (lf 14698569875) (lf 14698569875)) (node (lf 62129856929839) (lf 1130511268542185492) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48930482233353) (lf 1116976278524854283) (lf 8560289158177139441734) (lf 48930482233353)) (node (lf 1414164371814629402) (lf 9371927859933582409756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564368537) (lf 7896161338824648720460) (lf 14564368537) (lf 14564368537)) (node (lf 2007253) (lf 1130507971215212582) (lf 2007253) (lf 2007253))) (node (node (lf 1564827) (lf 1117010363385823243) (lf 1564827) (lf 1564827)) (node (lf 125908377182403) (lf 8634031084182186917932) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457250336) (lf 9372026969911710318676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249018081) (lf 5903633718300100444168) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1188963496839159814) (lf 3227961) (lf 8559964871516177481748) (lf 1188963496839159814)) (node (lf 127554490237064) (lf 8412553050711841521688) (lf 127554490237064) (lf 127554490237064)) (node (lf 121509793849541) (lf 9150566944242804670516) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098148) (lf 9372063010803357253738) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 117108525670547) (lf 3309929) (lf 8191327230915257237530) (lf 117108525670547)) (node (lf 3691405347) (lf 7822194192156302082076) (lf 3691405347) (lf 3691405347)) (node (lf 9002984002601856041108) (lf 9150593966940080570422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788374758) (lf 1130511268676403222) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 32437539397651) (lf 981879282806915079) (lf 32437539397651) (lf 32437539397651)) (node (lf 1432213954964701230) (lf 8855491083462813499420) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 121510733439179) (lf 9371927886321861476428) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 1130531061228175402) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805813401) (lf 1117018059967332359) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 9150566939844758159404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181492323) (lf 9371972927815693402198) (lf 7181492323) (lf 7181492323)) (node (lf 3416479) (lf 7674728314962298044424) (lf 3416479) (lf 3416479)))) (node (node (node (lf 94568470126724) (lf 3195205) (lf 7453367392674450538516) (lf 94568470126724)) (node (lf 102266125508770) (lf 8043735262827291246616) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 9371981916323250487348) (lf 5302214727) (lf 5302214727)) (node (lf 1908965) (lf 1130525561388253192) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 8560262117887677497380) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 9150395794262824747036) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 9372062982216054931510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507191877809) (lf 1130514567479771162) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698373275) (lf 1080962874132037639) (lf 14698373275) (lf 14698373275)) (node (lf 17248428193) (lf 9150395803058917769260) (lf 17248428193) (lf 17248428193)) (node (lf 14832804045) (lf 9371999943915899535436) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 1130534361105285182) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013887651) (lf 8412417942723020161048) (lf 12013887651) (lf 12013887651)) (node (lf 14564253833) (lf 9371999926323713490988) (lf 14564253833) (lf 14564253833)) (node (lf 57731139264581) (lf 8486529214475047567450) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 8191020978444014092300) (lf 155653)) (node (lf 10773348923200854310916) (lf 9371648634557661675544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143173) (lf 7822239241346715402292) (lf 15638143173) (lf 15638143173)) (node (lf 13134550210374361710628) (lf 8634112174264247173210) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 139275) (lf 3260743) (lf 7674755343157132083220) (lf 139275)) (node (lf 1417261) (lf 8855392002071987912728) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9372026952319524274228) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 1130485979237498892) (lf 1925227) (lf 1925227))) (node (node (lf 10256777027746147745798) (lf 3449251) (lf 8191210143922015158310) (lf 10256777027746147745798)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8855355991966666555450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731804336) (lf 1130531060154433562) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 18143888236557) (lf 954863182198259723) (lf 18143888236557) (lf 18143888236557)) (node (lf 17181311136) (lf 7896026213243641315372) (lf 17181311136) (lf 17181311136)) (node (lf 53332690034775) (lf 8634040113371674230868) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056379) (lf 1130525565549002822) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106663500726404) (lf 3178785) (lf 8781343810401557757964) (lf 106663500726404)) (node (lf 125905692565637) (lf 7822230218754297856024) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 8265060178308352278580) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 8855473106447699329120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3539285) (lf 7453250300183650320406) (lf 5436219409)) (node (lf 96768634421388) (lf 9150566928849641881624) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933395) (lf 8855355989767643299894) (lf 5704933395) (lf 5704933395)) (node (lf 876621) (lf 1130525561656688652) (lf 876621) (lf 876621))) (node (node (lf 1677910037) (lf 837753097467133959) (lf 8191327243009885143088) (lf 1677910037)) (node (lf 1107989974220062870) (lf 8855392004271011168284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764505) (lf 8634103149472806371386) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023635) (lf 1130494776941264932) (lf 2023635) (lf 2023635))) (node (node (lf 121506572181645) (lf 1053954470104891403) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 8043699245025388494892) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070935) (lf 8855464092651374805076) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 5682227753418909384712) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 7453376395475658784780) (lf 13221798021)) (node (lf 15637733541) (lf 8412535036313332006936) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 8043744285419708792884) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 9150666049822886068324) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190509587) (lf 3440993) (lf 6125039693076896153626) (lf 46731190509587)) (node (lf 1369155862660497424) (lf 9371981900930087698456) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 9371909859828724056118) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438324271) (lf 1103500665894404116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119307280507029) (lf 837755296490422283) (lf 8560262142076933308496) (lf 119307280507029)) (node (lf 105015911211163) (lf 9150593952646429409308) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 8855392030659290234956) (lf 16711884953) (lf 16711884953)) (node (lf 8121147479) (lf 1130525563401519142) (lf 8121147479) (lf 8121147479))) (node (node (lf 999903581619568790) (lf 1080983764853276683) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14295801989) (lf 8412679162496524402732) (lf 14295801989) (lf 14295801989)) (node (lf 141302345375905) (lf 9150566962934502342742) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162371) (lf 8191047997842755108872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 352267) (lf 3440955) (lf 7969732111551181389844) (lf 352267)) (node (lf 58827026571307) (lf 9371783742546483036184) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 8855446060660679245876) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803303) (lf 1130491476527284232) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516071190661) (lf 3506539) (lf 8191237162221244547104) (lf 99516071190661)) (node (lf 12550856883) (lf 8633850931400998748188) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 9150611981338590085174) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 1130525562327777302) (lf 1974385) (lf 1974385))) (node (node (lf 10404368996933625331722) (lf 1116987273641295883) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325179) (lf 6715425585324827770924) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 8486529206778466173004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 1130517867491098672) (lf 16577781943) (lf 16577781943))) (node (node (lf 2617548835) (lf 1144040757645852683) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 9371954890327439704108) (lf 15503909063) (lf 15503909063)) (node (lf 15772459235) (lf 9150639020528540401750) (lf 15772459235) (lf 15772459235)) (node (lf 3211529) (lf 8560262102494514708488) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 6493929530858903093260) (lf 286731)) (node (lf 15369281699) (lf 7527046284777389129752) (lf 15369281699) (lf 15369281699)) (node (lf 14564335753) (lf 8412535051706494795828) (lf 14564335753) (lf 14564335753)) (node (lf 1099005867797004452) (lf 8855491117547673960538) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647179) (lf 3195211) (lf 8560262109091584475156) (lf 647179)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 8264979114614571089974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7181459499) (lf 1130493675819008012) (lf 7181459499) (lf 7181459499))) (node (node (lf 100615582834835) (lf 3219847) (lf 8560262118987189125158) (lf 100615582834835)) (node (lf 3691307031) (lf 8855256896282189807644) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 8265105217603160948794) (lf 48934106603545) (lf 48934106603545)) (node (lf 974947) (lf 1130496975696117792) (lf 974947) (lf 974947))) (node (node (lf 1279039888305635348) (lf 1035927976698888203) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 8633895976193365557292) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 8412697198885266473044) (lf 69825364451407) (lf 69825364451407)) (node (lf 2105565) (lf 1130522267282505802) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 6272640659568023879692) (lf 2483101701)) (node (lf 56628540203047) (lf 8412526029114077249560) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 8855355988668131672116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563297027211302) (lf 9150639026026098540640) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3490135) (lf 8191210135125922136086) (lf 1812127763)) (node (lf 7449485359) (lf 8634085116382599184408) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8043735279319965663286) (lf 14698586323) (lf 14698586323)) (node (lf 925741) (lf 1130491477332590612) (lf 925741) (lf 925741))) (node (node (lf 1677910025) (lf 963853888912556043) (lf 8560289153779092930622) (lf 1677910025)) (node (lf 8120623129) (lf 8634040082585348653084) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 8634112156672061128762) (lf 16711885015) (lf 16711885015)) (node (lf 2056371) (lf 1130512369127571492) (lf 2056371) (lf 2056371))) (node (node (lf 990878240020267148) (lf 1053958868151468043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940561512599404548) (lf 8633995055385167888428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 8855473099850629562452) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 7674476113383164837896) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319495) (lf 3326257) (lf 8560199054298754662412) (lf 319495)) (node (lf 11879620745) (lf 9150404799263056248856) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 8855401024664405458996) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 9150639029324633423974) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801155093) (lf 3228003) (lf 8191075029336124031002) (lf 46732801155093)) (node (lf 16174686381) (lf 9150666008041444212760) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 8634058111277509328950) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332299202606) (lf 1130488178931875862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 119307817394313) (lf 1116978477548142603) (lf 8781695136252470034526) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 8855464061865049227292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909840411) (lf 8634040108973627719756) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800631) (lf 1130507971483648042) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297054836503805968) (lf 1053965465221333003) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 125907840311429) (lf 9150548925446248644652) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 8634085150467459645526) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227907) (lf 8560009900915381501960) (lf 3227907) (lf 3227907)))) (node (node (node (lf 80999653353768227677749252) (lf 3211583) (lf 8560036929110215540756) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8265060162915189489688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769868) (lf 8634103146174271488052) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712016103) (lf 1130500272620437512) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525670533) (lf 3285391) (lf 8560262115688654241824) (lf 117108525670533)) (node (lf 12550824083) (lf 7527082315773431414812) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 9150620988537844842550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913457) (lf 1130493676758532122) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550643867) (lf 918833285130780683) (lf 12550643867) (lf 12550643867)) (node (lf 12819325111) (lf 7896017206044386557996) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 9371972922318135263308) (lf 15101305051) (lf 15101305051)) (node (lf 8121147497) (lf 1130511271360757822) (lf 8121147497) (lf 8121147497))) (node (node (lf 11208532131) (lf 1144046255204073483) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 9150611975841031946284) (lf 14564253893) (lf 14564253893)) (node (lf 15504007363) (lf 9372062999808240975958) (lf 15504007363) (lf 15504007363)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 5903651734897633214476) (lf 548899)) (node (lf 12148121765) (lf 8264916047727113371672) (lf 12148121765) (lf 12148121765)) (node (lf 972891882010476680) (lf 9150404814656219037748) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 9372026973210245202010) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3211601) (lf 8781695095570539806740) (lf 2214731789)) (node (lf 97318390292645) (lf 8855401009271242670104) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 9150422830154240180278) (lf 16174948557) (lf 16174948557)) (node (lf 131407411765419) (lf 1130500272888872972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782161559) (lf 3408255) (lf 8560081977201117233194) (lf 118209782161559)) (node (lf 100617327796375) (lf 9371783744745506291740) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 8634058113476532584506) (lf 66526963769429) (lf 66526963769429)) (node (lf 1666396739890462770) (lf 1130512368859136032) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397525) (lf 1144014369366392843) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8043618180232095678508) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577635406) (lf 9150566961834990714964) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 69826438225983) (lf 1130525566220091472) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 8781397853597086302220) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 9150395792063801491480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206375243971) (lf 8043735278220454035508) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608413863) (lf 9372063005305799114848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 3440987) (lf 8191246163922941165590) (lf 12013707411)) (node (lf 4228243495) (lf 8486529178191163850776) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8855392018564662329398) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 1035911484024225803) (lf 7969930297422576746566) (lf 1677893641)) (node (lf 1531963) (lf 8486484144393913319452) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 8855491099955487916090) (lf 136904298930389) (lf 136904298930389)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1564833) (lf 1008923970718318603) (lf 1564833) (lf 1564833)) (node (lf 15369543875) (lf 7896161321232462676012) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 9150639019429028773972) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067233) (lf 7305577260705321746440) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9739988966106397196292) (lf 3506485) (lf 5903633724897170210836) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 7896044216647034552344) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 8412697181293080428596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551800420) (lf 9372063008604333998182) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516071190675) (lf 3178857) (lf 8191147086930162090010) (lf 99516071190675)) (node (lf 3959857203) (lf 6715389547731715719196) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 8412724203990356328502) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735783) (lf 1130496975025029142) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972865490711134344) (lf 837764092583575563) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705583) (lf 8855473069064303984668) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558295504352788506) (lf 8265123241897275113548) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114800375) (lf 1130517867088445482) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319069) (lf 1053967664244621323) (lf 1319069) (lf 1319069)) (node (lf 56630687883331) (lf 8486484153190006341676) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 8634103164865969160278) (lf 6913040483) (lf 6913040483)) (node (lf 3293443) (lf 7453250292487068925960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 112710479093893) (lf 3350935) (lf 8560081965106489327636) (lf 112710479093893)) (node (lf 129204227498147) (lf 8855355973274968883224) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8634112153373526245428) (lf 5436465223) (lf 5436465223)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7969786163542802956324) (lf 7822122132367603810436)) (node (lf 3557187605) (lf 8486313007608072929308) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 9371999931821271629878) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129454063665) (lf 1130507970409906202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073885339) (lf 1026919677798285323) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819243169) (lf 8486313016404165951532) (lf 12819243169) (lf 12819243169)) (node (lf 15101305045) (lf 9371981929517390020684) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812360920) (lf 1130522266477199422) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11476983971) (lf 7895909108658213191704) (lf 11476983971) (lf 11476983971)) (node (lf 15638077639) (lf 9150620983040286703660) (lf 15638077639) (lf 15638077639)) (node (lf 8634112179769926238370) (lf 8855446081551400173658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 7231817308207136849932) (lf 1597573)) (node (lf 15369412773) (lf 9150359763266782461976) (lf 15369412773) (lf 15369412773)) (node (lf 1044953874766004360) (lf 8633913994989921583156) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61029942616103) (lf 8855464099248444571744) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3391829) (lf 8191075027137100775446) (lf 3288473609)) (node (lf 792728653582860428) (lf 8412697165899917639704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 1126030764498567338) (lf 1103492968776024076) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 963870386017198226) (lf 702645106632753163) (lf 8560262121186212380714) (lf 963870386017198226)) (node (lf 855784546461073558) (lf 8043735265026314502172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691900407449987498008) (lf 8634085135074296856634) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007251) (lf 1103503965234642976) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 1035930175722176523) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 8855274919476792344620) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862871) (lf 8855446078252865290324) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884494345342271550) (lf 1130534362850115672) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 8560054939110678544396) (lf 11074117765)) (node (lf 15503646887) (lf 7822239225953552613400) (lf 15503646887) (lf 15503646887)) (node (lf 128656552321218) (lf 8634031088580233429044) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407143297191) (lf 9371981942711529554020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3277151) (lf 8560262110191096102934) (lf 14161207443)) (node (lf 1369121227842879504) (lf 9371972893730832941080) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8043744303020015894674) (lf 8412679167994082541622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574823) (lf 1130512368053829652) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5972959257) (lf 774704900767711239) (lf 8781650087062056714310) (lf 5972959257)) (node (lf 1414164371814563866) (lf 8412724189696705167388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136903762026649) (lf 8043735291414593568844) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007221) (lf 1130511269750145062) (lf 2007221) (lf 2007221))) (node (node (lf 1826971) (lf 1008926169741606923) (lf 1826971) (lf 1826971)) (node (lf 14295867589) (lf 8855392013067104190508) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401054597152) (lf 9372062998708729348180) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2105593) (lf 7305586267904576503816) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122437) (lf 3277113) (lf 7674566191972782178324) (lf 1122437)) (node (lf 127555161342088) (lf 8486340027006813945880) (lf 127555161342088) (lf 127555161342088)) (node (lf 112713566560397) (lf 9371927873127721943092) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404901) (lf 9372063014101892137072) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117110136283283) (lf 3342697) (lf 8560262112390119358490) (lf 117110136283283)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131957436268774) (lf 1130512368188047382) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 50029725442067) (lf 981879282806915083) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432213954964668462) (lf 9150638988642703196188) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 121510733373595) (lf 8412724216084984234060) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783975) (lf 1130534359763107882) (lf 17114783975) (lf 17114783975))) (node (node (lf 123705863938201) (lf 1117018059967332363) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 8412724198492798189612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6913024067) (lf 8855473100950141190230) (lf 6913024067) (lf 6913024067)) (node (lf 3449251) (lf 8560181037701221892104) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112160656171140) (lf 3227973) (lf 7674728321559367811092) (lf 112160656171140)) (node (lf 128654404575394) (lf 8265096191712208519192) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989323) (lf 8855491096656953032756) (lf 6375989323) (lf 6375989323)) (node (lf 16712081641) (lf 1130531058946473992) (lf 16712081641) (lf 16712081641))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 8560289139485441769508) (lf 7822230220957885309060)) (node (lf 134152566751396) (lf 9371756723147742019612) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 8043699252721969889338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419314385) (lf 1130517866014703642) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120409073868947) (lf 1080962874132037643) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752126112) (lf 9371756731943835041836) (lf 12752126112) (lf 12752126112)) (node (lf 14832803997) (lf 9150666036628746534988) (lf 14832803997) (lf 14832803997)) (node (lf 1153058410180968664) (lf 1130525565414785092) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 15235113123) (lf 8486204919017992585240) (lf 15235113123) (lf 15235113123)) (node (lf 15637995657) (lf 9150666019036560490540) (lf 15637995657) (lf 15637995657)) (node (lf 6778806341) (lf 8634103167064992415834) (lf 6778806341) (lf 6778806341)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 8559955859918876213260) (lf 286725)) (node (lf 10773348927598900822020) (lf 6641602569237720039448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564237449) (lf 7896026217641687826484) (lf 14564237449) (lf 14564237449)) (node (lf 128108474425509) (lf 8855473103149164445786) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385041) (lf 3293511) (lf 7969930269934786052116) (lf 385041)) (node (lf 26941055131685) (lf 9150539907251877609496) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7527109351664846848054) (lf 1712209) (lf 1712209)) (node (lf 7449960547) (lf 1130488178260787212) (lf 7449960547) (lf 7449960547))) (node (node (lf 10256777044238889312262) (lf 3473785) (lf 8191246172719034187814) (lf 10256777044238889312262)) (node (lf 4228309043) (lf 8412535038512355262492) (lf 4228309043) (lf 4228309043)) (node (lf 1777753) (lf 9371864826031473524794) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 1130534358689366042) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15944730714125) (lf 981884780365135883) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8043600165833586163756) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 8855401042256591503444) (lf 69825498701915) (lf 69825498701915)) (node (lf 2105595) (lf 1130531063107223622) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3211553) (lf 7969714092754625363980) (lf 1089541)) (node (lf 125906229436549) (lf 7896017195049270280216) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 8412634130898297126964) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798918) (lf 9150621011627589025888) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 3359063) (lf 7674638250666331865110) (lf 1204243)) (node (lf 3288719403) (lf 9371927857734559154200) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 876589) (lf 1130534357749841932) (lf 876589) (lf 876589))) (node (node (lf 18143619768329) (lf 837753097467133963) (lf 8560262124484747264048) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 9150539909450900865052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 8855464078357723643962) (lf 15101272279) (lf 15101272279)) (node (lf 2023603) (lf 1130496975964553252) (lf 2023603) (lf 2023603))) (node (node (lf 720662262378037388) (lf 1117004865827602443) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587355) (lf 9150611997831264501844) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 5903588682303826657288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 8560181039900245147660) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 8486322012608304431128) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 8265105214304626065460) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 9372026978707803340900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801122323) (lf 3490145) (lf 6493974574551758274586) (lf 46732801122323)) (node (lf 1369155862660481040) (lf 8855491081263790243864) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531272257522515988) (lf 8265123229802647207990) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438291535) (lf 1103503964429336596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119307817394327) (lf 954848888546885643) (lf 8560289163674697580624) (lf 119307817394327)) (node (lf 1126004372998078634) (lf 9371954881531346681884) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9150593986187843240088) (lf 9150539935839179931724) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8121147447) (lf 1130531060959739942) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 1117012562409111563) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 8486466138791496826924) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005191888) (lf 9371927891819419615318) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 8559982879317617229832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 3506491) (lf 8560027921910960783380) (lf 614411)) (node (lf 58827831877675) (lf 7822338305145354944536) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 9150593965840568942644) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 1130493675550572552) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235077) (lf 3539307) (lf 7969903254934091546656) (lf 117108257235077)) (node (lf 12282388643) (lf 8855211860285916020764) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 9371972910223507357750) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 1130531059885998102) (lf 7584211049) (lf 7584211049))) (node (node (lf 10404369013426366930954) (lf 1144008871808172043) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564855) (lf 6862999537914772619308) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029609626) (lf 8634103159368411021388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885984291) (lf 1117021358502264843) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 8486529189186280128556) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 9371999949413457674326) (lf 15369789635) (lf 15369789635)) (node (lf 3227913) (lf 8560289124092278980616) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3522841) (lf 7231799293808627335180) (lf 548875)) (node (lf 99517413499043) (lf 7822194189957278826520) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077577) (lf 8486322028001467220020) (lf 15638077577) (lf 15638077577)) (node (lf 9003056068993060733092) (lf 9150639022727563657306) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647215) (lf 3260747) (lf 8781623037976501747732) (lf 647215)) (node (lf 3020251173) (lf 8412679151501408124952) (lf 3020251173) (lf 3020251173)) (node (lf 12396716465226540220432) (lf 8486340043499488362550) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118207768879251) (lf 3416479) (lf 8560289140584953397286) (lf 118207768879251)) (node (lf 30239992635415) (lf 9150404801462079504412) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 9371909862027747311674) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 1130500274231050272) (lf 974931) (lf 974931))) (node (node (lf 1279039888305635340) (lf 1053942375476805643) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 8855256905078282829868) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520526) (lf 8486484175180238897236) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2007261) (lf 1130525565817438282) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 7305658327697637818380) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8486313005409049673752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 9150503893848021368884) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726957799) (lf 9371999954911015813216) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5570224147) (lf 3342681) (lf 7453367393773962166294) (lf 5570224147)) (node (lf 3154468903) (lf 8855446045267516456984) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8265096208204882935862) (lf 14295916739) (lf 14295916739)) (node (lf 827469) (lf 1130493676355878932) (lf 827469) (lf 827469))) (node (node (lf 48929945346057) (lf 981868287690473483) (lf 7969903274725300846660) (lf 48929945346057)) (node (lf 8120606745) (lf 8855401011470265925660) (lf 8120606745) (lf 8120606745)) (node (lf 14564384921) (lf 8855473085556978401338) (lf 14564384921) (lf 14564384921)) (node (lf 1859795) (lf 1130514568150859812) (lf 1859795) (lf 1859795))) (node (node (lf 990879889489035404) (lf 1080980466318344203) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565911115702276) (lf 8855355984270085161004) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332690018385) (lf 9150621005030519259220) (lf 53332690018385) (lf 53332690018385)) (node (lf 9408965512754617893054) (lf 5534689829625983565832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3375413) (lf 8191327223218675843084) (lf 581639)) (node (lf 15637815461) (lf 9371765728147973521432) (lf 15637815461) (lf 15637815461)) (node (lf 5436448837) (lf 9150548929844295155764) (lf 5436448837) (lf 5436448837)) (node (lf 66527500755045) (lf 9371999958209550696550) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3391845) (lf 8560009910810986151962) (lf 46732801187861)) (node (lf 1974449) (lf 9372026936926361485336) (lf 1974449) (lf 1974449)) (node (lf 117112149942421) (lf 8855419040162426601526) (lf 117112149942421) (lf 117112149942421)) (node (lf 110621361574202983892762670) (lf 1130491477466808342) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 720660063086346376) (lf 1144000075715018763) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 9150611967044938924060) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 8855401037858544992332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 7986798679) (lf 1130511270018580522) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164750401552) (lf 1117015860944044043) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125908377182341) (lf 9371909854331165917228) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397715736690848) (lf 8855446079352376918102) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 7453250299084138692628) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 8412634115505134338072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 8855464075059188760628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1908967) (lf 1130507969201946632) (lf 1908967) (lf 1908967))) (node (node (lf 117110136348821) (lf 3309935) (lf 8781623044573571514400) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 8043591149838238384156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 9371981917422762115126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129856716849) (lf 1130494776270176282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14698127515) (lf 954862082686615563) (lf 14698127515) (lf 14698127515)) (node (lf 140200551866551) (lf 8043591158634331406380) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 8634112166567665778764) (lf 14832853205) (lf 14832853205)) (node (lf 8121032793) (lf 1130512370872401982) (lf 8121032793) (lf 8121032793))) (node (node (lf 11476967587) (lf 1144050653250650123) (lf 11476967587) (lf 11476967587)) (node (lf 15637995717) (lf 9371972904725949218860) (lf 15637995717) (lf 15637995717)) (node (lf 15504007331) (lf 8412724223781565628506) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 6125012663782550487052) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 8412490000317058220056) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476048404616) (lf 9371765743541136310324) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 61029942616163) (lf 9372063002007264231514) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 3288473613) (lf 3244369) (lf 7969687076654419230742) (lf 3288473613)) (node (lf 97318390292621) (lf 9150548914451132366872) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 9371783759039157452854) (lf 132506252353741) (lf 132506252353741)) (node (lf 129207851638955) (lf 1130507969470382092) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14429642899) (lf 3441023) (lf 7453367404769078444074) (lf 14429642899)) (node (lf 105015642742935) (lf 8412634117704157593628) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 8855419042361449857082) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023669) (lf 1130514567882424352) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 918836583665713163) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8264979109117012951084) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 8412724220483030745172) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884563640414) (lf 1130531063778312272) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 7305676342096147333132) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 9371756720948718764056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 8265096207105371308084) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526599) (lf 8634112179761805312100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3473755) (lf 7674755344256643710998) (lf 14161191059)) (node (lf 7449468967) (lf 8634103130781108699160) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150539923744552026166) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929895) (lf 1130500273425743892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972893717) (lf 1080947480969019399) (lf 8191327255104513048646) (lf 5972893717)) (node (lf 34638576050203) (lf 8634058096983858167836) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 9371999934020294885434) (lf 123709622493337) (lf 123709622493337)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053))) (node (node (lf 1826977) (lf 1035945568885194763) (lf 1826977) (lf 1826977)) (node (lf 117111747289283) (lf 8265096202707324796972) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315920) (lf 9371999948313946046548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2105599) (lf 7969660047360073564168) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188959098322862084) (lf 3522869) (lf 6124994653782087483412) (lf 1188959098322862084)) (node (lf 127555161342116) (lf 8043618169236979400728) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301387) (lf 8634058110177997701172) (lf 121510062301387) (lf 121510062301387)) (node (lf 1621361843598311524) (lf 9150666053121420951658) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 117108257235091) (lf 3211625) (lf 7969876230037792391194) (lf 117108257235091)) (node (lf 3557187603) (lf 6862963500321660567580) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 8634085132875273601078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485287) (lf 1130500273559961622) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 972865490711117960) (lf 918828887084204043) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216672815) (lf 9150620974244193681436) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765570287405265141786) (lf 8634058123372137234508) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712130791) (lf 1130522265135022122) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319065) (lf 1080989262411497479) (lf 1319065) (lf 1319065)) (node (lf 12027664488512300269574) (lf 8634058105779951190060) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181475939) (lf 8855464093750886432854) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 8191147077034557440008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552835717) (lf 3547567) (lf 7969849205141493235732) (lf 112711552835717)) (node (lf 129205167038635) (lf 9150503878454858579992) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 8855473082258443518004) (lf 6376005711) (lf 6376005711)) (node (lf 16712016101) (lf 1130522262853320712) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230220957885309074) (lf 3424627) (lf 8560081973902582349860) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 8633886960198017777692) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 9150666024534118629430) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 1130511268944838682) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 1035926877187244043) (lf 12550627475) (lf 12550627475)) (node (lf 17248542897) (lf 8633886968994110799916) (lf 17248542897) (lf 17248542897)) (node (lf 15101305037) (lf 8855491109851092566092) (lf 15101305037) (lf 15101305037)) (node (lf 1153058410315284712) (lf 1130525565012131902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013854883) (lf 8043483061248158040088) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 8855491092258906521644) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335443) (lf 3473693) (lf 7453178237092054122508) (lf 1335443)) (node (lf 15369281669) (lf 9371720692151699734552) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 8855274923874838855732) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 9150612004428334268512) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 3424597) (lf 7969741119849947774998) (lf 5435957257)) (node (lf 96768634470564) (lf 8486484142194890063896) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839167571) (lf 8412634131997808754742) (lf 5839167571) (lf 5839167571)) (node (lf 1126029114627145898) (lf 1130514566540247052) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1253401) (lf 810731499300257799) (lf 7674737344151785357360) (lf 1253401)) (node (lf 1107989974220161190) (lf 8412670146501176623132) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 9150593969139103825978) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007219) (lf 1130525562998865952) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 1053944574500093963) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 9150422824656682041388) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 9150593983432754987092) (lf 15101321431) (lf 15101321431)) (node (lf 141304358887647) (lf 1130534363252768862) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7969786150348663422988) (lf 13221601413)) (node (lf 126456052375714) (lf 7896026202248525037592) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491853515) (lf 8855392017465150701620) (lf 128657491853515) (lf 128657491853515)) (node (lf 9076870068535266394310) (lf 8855491123045232099428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013756563) (lf 3318163) (lf 8781623039076013375510) (lf 12013756563)) (node (lf 1369155862660497452) (lf 8634112137980363456536) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1744981) (lf 8486466144289054965814) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 1103492969312894996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5972893705) (lf 774704900767711243) (lf 8191327257303536304202) (lf 5972893705)) (node (lf 1414162721943142426) (lf 8486511165991677591580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950553) (lf 8412670172889455689804) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 1130512369261789222) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 1035947767908483083) (lf 1564823) (lf 1564823)) (node (lf 15369609413) (lf 9150539918246993887276) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179297) (lf 8412697199984778100822) (lf 123710025179297) (lf 123710025179297)) (node (lf 17248952545) (lf 7969669054559328321544) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1253513) (lf 3309881) (lf 7969714097152671875092) (lf 1253513)) (node (lf 127555161325704) (lf 8633913979596758794264) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793849485) (lf 8412724202890844700724) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835916005) (lf 1130480481410842632) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 86321931657349) (lf 3391851) (lf 8560289133987883630618) (lf 86321931657349)) (node (lf 12550840499) (lf 8043555121041219354652) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 8486529194683838267446) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139654084813034) (lf 1130514567211335702) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 50031738724379) (lf 1008900880973791243) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070832541742) (lf 9371999917527620468764) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 122610245001371) (lf 8634085144969901506636) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783959) (lf 1130507971886301232) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813469) (lf 1053968763756265483) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8634085127377715462188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913024035) (lf 9150621006130030886998) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 8781541966586139164680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112161729912964) (lf 3162439) (lf 8560172037099036901396) (lf 112161729912964)) (node (lf 128655344107691) (lf 8412670144302153367576) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449731147) (lf 9150639001836842729524) (lf 7449731147) (lf 7449731147)) (node (lf 16712081641) (lf 1130534357481406472) (lf 16712081641) (lf 16712081641))) (node (node (lf 1237015) (lf 3375481) (lf 8781695104366632828964) (lf 1237015)) (node (lf 134152566751380) (lf 7527091322972686172188) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 8412634134196832010298) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132506789224625) (lf 1130522264061280282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983818403986) (lf 1116991671687872523) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17181425840) (lf 6863008545114027376684) (lf 17181425840) (lf 17181425840)) (node (lf 14832738461) (lf 9372026965513663807564) (lf 14832738461) (lf 14832738461)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 8633778871607937433624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335813) (lf 9372026947921477763116) (lf 14564335813) (lf 14564335813)) (node (lf 7047258181) (lf 8855464095949909688410) (lf 7047258181) (lf 7047258181)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 8781316788803793485836) (lf 548869)) (node (lf 11611185315) (lf 6715389545532692463640) (lf 11611185315) (lf 11611185315)) (node (lf 15637979273) (lf 8043600170231632674868) (lf 15637979273) (lf 15637979273)) (node (lf 128108474179749) (lf 9150621008329054142554) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 3342663) (lf 8191291198819703324692) (lf 647185)) (node (lf 26941055131661) (lf 9371900836136794882072) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7896044233139708969014) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449960523) (lf 1103469879031496716) (lf 7449960523) (lf 7449960523))) (node (node (lf 10256777044238822162438) (lf 3506553) (lf 7969930279830390702118) (lf 10256777044238822162438)) (node (lf 4228309031) (lf 8486322014807327686684) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 9150539925943575281722) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153054011731607728) (lf 1130493677161185312) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143888187405) (lf 1008906378532012043) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8264961094718503436332) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 9150548947436481200212) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)))) (node (node (node (lf 872488965) (lf 3244321) (lf 7969732107153134878732) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8043591147639215128600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 8486421107193269551156) (lf 58829979607107) (lf 58829979607107)) (node (lf 108203214782563847118798886) (lf 9371981940512506298464) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 3408215) (lf 8560081966206000955414) (lf 1543675923)) (node (lf 3288719399) (lf 8412724187497681911832) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 9371864823832450269238) (lf 5839151123) (lf 5839151123)) (node (lf 925797) (lf 1130485979774369812) (lf 925797) (lf 925797))) (node (node (lf 2214797335) (lf 918817891967762443) (lf 8560289146082511536176) (lf 2214797335)) (node (lf 3691421721) (lf 9371900838335818137628) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930391) (lf 9150611983537613340730) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056419) (lf 1130500274499485732) (lf 2056419) (lf 2056419))) (node (node (lf 990879889489084564) (lf 1008922871206674443) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 8412634126500250615852) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114587351) (lf 9371972926716181774420) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7231754255613330292744) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 73735) (lf 3260721) (lf 8781541968785162420236) (lf 73735)) (node (lf 15637815463) (lf 8633895965198249279512) (lf 15637815463) (lf 15637815463)) (node (lf 5436448843) (lf 8412679166894570913844) (lf 5436448843) (lf 5436448843)) (node (lf 9076870067985174806694) (lf 9372063007504822370404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3514795) (lf 7453205266386399789082) (lf 29139004497941)) (node (lf 1450157) (lf 9150638986443679940632) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 8412697182392592056374) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438291503) (lf 1130525562193559572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954912905) (lf 1035913683047514123) (lf 8560289168072744091736) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 8486529180390187106332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 9371900864724097204300) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 1130534359494672422) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528777241) (lf 1144034160575987723) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 8634040091381441675308) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 8412724221582542372950) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195139) (lf 7969714090555602108424) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155085) (lf 3522875) (lf 7969741118750436147220) (lf 1155085)) (node (lf 58827831894059) (lf 7896125281440327368728) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 9371954894725486215220) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175145191) (lf 1130494775062216712) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136316053) (lf 3162479) (lf 8191264183819008819232) (lf 117110136316053)) (node (lf 12282388627) (lf 9150359765465805717532) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 8634112154473037873206) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211025) (lf 1130534358420930582) (lf 7584211025) (lf 7584211025))) (node (node (lf 10404369013426299748362) (lf 819754091852234763) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325175) (lf 7527082324569524437036) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 8855464088253328293964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372063017957162926262) (lf 1130531061630828592) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2886000675) (lf 1144042956669141003) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 8634103141776224976940) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369789603) (lf 9150666042126304673878) (lf 15369789603) (lf 15369789603)) (node (lf 3260681) (lf 8781695088973470040072) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 7453160222693544607756) (lf 286739)) (node (lf 125905692565667) (lf 7895981166252251250712) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143113) (lf 8633895980591412068404) (lf 15638143113) (lf 15638143113)) (node (lf 1099004218327990436) (lf 9371999951612480929882) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9961593105863934033926) (lf 3457357) (lf 8560289130689348747284) (lf 9961593105863934033926)) (node (lf 26941055082509) (lf 8486466127796380549144) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 8633913996089433210934) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13355938164155175485482) (lf 1103475376589717516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12282175639) (lf 3359103) (lf 8781650069469870669862) (lf 12282175639)) (node (lf 34638307581975) (lf 7527109337371195686940) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 8265123232001670463546) (lf 53332287348761) (lf 53332287348761)) (node (lf 811091) (lf 1130507970812559392) (lf 811091) (lf 811091))) (node (node (lf 1279038238836817932) (lf 1080963973643681803) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 9150404810258172526636) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932669026382) (lf 8634058127770183745620) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 140754267570396) (lf 1130531063375659082) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 7453232280287582666764) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8633886957998994522136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 9371864822732938641460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777095) (lf 9150666047623862812768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10134659219) (lf 3359067) (lf 7674728322658879438870) (lf 10134659219)) (node (lf 4228243499) (lf 9150593950447406153752) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8412670160794827784246) (lf 14295916691) (lf 14295916691)) (node (lf 827437) (lf 1130494775867523092) (lf 827437) (lf 827437))) (node (node (lf 5972893719) (lf 1008889885857349643) (lf 8191291225207982391364) (lf 5972893719)) (node (lf 171527438237720) (lf 9150548916650155622428) (lf 171527438237720) (lf 171527438237720)) (node (lf 136903762043033) (lf 9150620990736868098106) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 1319067) (lf 1117009263874179083) (lf 1319067) (lf 1319067)) (node (lf 13758931139) (lf 9150503889449974857772) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 9371981933915436531796) (lf 53332690018337) (lf 53332690018337)) (node (lf 17249067257) (lf 5903624711100845686792) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1122313) (lf 3391797) (lf 8560262104693537964044) (lf 1122313)) (node (lf 15637717129) (lf 7527109335172172431384) (lf 15637717129) (lf 15637717129)) (node (lf 44535388872717) (lf 9371909858729212428340) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801122309) (lf 3424615) (lf 7453250302382673575962) (lf 46732801122309)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 9150566945342316298294) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090855) (lf 1130493676490096662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972865490711134356) (lf 810742494416699403) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576148527) (lf 9371972895929856196636) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275482) (lf 9150548943038434689100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 7986798647) (lf 1130512369530224682) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455625232) (lf 1144037459110920203) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412670172895966150788) (lf 8265123224305089069100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746396616225063072) (lf 9150593984532266614870) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260675) (lf 8560036922513145774088) (lf 3260675) (lf 3260675)))) (node (node (node (lf 81000834017446539126980612) (lf 3277119) (lf 7969759133148945661972) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8486421091800106762264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989720716) (lf 9150611980239078457396) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905372803301) (lf 1130512367248523272) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136283269) (lf 3482023) (lf 7969759141945038684196) (lf 117110136283269)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 8855491097756464660534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584161873) (lf 1130496975293464602) (lf 7584161873) (lf 7584161873))) (node (node (lf 102814874558611) (lf 963869282075574283) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 8264952087519248678956) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 8855473095452583051340) (lf 14832853197) (lf 14832853197)) (node (lf 1693419988264484952) (lf 1130514569895690302) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013838499) (lf 6346382606463792283672) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 8634112148975479734316) (lf 13356277897) (lf 13356277897)) (node (lf 15772442819) (lf 8486511200076538052698) (lf 15772442819) (lf 15772442819)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 6272586616372495335436) (lf 1204357)) (node (lf 15369347237) (lf 8633850929201975492632) (lf 15369347237) (lf 15369347237)) (node (lf 1044953874094915720) (lf 8264979113515059462196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 57731273482311) (lf 8486529217773582450784) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5435957261) (lf 3342673) (lf 6493974572352735019030) (lf 5435957261)) (node (lf 95119232770189) (lf 9371909843336049639448) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 7822338321638029361206) (lf 16175079633) (lf 16175079633)) (node (lf 1126030764498763978) (lf 1130511268005314572) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 118209782145171) (lf 3473791) (lf 7969876238833885413418) (lf 118209782145171)) (node (lf 135802505322647) (lf 8855355975473992138780) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 9150566947541339553850) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 1130517866417356832) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682651) (lf 954865381221548043) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 8412553061706957799468) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862875) (lf 8486511196778003169364) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884563640382) (lf 1130534362313244752) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 7453250294686092181516) (lf 10000343173)) (node (lf 12282290339) (lf 6863008534118911098904) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 8412670159695316156468) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941383) (lf 8855473108646722584676) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403111059) (lf 3490139) (lf 8191264178321450680342) (lf 10403111059)) (node (lf 7449600047) (lf 8855464059666025971736) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 8043744286519220420662) (lf 14698569923) (lf 14698569923)) (node (lf 69826572574827) (lf 1130507970007253012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214797321) (lf 1080947480969019403) (lf 8560262136579375169606) (lf 2214797321)) (node (lf 1414164371814629418) (lf 8855419025868775440412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885013) (lf 9150666026733141884986) (lf 16711885013) (lf 16711885013)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269))) (node (node (lf 1269911) (lf 1053959967663112203) (lf 1269911) (lf 1269911)) (node (lf 125907840311491) (lf 8412670155297269645356) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 9150666041026793046100) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17249018097) (lf 5682272789415183171592) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1188963496369373188) (lf 3178809) (lf 7969669061156398088212) (lf 1188963496369373188)) (node (lf 1044931881714614408) (lf 8264979098121896673304) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082829) (lf 8855419039062914973748) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098150) (lf 9372026982006338224234) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 99516339626131) (lf 3228009) (lf 7969885237237047148570) (lf 99516339626131)) (node (lf 3959873587) (lf 7527046286976412385308) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 8855446061760190873654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 1130507970141470742) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 954857684640038923) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849198) (lf 9371981903129110954012) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610379350219) (lf 9150566957436944203852) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130775) (lf 1130525563669954602) (lf 16712130775) (lf 16712130775))) (node (node (lf 1843361) (lf 1080989262411497483) (lf 1843361) (lf 1843361)) (node (lf 12027736546106338197510) (lf 8855419034664868462636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778806307) (lf 9150611998930776129622) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 7305793440084505690132) (lf 112711552966797)) (node (lf 129205167022243) (lf 7896161310237346398232) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 9150620987438333214772) (lf 7449747535) (lf 7449747535)) (node (lf 16712016101) (lf 1103503963624030216) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 8191327236412815376420) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 8855247889082935050268) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 9372026953419035902006) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192074417) (lf 1130512368456482842) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698111123) (lf 1053941275965161483) (lf 14698111123) (lf 14698111123)) (node (lf 17248542881) (lf 8855247897879028072492) (lf 17248542881) (lf 17248542881)) (node (lf 15101304989) (lf 9150639015030982262860) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315284696) (lf 1130531062570352702) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 15235080355) (lf 8264843990133075312664) (lf 15235080355) (lf 15235080355)) (node (lf 15638143175) (lf 9150638997438796218412) (lf 15638143175) (lf 15638143175)) (node (lf 7047258211) (lf 9371954915616207143002) (lf 7047258211) (lf 7047258211)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 8191048000041778364428) (lf 1597587)) (node (lf 99517413499013) (lf 6715425574329711493144) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029808365639) (lf 9371972933313251541088) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604689) (lf 3473749) (lf 8191102048734865047574) (lf 3288604689)) (node (lf 96768634470540) (lf 8634058094784834912280) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 8486421108292781178934) (lf 6107603027) (lf 6107603027)) (node (lf 925803) (lf 1130517865075179532) (lf 925803) (lf 925803))) (node (node (lf 18143619768341) (lf 810731499300257803) (lf 7969885249331675054128) (lf 18143619768341)) (node (lf 1107989974220161174) (lf 8486457122796149047324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 9371954898024021098554) (lf 14564384981) (lf 14564384981)) (node (lf 2056439) (lf 1130531060557086752) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1116994970222805003) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 8486529211176512684116) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388959) (lf 1130534363923857512) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 8560081960708442816524) (lf 11074183301)) (node (lf 11879637157) (lf 8043600154838469885976) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173263995074) (lf 9150539922645040398388) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076870068535266394278) (lf 9150639028225121796196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 8560289131788860375062) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 8855473066865280729112) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 8855401025763917086774) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438324327) (lf 1130514567077117972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84628054144109948558278664) (lf 810733698323546123) (lf 8560262138778398425162) (lf 84628054144109948558278664)) (node (lf 11584834533905444192282) (lf 8634085118581622439964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272217) (lf 8486457149184428113996) (lf 15101272217) (lf 15101272217)) (node (lf 8523817079) (lf 1130514568285077542) (lf 8523817079) (lf 8523817079))) (node (node (lf 1826967) (lf 1053962166686400519) (lf 1826967) (lf 1826967)) (node (lf 13758931077) (lf 8043744281021662281772) (lf 13758931077) (lf 13758931077)) (node (lf 123709890896033) (lf 8634058128869695373398) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105585) (lf 8191029983444245594120) (lf 2105585) (lf 2105585)))) (node (node (node (lf 106507) (lf 3359035) (lf 8191075026037589147668) (lf 106507)) (node (lf 1400875) (lf 8855274908481676066840) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8486511179185817124916) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257893) (lf 1130485978969063432) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516339658901) (lf 3441003) (lf 7674728328156437577760) (lf 99516339658901)) (node (lf 12148170915) (lf 8264916049926136627228) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 8634103147273783115830) (lf 1761367) (lf 1761367)) (node (lf 139654084813030) (lf 1130517865746268182) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 50031738707987) (lf 1026915279751708683) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325111) (lf 9150666010240467468316) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 8855446073854818779212) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783927) (lf 1130512369932877872) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813465) (lf 1080990361923141643) (lf 15100813465) (lf 15100813465)) (node (lf 14430036163) (lf 8855446056262632734764) (lf 14430036163) (lf 14430036163)) (node (lf 106993846205060452603936802) (lf 9371981935014948159574) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3383707) (lf 7674755336560062316552) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161730035853) (lf 3211591) (lf 7674737328758622568468) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 8486457120597125791768) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 9371999930721760002100) (lf 6375989319) (lf 6375989319)) (node (lf 1974505) (lf 1103463281961631756) (lf 1974505) (lf 1974505))) (node (node (lf 47832447000599) (lf 3408249) (lf 7969786164642314584102) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 7822239228152575868956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 8486421110491804434490) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419117745) (lf 1103503964831989786) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286173) (lf 1144013269854748683) (lf 1286173) (lf 1286173)) (node (lf 17181425824) (lf 7527091331768779194412) (lf 17181425824) (lf 17181425824)) (node (lf 8265136760400524181660) (lf 8265105231896812109908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056427) (lf 1130514570432561222) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 8855139800492854706200) (lf 1351717) (lf 1351717)) (node (lf 15638077637) (lf 9372062976718496792620) (lf 15638077637) (lf 15638077637)) (node (lf 57731139018789) (lf 9150612001129799385178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 7674512144379207122956) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p41165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48864848800a43f05fc0c0807900723ab2902c04924094876024802b0132486e0928add80a2023c56e87e0a43306cc905481591d62052909c1b3070522363c1877f2429098e3c1877f04c622348b39213242f0a7490ac1f30501484e1638262a4230794031846108ae3df47c8803307120052907c61307b9459e1319167058e3da28b3cf4704c60a0c0dc8f0500c2459c907809f03663c828b3d15922cd483e153804b23d922364468263052e3d6c03182991ed20a940e08f9d22b206f4773804903663c8404f808f0fea1f14421828305751826304882ea3e347b48ac91f0a41b2424417520b8f0a0e0a904c90b1021223613182c70f061dfc14f82a30f9307b414042638366098a2a4c90910f910a6239804d011e1fd43fc87c50f9a2244440848b0b060f52131c54923fe3d6c0318f21038206f40dc8f9d1dce3c148ac812723d202ac1318093013202847528e7d1f2e00d403e844308ae11847c88f7d0a960e240b18429102a23ac44642638156012403187830f021dfc3be87c9011e09841318d3502c2344c40785850f8a208c0e647c9815601243e452078396023c56e8822a40b02ac04787c98fea1fdc3fc87c50f921f344118811100a07340b185830205480e3e687e500b1480640391f791d620d24acc10100a21f46400860992121f822a4c5490f0225648ff8f5b0efe1ca438f81c1037a06e40d98f9d1dce3c1405587d11f2246247c3850309ce2efa2a4d1f70c1215243be877f0d422fe28ffc7830efe09f28fec457087947ee40481e7045a47e63ea8836a3ef1e1c3c287810efe1ca438f81c1037a06e40d98f9d1e0a3c842c485850a9647a47c89189087a140c56d8bc10352115c2e551f59226237648688dca3e720dc04787d50ff947c60da8f9ca3df079c11651ed8576023c5c9c84315bb24243fa47d19e0a3c848f4915900c21e1c3c187810efe152c5ea8b9304ce2b740b181a9034e204440a803900fa1f243e884430fee2234214808f071202847be84611f2d47a60bf818103063b2475291e7807201e28acc7810efe11fc23d8bd39f0e46247c846098c121e1438f87170eea19d4304c6790c111f7e39f87970c5345643b746098c521e1439387170c12479c5e987df07fa1c025e9cf9f0e2e1c9c304871f0c9e2f4c1f5863c8fbf1e043bf8bf517ae0ef41d987df17592f4e3c0877f17de2f4c1de83b30fbe2ea28f3c7270e2e18243c08bd90efe2fdc1de83b323cd18a6314877f23d219d43388bf723d71a7c5fd51e98f0a1e043bf87270e3e1c5c3048773077a0ecc5fb8bd923cf2ebc3efc43f08463e423ecc7870e521c5c3ec47db8436461a3ecc3c109a918a67cd876d0cf23e7a2a4c77d069a2fb42a487d917d61cfc3cb890f0fbe23f48f38f9b037a1f6c3b686288fb71cac38f83208c533e7c2a487d917d61df45f6834d0e7e1e5c48787df11fa479c48a87db119e08a418a91e907a218cc3148be4a3d33b9c7cd87290e3e13fc7c384e51785479e3be8bed0e7e1c9c38f85050ede19248f3823b0c7d1f663ec91e88a9347a42a487d917d547a63c08bd10efa2fb45ed858522cf07047ce47d98efa1e045e88bed0f0e1e140e081d71f3a17242c48527178515263bf8be70f022f443c18b9717121df45f6834d0e961e5c48987d911e60b5c3c1877f04fa3d6c0e081b91f3a3c142a49166a3cf1df45f6834d17ca1d1c3bf8be70d7e1e5c48787df11fa1dbc324864f17d21e143bf877d059a47963708702a3c71ec436987a6a3c31ce41dd857909a907de0fa81f70e65477e3a987350d02464a3eec7dd120d47760e385b6a3b7044c19051d982ba062a8ebc73f0f31213e486884ea3ab037c8e9c73b05b60bf28e8c7592379473e0f88022a39b1d2c3cc51cb81be1cd416e82fca39319ec38051c79136243446051c58e7212a4291857b01c2135a8e1c49f0989470624e91a2a37f1d5c29591bd8f761dde39a877691eb23d438951bb90362276481889c915f22bc4888816a3731df43a987a68cc71cd433187550ee946de45b88c710c946d644c91b3922222ba8d8c8af122223f28d7c7350cf61dca8d6c54f23571c4c459890311e946a627491a79132229648888a4a34b1e0c1a3834905d209ea428c90310a117ce00e801f0be5468e3a8850f01fe13aa8d0c7270e3245928cfc579078e119a8cec56f086a119a8cdc76f233316d48cbc9011206230a8cac7370c11464e3d78774a3230d2c8c7c1ed04f546361b18346a3170e5421c5189872a11028c3c73b05f546160a080af01e1460e8c191850c9619446b851859af619346b751839ad2359c3278d62a30320bc484884286971e0c1a54869921221a28bfc77d0f6a1e3a8bec8eb100d45ee16e82fa83e307bc0f88732897702d425d51798e421cb427e477b8f761dea8bbc7550ef116e62c285b8a2eb02bc07951738aea11ba8b8c53d0ef545be39a877a8b871cd43a987768a03242444844fb8a021c8c27d45bf8b8616fc3c7516d9ce2152c73c516b87d213ea8b4c38f08a610e2108c2250422008a8b3c7450d161c4a8b2c57d0f1d458e0f98278919b243446651618e521c6c8afc5750f1d45762118552a2b718ec8a7515991fa455e488890ea2ab45546cd85091b99455628685131b09454e25684af004545468a886a5043631ea8a8c21704362dda8a7c1f3047945362c184a50a99) (q (ReplayFast.packedGroup 6 0x21ee47d887aa5971ffc1ed888790e6221a964c77f0f060a5413e52c78dee1b7292fd25f011d4b1648587f7011d1406047848f0a021fd293fcf49066a3d72108c3b304213c663bf8783052609fa770d27f03953ad678c8ee09d5b0cd40b04029804e00a47568e8125663ad2961c0ab02014b0625285830a9d4afe2c18e1ea57b244c430c90d10c14aee02380990396040495cd233104d4ade40388eb11060f6a95ac8fb11020f5a959c29924cd1f563ea8896964327f45178c3b01922bd24fec9fd018e032c59049fd950203344fe52b1838a0dfa420c841002a1f4e45e87d2a55b3b8c3c98ee69e333c6476681391cbd3c6609681291cc53b867708f19024a39d20a3c785028e0dfa0a0c78502820dfa955c6f90db94a9e1f185028fbb1f744505291922622c648688b09203240c48052878ffa023a8b3cef3036e3b5a754c34d06fd348e45588c71231226e486889a97331e141bf483188823dba130c2811e9505160a28261255d1b66025877f0f0647bc116924d1ddd09860a281b925123bc20a2c14504c206e40a28b9904c20dcc3c0877f1dd20b1c16681bd03822f548ff8bf51d963c0477781270b12161436c8a17178e2f74122852902a51b663be877f1dda0ab441886130d761b648b34b998efa1dfc1638bf884c30b1c130428d84760c72130d2a11de6098438b872b0e4e1c7c3be877f17f20d445c582cd17ea0c7411f824704763c0c3058bef0c962f9a130c77f0f060b1c5cc41459a4606e46918261028a0a340de8ea8851b1c5c39587270efe1e0c11f82471dd60bec305828d18353aa6765872b0e3e1dfc3c18eed06420c2c6474d2384c205149508ef30efe1e0c14187170e5609f47778d23254e3bac17d828b18363aa47424d238efe0a0c3c1827d1dde1cac38f8c8f255a08fc18e428d8402348a130d219255d05160a281b9028a4a1c395871f0efa1dfc1308cf324320dcc94887170e561c9c3be877f241608fc1238eeb05f64aaa130c28323fe3bbc1468260a53b1d242c3879884c30a0c0a291ff1dde098491292871dd606f476587810efe07040d98f011dd2049c94e836519954a7602485890b16041440388eb0ff620d404791ef01323bb41208e60828b4a1c0a28ef3036e3b5c024828323fe3d2c13092b11e7247bc41b88bd10121e043bf872b0e3e0c94665929d037606bc7ba8f0f0b12049c08252b1836e1cac38f8785063e0df438b872b0e4e1dfc11f82471e520bec3058c0f0402337a943d2a3250d4a967b7847d1ef14a8e0dc92a0a50f05141418ef323fe3bbc91281bd04c23b2c1858ef30efa06cc77481c11e0206f476587850efe3bb41c182cd047e091436e8eeb1cc2098c241921c828b0d340a292a105061dfc3c1827d1ddd05161a6826125464a940a25235805a01520a2d2ad05061c5c395871f0f0a1dfc91a92af049608fc1268e61063a3bb43ba8f03008e47bc678837f106e0cb43b688bd148e3bf4404814502924a1c76552af8f0a0df291ac78506fa1c5c395871f0f0a1dfc11f824d063a1dd47818c0f19e20b3410d92350ca2337a956c2830e2e1cac393871f0f0a1dfc775828505163bc474282fb255a0c7411d82470eea3c0c3058ea918d631cc3268c7c9d530a0c3c28ea8a55b1e143bf8c0f1d530dfc17a92231d514aae63f860b04023902954c31d047e0df2952d2a306a24a94953c34d0f0a0df411f83071dd94a9638b872b0e4e1df43bf8eeb230e31fc1008e410c1619dc1948e58a5470d34950c785253f06bc1bf529d8e561c7c3be877f063e33ca94dc1b7063d4a6616b835106714a5e230807c921f244448791d6a52b3bbc3468ef8a2db45b473052938e561c7c948c1bd06414a3e393871f0efa1dfc37086dd0cce190a946c66d0c854a2e0028054a5130ae490c527788fe11ec93b4187a512061c74081811d09061e0c381831d514a267558ee9030a3a22943c1010156029c754483b921220ea942c7810efe3d448c48f4ea5071e043bf843d24e2110c013806ca50323ec419527f904e49f647d87e4a4f701840dc8eeca4f304940e552779e7e462479e52758092023c918810690bf244442f4f858c36188c7c252738616339a938c7810efe462421e8e9908ae3e02937c4e31b7d49b63bf877d19e633bc35d8ce6a4d73cfc3118f7ea4d31e043bf8eed1df2188c8c48ef6a4cf00ec03c483180c6012c0f3924b04d620c4485883ca45f48bc419526583ba0e0a931c04b249549860c1808f00da497e3fa89090fd9497601a8078a4b71e0c3bf877d1a621adc69552598d6e2fc2914c47d09023dfa3ebc8870fab023c3eb87fe8f8b20bc41b87c50faa1f844429228a4af1fe404747cd811e1fd43fc87c50f9a1f844409229a452015292ac8fb1101494e41b88bd11094946025804d1e79493e117924d83c20a02925c1e7045d47f63c0877f23f949261c584e707b9491e31183d6a48b1e043bf847d09023d848c48f5ea4871a341c5854b085d49068c48f82a47f02ac0dc8eeea47b3bdc8c48ef8a47702ac91652398092026c095808f0fea1fe43e287cd0fc2201491bc05100060402160c2c1011d48d63c1877f19222e341328ceea45b48b4047523391f62012918c805245f23ec3fc522d8ff645f4080522b89ce36fa160c7fd058221263ea8848a453001c1eb52278d1a3b72912c06100c63bba911c19d23cd) (ReplayFast.packedGroup 6 0x3b4c0f3833506b209bc3608ee70dc21b7437b86f90c863b7c8c484711db91f2695181bf1d9601840da8ecd01321dfc3c1827d25920a0c9868e828db3011c395871f01fa1fc440091f7069a0acc18783250db23ad48f680910f9206d48f8924d1d1220cc96488fb1e16321e43693248f930c3c159834d01fa4a8c02381c30f923d94751812b25924b0c8fd8f568f9302ac18782b3008e1dfc3c18c87066a4b5411681e103c60a043e48f251d224bb60e992b2a5ab1e0441b8833117a23ec404886d020e0d6c2c3858903ae33128f6c30f056604ac4ac51818f021dfc23e848125ad3ad63f8880123ee0c3c07e872b0e3e0d3419286d90566011c15c809b23023ad48f891ed1f3947c61a68785036a0e028f6c06105661e043be877f0f0647b47ab8335191232549828c8ea3db1e043bf8783050209f40108283088247b423e8f8c9d6b011c159830f0136460436c806125463ad464391f10f26120c96a51f18efe1e0c8f892cf050609f28c0c77d0efe1b8436e86130dc6460411946d985664a8c3be877f1d5e1b6441b882f106622f448488fb0ffa1fa4421886d06b61e4c78286dd0dc64c449768ef0a6231dfc3be86dd2546011c37c8efb013a11d4047800100a9321e3c08783190e32228fbd2a323ee3bcc3f88f0f100203f4395871f064a4c5c9889308a6570a9c3be877f0dc21b7430986e3045e46068c082c2a3ef1fc498b930910021df43bf81b326560a9c15682b51e1a3c2c79091f723fd4cae9518ee906163ad2994c2811e154c5e0da81c11e1d4c46185931091e724344798712a62309840558061008e1e043be877f262208b441b88bd0ffa20249618107025a139c7b98f6d23123dbc23d854b011e334404e85871ee2170466253118efa1dfc3c182a7055a0ad47ae8f4b1ef209f48fbc2c90db93ad602380ab23ee3c5423d806101fa013c9268837117a1ff4404808f2586041c04e8eb509ce3c5c1f88f12a3ef1e043bf878323121104789802109ce0a040838f0b100e0ab48fb91eea6133dd40d98f1ca60b1e043bf9305046620dc45e87fd011e10943608f8d1f3a462494753058efa1dfc30986bf0dc23e7293dc28304d13abe78081b51dd1321e2c080fd0e3e1df43c18729192a16142c48c8b190e149427e48018fe23c240da8f4324ee06cc79c92a31dda0184023877d0efe1e0c4008f470dba1b8c7578f3504fa0a0c1658f3701360aa41604eafa5463bb407e87f11e1206cc79c83350e561c7c192878303aa0c240958a3690031fc478481b51e8603f40d98f390e561c7c19292a31dda1e043be877f0f061ca43c988011e6a0cd464a8d1903aa152c5318f3f01fe46242818d0c90031fc478481b51e8603f40d98f390f261cac38f832525463bb43c0877d0efe1e0c140802108823cfc2a5830919a11fc69518099024a1fc40e088011dda49ec7a1920b260a3d1c16392770efe1e0c13e8f35056248140bf818103063abc8f38e8ca60b1df43bf82cd0db9482e0e2920aa5770a0c8f348018616049404c92a3262620049888ef11dd63c6498b8eee90034c4c0928099008e018405592c3257620044038183121223ac3f087fb106a4c8c9829308a647011c98a5305824a02649828e8b1e323a4498bc2ad12b11fc609280992546011c98b87f126264c8c7798f5d01564b0c95d880102fe060c4848e950fc2014c959802b1e514c8e98b87f1024a026415989588fe34c5c0e280fd2546070c0928099008e3bb479c80ab25861fc495d88051d1a05fc0c088fb1d5e21b48f393231e6a4c9e1579325866a0d5a98bc30b262d4c8e141804725920a5c79b8f23055200ac15d8051264349f442247f1a5463bb403081250132011c3bf87830306072c98f8829066a23ac79a87f104fa0a0c013806aa63f02ac030882502c14c769518ef3015601840e280fd0386049404c80470f0e1e043be87850efe014c3f089090f86200400a8103070a137c22085a91ede173c1c4838b1ed60fac7b642618efe1e0c0f081e704c14c6e230807a904b1e043be8813102223ec4858805104a040c0e6c1cd2633137c2d585a8a62f0c2479c531580560142986c02726194c4609280992546011c3be877f03c6256491b82b5117a3c1441b9310a627049404c82a712b14c46118930f8c261b82986c18300d54c2e7ad8f191e654c263be877f0f92079c156808f046a491430993078dc23da2982c1250132011c3be877f12b2014415382ad056a001401587c904624b2430986e11eb54c0e0238052a6034bac7bf52ff855e0a947ae52fd8efa1dfc23c847d1f063e7497dc63b0dc14be67ce92f78d1a3e3297ac82503954bce02392f1805a014a93bc7810efe49da977c2b71eb54bb604d82c2a5d7124c21e52e9808e1e043bf8f2d23121104795838525cf139c1ea520f8f021dfc7b7918908823db4010838509ce483c11e52e589ce3432971c3091e954b861848f78a5bf16c424752dd8efa1dfc31886e0a49b1dfc3c191ef045a49347854959808e48dc45e8837045a003c0028958a5b749347ab5237808e1fa44049236a5b3120c8ac522fa45e08ca78fcf1f0dee3c8296bcf1523123c4a96ac08f06b61fec475886ea5a73c2c78c8f06a5a34b247414f278f021dfc23d847f1dba462476d47c98efe1e0c79387c91e914b3e9678f049e3307b478c52cf866a3d6a966c4411ec1))) (q (ReplayFast.packedGroup 6 0x1dfc23d847f247918be79b877d0efe10a437086130dba1fcc0d880470f02018431786d90faa47cc23d847f25ad1f5604d809d1e1a1be478b46d98efe1e0c0f081e7265118be03086d91e6e1df43bf84290dc2184c36e80470f021c9c38f8783013218bc324864307a246243ea81e1001e00140f38281250a11ec2a5808f0fea1fdc3fc87fb1212242c47d88eb0fc2204441988bb00a2059c0b1823306a2071c2c747d58dc647cc117847508f620bc7c489090df2210c1618f608c5f02640308f370efa1dfc21486e10c261b7402387d503c647cc23a862f0fe21be47ca47d58132018436c8f370efe1df421486dd0dc61fcc0d887c9008e3cc431787d5011e2e4c161462f8efa1dfc370878308f611fc317932b03c2079c14092848c5f3d9c3178f5e8fab4a8c2148f0300c21fcc0d886b30efe1df436e8f1f1e6e011c3ea8f629e073bc43f88f029e3f3c7c7864f638efe1df421486dd0dc61fcc0d887c91e623d9c37a92df1ec53cc63bf877d0dba1b843c387810e4e1c7c3c287830fe21be43218f310b963e548c48f190b623e3c7ac854b066a343a36ccf370efa1dfc21486e10c261fcc0d881bd0f921b6402391671e1e09847ba8061013247cc923c7810efe11ec23f8f6f23123db279bc77f0efa10a436e87f3037a1e0c79b82b3054e0ab47a58ee51eb93cde3bf877d08521b743f981bd0f063ce415782a91e6a3cdc772c2c904f910a63f981bd0852200640082b5056e3ce2400cf4705663de2214cee50fe606c40de87c92546011c3bf878310023d1c7828f211ef23e748ac8061011e1fd448487e108523d6c14081ed1e6604dc9914429a5463c14030804722b2023c3fb890b107a20443c0877f066a079c134828323d205840b280110006152c7c89189087a3e1c22192611d4a47f42148f9690033b943f981bd0f924a8c3c0877f10023d0c7ba8f01249a3d5c19a924708fa1204920d2411f19491e9268f5703ce4a8c7808061008e1e043bf808f0fee1fe448588fb107a2204137868d1f1a46242208f83070a491a926d2a31e02018402387810efe1e0c140802103da11047978f8d005611f48f848018fe606c40de878510020e0279dc54b1ec120062418ee52546011c3c0877f1e76051492692251dde4a54047868d231211043fc926910023bda926d2a3008e4b24742805f004e47c604787f512121f8402a4f3b89063b943f981b1037a011c3bf878300c2023c3fa87f90ff6242447d88eb0fc2220441988bb1e7647c49278f091e1e3c5478592d30f26152c14093230b260074926811d09be0c0c08d524f89063b940238061011e1fe447d88811e7647c43fd88eb11761fd448487e10fda1fcc0de877f0f06493c982879325a2152c7a8827d25920a0c9868e9ca60b01843bf87831e9609f49648283261a3a52968cee50fe606c42c785af0b624b447a792d59eaa0fc47a952d1a5461e1c3c0877d25923c640d48b39038e060c9918e8aa49f120c772804700c2023c3fc88fb11023cec8f887f71216222c3f981bd0e4e1c7c1e88647249e3cfc2a5838b258f1a1c217524f8906011c030808f0ff223ec419877f0f06188c92792838f021df47a58f510f26152c70451f1808e1e043bf8783083a1104010838505023cd492392849e77120c772804700c2023c3fd88eb10de1fe447d88810fee242c445883d0fea24243f687f3036206f43c0877f23e2462421e844108860e14963838f090a47f49688f3b25aa3a640c192829e77018479d8e8d005a060c03652d5808e491a968c04725a14b1e3c0877f0fe606f40d88483008e018404787f7121620f444587fb11d621bc8f88441070a46243fc88fb11024b1c968cf09248e3c4a963c7f30efe1e040de8483008e018404787f7121620f444587fb11d621bc8f8843d08861fd44848891256a3dc42d8848aa3e3018424192b51e7209847b7854b0d1a47c295ac793066a0d6275ac7810efe1e0c75a8f0e9e4f1a346894ee58fe606c40de87c925461e043bf87830132026c048809d1dd23c3c78e8f211e1a3a2478b92c923fa3c2c75acf15066a1a342a58d128fe71f2436c92a3008e1dfc3c18ecb1da23b8c03087f31e4e3ad4769828100424ad477382b51dca47cc04d809125a23b52772c71f0e52184c311861b1db63b941f383f709f94ad636c92a31d961f24771877f0f063ad47698ed104fa3c9c3f98061008e1df437086dd0c2647dc8f982a705923b528f9d1f3045d3ad636c87c91dc63c9c76887f325463b2c03080470efa1dfc1568eb51dce1b8436e8613045e20dc45e87fd011e47de04d809d1daa1be476f4eb58db23b4415687c91dc63c9c3f992a31d96018402387810efa1dfc75a8edd0a961a3470787931dae06cc7668099011e1fdc485883d111647c613586b108593ad63f980470f021dfc8c484411db60e1431183d7110a22f441b822e90030e1495a47f18efa1dfc96347c98db206fc76887f325463b2c03081c11dae0acc0da8ecd0132011c3c0877d0efe1fc4117861310021b8476a8ee70c463b6c8c48edd08fa023c3fa87f71212242c3f6883d0f923b4c19a868d04dd20063c282b907011fce3bf878303c2079c1408ed28fe307040da8785070206fc36c81b51d9a02649518ecb00c23b440e08ed70566011c41b88bd0ffa023c41988fb10da20fc3f987810e4e1c7c3be877f0f92) (q (ReplayFast.packedGroup 6 0xf44214888d2546011c240847f08e63c0c7828f5b04c63e747cb91fd1ef206d40df8ea5066a3c8477381830faf049498f434f87a20a24214804f0f021df43bf86dd25ba1be41a7847908e63e24220838f08290d3e3eb82890efe1df436e86f90dc61b8430992a30852223491280470f0221f46858f61069e0f6c1eb84e7070a0e2c2208edd03623c521a7d2250f021df43bf87831102220c47d88eb0ff2201c04782af1e163bbc7a981b1091a3b4c22180ab09ce10f40838f5106aa0d3c2a58d189ec3011c214888d254648943be877f0dc2184c3eb887d05121b7437c86e31ed206d47ab8f611f253da668580470852223495192250efa1dfc37086130fae21f414486dd0df21b8c7858f171ec30abc247808f0b561ffc4438f689a17011c214888d254648943be877f0dc2184c3eb887d0dba1b8c3c08f611a16123c2d58f691102220c47d88eb0ff2201c04782af1dde3d5c0df85a91da6137c09280ab02053da602387810efa0f6c1eb84df071616a47ca4d0b8fae0a243bf877d0dba1be43708613254610a444692251a153d860238429111a4a8c912877d0efe1b8430987d710fa0a2436e86f90dc64b7c685cf53055e1f3243ec7810efe225444b88fb10e622043ff83d7011e0e141c582af08823d42280c5b10a011f5e144877f0efa1b7437c86e10c2610a41e892a3111a48943c3871f0f0a1e0c39487d7028a3bcc7778efb036606f40e08ee90b96140c7658f010b62139c3e682671a151f5e3bf877d0dc2184c02387d7106221f478781b11dae02ac27383db110623ac4038f5d8256040a43ec047036606f4766812b0156139c02c87d1020520c698b93088faf0a243bf877d0dba1be437186e10c26011c3c087d70b0207045c98f71024a02ac41883d710fa220c48488eb1122201c2479319020520c6003801326391f5e3be877f0dc2184c02387d7026e01643f0890910fa0f5c1c58f948faf0a243bf877d0dba1be437186e10c26011c41881bd1eba02ac3eb48318f021dfc7b885b1091e225447d888107ae0e141c588309ebb0a243bf877d0dba1be437180471dbe16c409b848f00b249f444a47d7808e04947b0428985121f5c90c8f5c9ec3139c95b81028faf10a414487810efa1e143bf87d7248a3da436e92dd1daa1c247af847925d63d823ebc429111a0a247a482af25463bc419a9225008e1e043bf808f0fee242c408883d11161f5c7af91891ec2109c76a8f6922b31a347b3c26d0d6210aa76ac77d0efe4bea213c2af066a00440098167084e09ba3ebd2a30852223491282891e920abc023808f0ff223ec44087810efe1f5c7b38ed507ae0e141c592cc9dab1df43bf86130c324c1a3ebc7fb11d621bc3fc88fb100a4a8c1448ef1085222347a48335008e4b747b487d71e1a45647b281bf1daa482e092918181560c240805159911a3d2415792b486b31e4c1ac47d787a21c7c3be87830e5206c40da8ed50a063d94317c4e70f263432144d2a308522234912877d0f0a1dfc14486e10dba4b74309863b0dc61c24242862f05521f5c0d881b522b21f349518429111a48941548047011e1fdc48588111dee3e0c7a78edb066a02ac0b382c10a960a1c9388f7ea2b31e1438487810efe45647c1847b260145663c287090f021dfc23f847925d63e323ebc62f05521e143bf877d05121b7421492dd0e121b8431d861324164a8c44692250f023c4c3e6847925d63c523e6c0470f9918be14484290efa1dfc370863b0c26482c951888d244a011c98b862f1e163c3c7898f1d054a06f423f8ecd011e139c965462fa4164c5c14484290efa1dfc370863b0c264a8c4469225008e06c40d98ed70c5e3db47ba84e708fe1f5c1ed4289a4164a8c214888d244a011c90c862f22b24c5c7878ef31ef23d2c7ba81b11ec63b5c04780ab0fee3cc4485868d0a9620f4445842f00260a2413551598852223490c862f24161e148ac8f6323020e027b1c47d1ec546060da81b1241610a490c888d0c5e45649519225008e023c3fd88eb10de46043c98eaf1eae3b8c19a830906ad46069518429111a489490c862f008e023c3fd88eb10de06c41ac91811da60cd47655181a54610a44469225243218bc023808f0ff623ac437830906b545669518429111a48940238f21259e06c40da8ee71f3a456404787fb11d621bc9708356a2cf0a1415d4f95808e1e043bf8f8d231211047c1838507ad3d8e3c0877f2302120c24081b524813cde8c48f8c9e63491c04787f911f622043c0877f1ede483c8c483031eda139c93a4f1f885222347a592a3244a011c3c0877f0056079400a826b070a1a344184f03a4523e1c23c8f9097273dd40df8ed68fe71fd404747f1a3fa3dba3e4c04700b118be97f82a91e9510a63c287f3037a06c41c087f3036218bc784809925463bb40308f37008e1f247a19277011e1fd448488910efe1df421486dd0dc61be496f8f408c5f3cdc3be877f08521b8430987f303621f2495180470f0618bc7808f1d00c2026478187f11eca4cac0f081e717251fc63bf877d0dba1b843c087270e3e1fc437c86431f2646242388f8c9e07023c3fc88fb10661dfc3c191f324964b6a5c9c2811ead18be79b877d0efe10a437086130fe606c495180470f021e0c3178ee901321b6441782810042078422091f300ca3be2417d2251dde079c8f946d98f02) (ReplayFast.packedGroup 6 0x9a41418b1280db05fc01292a308522234912887d008e0d3c3f6808f0fea242444887e105123d4c78581831d224acc01c807b1e4a110c015848b038e014a014c17f254610a4446922510fa011c1a787ed011e1fdc485883d05120ae40ae806d1d820bec002802b00523c9474592bb04d10bee01292a308522234912887d008e0d3c3f6808f0fea24243f087870f0a0bec2e581bf243e486c7668eab0242014a90dc18124363a9a90fc0250f0a1e1c17d85cb037e16ac214888d254648941a787ed10fa011c04787f7121620f40ae828900da3b040bf87f5121222447be922924363c5c744807b0886122a90dd2a308522234912887d008e0d3c3f6921a85f710a444692a3244a0d3c3f6887d008e023c3fb890b107a057414487f911f601b4760815b02fe20143c0877d05f606fc2d484df243e48d47668eab0242040a91ac1811ef63a9a90fd2a30852223491292291ef63a24785921f1e0d48a67698e831d9e487e8f3920b83ca49ea7bdc047024a040a760c1831e163c1c0f2828b04d10bee144834f10fa4a8c214888d244a011c3f6808f004a0574036815b02fe1fdc485883d0f8e0d343c387170f021dfc39481c31ef606040c18ec1015e3df4905915905f613541da8441004611ac0f091e7002a0a0c1c582691ea10bee05787170e560bec07c4ec18efa1e0c7608ec91d8e16c43c98d1ea4171c5c39580af02863df417d80f0a2b31e043bf843d00f63a742a58ea29efb10a4446834f0fda21f49519225008200e425e8e969ef710a4446834f0fda0d3443e92a3244a1e043bf8f211e163c7425e8eb51e222ce61c7844080db08fc2144025a54610a4446922510fa011c1a787ed011e1fec47588bb0fee242c44587f51212208c0369181004a3d6c7a8838b1a163c2c59c8f7b1e9a3d5c2a592c69ef71fd448487e1051210a4446804702fe4acc792802b00a900961a7806d23024a8c214888d244a21f402387ed011e1fdc485883d066a3dec134828300493dee1a792a308522234912887d008e1fb404787f512121f849454025804a0d3c0369181066a2c4e9518429111a489443e8047069e1fb404787f7121620443fa89090fc20a2411f80550006009c01581611e0e487c74544bd808e12f2012c34f00da460419a92a308522234912887d008e1fb404787f911f622043fb890b111620f440881b1036a00945898f7b1dc63e747c6838901561a340b0826d085605fc141844300d201fc7514b13808e483c3c98f7d1f223b9c1c492e6804b06d40d8834f00da460419a92a308522234912887d008e1fb404787f7121620443e38b13004a0104021803d1ec2483c3c98f911dce3ccc1c580ab03ca00527b0cee31d8e3a8c055818502c12c4e0da81b1069e01b48c08335254610a4446922510fa011c3f6808f0fee242c445883d10223d840f0826f25f20cd4589920f0716482a7b0c1b503620d3c0369181066a3d849518429111a489443e80470fda023c3fb890b1022008c052816722b2483c2a5920b8f263e428acc34f00da460419a92a308522234912887d008e1fb404787f7121620447b08023014a05840bf931b0ff223ec402888b107a48a47c68ea3071648d27b0c34f00da46049518429111a489443e80470fda023c3fc88fb100a1fdc485888b107a20441e887270e52006c1c2839f1ec20cd45899229241606d48ac520b866a4a8c214888d244a011c04787f71216222c41e920b037e45668ac8f8ca4170cd49518429111a4894023808f0fee242c445883d2416456476e520b866a4a8c214888d244a011c04787f911f620143fb890b111620f440880ab02c205fc98d920b1d123c5491ac68d04da01a4215520b808e482a914c0471f3a06d40df8f2124163b9a589c33507a21e0438f87830e52160458981b10a06483c3c98ee71f22139c2a58d08a41f1ca42c0871f07a2140c3c0877d0f063464686854b09ce3b728c0c429111a4a8c7cac145252a3c12589c34d162605fc98d8f9503063ad47904f959d3a3a942a58f698d1a10ba589c3350f0e1df43c1816502c2152c0078f9104d21e4c1418b13252e06a27b0c72707a201b4394839f00364a8c214888d244a21f4023834f0fda023c3fd88eb11761fd448488230f021df43bf8f5b1dde3d446858f0b1672118403d817f1e9a3d5c3c9854b1c1e1a8c6ac4f4d885222347a64b398852223478592a31dde1e1c74881a903062ce47ab8f4d837e49e47694b398f021df43c9854b1671342e0d881b51da63d5c27387930a96164a3f6c2af25dd01b643e834f254610a44469225008e1e043bf843d0882114c8fe844300da3d6c7a682b7097b0ea4047406d870a006c00f887d069e4a8c214888d244a011c157808f00da0ea47be8ef51d2e1e4c19a8027097a49840d88f10897b16041e8871f0efa1e0c394850325ca3b621d4c7f512121f84023923480db4a8c214888d244a21f402382af011e1fd448487e100da06d491a8f7a80db4a8c214888d244a21f402382af011e1fd448488770fc21fb43c381a91a163c44744802d075201b402984bd030e04740794d0b855e21f49518429111a48940238d0b037e3c047bd8f611d45342e157887d254610a44469225008e342c76c8e831d963d8601692609a174a8c214888d244a21f402382af011e1fe447d88050fea24243f0812523024bc477a487d869e)))) (q (q (ReplayFast.packedGroup 6 0x4949024807a54610a444692250512009443e804700520d3c0e1859304c60ac404787f7121620f43c0877f02fe05745e988071f052f4e0ae817f254610a444692250512009443e804700520d3c0e1859304c60ac404787f911f6201444087f7121620f43c0877f0a962f4c8c48f151dba06040c18ebf1d3a4acc8f382831d712f4e2a5815b02ba1e1c3be87850f063c4c76d8f7f1ef6060c93885830b1212142e58d1e8b270a24214802510fa011c76a81591e263b6c44a812524050d3e2148289004a21f444680292546489402387810efe06f40548335055e023c2c987f50fee24244858891102220f40ac8161001e09bc1a78f831f3a462497b434fa54610a44469225008e023c3fd88eb10de00941a7487d8f021dfc43e92d91f064bf479b487d8efa1dfc36e8ed50df23e0c23a8f808b2705fc214888d004a00a40de80a9055e0cd49519225008e1e043bf808f0fea1fdc3fd8909121623ac448883d10de05642c98f831f3a201e78e91890302060c7c68ec71d461a348f3828304d9164e05482af066a0d3e2a5835905f71e043bf8bd282b3009414484290efa1dfc36e8ed50dc61be47c18f1325be3e02054c7810efe3db47ba91890a963dba014d2850a963d5a012d2a3085222349128047069e21f40128f051dde0bec158808e804b00941a78429111a1e043bf87831a1605640148d13015207047a58f791d2e0ea63468f6e81531e0468581590efe1e0c0148d130efa3464755834f07a24a8c393871f0386098c35f86b71a223454332863c8053342c0ac8eab004a011c01480a903824c5c3eb8ed68153342c755887d069e4a8c214888d244a011c0e182630152023c158880701563b4a054c0291a1602a405583a88053342c755887d069e056c01481c1100e164a685ceab004a0d3c1e88429111a1e0438f877f0e5207140d981b510623d2c7bc8e971dae140c2738f6f0d1a152c6df415982b23aac012887d069e4a8c214888d244a011c7678ed9011e3b241e887810e3e1df43bf87290a06070c68582629db33aac9518429111a489402387f50fee242448587e11022058c00180ab1d9a04dc0294ecf82b23aac012887d069e4a8c214888d244a011c0af80a9011e201c764c1c11d673d2c1588f78900f10a444692a3008e1e043bf81c304c60ac47858ed31eae139c2a58f7b1ea2201c22088eb070a220c1ea40a9804a1e043be87f50ff2242447d8823100a02a42c081c1262e07365c98125039a3dea054c7f911f620143fa890910463aac01280a924f20ea675587810efe3b8c2a58edd08820ea41c78ed89d57009443e834f254610a44469225008e03f40de8b931e963de4158808f0fee242c4458e9724863dba74bd2a308522234912887d008e00941a78f791e960ac404787810efe11041d4838f1ed50566012834f07a24a8c214888d244a011c3c0871f0efe1ca40ae81591d2e07140d881b3036a20c476b85031e963de427382b11b7e1a347984e97805207041a7802904c606f41e88429111a1e0438f877d0efe1ca428185931a170ac47698f5709ce36fc3618dc48b2700a40de8289085205fc012887d254622349128047011e1fd43fc890911f61f8440280a9030606147bd84e71d464acc90e8f2e830b011c741813725664c5476740a9808e20c476684e71eb900a60bf802510fa0d3c14492a30852223491280471e963de478782b10302060c0478eb71d2a1fdc95991e712163ca414187c7107a3c7a012c87d069e0a249518429111a489402387ed011e1fdc3fc87fb121623ec4758811107a220445d82fb005206c40da8185004a164c0b08eab001e02a405582691d4e0a0c11f92231d9e0a2c7414593836a06c4214888d2546011c3c0877f259e0cd46858ed31eae3d442738441070a0f520c2d2250f021df43c181851a32059c05592ac830b4b3c19a8ed31eae1e4c2738592804b05fc9518429111a489443e8047069e1fb404782fb005206d40d880250ff223ec44087f7121620f4408828902ba3aac74b8185047e3acc760828304d23ae40f28ece9d831e1c3c0877f00f201fc00d803d0882119a759c7290e3e0f44281877d0f063d84752862f1d050616394871f07a2140c3be878300ce06147b08ec90c5e3a9a74bc42925462234912828910fa0d3c3f68047011e0bec01481b1036a3aac25e80250ff223ec44087f7121620f43c387810efe08fc7598f7d2452456475c828323ce3a5c59c846a9d734a8c214888d244a09a413681e51e663cbc34692e89d67009c9518429111a489443e8047069e1fb48f84eab8e521c7c1e885030efa1e0c7ad8ed30c5e3d5a17dc34f25461e043bf918108820ea41c78ef4805300949518429111a489443e8047069e1fb404787fb11d622ec3fa8909104600a417d8f5b1ea63c2c7558f4d1eae1e4c2d8858e85f700a49518429111a489443e8047069e1fb404787f7121620f4408833505f60582755c029004a4a8c214888d244a21f4023834f0fda023c3fa89091122208c3c0877f1ea63c2c7a68f570a9616c47a8848b00db110c21e4029a54610a4446922510fa011c1a787ed011e1fdc485883d102205fc014806d030e2c4c19a84bd02ce003c05482691d720a0c745c03d00f12c4e78581811d6501b601492a308522234912887d008e0d3c3f6808f0fee242c41e881100da0cd40b382fb801e) (q (ReplayFast.packedGroup 6 0x506023802b03ca2104137406d804a02643be877f0faa1b72012c42925461e043bf802500da3bdc8c48ed5230101b60128289254610a44469225008e01b40a081b1036606d40e6887d011e1fdc4858811107a222c0af8ed50efe1e040af918902c6056421380ab02ce0cd47b7868d1ed210b400986b104d5056677381591ef1058e3c0877d0efe3d2c9428f571eb61e4c3438e0e82bf3b6c7a78f6d02b302ac19a8166828301b401292a30852223491280470f021df43bf8783028207040df81cd02b2057c20f9189030a058c408890b0fee023c41292a5066a346468987d70d823c820b1c16302ca02ac19a8ed6830b10a401281c1039a4a8c4469225008e3a5c3f2808e82bf05640a081bf038201b401292a30852223491280470f021df43bf8783030a057c1ac9189104a4a9405583351a32344c0b386c110263c8447d8125100a4b8496143599f0e3c4c7818477030649c20afc18502b210a40128141038207340df806d05124a8c4469225008e1e043bf808f0fea1fdc484890b0fc2204441e888b02be0d648c484270156059c19a8f0f1ede04942c98f68884f3b5c76e84271ed10d667b683351a2906160ac8429004a05040e081cd037e223474b8d0a82b310a40128141038207340df888d1daa3d3c20f8f6d066a347a0a0c06d004a4a8c214888d244a05640a081cd037a098c1588f0b1da648fc092818502c6204448592f4830b10a4446814102b200940e6826305623c2c0de8ed3024a0a24942887d00da4a8c91280470f021df40bf8b1303063a44959803923ce3c9403d802b088601443f08909111210b435c86c30596384a0a0c15908520a24012887d00da4a8c4469225008e1e043bf808f0fee242c408888b028206f4131818502c600440558edb1da646247b48edc830b1dfc3c0858f23120a241ac92a3085222349128047011e1fdc485888b0fea24243f0806d030a3b3478a812b0fda3da20c2c77f0f0246240bf92a3085222349128047011e1fdc485888b0fea24243f0806d0512060c0c281250fda3da474e92b3243a3cb23f6c0470b27001c029458f82fe009414492a3085222349128f131db6060c403435982fe4a8c214888d244a3c2c76981831d224acc90e8f2482831fec47588bb0fee242c445883d102248943c0877f038605040b2816300220d6419a8f6d1ef246247b48f6e86b31fec47588bb1e963d3c7858f571eb61e4c2c785b10b5e4b52134c3f11ea905063c0877f02fe05040af82691eda3c3c8c4818103063dbc75b8e950d1a00e4216844300f509a63c0877d0efe1e0c19a8d151a32344c8c4879325ed057e7908f7923d20cd41418167001e09a20a0c7810efa3d2c7858b131eae3d6c3c9858f038e0504552415988520a24012887d25462234912804702b2164c44b81bd10e607340adc7ff011d01b60128289254610a44469225008e1e043bf815b036206cc0da80a9039a00a443e808f0fee1fec48588eb102220f4445886f00da057c8c4826d066a1fb41ac8f8c8fdb0cd41a7c68d084e3d9a17dcee30a963b72136cf9d0a960bea0afc88d00520cd47c38f831db61e4c184835c80db4a8c214888d244a00940ad81b3039a011c14481b510fa023c3fa890911221e043be877f0dba3b5437186f91f063e042a5848d00da3dfa0adc02508521e043bf834f038206fc0ad81cd02be1fb420f91891daa4a9419a88250fae09b2412cee708fa3b723ebc0470fad107e0df81c1004a4a8c214888d244a011c7898edb083e02ac09288248fdb22347a78ed51d2d07360e682af05623db476a8f78839b22347a58f4f1daa1fb20afc15b069e06fc0e08025254610a44469225008e1e043bf808f0fee242c408883d083e462476a87e502be058400780ab04de489c773415f869e056c3f287f911f620143fa8909104607042c087810efa057c19a81cd1e1d1f963fa8909104610a44468f4d1e15107e76d8f4f1eda02ac756415b869e06fc0ae8bd3011a347c0ad826d9ec63c820adc429111a009474b808d02ba05fc14492a3244a011c0c0818302b611dc23e92711dba3afc74e81252566479c796828300560794134883f11f61f94029415b830602340ad815d0efe1e0c17d91e91d4a11c4212841f05060a647cb8d0104da3ccc908883f1d4f23ec3e54e97a50a11f47ad4d1f804a0a249518429111a48940238ed51e263b6c7a781251a2a480c41f4bd3869e06fc0e08429111a2f4c68f87ed1d65347e1a781c1037e2f4c0ae817f004a0a249518429111a489402387810efe023c3fa87f70ff2242448588fb1046204441e888b100a342c68a91891a3e3c8498b8f15084e1a34215826d088601a4141807f1d11347e0ad815d02fe06fc14492a30852223491287810efa06040c18d1f024a3dec26f85a90b56073a68fcea71d064acc9144d1582fe3c4c0c081831d763a6495991e724163caa685d2a3085222349128047011e1fe447d88051e163b4c09292e325852f4e0bf802505124a8c214888d244a3b547898edb1e9e3db40c182af100f3a64959921d1e550d3e0128289254610a44469225008e00a443e834f0386164c13182b1011e1fd44848823100e2f4c77192791e392f4e4038429111a009401492a3069e070c2c9826305620a2443e92250f021dfc2a58d0b23123c545e98edc9a1700949518429111a48947898edb17a7) (ReplayFast.packedGroup 6 0x1e043be8f57005229563c98cd091173d6c393871f0efe3d3c323888b0d0e339a3fac7810f06322468487f503be295407f83071da11fd63c0878319121fd47a1830f1dc521be395871f064a00943c087831cce397c736916d10dd34461fa8f751e1e1e1c3c087850efe172c7b885b11be1343e24b85ce830b0cd43be877f0f06343c3468d350f260612687c71f0e4e191c3c387851f0e3e742a58d11081a172c6878f9688531a342148d329a330c1c7a3434f81424b141a74d0f8f021e0c19a88131a1e16c47904d158d1a0612688c7810f060cd44098d111e8e18747cf4d13814247ca686cf8901423c52685cf7101423c3a682c0251cc602847394d018dd233a2444cf5b0e4e1c7c7a7864711164a0a157c889055e0ab479c488991123d2a67fc04715b92f4e376848c96273b9c3468ed291173d6c3118f3491130acc79a48818a921f8243ecf3902be1e04393871f0efe191c7b686231c0521be19a830f1911210637682c2904b1e043be877f1c26382c35f8e0490271e043be8783066a1e4c68c48078f021dfc3c18f831eae3e748c483351e4e3e32133c58104ce1402402c3af08291ffe95c81ce8feb1e043be87831a32343c2c38d0884cf12143c38785038a16c42e587810efa1dfc3c18d0f1bee37c413383531e951fc6163827c8fcb48bc04747d7855a47ba3eac77d0efe4aaa35cc87f0c5f242c44545c18f021dfc23a84712481164e023808f0fea24243f08055000a47ca2c7cf3525923a32216ce9525923d2a029c08f2462040a003c08f0fea1fe448488fb0fc22204029800707a910a6371877d0efe1e0c69a86bb0f06496c69644278f0e019c224846b0efa1dfc3c18d011a0a1afc67f4421861e107e3468c8e87533d6c9648ea486b31c9c38f877d0efe0d621a7c811107a222c1a7426980c209a21a7c335055e01841a743598dba1b8437b864285130c3c4ac426981560c3c93a41cd8c3234aa0c2cf431f3a1c9c38f877f0f063e0c32381658c4634aa0afc2631ef105663be877f16c22d7435a8b5682833e44393871f0efa1e0c323926b1a6101b604787f51212224424640258efa1dfc95180250136024404e806d1de23a1477d91fd25564602036c025013a024404d84290f021dfc3c1806d036606d40a0927102b2057c0c281651eea3e347ce83351e4d05960c28159004a024404e814124e201b40d987810efa1dfc3c181cd1a2634640b28793075105963be81590f061e040e68d190852009404d809d0282057c03681b11dce3e5c0b28d0909c6161c7cd85c11a1d0596214806d0362009404d809d0282057c7cb8f87036a05920e6c1850852009404d809d0282057c0ac809124e201b40da81b303621e0438f877f0e520cd476b8f791ede1a340e684fd24de3dca0e6c06d0366009404e8141030a0cd47b883f11ed906162148025013602740a0815f02b201b40da81b3036222343c0877d1e963d3c7698f571eb63d4c3c981851b8a138c13441858852009404e8141111a01b40da81b11ea63d3c0b2c71f0e52058e1f884fc82bf1df43bf86dd1daa3d7c37c8f8082b30094048809d028249c403681b5036606c404d8429111a1c7c3be87830e5202a40148165066a0564136815f1f1a1e4c0b184fd1f16138c686416382820094048809d24e2057c7c483f11efd057e0a0806d036a10a4012809b012202740ac826d111a00a40d980a9066a06c40b2877f0f06152c3468f8302be3e6409681d514b9057e012809d036a0fc47c941598efa1dfc36e8ed502c63e020a0c06d036a06cc0d88025013a0244214888d0f021c7c3be877f0f061ca41e8850302b205040af8185066a344c6848d1906b21a343c981cd05123b8a1accf9d09ce3b9a0c2c7290e3e0f4428187810efe3dd476b8f791ee23a5427391fd075236fa0afc7290e3e0f4428187810efa3d2c7698f571eb6139c3c98dc482830564394806d036a1c7c0d883d10a0606cc012809d0122026c214888d02be05940c28335051207342a581411ec90a2614483591d4647f47c943598efa1e0c31742899d4a47f47cb41cd9f223e343c9920e828310a444680250122027403681b502be06cc0c28335036205940558159010a4a8c912838b0a963e74751868d02824bb479741859eea3dc474a854b0fe1059617d8e8323fa3b7a0afcf571d223d4c2a591fd1ea10566394806d036a1c7c0d883d10a0606cc012809d013610a444687810efa1dfc3c186dd23ee05640af81850df249fc0b28f64830b1e043c18f711f260cd40b2c4e71a11057e012809b0efe1df436e806d036a02440af81638df23a4c7b291fd1e75057e03680250efe10a496e81b507a20274048804f0f023e4c74f854b1f1210f422d841482b33d2437c8f5280db009404e8091013210a4446804f0f021dfc7858e891e2e47f478a806d1e421a340af8f1302b20d340de88311d9a152c0958a9f07e2054a0acc02501320244744809d1e2e47f478a8429111a3c2c0368f210d1a1e043bf87831e1e056419a83891a263c4421084611a01057e012809901223a2404e8f1723fa3c54214888d1e1601b4790868d0f021c7c3bf872907a20e2c0ac834d037a07044188ecd0a06152c9154159804a02640488e89013a3c5c8fe8f1508522234785806d1e421a3404d8f0d010a4a8c9128f0f1d6a0cd478e81bf1d9a02ac0a0823f1e0d))) (q (ReplayFast.packedGroup 6 0xc9476e830f028e0fec31f8f8f07ea186c0a08d011f11051e79f804b1f220184393871f0efa1dfc3c1833503ce325464787930d821adc35f8f8d1922323411a81b50c7e20dc37e88bd1a1a4a1a037c029100201ac3c3872b0e3e3714192806f036a061478c92c90352051c1fa8061004a1e043bf8e671cbe39f47318e651cba012c187847d005e060c0498b0924c2108c58041478f061dfc0c28281003a006413e82830f0e01bc0da92c903523c6412f872b0e3e3714192802900d6018438b87270f0a1ca468a846b07f61c0431f860b07f20fbc3b984d504da36fc0a3834f061e3d04213858e828f1e1c0d4835102b2061c0a380f284db1e143808f971d4a3e7c2249182830b01bc395871f1b8a0c94014880100d610841fa84210e4e1c7c3c2877f0f060fec380863f04da0cd421487871e8e3b9c187818484db3d6c79a83a90c363d62037c72b0e3e3714192802900d60f443bf878300de097c78c92c904fa0a0c13683f5004a1e043be8e671cbe39f48b68e79061e2952136c3d100c21c9c38f8d1507f618fc437406f84da0cd4403806e84db3d6c79a8ed3061e3422037c7810efe1e0c6478c890d1a09b2014c06b00c21df43bf87d50dc21b7430986e300523cfc02582b300de3b74187814103ce08d441988fb190d05063bf87831dca3d42037cf8907a206c40df8f151a1a3e342e0850080531dfc3be86dd0f063b94395871f1b8a0c943be877f0dc2184c3ea806b00c200943c382af005206d40a083a9066a01bc7688e671e823c2402480ab006a11c4050808f0fee242c408816102fe107e68f807a80df06d418381e700961df43bf86e10c261f543c387810f0601bc6478c89046a119c2128837117a1ff404783ef1a090ea60da80611ea63c2c79a8ed308e20284025830f0fc9073629f85ce82831e1c3c1846b0352073419a806f069e0c3c7a08f0902823a321a7c7831d9a3b7c0a08e82839b3d4c7858f351d223b4c2248183061e2bf2014c72b0e3e371419287d500d60f440e181650051061668f806e82cb1dfc3be86dd0faa074c1658ec080531e1c68c846b00520cd4184806e80531e047a98f351d2200a4224830f193105060c18449161d01be3c0877f0f06323c6448423190901ae030925106b23c0c400806b1ede3ce40af8f6d04c20e2c311806f1dae02ac0a0868d1e9610b478c8f29005e00543e3890b0fee21fc0479249012620c20a0c06f1dae1cac38f83251e720d640af8f6d0c461c9c323877f24e501be79c835902be3db4311871f0e4e191c3c3878101fa06c45c98f0f0a9621f43468f4b085a4b240c181a9166501ae38f83590e4e191c395877d0efe1e0c0358f3f1f2249ac1d483591f2249ac38f87270c8e1e1c3c0877d036206fc7c687930282382419a815d1ea22d5c96481a880d701bc1ac88010e3e1c9c3238f0324a201843c3872b0efe1e0c6e28325030a06d41a7816504be3c64964827d050206a414181e1039a107c79e8ed11e12163c791838b0156060c0178093002a1fbc035441f861e3b6c7668e830c46024c8f941cd804a107c0e68f3d1cce18642068f44839b107c0e6840d1f09107e3c08783191a33240ae8b06839b00947378e5d1cc6188c0c18b0682cb1c7c39386470efe1e0c210841f081a059479e8f351e8a0cd434681cc869f1c7c3938647004a1e1c3c087831cfa3d1c7738f87081a0c3c7cf861d191a3324967815d259206a458341859b8a0d643bf8783030a1fc4444406f8e3e0d6439386470e561df43bf878300de3cfc7c8926b069e0ea61928edd061e32346738ced066a1adc7a88ee519d10d3e7c487870efa1e140d881bf1e2a172c7c685b10f26389a037c35910021c7c39386471e064944030872b1b8a0c9403781b50752019c96487f5083e05942c78f41069e3c220b2c30f02ca0cd4769441f8efe1e0c4458335083d10860128e69066a10823fac71f0e4e191c01287870f021dfc3c18e7d1e8e3b9c7c392cf061e323c6448c8d08461fd21d4c71f0e4e191c78192510f0e1df423581a90752329c7a08e8d1e121124213818315fa0d4458c4ca78f0e11ac6ac8d351a610ea63c18f471dce3e5c75283a9061e112419a8c8480df1cac38f8dc5064a0d64393864724a21e1c3bf8783030a2224964827d050211ac68c828303c201bc1848ca69b8b1e146b9c1b106fd22264448f56875301847cb83a926163c842248097005e4982437c7850e021e1c2358d191ae636fc437830f104a3d043748f449b7f1df4698926d0d7e1ad467b4d739e8e0c3c3c08f97075209b42248c989a2b009473e847d1cce012c68a4d598f0e11ac3be830f1dbe3a0c76d8449084e188c1a88d72994f4b2412f877d0efe34c469a858f194e3d02698c7810efe34c46644d358efa1dfc3118f811d32329e2248ca10d7e329a698cce70846327a037c0611dce3e5c1d4930b1f0e02ac1c5802f0892025c03780150fdf3a9c3f74d198f0e11ac3c0877d0f060bec76f8e83089233ec6ac8351193134560128e671ce6399472e82b3005e112404b8d11a4be01ba589c0251cda0f440548d10900f21bc40388131a3121be2a582fb061e3d0a0b2c77f0f060c3c76d8ee7162605923facc850c3a119c2038f9e884300943bf87831cce397c2108e7c830b0cd4395871f064a1ca4281886f030a1fd42a58d151f39347e1f784669a13) (q (ReplayFast.packedGroup 6 0x1db41984059808e0162436c04b23e51f1602687c4812f012c04b486b88ea4b7a433c2a9058509a615982688cc71efc331485d8f06463242dc73522e10156023805480af011c02b416180c20582116c04b045909ae031826a82cf01840b343d9809a0f621ebc04d07ad10ae032842a87ab01341ea43dd809a0f721edc04d07b508c60258230846b012c11a422f809608ba119c04b0465041e024810682070124081410580920412137c06304dd10be032842e86b31cd41ac42638efa098a42cc90311e9215648188ce907b240c4544819921a20622efc8fb0bbd1f1e47d87c6906f23ec46b483391f62162416c8fb10591fce48487f28f8724243e148319212239a417c87510cd20ae43a8854904321d4410480d90ea2032414c8c71189209646388b6903f231c4554813918e2282408c8c7103d203e47788e0900f23bc468480191de223a3e5c9110f951ff643988da8ff721cc45647f990e6225a3fbc8bd11d91fd645e88d88fe322f442e47ef91d622ea3f2c8eb10b51f5e47588288fab242c43c47d3921620aa389c8f90e251f3e47b87128f9723c438945df9196177a00ac7cf00291f1e3e580148f871f0c00a40518132011c02847ad8da20d8c14047ab80961f5a3d4c0ab0203012408047a78efa478a3d2c73523251dee3db91ae8ef31cd48bb47758e6a1dea305c7370c150bfe39d82fe8d331dfc34c47738efa1eb238bc77d0f551bf63be87a6868f1e0c1a346d98efa1e9234ec77d0f511a6e39a877289af1ce426b45638f02158a34bc77f0d3915963c085648acf1e042b345618f021582308c7370c21183639b860c8c1f1cdc30744dd8e72137226cc73909b1135639c84d489b71ce426d468d8efe1a6a2e0c77f0d2d0bf639d82fc86031cec180458f8e6a1dd22b4c7350ef10d263c18348868b1e0c1a2447d8f0215a2047c41d011d10b639d917a804b009473e4429804a39d2213c0251ce110960128e6e88430094735441f804a399a1d4c0251cf50dce3d9878e80a33b84028435d8bde008a1acc52b0eae1dca192c2a905f7027c15d42af8f820df2136c7c122bd01ae03083350566079c187806a84cf012c18792c280b3026c02c406b84de20f4485806a84c71b443d887aa82bf22f443841478f160df20a0c30b12b1025e159833523de0d7441988fb10d9023e01481b904da00a43be8267037a1e04393871f0efe023c04b8ccb1c1e02a416682510dba382c31f82af04c502a60128e5f0616399a04bc08f028a00a40de814103820d3417d854b26123d0c7ab8127055a0c2c8fd92c2811f00a40e081bd06e60d3404781470152025c0af8f94815300a41b9877d037a023c3c087270e3e1dfc054415f806a1df43c3877f0faa0d6436e83ef0596057a04bc14100ca1df43bf84250a964c247a18f57012e0ab40f387d50dc23e4c3098d12828f00a43be81bd028207041b9877f064a3bb47748f011dde3e5474282ad0db21b840498146864b1e1c01483730352099c3be81bd011e1e04393871f0efe0c94054c2cd04a21b74054434f8b0e2efa192c029038206f41a6878708460bec2a593091e86025c751830b0faa060c2358afc811f009472f8e670616023a157c6bb1c0502a631f8263104a1adc054426d858e47fa133d293005109862498466830f2424407408f804a399c73482ad0d1a023c73e4185802a1f4c41b4165814e047c0804097812e3d5a014d2a10051057e233807c828301240258ed0811f019402580250efe1e0c3ea8e731a0a11c404787f911f620cc0a0823503c2079c1408e6882831df43bf930e80534abc0a08029004a09147304141828200a49578025048a39b20a0d2af0052057c5cc8245111a009473e81b50281057e014802502be0914738415f80522e640af8245066a059401287d51ce61e1c3c087831cba11ac2248cfb036a45b20afc029111a00941228e6882b30f8c27f41478c2620ba0a0c0251cd245b44098e7881531ad470440978d1a3e72037c7fb011d00a601492ae80d721ac9924029804a1cac38f877d0efe1e0c39480291de63be47308eed00ca012c159806b1f2a3c1478c92c904fa11f47758e85050600bc0378d11012e024c77d8eaf1dd216043c981b108160c947658efd09fa0c3c2718cc280df0094730844b08923bd42008efa80d73bb4159804b1df201943be877f0f061f543708efb0c2611c403592c905023a140f080a880d73be43ea8efb08e21df43bf86e10c260d6477680251cc21cac393872900d6025c0508e851dd200d40a381b102b101ae159804b105d00a6012806100d600a47368f3900960984037880102be4a940a0842d07f63ddc1fa861b01523dc20a0c02900de057c79c8f6f004a39b4035872b0e4e1c7c3bf868d02820c9476b83fb0c7e3ddc30d9272828306c40df8b1280df1df43bf87830dba3b940148f6f0faa3dc4238877d0efe1b843098f3904c2012c03082af00de06d468591f280df0abc014806f0efa1dfc37086130faa3dc479c8f6f004a39b4035872b0e4e1ca40e181411d2a00d40a38159833a092c05f83e103fa008a0a3c0350faa1e1c20f414188e2098402580610153025c8f9406f80523dbc3ea8f7108e21dfc3be86dd0dc601ac1e880610f0603f40d881bf17263c3c68580a91dca3ce40258266805301ac012872b0e4e1c7c014880100de39c479f8f911b8a) (ReplayFast.packedGroup 6 0x1a9435086b70d6625844e889df0c221c1414c846e990f03042898e6f137a15544f1873f00c2017c64385b11cc2251c8ee89331ce21314264849d136a39e43b788ff1032063a73cc3a1090a192473ac52d1ce7017420d4e718aaa278c39f88991026455c4838e690edd39be0308065173239b624f8e6b916622742624e618a2603042aa89e30e7e01840318e61133639b43b78e6b11fd39b62d885131cda244c7344e6d80c2018c735c86111361314733c711067939862b885b1038a144c060855513c61cfc0b981a9007239843b78e691226226c26284c90936399c2b34e69838a15544f1873f0f2a1e64374834d11ce277a733c44d134210d403b89dd1cc71a944b04e61818215544f1873f11fe23f444d9157098a13243cc849b069a159c1a380b305d2008c218844d1341321e28980c10aaa278c030805f00c616dc2c085850b0e26f44da84b11cc223fc40c88611136063c26289470e2215c419e8c870ac5398628980c10aaa278c39f8083001a0004045806100be1dbc730818f128e15c42b18199035e3a1c73189d10ca2277c732c7bf059a0e0a731c7810f1e12143df89df090e26841de846e9cc3206c44e84c90dde11342fe848d07561f544494e5f842610b26dfc21311d535663df878e8aab1ed42aa4d3181d6136a68ac5e70bca008a688c513098a130c06083a1191b06b423781c5090a16ea643c173133515562aa89dd190e272464689bd0ad634522aacc87139232344de856b0b2e155445c882f00c2018c6888d5904c61b442b1834d0db20cec390899b06861a62688cc87139232344de856b1a61323668889a1191a36fa688cc8d13be321c4e4877d0aea3442646cc8d190e167c4e44c8d8aaa22cc64389c91cbe15d42b989a11352127c73086d90e421cf43ae8753136a27842848c8c9cc31b4435189dc9cbf397c3688d1513b9397e3be86d91cbb1c543c74d158efa1a8468a4e098e361e3a653c553137915566538e09190e27242aa87150e6e1b644e886d11c4f1a844ee4ca7990e27246448ca68aab018403285810b2e166c4de89b5094a1552704cc87139232246984df78d5226826e2c0cd031d36fe35489de9a6334c44ef4d598e36329a698c77d1a231a9c68a4d0b8d52268421a869f13b9329e3be878e99130184032856b0ae634d2643c06100ca34446438865104a35646888c8710ca2094644894700be2044030818d038a34c44e88ca706c6266c68589611a030b2c1c14c8980c201942bd85711a69321e69889d11a2232240308063190e251c2be89a10d521a8c35889df13ba25842f186d10dfa1a641a682751a0135664ef86a9134215bc2bc8d35937a33ee5cc89a8994f3444644806100ca1a7437e85810da215444ee89bd0d4633ea643cc8900c20194653869d0b02321c40b91b30aa216944de4c8780c2017c6434d319a22322403080650d5a1a8435389a113ba277c2b785790da226f44d486fd173222e44178ca69a233224030806500c634444cd8d1f13a21ab435086a7134227744ef86d10db21bf42c0834d067621944128551137a45fc21a87190b81347e39b917e9a33217c40b4d0b9912018403280630d621a9435589a113ba277c2f186d10b821b6468586fc9a231df46888d1593a2344e39b878e9a231df435086a70d5e27744ef89610da209d43c787190d31343613a86989a1716041a68435067626f443288250aa134262f1860a994f0184031834d0676329a682c2750689340619d899a99f715bc4d04ced85a60cf2653c36313353256163837c99131d744da875313c214343af87150e4a01841b48c89137a160c96088b111824ac42db4c8993161df4644899b02f22172646c901113a1dbc261864907420e948ca89d099130b5c3c7806100be018c2b88947067a21944088c87a5620632642c7c10f1d0cfe16b8351067d2e6624f85529727012c442925523f2495c005822e96af15bc2b34b338c4e201c3e74b19807a01ea589c43d08820e3c8b94b0f87ae220402a4b018bd2170252ac02d07ae25664409302922300d403d490d8df21b6a485c4b10ac1242637486190d91173618481008b8f17343c585c692070c3c08048fb896215ac2ca85608c6f138c083435d8be20d7231ac01f016602d41f386350c6e1cca47cc57b0f1d23de1cc83970e651826304822e84cf0c3c13392010459118e23181a100f523d63f0805691e300ac02b48ef90b222cc2a648ed8e42163a475c2db230d239e3df837e91c31d743d9859b0d390de61bc878e91b7178c8ca482d8da21a3237fc6ff0f1d0dd62a3816684d715e43c7420386ea1e3a0f2c1e504d620b410148d981e603ec059918691af147c25491e091a316cc2454317870e0f520c1c7e10f910146013818300a10c4618b83110e65233e2f18696906b17a432147ab906a1eaa465c30b0f51231e1698336918b410c30e904a802b45f400a46fb8df61e3a45ec4e7020d22ee06b8209004522de42482c2915b18741c383d691571d7436c4835906a1f9419748a9892e1c22450c4930e11225e00e80b905fa089a447c3bd23424652446c7ab24021ea2445c81f0e2522263eb81ca90fb072c413927d0f9121e63e8930287270e4c1c8873290eb4c0c3e887a88b871ebc2e1483f8f6e45ba1bbc3770f1d20b6416883e864704943d4431b86361c941914873846621c692983d690df))))) (q (q (q (ReplayFast.packedGroup 6 0x27744ef8ecd8bc63b0633891949ccf0b7417f4c8d80ee32324cdc2dd05f91bd675383a100ca114447f88b100c2062476089a9173226f44cd89610d561a944ef89dd0bc6467421a91950dea17024cdc06508a223fc458806103123b044d48b99137a15bc48388291136218440c80631d9a251c03b8ecf1a22399c4cd4ecd80c2017c0c780cd12ea08841804ea780ca114447f88b100c2062476089a9173226f43c0851311fa455c44d87370aaa278c261849b1d9a26842b78ea713ba1e3c34f87bf13bd3b3e2b7807702e606aa753c56f0e7e178c21a85611d4e1702766c6a913be1a8c358867113ba2584765c5e31d93085c3054ec18aaa278c0308065190e329c4de856d0782136a75fc3c709b53aee2f186e09d671d942814eab8aaa278c39f876f0c921e54734c6b31315398e3b2831e93171efc16687029003226444d9157118239a42da44519d5627242aa89e30e7e19e44c585050ede3acc499852d0a7226d44d48587093a398c032805f07420ef426189a1113e226444d880122ae2304734845093173aac4c54eb5895213624c5c9c9031215544f1806100be3acc75a8933128e01740aa8151038a3abc4ba8329131606340898821136a23242c3850d0b6d3ad6759893303b23a92755ceb51d553ae61e084dc9d6f076c7524eb383123aca75ac1890a7e3ad2755c1891d563ad64998eb3865a25d4757c21b060117160da85c49a1f1ef46874ead92ea474c4c54eab83be3a92753c6b30b021e52752c18900ba0552751c4a909ad398e8ca85e313ba184410b8e629d3f1dbc324865113be3a663de8e75859a2282685c53109a920761e3860e83130304030806500be06244e48d0b137a3a640c789471d3e266c40e8865104a2e6473a4e9f8f0615dc3e081dd0f1e1ce439b89a913a239bc35686a70a0a26844ef84950b9d3a763b28113063d3a6640b885f00c2018c68589bd00ca46cc2a98711067a266c3c18b9913521ce40c489c91912321274bc7c11d2b1cec3c74e8384ea0d2a73ace831351342e0c489c90ad61e04060855513c61cfc030805f1a16126c38d84ab096226a44da8509098a2264451881322ae217c4108907031e1dbc4a3881d133639d43cb878f0dca1ef44ef4d0b831227242b587810b32158474389d10e6e342c4ef8e918f7a1e3a743c6a10d5a3a1a746c5e30b813a1e4d0843513b939d61a6856b0f0205cc1a3871d19092076030806306760d341cbc7c103ba0dfa0c4c0c10aaa278c39f806100be018c1cb81891352144c73789bd103a39d446088c3117e2064430889b1202455c26284c90ede1c441d086490bfa063c19e8e8713a2251c4cd8581232a05cc3cc872f069a0d1a73ac0c1072e06244d48513103a39bc4de85b50b0239d447f881910c2226c26287111d0d3a262b784350ac13a1e030805f00c6063c19e8947133616e62b885b89ceb15544f181891352144c1cb85b50b0e26d42c085bb038a030440e8e6f137a1cfc3b786491d1a24cc74484c907423a4473a89d11d2a038c74389749ceb0e843248651074a277c4d084931ce93a5674a80d30162043405989750ac60ca43c5898b0c220e0c3b2823f06413a5601185e723293a461d08e910ac215bc4d083a513a23a4e2f291949d2310dc21889dd0d462682746c781038e0cac1968947131625d42b8876505b61cec07491870ac21ccc1ce88ba9d13228c41081891352144c2aa89e3072e16d42c389b50b02030440e806100be3a1c4ba80df031e251a743c32913163a163b281130a5a13f240ece6f137a15544f1849b096213144da889b0b0e1c120c4c3970aaa278c0c484ab0952321c4de89b5116216142868705918216d20c4c39701820184032805f03123a0c4a381c71266039c4ba818f103a205c41088012366232474285050b5e15443824e858aaa278c2da83290b02161c4c589b51cfb1d94089852309f916e60b9856283130e5c060806100be06242aa89e300ca017c40e8821100223242dd85b90a0a1c164de856d23c213544d083a108a10e5e38289a9072e141428689b5095247844d0848713be1a8c35689dd13a239ee3388e798bc639c61e09194872f1c144d4855513c61cfc1cb876f11fe206473e8e7083130624738ce83128d0e5e38289a90aaa278c02f83971cf626f474285810b0e16c44da8e710ada12ac2b1856109a239e40d790249cf301040cc845b00f539c6030806500be018c738851f1cf13a1638289a91d06251c73e88171042455c4648e689d0703b40708975065a24ca73ec0c100c2017c0c74e7b8aaa278c03080650b0a154441288b112322304734ce690b6d39e688b912d2082435426a8039016206642af915302fa09c48f34e7180be133c2bc857b2082237601c807a872f192438289a9090a019402f83a111ba106c2088037072e13548f0856d0af6462c03d9048872f0e5c25483e691bb15544f187051352147c4da85870a7224cc46e832d12ea4774076894691bb0e8438289a90aaa278c0308065118222c446e8c8709aa15b4730c9bd194f16142a84c8780c2019424d84ab194d237645f91571182206438289a9018215544f1806100be14e428f8933136a0cb42c3897501da39a40c489468e0b1214060855513c61cfc03280630a2639bc4de8c871182230c44d88dd12021314264876f0e1e0e84324844d134215bc8ce89dd0d1e) (q (ReplayFast.packedGroup 6 0x204c3894f19874a130a78bc53909ad3c5636787029e271cbc8c34f1180ba054a787c5730a3a3a8a786c4230a993c2e28a91c29e13127428584c49e0f1d4407f850b019213ac8d384c4905720ac4514f058f6a1a72781c2c7028d3c062c2854e8fbb1f742624efd90b2245277dc2c7070514be3ab852f23791f4697987d102011c2e385870f09d107e60fc81fb0e653be645886b9918216da217c47907160f7435c842e9def188c1ed40538156014a77ac43b08823bce2b780fa9de30acc92b4eef812a027c7d24eed81c60c02775c5ad0b213ba677485ad0b66438a774d1310b624382773cee7227a16c48724ee78b5a16cc8734ee5852a01f2771c7470f2d3b861498edf83da09e26fbc01f1bee454c079490f921e23f276ec3df00453b6e22484451ff125664ac83d49db340040968fe89dab4a442a74ebd807e03da756c63b0479398605380ab1fd5014e02480529c4f010c0114df78bd61d8c3994d35890218641eb4c89868609e24f1c37f033e1e3a360c35f05c60d122c5c58b0d821e524f0c57d00ee06b24efc4450b6927762a1877493a3077c2b98d3493930c2484e49bd893a141c26249a1893a26824dac5b7135320a448c49a18a0e4a742628975913a24520a7c543029d251e10991869267037c17e472981ce0bf237ac573190915562b984d48a831d6433785338f6e163a07dc4b10ac503d607d801701e906260c489e10dea15543dc85330a8227222aac6f51022017c394894700c206340e288250a6615044e48c891a1e173c4ef84911bed14ce408805f0e52251c030818d031e06244f085331d5a27222a0c81100c2017c3948947031e0304412855513c601944ba8ca7135220044de45338e52251c0c489e10a6615044d480c912651bd671389a9123206244f089b50dea39843db89df0d3e1a9c35489dd13a2268475bc5e31d570ef48ca4e61831245bc4f046f58312278433a867b0de925d6394894700c2017c0c780c1019a39844ba872505f926d6394894703122784030805f0a0a3aac4e485410a4e24cc4da80c9093a063c8dd84c49d571ca44a3818913c215544f1806100be3aac0c7818d019207143dd89330a5e3b52755c729128e06244f08eab1d5b071c75b4eab90422324282818913c2155475589e29c4f1ca44a3818913c215544f1806100be389c28285330a4214ec4e489b51266161c0e391dd031a3a1e40c88c09c4f06244f08ed90af2268435686a90d4627444ef89dd0bc619bc73847298e5227242bb818913c21ee475e8e268e533af475689bd031227842aa89e300c2019465388b3113a3b6c4d4849f0e52274433a8e870f6e277c34f89dd0bc646541de8df69d0f06244f0867506b21a6c4da87210a0e46541d084c28e533a1c2be87289db73af42bd8ed99db23a1c4e84ed9831227841e086751daf1354769c72d23293a1e35386a113be27743bf8e869d7b3ab44de818913c215544f1806100ca14143dd8ebd1392161465388251162246446085b7038a3b4c4d485211dab26d4754929c9da715544f185850a0a01940308ca7116223042db88b3107a06244f0849f1cde3b4c29589b49da714140c489e10aaa278c3a484eb023e3ada75ec18913c23ab44de87bb0aaa278c030806503ba149c29989b513521d242c48b99104a246475487989d6f150c4994ead8312278439a87810ae23a6a755c5b70a56161c4da4ea58956478274fc4ab09a93a6e3dd878e9d0f06244f089618e6a2582730c189237a2782713c1dd1a6b17240e0837e92c31edc3c744f58e42182a24bc72f0c1d11463ab87768313062427a89a908a227442bc87288313062427a89a9092e141422889d109ba0eec394c6ad1341125e27a89a90e5223fc22889d10aaa278c39f876f0ca2277c4b089c90ae614c43de84970b8a343a4b0c7290aaa278c27a89a91182062471389330a723a940e28801137a23ee2c285b6900315b425584d689eb1ca447f845113a215544f1873f0d5a268447d876f1a6a13d42fe89c9100226d247dc45113a21a9c4ef86ad134225844ee806100ca017c28285130a2e14244e48933136a15d46878eb711f607144a389bd031a22bc5cc44f588a2274439488ff0aaa278c39f876f1a6a2724713893300ba19444ef84930c9225844ee8913031214b47558151083216042c284f51d1226f2713c18906560cb475648018e5223fc2aa89e30e7e1dbc2c3849d1002130a69ac45113a21ca447f855513c61cfc74f4c8783be1f042e748fb886a23ea4b0c4510d422742394c45113a2389c458845113a215544f1806100ca1ab44d08729191215bc73089c88e5311444e886af12c21ab44d087290efe22c40c4806500be34d44de8e87190e26a43df878f0e763af474d897500ee03344a34c8788a2274445886ad134206246434d358aaa278c03080651732329c4d489c90e723a42643cc8719f70eec26d472988a21bd64e886a713bd11460c4855508a223fc45886f51392322469a89a10e521ef44ef8cfb137a1a7c4ee8ed18bc63b3e21a8ebf8dbe170267dc06100ca2e642a989a909363afa394c18908a223fc45886f51392322469a89a11a26018403287810e5226f41e38cfa9d4f12ac26d4d3588a223fc45886f51392322439b8ea68e53018403287290f02136c69a4ea78d461aa44ee89df0efe3a4237acea707421bd44d086a30d52) (ReplayFast.packedGroup 6 0x2c445b0849d23c6176416986bf0b0e216448a8794800f12140669057000d423628985070d3e379a7dacf3524f23ed483acb5916b62d745a88b2b0b0e417632786bb0c513ed693c8485019a3ed482bc1c524c53ed690a8007800e1844149837a800f10342048fb5211a4004833907520ae422482e9081008e024415981250906139c003416382c61c848ca83f3081213ea93cc5050a26141c6f184fb22f20fcc8ca4c1b8a0a15a2472d27b02f206e490a81b724de114c0ab825f083a124c79a8c1b0f6a1a7c6418c1d18ea1afc2ec868f11ca20bc94c831b1821306e0db8157183631ec63987bb18fa144c3a0864f0ede23fc4309278a4f705e40dc926f0926491c90a825f248249ec90a81b70d421eec34f8e4306520c6c670527b836e055c86f80cd0f76417c289927f0d4e49ea93fc3290636337a93dce3d1a660b4c19e886310a2227417b8601099149e619e82d70636303a939c69f1c8549be9379272a4ef07141bd5273850207b4938c2c7054549be138817b0ade11bc21883bf004549b63368640a4d70b2c1be526983724a7a931c5bb1d0e062a0b1c1630a05498638b869d0eb62c3a92fc0190501496e3a9869ca4a702c407c4a778a1a29da928c69f249f1a845a5524d8d3e1a8470d524b86a24a64924d2bd0f2d491e89792458d3e1a846d1512f9b621a9c6d05085a0ba42142d8908895eb2bdc34f8af4a1bf2d243538b58a0bf39543538e3ea0b71aec2c386289dd3199437044c18a0a416c2d685b31dd2130482f505ba0b644bc2d790dea4870a540dc81af06f5421e28985071899416e26090870b5e416a920d23f18d61a7c636523f8d4e1a8463d48bb843222ea44bc0af112d1fb604e87ec9d0b12c4742484181462102778c04b1de13bae23a8eea9213120448442678566099a0adc04b02b53d362b78f4c9ebb1ce47ae4ef789023bda783c49d1e0d22a63de88a890d702844354867813e219a685c5731a15488e2b69222a0a715f48294d018f7e3402777c09b1ddd0596024816490b71ee442d4f7d8f6a3df2293c7b90a4d1b4e3d886d2a3731ebc8dc523da45e01f291ac1af070148c61c784daa45f006413d522b82e6158c398834aa45301840318ceca44f121c2da52258e4a0d127aac1dd1ea9488e0b991aea43f1c9442e521d85c60c7290dc0cb1e11484628f84d49efb0d9c7be520f8a5a13ea003c007000200344ac520b8e5e190a902c125215d480e16e8346a3fb0e1c1ec4b0f8d261b6a3e2cb0f0f8947ee3d9869ca3ef00fc07c4d218ca2193c69051f58ca2193c71a51f3a3e647d435486a71ac947d68f98e3d0d5a35d28f9c69f0d461a846b351ef97721aac6d851e98ae6135a8f1c74d0e861d247294fad826a3eb28dec0cd134108b60f182b3045946be2558562a12317b401146298e7e18a43ca4ec7949a28d41948ace8e0f1efc3834ec59d8a3b1c848878f0f7e1b728d6c6931de9469e0f9827aa34304dc04c9302a32700cc2ff83aaa31b17bc21985c09d2315dc748518183d608f28bdc275053945de0ec87b506fd45c67da812b20ad45b6285850f0a2236727c1c6231f0545662bc84daa25b127c261511789ce040a882c2a700dd440e8ca90e78e5a136a0adc05f054e02540ad50e58bc24652871c1e304593f7e15692629f573f7c2258faa9f0f05cc7c350e18bc2182a86ac72d0e4213fa857c2b3051119163df8f628c8319143908640a1571cfc3ca509d886a1702829c07708dd412617a8602961f004c0028b0e8f4b1d4c3d25043818241060e2814ca04b00b498183ab0faa1f8a808c34d134140362b78e949f731d5c7a04faf893a130a52ac38714a93e9699082be9f3f1a043ba4f9d825e3ee27cdc1271f593e667dc81231f5d3e5e09b81330256414a083c2352402041a7cacf95221a441430c910e9f2b3e5489c861b22753e5630e862322953e4e48c88290b693e463ac8f409f1f15c43c744978442125c8c34f8d90b2230a7c5c5e10c851f4e24e87d3234e468a3e9c0cb137908160f1887f110a1f4c8fc87f5040a08c419486548fdb1f9c44187ed07a91a5634986950c79050609581408f8b1f141174f8985023e1e17183469f0b078c7c1c2b5045d3e0622d8f7f871e10e27bec75f0df93de605581069eef01249434f75873a1cca1e6c3cd007e183a7b7cf6f06d223827b9c36711c11a463488f71873a10ea7b7c7430e8a32fc7b6c59f1e092c767b68f6f13f2032c58e4f6f818e033453e4f6d94562bc40648c369ed7281c03489f09ed329143268a429ecf0b5c0ae91ac9ecb22bc0c64f638f061e3a369c6d31ec31d6c36c4f5f8e821dba7aec4a91eb71d943994f5987ce105a7abc53723c13d562bb85ca9e0b1d7c1b38f049ea747d43ca4f518e7e1dba7a7c1a9034e00e403e4f4d886a11b279ac5e11e693d2e3b284f89e9316142a64f4787660f140114f45807a02027a1c7551e831eec2c747778f7614ec3bb4f2f8f763cba304c60900a93cfe02e825c9e7b226479dc8a509d53ce60ef837e9e6f03247844f358cbe46523d3c75b0f4d3cce16687bf0e11067e0cf83789e6319ec2c74f2f8a861dda796cf2d202211148064f2d8892112c8574f2b8eaa163a794d0ab0616440a793c7bb06fd3c9620384d49e471eec340858e88a314ac22845278a4e114200ac01502c93c860ef83829e3f1c4c40984c29e3b))) (q (ReplayFast.packedGroup 6 0x2bd471185131cd64a8a46fcdf31c0a144c34788df120222747a884c90c920e849674b618e6e10747098b61019a4af41368e30a57b127c28984c51132204c8d98907229a37a495e8e5124f717843b0927aa57b3d7c3249263877a4b3a8d5c78325b609b471444c78f06097c20e84c70d3e39647068737235609b4715524f8e5a1c8427c51ab8b0a4a8c41286c312324b2472544c78e6e1e0c20e8e551cb638445af80cd098e09b47174af58e8e1afc34788e3101e0d3493148e3893e17643a3868f11be238c42c8825059e4af45cc44c7893e4a8c45988b5113a203c263868f07423cd4727458ba54a2bd4472841d254a4adc83a871925ae46ac39b87830886493c136858a8d870ef479a458b8d3e320c6318c5712f21cfc2898585254620944588919118242ac2c585b70b6a1b0c96ec1c900d9493e20e92d70e6e1e0c136924ea573178493dc6610c79494635d864f0fbd493e6399297249b0e8479a51ab99021a7c63e512f8bb246aa4fec7110989227e8a691b513791c6695b92a520ea462420e92d716b61b743e08b5b0aea1e0c8b0878f0e3a1c5438c924113fa1a7c941924504be227c9284b2b86be3e2244fc0cd0d422cac7228dfd093e131444f8813101e241c3478f511c6e192431e4b2b8a0a142427c927a93fb44bc8b08575249a417c9278b3516ba2d2424f865116563d4447f889b098a27f40ef92529657141428484f91655493e8b080cd249e4ae439f849f0d4e4b7426288991026455c8d9890717323d440ab86e5068e0d343cb52dd8a0a142427c8dd2a5731a9c720524f8d4e37ea926ce0b2572395424f924d098a22648d98b9902ae0ca41a3835f19dd4936282850909f237825add24116b64914926869f249e033494186a10a2639149698dfc96b744bc5ad8162a10b142428b8dcb15560ca427d811319a92d6e96d92dd166a2d745ad908516914b7606686a720be37ec96c8e40a5b7395c70592b91caa4b66951849f0a2639aa842c73f0a26194484252d78f6a0d8c93052d1877a4b4296ac34d257b055c1a3465d8cba178495e52d39cda4a8a968c675259f085c30852cd8cba4392965c69f1ea74abc6d58d910e8e1a3c2c28f52a5230b1c10b82a298e7318463d8c7f18763154639858525464a44964c7470d761e52963c5830fa54aee95d8db0a56f1eec95b52c58eae14ac27c52c384b60a4c12c52bd8eaa18f295dc6bb1b514ae65ac80cd1b614ade16392b0a56b07541bf52b186c20df2957c6b70d7e36aa956c0cd0196280a955c6b70d7e31d2952d0750c5942163b7849f21094a8e24f8f48a363127c7a4851323623d42950c4b50e654a4e24f929317314a5e62a8c6118fa31fc24f85131e924a4e8da84c2a4ff02bc19046fb8df611ba1b7c36f0f5942168d88f4889831304842526b8f6e19f44b084550e11491e8d988be90a32144459510f8cfe1c22589c495162539763de85ca8f5b1ec472e869c8c5b09c43c187bf059611041cd839d221e44ec3c684550e0e1c2491a83410f5a1ccc31686e0a46b1efc935513b8f0635641b0871d068d443e1a19234a0eb41d400350df8a26132283ac1d300ee15bc0b681a89d3706e40e981a89a571cd474d4d1b82e6158c38d8d58800f15bc00385630e361cb49378d1b21be34aa6d7c6b51b5d34ae695924691cb239461d4d1b800e49bc90a856f0ac61cc439687230e3603ec3c08d1b20ea443c86f8d2b22751a3e2ec86bf0d1d44ee64286a124fe0d3489d869f1a4a0d4418e8ce0a50b161c2db46858d0a1e52887d0df221d49a60f6860ea21f34ac92050df8f7e4a5283ac56f0ac61c6c8bf4ec5819a26f268dc00724de15bc2b184b90e5a1c8c38d849b01f649a494992970ade1e046428d1a9a67204c4838f509a371efc3dd8d1b1a574a141404d1b8dba48542b78d1b1a56191c31f83f307da11ba695d2a1221e1d2483a80cd1d8a204c951905f23ea34cc1698d2aa0eb2cfc28390749a374a8488786dd242a15bc22d845700ea03e468d863f0c924a8c4098ec5019a437a951c90720be14247a84d1ba542443c68d89fd019a075459f84c120e9346e3a48d1b05a634ac7628813120e417c28491f50edd3b164de84c50a1238aa695ce291c7a39244de85d31e39346e68d8d331a56161c35d8ec4a54337843538dd2a52f1c6c94ac56f0f021e3a934c4b90e5a1c6c2b784310f021e3c3df926903da157c92052938e364a2e2b7917ea50b07b42af52838d4249ca93fc6a1249a49ec93f80cd0d3e2d2a93fc9a1227549ee350869f1ba949e6021846ea4df15bc2b1873106c20d1a934c02324be4902931c9170f2d497e1e582230c1d001e00387c124d1494e24885caa4872d7c0668db6a2771a7c722510f9c821a9c72b508d8bc2416e32f860aa0af1aec7714fb585961c1a003c00724d205e40db921503723ed43df87bb20ae1a7c71783290636335a82bce2b06520c6c66a4fb598c21efc596c69f18c5157e1de860e82c738643538e28800f490c2af843124d249bc2298179036e485493d800709263cd40b18b0f07ce1eec3da8b2d0d3e36e46d58d851b6e161c35f91552276443c30e8628965b36c46d98db51b52360c3278b118a1a416a472c69f1879001e93d817924be494c0dc81b724de114c2af8157086223942498f35161e1eec0b183e70f6a3ed48468f35242a001c34f8b2d16a6) (q (ReplayFast.packedGroup 6 0x26c65ad922f247a05cc0d481ab03b203da06ec0dd13623ed668d8d649f470b8c1af83469dd31d8c90e4d659aca1abc3568baa9acb2f9c3588d649a371a8435286a3174d2d6e00e827a8ab32dd43588c28894319c430540dd81ba12842ac82cb16570a7414f8af5807601ea4f5c2170539272e35186a11ad1271e12e89c392220a8a2acc55901ba26c622e843a934f178432d860a92ef3d1c8ca47ad897205ec2b145598f5a0b2c3df85590cc619ec8f245598ab2037416589770d421ab43df8d77135a0ca4650455992ee0b2c3df80dd0df612843c189a71b422d2406689ad19be0ca471f8d2b0cc615ac2ac914f1c32270c42988131361270e16882f703fe0a8c488867d258526c64de92c51ba5269e3d682cb0f7e09c406e8783083a26c4695855b1656198c3518d6b193a358c3a589a6936325dc16580dd0d461efc6b489ad065232724d6c35f06f9269e12f86bf0d1e203c48b89a68f5b1efc3c183630f5a1a742ad921e92ef03744bb49a78f2e0d341be4977929a1a843568c28929b30943518c6a928b1edc33d916e91c738742838dd68e331d8431e46fb872a10ea263c38f082512863c185711a3511761ce838f1d81001e003834286df489434e43438f061efc165829f08ba1e3c38e8185869606e41a240dd800e03743df82cb053e115c7da8ee90e1103763c1856f06dd001e83a84a1030a41d406e8006830b16fc003c00709421c640c2878304db1cdc13641858f06061420e844320a62d6c2fa8737098e114c22a84570f1e110400f801b073a03e48ca840d0df64b5c4bb88e306861eec4e548e381060034030805f20363fac7d190250196031c4a243438e6e115422984570f0611041ce91950df6097c20e83430d8626c40c444c791c62d6c948841d030a414c31692d712ee46245ad89ad1396097c14b845b13861844396872f0e42178432483470312269c1a6894d0a0a13e426385130a1226ca4a6c94d15ea1afc3ef89c4929b271c4a680cd1cdd26b63c18d2b08ba4a42471cb5b20a6061420e8343203227ac3c5926112ee4b444e589ad0686097c47186c3031131ce1cd844093d7414c5ad8c73088126b634f89ac93870a5c22d860e9363269c471c69f11c5269e4d392cb1361238e4f588e3138525de4bb869f12f54066829862c98e70e741c78c729397272c4e089e7129226ac4f280cd25b12d6e829841d0c5a4b5c5ad905d030a017c030862d25ae1b743c18d2b08ba408c80f8441003e006c3dd806100be03e47f58361256a40643c9897f255a26c282ed0530c5a0d0c20e92d716b61eec94f505382f249ba7a9c1b109f53a6e47f88b1229939368a68a9a9c5b4aac3ef4dbd8a72135260aca35065630526d4c9a923b936661968aba9a23008c078923099e716dc8cb876e98e7183c14b846e96c3161c6de4b5d86523382540c7af24b526fe2bc83bb23c2136c29c80f0920b1d5c8c484f9096611020c2d075030a1282472c1d913c1237e45887048b7f01dc2be82cb0f7e3a6c0e98380830b061483a8b6101bb16fc06e807725ae237c948924491bf01dc472929100ee10744df86a10d3e386c6468e448b7f037403b92910f0615f46959282851b0c9c66740dd8b7e037403b857d083a4b5c47286dd051a36c46c78db51b321cfc2c288df1b4219444828a810a322d743b7490580ee15f4639428d80ee4a4403b88e5083a2414146832d00ee15f45558c7383b231ca146c49f0a2632346888e571c822cdc3288e4d0ede1cf43a28cf305c60d7c14649059bf61a9c70540dd8f0615f496b8da901ba34ac6d940dd84e2462424f878300ee15f420e8d2b1caa39644728e2b0b0a4a8c45988251162227448c88c12592392c48285050a2a141c5638de303b2483c3b089e1021a13e406e8e218966008a6d4c57d1a5638325b0cb5103092d7647f8907116220a465385b702ae07140d449058b6e13140e280c113c123962be81dd18e516fe12f841d16c236a471085bf11ca2414361869f18ea2bd464145bf8dba15f43c1873700ee462420e8b5d077a414c2df8c7382d606a25aecb5d0cba31ca710c57d1c1f1e0c702c7371ab12d7662a8b5d187536a62be8d1f16c134462be88ff120e226c4148d10991b127c2be92a3116622c444e88c11a2131f648c879496c32d449204b5d98fa31fc2be8c61252e144c95192d9074222c406088c119192d462be816b22752cd633c858a937f1a8434f8dfc830b41d40c284a0920b1a7c62b458b850207ec0f6860a89430a040108440830b4a9483a92b70e324b5c36e8783030a12842c5869f0e6e36d46c788df04da366246fc5850d8636a435d864f0cf2452a2c5c69f1b65128639b841d1b7212841368d9a894712d401144a19b62097c3618f52830b162c9529075256e1c6496b86dd04be131c46f869f0e6e1e0c8c4841d16ba09b43618185093e128425184c5019a2cfc5a8858520b9128e44c88132366241c9518b371c41128628285132109061639f89bf166a37c470180cd0a261aec3279251166e23fc482884f1136201c26284c90e1e1c4425084a30c4e0bdc159830703c6438c019818496bb1cdc8c4841d16ba09b47164b5d96ba0334707849f0a26131444c88132366241c8a68de5166e49ec7264b378c9e3d7a46fc6dd0e6e1e0c8c4841d23562d8413688df019a2cdc57a86c316a5237e36188df093e) (ReplayFast.packedGroup 6 0x5329acc57b0ce2465439685e70bca136c06c80eb00454d5e9a88346a6ab286c2878bcaa6a74d44011816f24d14d4617482eb0045487e90f9346a69f1ed41b1837ea69b1104236534b843a18328d2c36323494d260dd8346a68f1ed41b1869ca447488c9a2c17326554d0e1c7843aa6831adc85552b786524ada5fccbf90d461a945d84bf997f21ac46bc4c8d991a1a9434f8bfca42312a4908533f8b06237c8a64ec7865a3b1a91dc049247547ae7c987949b7b36f435291eaa03f407c5fb86b11aed4c9629b8f9e9aeb35d43529324a67b1a9434f8b8ca677161c2868f9321554ce62bd80e10a72137299bc76304761784330863ea66b0ca4666533397aa1ac46aa521d86be4872952d195254a1842998c69f0d4a2f7a997c58921554cb61e0865aa65707048d253298e6e4bf2992c69f0d462eb298fc32917194c761948cd0a5d7161c286862899b70ca466d52b7865a2902917c1570aa547be171836d068d46ae3348f429c1714143bc4baba4ba1052464c00725ae23245d589b18ae2414c95b89b09757001c5d58d750e6e1e0c2be878f0f7636f672a86ab17ed323672b86ab17f12eae00388c923562eac6ba91ef0d562f546468bf8975736c47058e57191a35d25acd1910c1d232600392d7000e2f9c1e080071aea4bac2558dbd11923d5c72c48c9a5d612ac2b684db0182135400392230ac636f45d5815711921aac7ab8bf69193141472a8b59245e148429d88211bc22b14464931b8b0e4772917ce5516b214ec0c581c715892eae2558e2b1eae2eaa6dec00717ce0f0497592230ada1eb42b684ab09b60ca41968dbd01e2291c91786c0a6330d7c1bf4bab975638a298bcb490d8110fe1c7843e9aeb35d45d5c6a90d562eaa6bacd750d622fd2988c83d116546ae71486ab17b91ebe3d791aaa5d7001c9888be6a5af4b5c3da92ea97cf4c5c35586a717cd4c5e71e86af17e94c4621e83c726224c5633c9194a6230e74220530f865a285a5b0c58516c14c262558f56a60b1a8c61652f78ec617b439952db8b1216146e7526984f60d2a003d26925b6001a977c32d14854b6e21e92d58e7215e432252d18b12371a935c72f068949a600387390ada19128d8c3271949466641485b6a32f179c105860a8cb7178432d919481bb00fc26d400781ba4bbc0034343a5aa475a003c0070686368498286af17710d0e97b83430f0649aa6b2c67b0a650d0e06e92ef06852d268cb827a8c5b117421f4343800e4bdc8cc92d101ba0d0c0038d6516921b021a1c62d0685466600392da9acb0ca46b24e9b894a2eca6b2c6a1195d1c068cc8f50800f1c0406e80071ac9397624e8dc29acb1ec41b1836f16934c3c2204b13874a4a4a571ce9b0edd24161958a2a8e03037497780dd0e022c4c3db8735120a4c146b28ae30d5e2d226b2d2fd08792c4e06e8e5d26221c0472e80dd260a1ef45898d649cbb1c0406e930525de39728cbc5e724d1323639f849f083a4a8c8d892d9191a22cc32482f308b621642e891949cbb10743df930d1cba465c5fb86af1c7d465e8cb8e190d5e2f728cbc73f2546161428991b1104a22c4324891911823cae3ca91970b6939765ea86af1bf51c0672e80dd0e6a10f438084550c891c063db867d1e561c0297ec78322c92c4e9848f551625397606e92fd1cba4c4639b87bd1ec615d421e4e5d81ba4bf498493051a3615d472e81dd16254bf606e92ef25f94bfe35f87470f294bf606e930525fe48ac97e86a125f54bf620e86a125fa1a14983c6a517b51a1624f873f2546161496c882505e624643428712a5fb1a945e852f186be3ba611d8ee8a4630284903490581ba4bbc98292f101ba05fc91880cd25fa359458993070d5e10745ea8bdd113e24145e35307a60e3862987c02104f54c1e6fd841d113e374c482c52b12094bf691880cd02fe107498692fd1626359297ed2fd260e1abc5fb53078d5e4c1a97ed2fd1c7d4c3672086af17f14c2e3578b74a613125421e530797aa4b645ee530581ba001e003843ca5fb37ec96c8e18a4d70b3493552f980d20642978d2f102fe037497b800716264be497786a50f7e033420e86a125fa4bea97cc17f16264bbc20e92ff0d4a4be2980c51319a54be606686a125f14bfe35286a117d94bf65e88bdb113e2f0c33d8358a5f71a945f552f997a24b645ed52f781ba10f297ac0c914692c4e220801b00f22c4a978c0dd087a001c91592ef88ba1102976c4e720054bae1b1836ea5d31fd444252e785c61b041af8759234e0c72972c5431f3d4b8e2c38794a5c31d6418e52df85a21d3c3e548ed91da465296dc6a1186d3cae79586e0a5a31a846d252cb86be4b163df82cd06f94b0e3508bb8a3931edc8e452bd8ce61c2295bc56f02e6158c396873123220d1c307845b036606a2952c72f23214a5e3b18320a4f71d642c752618e361912887c493221d037693080dca4df1e0c4b08bf6a4c315bc322871b02f2158a4fec9fd05ed496e1948cdea48b12542e5523d86522e22918cb750d5e31aa798c7591e6148ae35086a516e1479624991e4a393124c8e4522589261c028f2c6650e0146ae3a986d8a32f12143598700a27719ec3d250858076020283ac1df0b9141763928f40a0a715c4915502386522e2a7bac39b1ee9407e35186a5175d406e3db866f0e01406628485131b8d2d6e35286a316cd)))) (q (q (ReplayFast.packedGroup 6 0x8ec2f583e10c854a96112814f25494b0e1948cf6a54b1a84986505d92c2053c82e925890b30b443a58858a3b71d948ed4bf78d5e1a845fb526f8652311a92ccbeb0d4a38fa8f5d34723971ed48c8c1b506fd44be02e841697ab1abc3508bd4a0bb053c5f38fb50d5e1a842be926e9e7b1abc9614f318a2e14245454a2f8ea203fc5174e578ea2395a517c583145d395e07f8a2e9bcb1d4416887129b631294517ca2f0a9d360e9838e189af319241ac4d558e9212942c48ed50f3135465418327196535061938aa498ff0b443a8885892c3053c3c18be712c23ed262ac67b13b926d64da87988cd719ac4ee49618afa2582624c50f1df245323bdc7570a561dea61dc7b71e612f9e5f3869f0d4a1a845f44c0f8b0a161c6e0434f8b0a0d3a603c5850b0e2a225fcc6bf24b12d6e0b9932b0b7123260b988c896b30eec99c4b2d8032007407b4a2fa62213aa4d8c70904961052453c8f707cd1c160d381a9007203da342c49d1e790ba63a884ea829f0ba40a78c55268a26c2174c14f02e62fe20a7c14f044b05ac8d24211a62245320cdc4b307be0e7a08fc11f0b6d053e0a787691aa1053e0a7819b042234e46304211a0ba066c108868516b6066c108868505ba383472c858518aa36cc6bb8e55090e24cc563851516b21c12108d3330cea31540a782250f6e0d641088c7f18763124174850702ae4e3c31642258cea31540a78225185230ec63d84870f764b9c4ee8359145e312428a8c0e844b19d462a82dd239608946da8d791cae2b2424385150f760d648c38de5165a4642112c2dd0cea315411288a71a82121c3dd8359230e1dd46c191910a0a2cb60ab88de914f0b7433a849f230e0bf43ba9191018214140ab9375098908962c291cb05ba19d46d88ac5093e14545ac87bb25ce229c1ac8cef234637820cdc14f0336089469c8c50844b41740cd8d5118aa053c3c186751a7230cc6108c5b044a315c4b092a505d118b646089131aa9089635b84870f764b9c4ee8359180e289c9b1874b0a2a47aa0cdd05d033635440a786751a72308c63384230f764b9c4ee8359181228a46228b2d0b52162407f862d044a4dca0cdc19b20bb4ca43dd8d509e5715147ac419b833635463428d3985ba1f6a5adc6710421066e0a78c550cea1eec4ee835903362d6a112c1b7216d066e97387bb0f060b742c7918705fa1dd439e91910182064c282815703360dfc4b0834d044a3544459889d23864e52112c5850f32244c48a88b116b220f465384231a71084616e822526a60ba4760860b02de0842773c4b30e6536262c2849f05ba144c0cb88b3122a3c048eb8157069a480a0cbc89d032d2d6624f889b1162130c78083a102ae2d620cbc19709892fe616e88c9a32210b2112c0e9044a0bfa0cbc0c105f9053e62a82ef262e4e143dd9329029e05cc2b8905d24d24d6400c801d13ba03da0a7c2ef262e4e143d2814f18aa0bbc98b87bb26524e147c893910e6e36241ac85a911921ac46ba8bf926664de49bd8f63178e4dcc2c281970a0e1f4c0ab88df142e111c2a18ee69b131a8c0a74d558e92161c795414f98aa0bbc98b938527221e943dd93291f221cdc8978d41194235546ba8f6326e6066c0cb83591b1206dc0a7512f8f764ca48978d74a58f161c964512f8f764ca49b981571e863e445fc933326f24dec3528f01093e1d2c168912f175134e669c8c9714ca45762528583234536266a592c714e135469608d5122ba36229cac69f1b714e4e1e2860ca7234c5c3dd93291ab94e1633a9316a6e71edc33793730e4a163a9b6c3bd08cd4c5e9b68685262e35d29bec32919dd4cfe7a3860ca62f05cc2b8933f0ce23b049b983b30e6210ec2b349b182e615c44d885648d0b4db43428558a54b065c7324f0b890a16042da487781963c2a174c67126e64a9417482eb1e8d1a169b6901f26da4ccc9b6868527091a1e3e1887707551a166ae868526fa05ac8f74685a6fa144c24f82e30d0a2fe46ba85850ce24dcc0ab8f01116622c444e88c1098611342da468585c64c5c5fc8d750b0a1a14338868726e642ac0ab8913271f22c4780531785c6144c24f8d791aea19c49b981571e0222cc44e84c307424c5a9c6c3e30e314e2e33c860aa713076473253838ec64e0a9c3c58121554e1662a9378a7070f8c32153818eba4d1a9bfc1c51cc94df6194937ba6f61ac43518b8aa6f732843528b7ea6f34de435886a317714de66a086a5173d2d6699f8b588ab32d6c2ac5377893e153a8aec49f22b94dd68da8f00a6e74cfc8c8860aa6674ccc35186a517453c0624f8f009abb357435186a5174935766ae86b117b94dc610e8610a6a7179c2f29352a6df179c105860ea6db05ac99f936a8f2f1d2c3cb536b8cf23aaa99fc72f0bce49a28a1d14321d616c48a34345a6a20d12923c5870fa531ce0b58fa298ab0f046394c0f8b064cfc2da8423118620f460748dfa582160c46f4c0f989228bc6078c55094a468a911c5b5248e154262acc550b063122639d22318e54da636e863ca6cf03b417e5365a6c6316c2c18c4ea6c7161c2c28c42a6c30d341bd535fa6be28a42888c44a6bf14642868a24a6b349a40d5801900f931ce9ac8c731ae92cb65968c60a6bb126420a4c738af631cc33c91950c221cbc2f2919103324d32639c57b09ba136c3969195081231cc233535b836e) (q (ReplayFast.packedGroup 6 0x2d0459f938b0cf2465c30586110ba21cbc2f085e30bca1f6c59e86d715de193c87e832905ea2c0c8498041004602bc190831f04520d343138ee3100e245a9c5c721271513d6a008b3b0cee13d47a054018d4e2d043dd82cd0cfa5004384505b8f7e0b343398702967f1adc35d8b3f167a178c82d5405843623aaa01c4370ac150063ba840b04b93aee16687bf134e19cc3818ebb0c154ffe8d586771f22453c12a53fd83b20dea9fdc2cb0f7e0e02806c78120192d6e02193ae88af115c24c47b98f722d6a8dbd1b70a9d4fe69ab80b700454fde71f8d778d5a35da5e9c0a317a547c602391f0857f028c15f848d0ff2212a9fac44523250c5e23f831683f709f413c81fb0b814fce34986dca7e319e46844ecb8cf23b2a9f7c5e30d314fb63688702a7d7178c33c8e70a7d31b4434c51af8ada46ba9f3c5e91a19129e05384a709d51fb624081e30fd94f9620e85c0a7c71a4c21d53e182ba4b0278bc57b1e2d02b605680a709894f7e1698338a7bb127427453db90c20cda84fc309060e427a9ecc4b10b42140a9b1c53926c54f5e16987caa7ab1a047c853d3893a1f763ee876ea7a3226c7d753cf8a8647429e6cd0d04ea49aa9b1c3c11bed4b9e1c39024a45b0f0479a48418556210282ec07726c53e0e2b8905c9eab19b49734e758cfe39d2130c57904c13a7e3e08f5482e315c40b84df78ada3a7a4e8c0211bed2566024922c90e31f044e847ed8c4621c47c14003824a1fb48be8f7b0022000c4ac53cb80c2014a9e4ce91029d4f1e2da89a90f314f16252815d0a9d4f0e48687168da71b4c0e087a6a78346548cb8f46a77f0b8417e459f8b3e172a8ddc49f019213148dd91d8a77b0174089852d02a14d2e17382e50bc24b9c7a3934b272d4eee9dd8e550d5235da9ddc69f0d4635ea487c90f1ea14ee62c291cc8c8f1a648b18646a76f4e5c9d053b582160c821dcc5e5077246529add35b03494ece18d823f0c164ec63978721063d4e563b18642a6b304440a953558bce083c3054ebd835a06a40588ebca5b7010407b4df5a5b64e546fa52a183660692944c02302de4d5a773c7651dcd377e8f18ddea2234d545f04421a5121082748c7831d2143ce1dc84ad09b543be3b092a0a07b07041a34f5b8f023d6a81cd039222240f414590f2a07343bc142828f207143be813828721dd3d6e9cb8f5a82e305c49ac4f5b89623d6a8b8c043232909fe0f6827e826745c409981231f794ebe1c7802287370e6c21c53ad8e620bf29d5c321037a0c72989d0eb1fc6449485d931322154ea627380529cbb0b6c7ad4d938862119a464c8c91cba364a9d3c16d0ac54e963b193970e654e8e19080bb0e654e863b292a09e273c4c305539f84f21a5a9cec0d700454e6e16f82e100454e5e1729396a73306fc0a9539785ce008a9cac5871b8506560ca80b7029905a60b480d103a206929c8c765096a0b9c399538f8af6454c01180d909ad4e16089831aa6eb037c1804c078e620c72552cc07153216245454a97954a152e2c18a96885f152c217537382323aca059c0b3016a1cca6c1c73f1b054d9e173831ca6c715f423653598972158a6efc7411bbd4d4e13a836102d60d229a2c77f262f15dc64253118a222a0a987c327159513e627f81bf09f14c3639f87431bd14bbe0db81a6a45719343288c74a0bb05cc2b34ed586522d9a6e0c49f093a370274dd307230d343e29f8d0e9caf017429f841a9b8f1d245ea87949b071d243a58cc09a37129472b4c6b8e9216242528ed50f292d6e29e869a839b12440e64961893e3a6a464c49f094a361a112c32918b9058e55385111b8d053e0b1814f1b06053c98b814f12c2058c68d8e3f044a39046d088c91bf63624635832d16b62ad2464c8c902e63e8a464c14f12c2058c68d8e3f044a39046d08cdf119237ec6c4905c96b707647328be69193346c0b1814f19be258471f8b5b0e62232482ec32918d5346e0a7905d0e3a346a82ec14f262e417290ed26f19754246286930e920b24149778c0a920b0ca4482505d829e417436091a7243a1c5468dcd1b0afa4c3282ec14f02c6417484886a5247a48aa97dccc70652314a848c2252622053c0b1905d12664bec9a290910656362453e534586562aea987c51915194c2e2868d80a5f732bc6638d8919c94246663832b153541760a7816312c24bea811c32715713c5e0708f1682c7058c171905d0d4242443579022a123058c35082dd261531863b08733177317ac8484261877609820b1cc611772053c82e86a102c61efc1968329155633540ec9318a54b17b411c864298c341745dc86a118c231cc4998cd506562aaa79ec173068d0d0e2c4834297eb0ed426d4bd59a4613aa5dcd05d17aa143428c85130d421abc5e38a17238a2ee2388c7110a9d2f5679e8bd520ba1a849528585268a1abc98791c503b22ee424f83431ea219447328bf4a61f1abc98753458b0a1abc5e384a506863d44328832d17ea4e2450b5333941a0cac5c04f3d9e7a1a84985434391fe23f445891570686153a995c0a100d94ca61958a309ceb1efc73a53178e7215ec9864bd597aa4c460a7857116b61c6c9864bb38a1a144c5d94f3b9e7623f279ed36720ba4a9479e8d89119231cc49986a1153e0cac665530d8c8a2f9a4efc8c313bd3a8e28f8ea2945f129451753078412086401152e78ec6) (ReplayFast.packedGroup 6 0x1b845879215087a1ec42ad8f6290971864a538d3525d2194a420c10f063d1fde229934286830fd47fd42c18dd6186c00581c12006120c153804b10da4a1c16081e103ce1fdc1418ff30d92322413c8683068249a2304c61b25ea0004005860885133fa476c8288871721041558473108a210c425925510621fe469a890917a60e141c58683088610ec7fe54d3a30e474ca68c03f01e5533e50a94cd8d6229b284cc6af17631ab45d84fc78d5a282a788c5170a32365227bc52d1e2113ce27984f703ed3e767ce8fc7025642627cec13d1f393da67b48a4a950f2bec54354cb88de01142be80f4a9934e5c73154c78eca13f256cd4c729922b640658ad0a993031c0648b68a98f28344f780cd14094e9e2b893a6a1071ec4a26507b847e0dea225cedb20f50cd619a908308963ffa19ac44f088a3ff2137c33504dd53160928104a987139408254c180860f3aa5fc03901f14bd615a8592a55b45f484fc7e700ad3ca600883d4963f427c79449fb93f62c7c0658af295f74ab497a8afa9cd7127c735854c9f3325d48964f979f2e04c47cc54bd87d24652a5dc1df06f5076e2bb81db1a1d52e61de8610a96f03340c854b5893a142426254b3893e032426254b187824842a57c241082d48963d89224a95b1c94397863ca95708ec12d4fdd8c3a3f72a54c4050c21482e392920aa94f3fbc2ff8ff8a94b12c423e54a38d0249eaa50c021003e0bb2a4fc21326e9527606a810d0a460542873c579078e439c40e549b896e514a1b9c77d06e5526646b8dcca92f525c1388344a92f008c0bd935685d7007c13a82eb119e0d2c0bd8438a92b09d403dc07b0541524e2f3820f103922ae2d088aaa9231a9c6ec548f8b62073aa46c6a71571522ea3b8c6ea913287c51d80cd13e1521e3538a30a90b193455f54838e6e1ceca40d22b18d2193c636547f87ee140aa3ec1bd0d3951ee3538a8ca8f31a9c56554778d4e3202a3ac67f05922282a39c1dd0b9151c613a86c0a8df075c7324b458d4e36da27ac4f5168911862308b18a8db1a9c3548d48a8d71c5438d81b5036213f2a34c64f156d365e6cb851914fd519e289851715512c9659280cb15f1519628985171559518e39b873928c6193c3288d9ea8c71cdc39c8da30c9a36aaa30c1d902a9517e28b8a8ca8bb057c1ad4a97954a2a5c558545b8bd21a623d7c6d10f5d487e0da81af243d2a061b18a81036a4d3a47cc73911f151660598022a8af1ed41b38c94a8ab0d8c1be545396ae51460dd8560a89f15e41e384d4a76f4edc01151918f6a0d9c8c88f04a89b1d742d3869ca07b06ec81e53238eb61b5431f4fbb808e01240268fba9f833f0499151b98e721e042b6878e8f5f1ebc0e091b8a8971614855519b8e86160c8cd4bd58e922f543cc5449893a1d2494e85870a0e2f52a23c53509b951162bd8ee2806b00d403e5443807601f273ec4a91cf93c3e78785730a3a510602084d4a3533ebc24e91a8866f0d4416b8336a87f044c0a8434984ea06ec1a4543d8dee2c3aa1dc0b1016a158aa1cc57b09b550de3678b00a86b0c1c1598232980f1c8c60354338c3a0acc439543184760952a17c7b5285b0da434e542b8af2137241ac6dd106a1b7a7b3c5d31ecd3ef6093813702763ef2990c1f904f13f0699082ba9f6f3edc7e08125212950a61c5847907ad49de1a692769f6f04e40948fb6a3d314c48f4542780d2286aa12c2d706713e6e1948a30826304c40e28f971f35508e18a837aa8433fdc7f48feb1fe201ac7f9541f8ffe0402a0ec2a50585506e5148a250b0e28d214ad2b3052a07f2a0cc39507cd505e16d803f05f92e4e30d8f8510721ff432942058c3a08141eb401397260f5c006801310d9505635586a50d91504e24184770b691b3624186cca82310d45ab540f8ad6165c2b14ed5815e046a2c7c11302a514ce2c78baf1daa2eb43288ba70c9e14cc5d44fa581363e9402a54018b0616da76aced516fe500459f8a0a9dab163c76a8baea81b08ec12c45338a662d9c32485e127820ca45bf832d0ec608ec9a593b514153b562998ed4a80314cc5b3858f065a2eba2c7c53316ce19243dd858f22de1d645bf9401173e14ec1938a0aa80319243dd916f280214f45d254018c921eec2c78757174214cc5b3875916fe45bc3d28bb10b0e1f4c2a18a0a8a6750045d787bb0c9250045d78f13174e1e945d8853316fe163c8b787550eae14145d48ba10c962eb442d85430a6e2e945058b9f0b0e03fc24e8e691b8d50063249401175219345d38f1384363c4aa00c7db174e1944a048bac9dfb4e6c01180d305f91f6e3248efc8a6750045d786490eb223ac8e9803f0a662eb416d87db174e192c5d48f5504764c1c44b8320a8030b6ca008ba90c9a1f6c5d3540185b61d8c11d83210fb63d548c38219112e4c1a99fc5eb07ca190a699c49d0a1234cc2624f7181ce14e426c4efd8bc21f6c62ac21b05c20b7c99f4b438e5a3dc42b34aef9dfa1e624fbc77f1a5513d627a89f715de086c59d82130d5e2b7a5a0c23b063527de27a940d168250045a18c3b16060c9c62a89f6a81b1a9c59d82170d562b7a771d15309a913d627a8b3b28123b8aa05c66d04b950263df82cd1cca501e0d9837ca8030ca41968b03167e27da9c5c66d04b13b8e3538b40967f0b3459ec1d5122f0d941bd44f589ea2d0c39f87911d76))) (q (ReplayFast.packedGroup 6 0xcc7f6809f0716401c1208613047218ec31c8ffb0bfe219c162941d1fee0a0c7f981bd0372070413d86951fd23fac80186831ffa139c21745ff8de63ffc20584012002529c2ff438b8556194a0c1c0591fea08fc4788fee80571fec7d0802b047e3fd404d8183005608fc18192210f52245a015c7fb1f420c0c7f7802b00ae1f8491083231fee1fec7f787f11fea091c802865720063e84015823b046e0c0c7408e7f10d2152491087a91fda026408091a11fd21f9c0db83130632046408787d70fca3fac453831710de0cc49938ffb1ffe40047f9847f07163e2480383fd0d7a4fc437c94a728d11ea60d881af1fd21ea47f547f18ff63e84015830301364c0c3f0886924420c8c1ab8ff6864706cc0de81b91fda0c8c7f4435781360aa47e0835705060a143f847fb8066091448b47f19fe60ccc8b147cda2fa1f9c3e446bd88fe06c47f6809914aa1f247fc87e707fa1f5c18b8ffe8caf06fc0e081b51fd204047f6413b836204ec7f645ada0023b6409c81b11fd90d6e09b8fed03620b0e0958fe885633fa40d881371fd9057e24084770d7a3fea083c107036606e40e08fed1fd6400c0af8061024a16b47d041079fee0adc1588033049209147f690051fea049c375809f06120b0c4228843246621a43d4835b1fd61e4c08342b19f4204ac7d08ff7056e195c7f681af036a3fac80184830f9a00ac7f7823f0562026c7fa47cd835e398495685cc8caf071408090050c6f091c1bd415f837207047f5900300c2057c2d6c483049209148028ff505561bac04f88b71eed057e0e09003090606e47f580611f42026404293a90b5a3fea042c2ab010a057a080cff70612195c8038fa1013218dc7f7802b10ea4c0c7f587e10fc606ec91087d52006531408084df09ce138c0088ffb200218ec1f5941907e23fe47fe93f51ffd0c8e1918fea8caf3e8404c86571fd606ec0428ff706123fdc80187930132517491b46579fee3e8431b8fef00560c2443a46538dd60b0a31bc1c520f50ac6055806106122562042cfa1010a0ac415b82ab1fe63fdc7fa81f3036606f40dc81c11fda3fa47f58e612006049411f8fef00564c0c43a87e10fd20c0c91087f5047a3dec88b861309c63fec80083eb294e194c1f886e91ffd16b603093cb19fe138c01690010a370fac7fc43d58a3618ec1ea451b89be00841f383d58ff63fea1c5c619056e34d400687cc862f027409b948e82bf40141238ff480a7070480181b909ce3fac030888d00a63fcc153943d1fe9041e0dd900280ab09141bd403380aa401404b81071ff609047f780331ffe057c18b420586123fa20afc2051ff2041c7fd81b31fee4bd4184815e862f102c800415f89ca3de44058887062e49a2083c1b124d23fa408388090fe2025c0d98ff700aa40141228ff50612057c800812f10dd041e0d98ff7035e39841848636812f025c800810705830fe47fd4107a5ea3fc402a90050c3a025c80084051ff20e1c0da900308fe0f5c44291f9110645f41858231001e22f204bcff100aa40141028ff9012e3fec1c381b31fee06d40d890031fd211fc1879432812f0f540838ff100aa401428d8ffb1db63fcc15681e7036206d40d981af1fd2400c7fb8feb2842138c18788d1012e1a0c30987910dc1041e0838205880a400402a900508020fbc7ff851b1ff5041e02a90051fe2401c30d82b50b5a0e2c800820504963fd43b6865711a64834a1a822f020e0b047fb438b80aa401420583f91ffe0e2c7fd45ad9ff201548028ff10c361ba43758fff1fea092c7f78f851072221c0da900307ea120c7fd83870b5917fe3b6865487ab0fd47ff42059fde529c5c9405587f63fec0d98ff7040a17fc1248ff1049e3fbc2068407060e438c7ff8ff9107211cc1c3888700aa0f52019c0330a362f4a35ec3f11ffd057e15483f91f42026c0a0812b1fe248dc0af884906b60d5c15d82c30f220ccc14186e322c63fcc03192390d7a401c31d86de9ef3139409781049db706cc7fb81b1056606d40d78fe920060c3c73086371012057c42491f921c63fbc0f6824b1fea08cc1ad83570c261e4419986df04f21b8c14182bc8c6f18dc713c3f92001041e04f8fed010a08cc18381b31fed0126024830f020e495c93a9281001e08d2083c0090016041a468c23524023de2280c4750a01220615487f290ff0f5c44087c890db0e4c71345ad87ae18742d6484b84a23fd42ff804d00ca11c405087f31122103c05084712002212c46845ff854e17fa425c4071db51fee0e092ec8bff09247f8420584a23fd202ad2f509ca103c8004033870e11cc01983d503623fa40da92ec806717fc019838710fe1f548c98443110e1fac44287f500aa3e841028ff50de61fec3294055813a01523fdd25508e60134051886d0366495c1548ff6840b146c80084051ff20e1c239824b1fde529c01982050b5b09147f8438b8a3640042028ff9070e401c1c586e91fea092c425451ba9aa4ba49a183d303623fa40da90030b5a4a1c405876d025e1fec28d534388e64d0c1ed54d588e64ba41ea934389ca4bd60d88fe8a5d3220c8be9287836a06cc0d890031fee06bc7f48e61061222f2934c1b520053226207900497a740042028ff892131a4c3708b0f087610f43d880210ab63d8c140486d8c2601847f580651ffa018c7f98e7f071618748038ff10d26) (q (ReplayFast.packedGroup 6 0x400c02585010dc611cc03787ef24ae49542d880130b2101360028fff08e6000c7f481b71fd601840158ff1009606c47f680a1037a3fdc159806f0fde495c92a81bf20061404371805320021384775801387b63bdc3c886130dbe401a001c0051ffe11cc0158ff10096004c800804d1fda028400184e7200607040dd8ff71fd63984159830f00c2495c4ac9255024a3e84029c40f080a40144568ff8800700147ff804d1fda028423980851fee06e47f58003024e4f2a001c053000a3ffc0268fed010a3fdc0e090030b6211cc05080031f42004c800802b1fe20ad415690071fe610141ed8ff9110649543f788950b22122c2478791066a1b8c9f94053810a3fdc0dc8feb00c2070480180051ffe01347f684730142000c7d0802b1fe2184c30e8623200a401c4258ffd024e4ea41158052810b00147ff804d1fda11cc05080031f42004c800802b1fe20acc024861d191101360028fff08e600ac7f88097035e06d40d98fa11fd6400c7fb809d09ce09a2009c0051ffe11cc0158ff109ca004c7f68097035e06cc7d08feb1fee02741344013800a3ffc05085b302521ffc094802b1fe2530c2178084800b01340469005000a3e840158ff100263fa40de8ff7028250d2009c0051f4201340098ff5011a40140158ff10616092c7f781e3028208c2026c839110e023480280051f4200ac7f8840b07ea10048008ffb1ff218748fe84e109ca01348014013811a40140028fa100663fb40158ff1054e027c20583f5080240047fd8ff90c3a0e1c009818308fe20e48018887037e0f642728fe8828318741a0408d800a10347d0404d837e3fa2002c005200a01347fb81c12006061c0de8fe9037239840d98fed01320ffc1f98ff91ff600b443c9116809b0014802802b1fe20acc0268fe9036e06fc0d88feb20063fb40308099011a0784411814083c300ac7f8804b0fe611fc1f98ffa8283073c2d7840920010236158804d86b600ac7f8830f056601343d48fed01320502026c80923f200ac7f8830f000a4014857822d01363fbc1268ff4800b00ac7f8804d01323fb40d881af03663fa47f58ff7061e0d6c3d4826722fa001484f404d809a00ac7f8808d1ff6187400982b31fee061c3e6842e811b0d6c0464187836606f47f681251fd102360468ffd00ca01340b39001030e4bcc28d418780ca00ac7f887e124fa48847788ff7037a06e47f488cb1fd5059e0158ff10202400c3e487e124fa48847788ff7037a06e47f484e31cc2040a046c02b1fe2040402683f107d216b47fc87c9005a1f843f187e9030e1f543fa80ab200e057c15682a71fe63fd4349808d1219057e2d6802b1fe2012c56e80611fd606dc0dc81e081570ad4304408d87c6184c1f48ff907e2400437d91890886124422a86c3011a07b4a53865520320eb2046c54705020ccc0bc8feb0ac6059c39880ab068e06f47f4408783f20a02026c08d200e021c080900308fe3fec02687e10f920fc42d6410180563fc40df81c1036a3fa40808ff6811b021c046802b1fe2120c0af9003037e07040f0c2891fed060e046802b1fe2187423f8233200606fc0e08fe9010b0c3c7fb404da41a061c910808d00563fc402686131fbe08bc1198ff303c2003c0428fe9061e3fdc0d981c11fda400c7bd84e307e24002042c1b7037e3fac801847b1ffa0e54349828108820ccc1ba404da44220ec043802b1fe202147fb804d200606fc0da8fe9020348147f64085836606f40dc81c11fda3fa473090031ef611ec26f94191ff90136043808d00563fc42c0847b1ffa0e54a0c83f1051206dc7f58ef5235a1a0c7f981e704dd00ae015804d1fda00cc0d882c31f41013601581c5009a3e8412281271fd206f41bd404d826e00ae1629221009a3fd41238245047e40147d0802b0cae011c0c18ff720061f9c93e87d7040a3fb404c81cf02020c5c2d585af1fd23ffc80081b71fd6018414d86f9200e02142419256853712641f883fd08863fec7fc94a725cd08160d882050f510136026809f0136041e7f680331f4100ae1629221005606f40dc842f1fd239847fd81070206401c1ea8eac809b0b14418922100560134422884724fa20dc3eb81831f4200cc12482411fda40147f781cf054a3fec14d8283050a3fcc0f9914f22b609ec30990070d0617fc08382ab0d923fa424181bf20050a960198fed085e3fdc15290030b5e16c4800840b1ffd0a960df81bb1fd239842e6429b84924014120803305720b14418802b1d0239fc14d86130c7617fc80381071fd206f40df8ff720061e4c24182ab0d950a6e120823d229e008414d83e707ea01741fc83ef09e63ad42608a0c809b0ae4015804d05763fec17d8fef04ba18cc8a78ff3054a459a17dc1eb04863ab4802838b200d0aee0268fa1030649f402382c5244200ac2178ff705520aec17d8243230240143098657200611fc92b800d10fd0bee14182a91f420ae4162883110d200ac7f7825d06ae0a141848ff31fd207cc8a7827b037e184c31886832006401c3c986cc809b0b14910802b006609241208fed200a3fbc1c5900705f63fcc0f9915b1ff601342178ff7064a0a0c13d86931ffa019423c8880885f06f40dc81c11fd2398488b9002858b00ac3f0884311a6060c7d08033048a09047f68ff51fde0b148a78ff305f70a9414282fa858b092480282451fea) (ReplayFast.packedGroup 6 0xb060108278857714343a184a5229a160c4598901107a1dbc15cc61909d10ace13a82a0856314b489742ad8f7a457a118c0e904610a9636886fc816f0d7c7d180b7063d0a6e3bf878e85234f048cb8d151e8e4dc2147c7bf05961c22144c60d0e5e0bfa142c3c922b109be2f0865f272509a6a0b88ea84cf0f8c11d926c848f17ac1f2863c846b0f8c7c5423385b64aa44754231843e399a117c5a726e508b600f801b01e1081610280c901962bda102cb23018e30f20fbc1f71636031c61941f78192032c5764043a2da010c28b85191afd07d6a338d9683c7160c624404b809640fc8148285207507865af80c71901010e8b680431b9d01262489172808745b428a8d86805b0124021802d040a0132016c049040a00b20c9c193228a1bac89041938dd21bb4893413d8b0637a2024c043039e4ec418d80b1040a01240c9819906fe059c3c28789037604f43b28e5d1d6607dc8c58395004603ac020803f046504f60248193008608141cb837f0f6a059c18d837b0f7e02c40f18f912762151407584d1262a08ec11b82c7283208b40114049840a02c402181e31f22055c9d8831b037605f40d78f0505c60dec0b381e11cc60c7c1bf85050ec61f043df823f0dbe50642a282c7276623ac26891e7082a121424c8049014e04f43538e00827b37d409e832d26c9029e6f98c0f1c25012602480a71bd2160c71840a78b121614a4c4049814e16242c280491b91029e05388df2921029e3538e1e809337d435d85890b0a193c87e8bc105224142021c0a7008602c40f18157083a0c6c0e781f5037605f40d78f0505c60dec1bf8e63063e1e2c3df8a970ec608fc16393b311d6479c02480f101ea006c02084d508721414237848524462ac45458aad15521aec63541f5808608140f18f91033208bc07480eb008200fc00d81bb063608ec1189419231607d4119c3f1299508c618d823b039e3acc795422f8086064c1bf87b50f7e0c6c1bd82050162078c11d8237058e4ecc01193af072a08b620a84990dbe46345f340438086081618d81af00a907ce34c8be6808700b4021404995361a9c550402d814e078c7c8831b039e4ec40d791d306fe1e143c4878b0f7e0814016817d05c61b0473181f30a8a34441e184da805b1e2c0e780491f02136c2a2802d1cc60f7c8c58073272d081600f82e7274210e467d85448087010c053c7c1253d010e0e7804309b207d40f18f91060606ec7828a97035e029c0f3c1e7155e2a142838a94814f3f8485c9131211243a405380990fa1010e02181f5839e1d940dd84fc808745a40f1804323161062021d169071e078c22c845b03ea010c9cb820483eb078c12e81f5040b0c7c3b19419083107d6395871d05c60b9c1bc81ad02f9079e0f38f3114f5079e2898a7683c70c6c0d7863683c3078484d812b1f91078609b81271f7d073e3918731063d061e566832d1905060e3dd8f9125c2091c1be41679f7a3e720afc4a9289d05061dd942a827b1aa43538d53103a37b209dc7211ce104ce2528342820f442c18790ba8207099419b4101893a3c62055d2ef0299027613a8696812f10d434b408d8f1601e423640858f0623e2037c72f0e420c72029c21721190136099812f027a3eb2025c04b22260a2c87a404b851e0a1c87840498f1606b2019c1b9254100b622b8414805707d4189823c8027178c307400f8f9a040a004c441087615bc2b140058db21c842e0400388ee0adc92b4001800a3ffc016800108ea400c00181011f41000e0018ffb1c4e00ac7f880051ffe000423a900303823fdc0df8fe9061e06d47f681bb1cc200b42d98129283d00060028fff005a00cc7f680091fee06f40dc81c11fd2398480185b1024e000480084e30206202c3fc886b0d52122a000c0011f42000c1604009800a3ffc016801300023e8400480331fda000c7fd802b1fe2012c159806f0fae003c7f481bf200616c40e783f902764002007c02b1fe2012c0028fff005a002415992572502000c7fd830f046a003c1fc895902524002004c0051ffe00b40018ffb00563fc403080891fd606dc0dc81bb1fd23fdc801804909c6389a000c0331fda00147ff802d00563fc40268061000200247f581b703723fa47fb812510f2240a026c0051ffe00b4009802b1fe2164c1598ff7037a06e40c38fe91fd61f243f09221119500ce0028fff005a00ac7f88097036206cc7d08fe923da3fda016c09d0142041a009c61300063fec0028fff00563fc40168fa100663fb41fd83ef07f240147fc90010c3616cc803801300063fec0028fff00563fc4025804d2832137c029806f0fe61fbc448848b0886462c2a385a30b1a400a029c0031ff60e540158ff105660ab47fb8ff3037207048d6404d800a3ffc0158ff100963ff419a838909162254449889110f618bc3f993f508560ab41538fef0d063fcc7fa81ed052609ea016c02d00563fc4159822b1fee061c3e68322805b184c01690010b5a059c000815e805b000c7fd802b1fe20fdc1f590051ff202ac016900723e2004e031806500c23fcc7fe8feb28322c3c34981b921061b82001c0051ffe00ac7f8847300063fa40de81b7037e06c47fb8feb20063fb41598061014201347d0801309c240043e2861d200a100c25e8ff8802700ac7f880031fd206f47fb82b3036e3fac03080051ffe06c47f680a1037e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398c8524f2b85ba3cf278ec0ed275a50e278cd09d0e5a3a22343c5db0d0d3c3e13c86989db30da426047298e521cc47878ed89e2b4c8434b44e3836e138a76cc6e11dfa0ec476c4f0f85be1ca276bc3c70af2440a34dc675078214dc34d878b1dad3c2e06494b49df306ec05f4bb597662f042848bb49c67007c8e988bb11d531469b28e3318a13bde6ff85851c393bd603480009de3017c032901c9dd7018491d4ee79c3a375c6d289a11c8d200e0ae8d548fab049c54b43ab90061f541d54edda2661bb488f48498e86212276dc57309b9079e8a984da813f3b9c9db40438086079a04ac09f212e0254804409f813e024c805447988f242c423d90b288f311fc23c90b689b320ec26c4eb78f023ada76cd1531ee13ade39984a389723ada0acc1590966128a75bc4b700450dd679683751d6e403a75cc78b07053ade22790b48b8b19d475b44cd8b8a173a25dc4cd09753ace3d991fb03661722756c67724f53a2e8aa8e2f1bce141c6db4e87a29e094a740ce1b1baa161c7224e7f8d5a390a738c32d18d9398e89084e7223939863568ab689cb17c41398698801f1394096800e9cbb09d414f4e5984260c0272ac509262138ce63385891889387e9688e1e9c4f17bc2f8883a9c4346747858e8884d71ce41354e13806e51626efc17701f7168c07d4dcf81a206926cbc4b109f9364e5f586a717f535fe10289ff019a28c26a9cd531afe292c2848a3c9aff142c28b8cc09aa728ec6548511196934d67298e5b0c96391a67fcb8f16f20c9c50d4091836a1a72023c091008d33f6031805f206933ee3d893ec91bb19c446e93551e8d330e13a93ee88d711ac7458466991332246b486b117d5322635786ad175d31f65fb92588a671abc356853298f719fc4544c4984e607f2620c4af01e121ee257887a9873513c396881c985314e40a04bf58be207f25e9c5391d492e4e3a385850f3120ae41591c296eb071c28a91ba964f218c432889d102220948e1818b0b5e4dda592c6671e2922b645688fe964714b42c74b1b8d9e479257dc513238513de08984f695bb07dc5764a87877a004a53bc58507590b2610b82c90c224af423082a294ab10743464a0d8d521a9c6b548dd91ba46524fdc69f13d71a8c61549778d3e1baa486cafb150e2c9c0638c409207340c3568d2491e31a9c3548cfc91bb3454111861091a30fcca5e48cb82ba127c8db9424875b05741d648bd819a39aa45bc207042a008a0fbc1f714f20334513455589521552456c89b2385225e0e2818a9127224c59280c9018e30fa449ca851402033451941e183c22b2a448c6a71855223639782e712ed221e2f188858cee3b22440c60f07da182a43fcce10d4233ba43cc879156e1a84562487b80ea03c243cc6a70d3e2ad243aca6d0d4e29ca439c82b05ed21c65ae8c6c90df0ca4375486b8e4a1cac398808687130e242b34869894a1624274486786a24a72425c351239921263a2873f1985211e6c1875119f1210e6fa8e1490770354072802282b31d840ac40b785ce02da41cc74925c520de218949a8dc314e437046318f8218c2418c7bf23710a963d882a4848f1d8412348238c761b6a405c57917e920262f493228fff178c98a47fb8ec24cfa3f0c7690fc11fe60ce88dc8feb12a478747f38efe1df436e47f185ce4e8a3f7c53510e1065605881948fd3005c44b47e38ade364a3f0c73f1bbd07362ba81cc8faf0b9497b47d1807e473a3e6c0f101ea01046fb4319863223da2ffc55d08810ad615a85fe8f9315d4248936c8273433486d81391f891f162bd80e10a723ae23d4c587278d1e4e3348f908dd7502437546878ba6177434344c18f6a13023b9c35124a11c461b4837c8dd731ec92086ab0d5219e45ba926318511ba6163837a8dc303941e184d88d9b19d47dc46cb8d02216a364c1c1072d0a4633c82908d7b0ec426a46899e761dba32bc23b0db50dce2ba83728cab1d7c8f782e306da4a6a329c679259d18de10b86338cf252e2318c57728e518be3de8575248918263a4849d09d2207c63e43dd858e27aa115c0cd0991062e066818a820b0ca467440918122393c35f8e5481231adc35d8e4a808f394c72d86b51cb10046048802726061f84910854900be011c23f911709ce2b74008810504560f722ffc4810c4621ca2d9cefd01c6474a2d8c5a50b6215942b081b90e461dca2d8c78b00090bb62d2942e817302e417645ad836639922d5c6731d91164e2f18591877a3b022c6c43528a612e4079804100723d322a7c57909a9151e16982f68a373c744de4501847a094a279d1d91d0e5002223c4a5088e11342a691b51f5d138e01a814c84670d9c11944e18b0a4772260d1cb0d3912f61af82e31d39123e1b191ea89171ed4a2a448385ae23ca23ac5a108b712c47444449812e1cb4a08442f8d124f6a215c50702010fde3538e4687cb12ac21a945287b7178c04b80131e9a00ec14b807887b30da484143d5a98e3d2c08b8edc875b475c1c5c91310c222c43888338871351440be43879fb211247eb43759e5a42b21adc9fb06b603240668a2c86b729fc0638c3886af11bc2b7844108d10d0e3e08f6286831b447be43258eb61a72191c0b51c41015602a831a862f1e2c16692bc82b314b40ac430f9aae1ac45ec42ff8b0a3be42a742fb8d2e3e0415042c59bea38ca161c05d2815) (q (ReplayFast.packedGroup 6 0xbfc80240038006023404f91d5156e14648e98e3311d6030407488bb01da368c0cb91911c8a0ae4692835f1b123cac6fe42b99b7e0ccc15c8dfd0b0a39ac20e8be706ba0b0434b42b99b7e1d9416d873b1f822f9a0cbc08d013e000c23891d301da368c0608e370e82475455b851905b637544de8197093a226448a88a52322391474082b9107111c604f82ff8ec60b6c15dc23b2755027e0468c6d0ed638dc04f808d00060aec289850d1b4647146ea42bb80ba0234001919103b239147428b291b460aec5918dd48577076408e89d513ae05fc24e86151a4a0d7c7d18f8702ae37f417f88df18d60aec05084710d8e481a594c05d01c214e4a30461585a61d0424e8b2901fa053406089bd1132455c9eb861521552ca66e384eb0c2a222a3b5c08d18da400c04fc32d156d0236001808d0c9e474c6df88eb11763d54710408d811a193c04f8c69065a2aca04fd191013e099e3248da904ce17a436e409f811a027c360ca8d065a311a04fd191013e0f9463844f3865a296204fd191065a0f9455d408d800646440ec864f200638ec02e83e516463742001c003011a386c32792f11c2d02362798b4b00060b8c3c186c118da1cec6df842d13362fa410c820917ce1ac46b391911f4639140ab80b11ffe0d748c683af0866027c359808d1baa31ac8068dfc8d831db4171832d156e0d7c36091911d3a3ba47228dd51d0238dc594827504ee2fa436f86b11ace46343b58da3107630a23b5c76b0eda033424e89bd1132455c45282b921552ca65f38e3d058e4bfc1bd8919038a4662279c0030c9e1aac34f92f117ca51c48fa44ef9eaa08ec3b1805b272e4eaa001c4ef00061d8c11d8f5509e616ce16d91d324fe3ffa279d2410c920cb443c805d09e513be27780030a371a7c8fa44ef9a4a000c32484ef0ec608ec7aa84f300ba016c55b9397065a0c846368dbf11d61fa47ff44f3a9560b1c5f344ef8eda192471b84ef17ce36fc6368e451c3638f41968ab700ba3a1497f89131232213c4148be70b6e0b1c0e2825b04ba508c0a681ff0182151a277d45717cd000e001864f200e1dac3b68649232213cc5a38b4f0ec617a411d8da90c7e4e5459486b307a2161c41c8915123220f4414886909d213bc9138b31093603f458a8e8903820c6a279d00700064644327877f0b66146c27985e91c4f31a46df8e218d562f92279c64f0c9213cc6d4948318d24e4416d8f5d29a536a611d938289e71db432484f30ec608ec7aa863f20021acc6238c711456161c6d488388b67193c324832d0a362acc55d87630bd208ec31f93950d660f8c54686ef267513de0ea84f68a37017480184f30a5a07542c744f38c9e38ec6e883e58dde1b9499d40039696464428d8c6d23a60304475826905b61cec8038d250eda1dfc3b483031b7e08247108be90006027c19185ef06ba16cc05880db156e368c5ba8dfd28221ac48c1400398da39145a58d251d0237540018ab7038e477427988c30d6237f40cb8d671b4607262bc83e4800731b44ea89d7023a1ca41978da31066065c4d088c3122a16dc2da88390392000a28dce45200e34943b5876d065a0b4c55b805d1d0a403c2e8872f1c4e368c28d8dd50a5a163c74e81c5069a26d2713c72d0a72389c370815102160d7228dc49d019a146a807d003201d40261b29008a01f0174324900f04b60964770900aa01f403c80ec2c7167921ce24e80cd10e61312807d16320153a1672285810b0a3a047428dfca0171b7c34c5009821e0c6a803c77f1c36193c70b823b1eaa1d8c2f49001200b31741968aa720070d940878b40a0031cec3f88fffa60e23aa7fec8b728613feea1887f1116d388639d877f0ec617a47aa80b3260d31861d08e20896712cc6304ff9816203ca7fbc43301190d161b0834493c315f44f0438b86a24ee42c2815d0715262e367898a9feb0d340e293fa8aab14742aa4483893e120a3dec5951b2d173e3de84950aea173a7f9c0770afa06a27f8c18125313c8616386c98f823c82318c6c90c613efe2be8fbe87371b441cd42a5854a098c39293489fdf4fec0da82629ecb1694782482d9eca154a1cdc39b105928be0ae8a2e9f5715e48bf4fa98eb6123a7d0c281053d06ae2bd81aa888b0dd40958387870e3eac222844f1f5106ae7d081aa9fdb3f8c09590ba9fd7487c9a74fe98eba13027f0c363240606bc9a74197893a14240cb45b18da210d42d849e180ee27840d781aa8bef17dc2fe8f1e8db31d6ca174455869a4f7a002c2cb0da21b64383917f08aa001236cc6d10f621c5415281c10db13efe03b905d0356107491746478bd2191a4fbc57d13ed120e24185fb225908ce3af8232901308ec404439b8efa07ec1cd9320905b20b47df93e89fbf1b44002c7b1000a17040e08721054902060408ef49fb307047444fd784ea49ac04e4f4581023d1401d80129f93128ca0180229f8b034c74d45b98daa4f9a118c2310b713f0610493070bde3ada7dfc5ef08713ef62b78f629ec31b547b04fad86ce45da7d3c5a109f9373e0b78dce8b73414c2dc827109453e860d781ac9f3b0ed42a74f8981d24e721c3c3871f4d3e1619686ea9e731f0479c4f818aea3a5a7bdc7c124c93de68d993e085b30b644794f778a1a466a7a5c49d1e3d3a9e2b68ea69e7b139c8344f3b8806183a798c07705453cb61de87fe9cc7) (ReplayFast.packedGroup 6 0x1a945f845998b32172a687c7370efe178c9c84c7386ca4b125eac6491e8e34548ca4b3186ca13ca591cd5d0a264de255fc6a30dd527e61e38ed3289d274668081b324692386291815e9013527401148039662517c6c046c78a7220043638df68feb12742c38bd5134226d406080fd20811c2e479883d0c2e1c2a3e8caa70a2629f23e6c3b1271d1dae2b5878e8c2b31e42fbc32d158517b60ef8d0e80070d9496280028bd7387c6f645b383620c6a2cac1d30ae205b47a741fb83f61a32279c1d306fd13be255856d071202c42b343d5952e0cb462843c9836e52921d6c5390c9218fc320872d0bda17ac1f484d886331ce48a993a4806f0f0c20d803709b90c569e8891286270e847d74267a6163652117c7310626140a077c0ef1645061e04f84d709aa0ed441d409f8af212b48a9883b07921372046d44109ad01be0378a230a2230c2037c5090a2e2892015c1bd02a5000e03780030c9a194401584f70119024e1d8802280df00ac3248da90e5a0f8c11782668057000c328864d005601bc46f808d81261934328818680df1d8c001865104760f540378319189501be1ea9003000619443b1823b1eaa16cc5188511011a05fc015806f0c920eb439c861518ae0c54641877d06ce027c60391e8875b1d8c11d8f550b6630f41d682cf27550f56001865107aa400c1968a9287ab0cb41ea417d816205f204fcf5504761d8c1b3809f180e4d9c3e843d58eda400c001865125e2297c169808d05de05fc11d8763005601bc32483ad150618545508315159a202443c4315894a1d8c3b585890e5e13ba046c23b0ec600ac0018651062a023457b83199eaa16ca18ad00300061944015808d065a27fa037cf6f261900ae001864d0ca201bc04980030c9a1944037802b030f0cb455f402b80061934328806f1c46376c0158093a45636fc16a402b80061944326818716a6017408e850d0e86024ca318dab0a7210a40ea853900ba19240aa815301ca035418a8649046e00ac01183b10632105a18ac25b058e0b563578bf081270624181849d019a0f544de8d2d1132228c44d8fa322ae229441088c102ae46440c7818b1ca2024c2c391bd107217dc27582b728260b544ac41878a1a1d0c326865123aa48ac5948dab093a0f546398d2c80df000c32890030ec608ec7aa84f31eaa08ec001865120061d8c2ca818700de1ce47aa823b0006194480183150ec619243a191910b661f340e3832d1906161c4da86af069a2ddc9b382c71ff91f363b1823b0c921abc43c8a190efe17a41638ffa80df3d5411d90030ec6000c328806f09e716cc279406f9eaa08ec001865120061d8c0378595952616cc1968c4a80df3d5411d80030ca2400c18a87630c924bc48c885b30b2a320c0378c3c8b2b19442ca832d150516563a18651093a0cb452f83d585a617da037c49d0b0e14343b1806e830f1d8c001865104763d5480181870b660f544ff832d15ed0f563b1823b1eaa16cc9788651062a13cc1ea93ab0af61cc49cb83c31a6113ce631832d15590f5639f87630ca219241ea8c3d189612742c3806f89de1cbc0378321069a03f4a2444ef8e7e1d8c9ca863f07a21acc2748d2321550f56328832d14be2a4c54182d3075b12742fb4187a006000c32882ff2322061a18ac3151b9a144455643158a321434549409f8476192427782588007000c2798765062a149404f8b4b1ee6391440183d50ae612a49088ea30fea0ec49cb8d2101e200741d643d5956e2d2c7b98e450a4a1d941968c6d05b623ac13491d329a6082419183ad87aa045c05b85810b2a0c7c69283ad1bf90c5627980030c9e1f3418a89d1156623842b992111d460ec44fc8d2181b63ffa470c64f1ee638ec559852502fe1d941968c6905b623ac13491d329a60824191801f022e02dc1ea87bd299234842c08df9075b0d341d648038a4a01740ef858e8f9b193c2798003062a2d1c29286308b37166c759431589e6000c324826707c61494470859b249e13ec18a939489e71f3440187cd1baa274455b851109e638dc04f8b4b000636246fe8d9911323c2c6d1832d18da23ac13491d301b608248a98fff0762342a6ccc5890e86455c45290ab0c3221a26c4cab70ad61e041968e9718d9274646f800291ef0174324847104b221b401188f7082d13ce3e684f31007464472244f38f9a3754401809f1696274455b85110ec608ec7aa84f30b6631b24e8cab71ce21e043b1873b05b609a48e989d1047616ca591c0db0045200e8c887cd00061f040ef93191a4a375404f8b4b1c8a077c3e0853f100637f42c48ea9075927e61968c688f9b193c3e6800311be2acc1968e2691bf077c29f805d021e054a3e6d1910ec61f3411d8f55200616cc36048038ad616642e447cd813e000c80192f104761d8c7aa85b3164627e446f880318a61f3460c4803a5e213cc2888a9b14b21f360ae87cc89e74bc46c4834d09e60cb44018a9a9b134bc43a18b4101fa0cb454d8a590b1205746d84b2386ca2c8a5a1c32d14f92cc6288850914f92c8e2b5823b1682301c0db85990ac527e6578832d13f1237e6cc8c708f9b1b94635476b8b12129418e8321069a03f45ea46c7876220ea30ac56b0f021ce42988ea510021f3405880b30bd22d0a238c2e727690ae67388ab6832f14fc318409f800602361b283968007000c70d864f1c2e))) (q (ReplayFast.packedGroup 6 0x403608694091ae9401e06694b48a13144c2848c449ffb50240868be69f1b18345bb44e3971a1ac465142b1a7860e02086c2b1021911861b08174875b48ac636410d821a12440ac43058ca22412086c10d0563194c2309290821b502408682b111ae47ca158c3050ca2193c24283ad0dd631746238c6905623e3463843ad860a19443278003075a0ca47c68cdc875b1944001832919ca334c1f28cba860b043439c9409000621c4182857922fe138c9158c11075a4ca2271c64d0e7215e48bf80032812041419483ad09c53e363ad8ed8860b502424c410d8eda0564182810d0c9e19447c6800318d239044824f8d8ca2193c00189050652390466e410d860a0564a04800310e23e349158c110ec204349944f8d8c9a5024001832919d2138c720c76102190c1618287a90ca21a7c70c8e4107ca374a182c485060a1ea61b487b519290c16a04800310e23ff47d286eb18c6312c6088c3d1906175424e87a90b0e16d41828f8c9f4b50240018fa485631adc99d4159a81247ca086c3e30c920ac495283af077e008c0868158a00b318c2898c3ca0031d0c3a28cba9ffb1d0c3a28cbe9ff70f043294fc19a9a1a8c6f040af82aa02bc0a943ad8a7230a48f084ad07593ed61688c90875b1c8c41d82390dba0eb27d2c6a126f93ad628f8eb49f170f0430842a7854e3e927c4c3bb08dd2d868a986bd01e2008c1d881e68d7b14e426b85390d7a20ea2f5cb610bd502fe396872f0e4202fc0df947c9f0f31742898c369ee7453c14e4cb98a1232e220dc41908360f841e74f6f82f23d742b2873120793d760bc856684af485c12b4175803e005c0ba93569ccf087c0718e669e5713f41f585029143124ca5c83bd0b22228495985e506ad32f61b492c484cf406413341778e8232f2084c1770212070a78ecf471d81229e739805d0a5a229a786c49f1e191fde0e98e648df71bec3fb84169e2b0ca46384f11865a29ba130c49311ae15e41dd826108de2eaea0c8baa8fa33c443e84f0b80ba3ba61668ed384ba460412d4eb781da3c7417e8eb387860ec49cd4ea98ec20f8c28f84a909f13a767388219041239aa749c32309f13a1639884f89ce3461c18080e9273513ee0e081bd09f539ae9cd8f8905f916660eb85989c933dac51c4e3d9c7a2e243508b8a9c7b1a943578cde81270174324876109520f8ca4e86e105624a9404945ad8b5a051a719c5391bed389e73a8fb4846b1d8411a4201840201a48134cbd8e861d1465e4e2189de20026f6c4e306524ca2271cc11065a29220d6c57b01c207640d684e3034d36665b08cd29b0303bc17e4d6f869a1302698c0f500012fc68968c5696af033400044a3894605dc5ab4ba996de2db45b2838b15a127ae670832b156d21061db919486e30dc4420490b8872233a47bc0b301e5000e8c880028b9737b42e5432197aa39243518d6e810f021c34888aa85130f1c8ca40878b42242a001c0030c92021c19083c111b60a24375869f0c92000c04383c1051231cc46d832111ed0a2610d828886430c84327808718e6000c32483c111b6194c6c08dec8643000c324832111b60f04043405580aa0532436cd0b0c2212b43f8c4af1ab90e361e0805d0a723a4c7ac4087800619244f58d090436178c76480870fe2193c4368003071a27aa3f8c0030c921fc44f5c003280a27ac043897693d7000ca02800318e6021c37588f7077a27aa47bc6eb0ca61822436c6ab16e51fc646d8d090436178c7648c73010e2ddc1de860d8d6230aa304c6a516ed021e04386090c1a000c32488db0bc63b2432783bd0d561aa45d4460d80060e3632485e311b61dfc39b876304763e2c1c687f11a6118260438d990c9e2f5432780030c6e37b2043c32d0006192419088db0bc63b24639808717760ef43588d42810f021c19086090006192446d8c73077a178c7648d090c1a28643588a728c1b1f040ef93191dbe34b2043c3210006192446d85e31d9231cc0438bfd077a1ac46be40878006192419088db0bc63b24304860d18e6021c8aa83a1261a0ef44368faf1132455c47b8587107218648d448f797be1ac46af486d97921ac46a6460d98e6000c5f886b10c191826001864911b6342410e91970bc61dfc0438c730e6e1d8c11d93371f161acc1e883eb071a4e5c75b88f715422a4c5418acd0b1214243044321865a31cc0018649064235b410b886c86430c8463980031c42388e10b8d749c4331cc3248f3f111b0b1c6ba432180061924a5c83bd232e2234148919502161c84190823f1679229e45384149b3331cc0018d818dba4cda691c2c71ef5045e6918291022e1ef2436cac50d4652e45394087800621b4639808704363604375869f22a136060018087042e36640018d8110da387e3278ded8d3e1aac5f74d9998e6000c43684f7010e085c1968d6d958a1a9450c4bd58d3e1aa46b640879bda3664393872d0006192430883c510da1d9439b8bd5010e0f726f6cc7300061924a5c886d1ae9366600186490c153626a328d9b0a322a0a436c7650e6e19243bf85e31a12236c6878ec9232e35745ad886d07220b8c78a4d818c9217846d44d5d843a082c0114d318c9242348cb821d004534b636f93ee9a470ef424887c911b646242084d2183be0552306c3bd1add0a26324860d051217942f380ee97ab19249aa860b17aa1c8405b45cb9c92) (q (ReplayFast.packedGroup 6 0x1cbc39880ef1d660f8420a94ad073e1b7438cc43309310c8684d88eb212210b48c382df058e09e462a872f0602030475483e306423a7438c8505082a1b7424c858d0d2e2fae20e8a1193de427c50886a717a22f6c5f68bb725b22faa508cbfd17be2eec9698bd693df2adc50389ef1412284c508838b14392ade35586af156d2f865ff8be117b24b4c5de509f8d561abc5a58e1b1a4a368c5ba8dfca1370b1c216918705be09e462a87250cda3b645f38e6b8e5e402a27ed47f09f9109e8058be68843461c1808f8b0a3e2362106ce71041a087c735408f8052109c210823f011d425e21988cea0f741ec18e5091a30e096416f823ca0f32d346ff8d27237636927f6c77f0bd243bc259802288973dfc75f4335866a112c83c4b9d952e451a083d129020e4c4a158c36905612b9e76f8696945f286c5ec8b8f173a2f845e58a2f15cd39467f68e509b034e6c6c0508384a209149054fd18866387a7e6c361273d27264e48fcd0c323f42834c6df1ff30d7434c4125a1d63f8c09290ba8083010447b4fdd8f421d9a562c1d51cc9272630d8fdc8a03461c16f8500860f27241858307215127264e4910085b70b6c7f64a17958a1aac50b4269a3a609a47fc8fa29ca342ec885830b1ca10b6e74982db1d093a6e36e86408f570c2c3d54e55847a096a2a7d4070705135e6eb8dff0b12391a09ec5791c46153c26b83b501b6395474d40a7827a029a718d1c72635303e1328bbc814f37347188589014d04f6607813d014d414e0de837e9d0b461c17e803f22e912d61f187611d0a13fc8c382fd096a534274ece9d06011ef63b2852902261ef2436c679078221b2820d0e7078e15e4879934d0076079ca4980789caf01742488e57082619b4a0c8466a07f439c40e80d501ca345281ad301195d40a63568c008a371a8428d44839136120a7d3c4b10eba3e9a813d0e7078e524c11181e69267470c89680c1126540662b694b0986314fc36183bd0f921244024941924ba104a284c4a525bd125e2848c310a1a30d2110c221092e461c1d983c52735403ea49809f289d40361e3944f26de027a739c67f1ce53f161e38ea69f7f19c4a5c47e39446144c51445678862159a1dbc3b70fc53e961e38df69f2f34f42438d948237046c7cb40d981d6036468a4f9b80a6085c14e914f0cf209526bfc0d9116d08166bf820515053e2e3928e8507be4e6a7c0c6730c2139563988e549e2719e47894c558cf23152150c2dd054116662b58598859319cc164422f8e4a08ba6d4c66d1b51166e3ae859a908f1d0c42348698e9221a277ec6711f1508d632f823489771dfc7c0413b8cea04ea1c8c391097520de2b7883690831eec64a45e58bca2102778c0611de1202e256880a8b1b15bc2c64eed85b6534a76ad1ff26412d76336934a90ff21fc3538b5c9d3b010446c4e939daa4efc08d4e27873e1c8c3214661900a389c3308f129c4f389c5f34cb99972342a077c0ef260e0c0272ac2df01de0a149cd4e51a2361eac88543218cda0c8270fd39b1c3d388e39884af095a3a6a65cc3c3076203bc8a991e88b97085c163825c815702ac2be85ca92670e847df419581c215ec0d3410d950652d454940df821a065406f47db865a28e228dc6a31939037e001810d0ca2037c5ae432187c61d849528cb882c742440b140e38d6e20e2055c1d90155037e06f810d0d3e21ba06fc9330a360c8406f80e28643043432883210fb532e6742918705fa086474949338642043401586510fb71a7c1958ab48a370c8428d810c8b97076403e935a864304340cac6492812193c0ca86c31c4643820cac3210c6e172a086d409000604340ca887e821b1f6ca04810d032a2f9ca4f82578652490206fd3750c9224cc74e83e1241608fc06f805d03b20dec0de814c832b04343ed940903b2017414880d126b606540d3878b0afa22341c1410da81232e408687db00ba192412b4e1f9dfa007474d4d738eba3b6212bcbe71cbe084c163825699731924789810c995339143268e508fb7000ca048ca90fb621e2654cca92812000c65c8f9b149132e6a04800306560cb46084ca98c923c4a62ac72f18a90a6614c807c928f06f46b9486ba90a2ada402c73b04260b1c72f894710d60a723edc32b10fd00ae29f805d00550a867e2899a8057077c0158f3881c704343ed810d28120a8402e864923e62f9c4a38e5905be038c77e83e110090a8608694090541321e10c8eec88af0b1c10982c285431cec8f98be70426397c4a38e590e621cbc16f82e110d6038c01182a107c20ebc22b839e97ab14fc643426f843a09ba5aec69f19bd07363e081df0399056672a8d850a2e2a4a086c10d02b225da453c56f08de01d41b0949682b30ca44538159021a194432780031c3e3372453c159021a194400186c30d3e496a0acc10d0c9e05645ea47278e4e32e465647278a2614346544159a81205640298d74821b2d7439b810d2812000c3248fa5182240341de86c3232a1c9c3978721114e4ca2806cfa50dd650244fd4fa596ba3e943618e1f8c6e387a7feccd70a2632ca7d2d40900060ca465186a319dd0eb629c8e72820b04141d64b5da812490400194091f4a21c2082c003020a19345ae4e1fa812000c2e5864f201d33a60018ce10c9a33a2086cffd201a1924a5c94090d8604340018e1f22a2403e9be86a5263d) (ReplayFast.packedGroup 6 0xf7c3c58383036a3d4a183c21b0709080e01a8219041200942a7878b011e084c10d82f91d0a080c25a8307073a16345f3430781e6007c2a7878b060e395492e8edf070a0fcc20083f506464d321f9d25d08de11ac1f7844106474354805430781e61e2c00f91e71dbe0e1418383ed07fe4354235900b16710c1e9a6846f20160fcc86a4203804a153c01a82090f16023c10c821304360be474283230a9e1e2c3dd80f30182479c6ef8edf04060c1c8c0876107c6140c1fdc1b5064307041bd430784b6102c202846f0709080e282866d01531b7c054408f81b603bc1d89210804b00940b6808e833f2b0c54789a114fd05b60b582b4811f00d401288bb1d6e08fc12582130e760bbc77082031d26023c7cf80430852067c0b38307096e15c40b685670b290c1e2d48a97217244643d59108811f00d40128eb70406151410c82130436035c77091ab011d080e01a82190426086c01280d71dc208fc45d824d0ff6023e8348be6804b00d4012930701620ad4101808f004a0c1c8d583e6860f00d47708203011e0094983821304361fa410482191b0208fc126824b01821cec1778545008610a4728863506420f9c1fd856f0b1a50ec06f81b50382059c1838a4a87f7126420d4321808602a2101c08f006a009498380b10426086c3f4824b056a080c27881b50b460c82101c035004a4c1c058808f056a3b841f1821304361fa41019179084d080e01a8025260e02c404782b507c61b7c10482191b02086c1268fb90182084c1018ef3073b00d410d8213070b0e1435586a90d4e2e9a1c2c38517d21ac46b343858d5a1abc5d642038a0a3b84054cbe714aa2842047c035004a4c1c058821304361fa410482191b020934125873b0152105c20c83cf08a6117c04784a304060de4901832182ce27ba054c035004a4c1c05882b501510926553864b155103a655b8a18815300d41268209043200946c080a90a8a3d0439091ab0426086c12440a981d21c8401a824d047e084c10d8025260e02a40588249056b0d8490142499dc2109a074c035049a08fc109821b004a4c1c3f480b50152082410c8d810a56141417c873b0a0640f407441a39b261aac3578e4281d31b7c12580c11dc203a404788f70d1a17ca074c41d0b462842054c761106a1902012c035049a092c17c82190e76007c0798e23076200947cf841707be02a2012c0350432007c079851f0a6e388c39d82f9049602a4749821b04260092054c3e128320e643b3808f0e65009600f80f3076208fc126824b082a01f43b38025073e028e2f78be6804b0e141ce8733251e107c0548425056a009203ec01f17723a6c38c8e26806b50248c387251db22efc39d8301230e1cac392872f05be23ac0748e1300b63c8c62a82e1085a00d403e8255049205fc75b8f3124e20a740d1819d242a453c1bd861307c206f40e084990d2a3f24190854500860fec05182c5224642e48a090e90de6049c56542c59bea0b1442185831bd5028e2039135224644f485c914121d250a405181271112220a203c0a7152e19441958d9919c90fee85d90eb226e450c8a384e7024e2a2a124c2550e760c048c3872b0e4a1cbc16f88eb01d2384c02d873111b208f4759880507c20a7434a839e80fb00d45df873b0602461c39587250e5e0b7c47580e91c260e1402d8f230e620304207866d0492103420383fb1f160e7c749841d00fa3adc938829d034606740cc8b0f06f610840e085628843010c2d484210dda14cc6fa82c5108637ac44f8dba8ddb44d488487ed21ed14ce0538a971dba0cac15a91070dda43fa210c5a9217a45243ea90ec80fb153c46c878b09a900d65df807d04aa10848c388eb01d20b7c11e873b0602461c39587250e5e0b7c709866103a60e0c1bd878b03723f340d48433006901f62108eb7230e1c94791853311d631545df873b06021cac39782df01d2384c02d8731085a1924336840707f60e7c03e84310b2901f6160841d018201f42198be680fb010c2a2807d207225845f04533a30e1c944758421177e1cec180872b0e5e0b7c0748e1300b610b41ef8f8b081e09548b1823d0e5e1c943988bff295910868c387251e462efc39d83010e561cbc16f88eb01d2384c02d8c550e6210b492e854f11b210843c58eb31d261354282840b07f2103c237839f04aa458c11e9369295a10dc3598849191216a429986f10dde398ca3645338a6627aa424c04b145e21243b788fd22ae3fe4314834f17824cbc5e74ff997fa1a9c5f64ea98d3e392a738c279201501ae885911b2176436c0359128977f461c3928ed9230e1c940748301058e1cec395872f05be384c5df842d04f231542134e6b8c9e1944559832b19b92efe1f0908281d303a4166867f04b903a68c388eb05be03a412e82530cda08f24b0c17726661f7424e8961177d07ce7fc8be681d307cc75b91870e4a0c0421682df1ce203a462a8ed91cd53a763508ab89cd70b1c13c8e9d17ce09e47354e9d858e1c94791872f0e6219b41f094ad17fe151420b8419075e12625ffced90dba074c74e8503038206ec5ff4e9d836e06f45ffc37f0f161a5c0d4843300f9078e0f18e1083e7461c3928f2303e50c863928731254d07ce8c387251db2426c12c88eb212210b48c382df058e09e462a872f06422ffc2a28e9d082e18ec0f94bff91d642448c382df05c2)))) (q (q (ReplayFast.packedGroup 6 0xc1e35786a717bd0b6e55b86a714290b0635386af15c90a866d98c0f1a0d084e10992af2575091e3918721073d08ce3c08f8e8437036c1f9421985820ad2109cdb91b5e36d20a4c1490d5a1abc5cf42098d4e1ab46bd41f392223a1a0b6ca0d1c8905265db86b11a79050e11e8258827b0a8469a40f38d5e5332004c00908f9036e35486a71ad1034e43a86a91cc100d63c0876a804b00943da8233004a32f401a824701a500d601280351fc2034c1048ed90e42084c0b682da80d71a845634035804a502401a8ed90eb601aa069c025230e1c9476c408f8d5e2ae203ec49901b501ae3da83690db60dfc0da8716806b009401a83690f6a4ad201ac0250e7600d476c872502920bf201ac06b0c9200d410c821b041204f401287b523be1df439d8fe100fa1c94390875b05fa023c2a280f3003e034c72a8f591dc20f3c34b84590f1d034e3da824b0e21023e01a8213004a1ed410c807d0e4a0bf403c8fe100d6086c104813d1d261cec06991df0efa36041d8814304d61d6c3da8369230619241bf837d230206d41258499082a0e542228f69163e07cc5518a950b062aba035c0250e76023c39282fd00d605263da877d06d2278a035c035042600943da8219011e1c9417e8fe10eb61c84104813d1d261a0c8ef81490086151407980b100d605b63d08f0e80d70df413c9181049a01aa0a4c035042600943da821b0e76034c3be826b0709050e21b84ee811f3b64012407d804a00d424784c10372084c104827904361cec069807d004a00d41098209091e09e410c821b0e76034c6c085ef011d01f603e844902861aac3538a15172e2edc5e88bdb16ea2b820a1c143213e2ada0a1ca1915ca2e6c5dd8bdf16ea2f5a09ecd73004901f639d80d30739009603e802b004901f603e880500fa50247898be680fb009402e873b00fa10b44cd80d3027a0d7c7d182df0292050c0b6837a85ff357c2898d4285f3126420c413d827a01f4012805d06c20b741a382df836e06bc0a942a19952193c3288e3a827b01f44cd8025029204f41b0837a84b74afc700413d804a150c03e8d390a5a10b41508e5f047e093416e81850bde0b743bf873b027a1d9c7ba8ebe827b17bc1f086410d26389c1d7838480fb1cec03e80d38f7e0b342d6829a811f0ad41c2407d804a01f48e980d311d60824643802300fa23ac1048dbf1eaa17bc738407da81201f40128f13060239646438e1f011e3f441c2407d804a321c70f85ef0042017409e821304b601f41be838304f2052415a84991f9a0e54263407d80ba01f212dc13d05fe0be41098025190e387c2f780210efe017439d87bb00fa023c7ba87670cda096c13c86390d3101f62f7823f049a3b8416f869707c20e3c03e841485ff0be40128c871c3e007c3bf873b0966084c0128c871c3e0b862f780211ce10b7e00f8ee120d104f6012805d027a0b1c22b824f9ee6094a09ec025190e387c2f7802104f20ad47898384804b0094a37813d1d5e39645f3813d1cb20094757824e85b71f040eb837e84d30df40b6c23f063504f609e821304362f9c012813d042605b2127c4bb070907ce735886a82db12ec183413d804a1cec8c387310e561c9439782df19724c5c47b805b02da0b1c09e416d91d6502c280413d804a10b439d91870e5e1cc416f8cb90e4a1cac98b88f700b609e40208c55084e00948c38c550cda096409e863b28b62f9a09ec41509220e12012d4090049011e3528ac6804b009417e899b006a084c10c939b041209e402386df05c2086c0f940478e5e1c941f0866d26d2035c15a8241008e2b9a06bc72f0e4a4a32023c38f26b900960238c730049011e023816d006a009402380d705fe04f401a82478436084c5f3413d8426082413c821920d103be12682430b660dea06dc411049e104a054d219049a092c1d44047804a00d417c80db1dda3a1405880b501520d949ea80430a8a0bfc134803504264ec418d8243047e09048b1837b028e06d480586df0ac603bc001804681df0b6c5ce40db81b604f41ce4047858a011c8a440db81b6009401a84d1099e0e74077871f048d0ad62198696848f086410d82130e762f9c3c78ff71ffd03be012803505f20d9483d81b1063d02a6012803505f21d940548e8506ca0c7a054c0350436084c46b8384804b5024012408f8bde2b9a012c02502da023a051c6a51c95023e01a8213011e086c5f3408f806a0864104802501ae0d7404782131ce1023e012816d004a3adc8d5873b006a086410482f901ae22ec336808f0a8a2ee410986610cda1dfc05180a916b62b9a054c72307c219b41cf87190821028e1f08393295e190a047cfed0dba091a012c025006a086405180f3056a00d410c80a3080e023c05180ef004a0fec06080350436010c1098edf01510fee3dd854e81df00d410c80a301e6009407782b58a9e1e2c1fd943a81df028c01a821901e602c415a8661011e028c01a821b2356010c060821317d617a457340a3804a00d41048e2301b603bc1d880a309aa080e3c5854e8147023c10185370ece036c01a820901de388c01282f90436084c39d854f0f0a028c399420381b600d410480ef07c2388c1d8821917720e7c10d82130cc210cc1c2408f804a00d410c8203011e101e07980b105690ffe3578bfc87e739fc6bd43238d6235c2047c0350412036c077851f011e) (q (ReplayFast.packedGroup 6 0xbc1c2802f23e6223435686a7085a45ec7a88d43162e340c47f80cd109e226c86f86010a8d2a3e3568c2e94ff28bc539c2cd14ab19fc79f4a2f945e1c5c01789e2945f1c5c017832d13a203ca38bc02f004a2844012802f145e274438b4a2f804a27444d34a1786521842508c89111f128363b48329065a3da2505c67f051d27be0668d3292c301749c5484792c21f0442389eb86ca32524f1c32d01a5272e03f800093871c5c4d6c32d01e5269e35786ad16cd0c161828dec8b3700946f6406f8a0a166c0374961908e3c84012946f005e2414481c6a71bd923e663686a91849222e445888c91ef0cac19685111809211ea378665805e0e12037c76900de0ca46a9458b8042007c00d8d10822304442c5459f8f66167a1d4c5f50751128e00b84a287c319941f043938e720e4a2ccc7c10b311a6e26f8846856b17bc15a44ad895a3e7209dc13b0d351fd63a487f4871b19e41c648f1819a2c9a0fbc17f03ed1bf633f8f0a87371ed467d86d105960da437e82630e4a1c540dd85a510ba0e6a448c6ad11210dbe13a834906dd223635686a71af91bd639c86f4898f131c28685191521222e30886a7066e240a441c34d0d664f3237ac77f0de91d465368b150a1e3522042c7bf01091c5e5b886b118491b263df829a8d6b19141c2458b8b46483a294d4a11ee91366930856085f31f04294907481e7533c0798fc6855f03f4344428b8d664f9213ecdb91f5e37a211ac4a90a4613620fac237189107962f18f7f0d2d04d634f86a91a9504be0ec838281b31cb406c9438805f00bc9f888830cf204bc32983dd26aa23c443588f6825f4fc4441896127e24b146ba402f825e220c017836727e23aec446412f910600bc1b38ebb27e235d4478829c805f12d401793f111061da40978505026a079411a8042826b04bc01793f111061da409a87b504fa51340214135825e00bc9f880250e2e0a2c07a81f50cf23aec6c486d7055e43f4849813505ea1f8a157c2130d761ad43a8428b805e4fc4097867900ba172c591412fa11a04bc9f88883004a1c5c1578f7d0db60b3414542af825e4fc401287171d762234145c679139609744e1828a825f4fc4441812f04fa197c02e940c84fb3df436d867111f23cfa0f2c9a70cbe017417c9336825f4fc475d867900ba172c6ba40f981f20552017c4b5211a220c15793f106ce3aec44693f111060abc1af888b004a220c9f8858b055e0d9c36480f51d761b5c1af87170bea09f433c807f009606f456c905921260004838906520e604bc155802f03ca2fe450e42af855e0b1c9f88d750f570b34378458b896a1eac163858a8f571eac166858a92c30d9c75d8d748b174fc444189ad13c6258414e82810b16179c79d49e38de21eaa4e5c679295209724d6d3f1110626b44b0888b853a222c30785e7050126b69f880250e2e1b24145c67904aa01fc8d3828a846b08ec11a4153848a054a4b0c7c1135924460ee85771e9d0a2e07a911b21f2413c845828b15b123e67be82cd0db523de9aa828091e30d7c59a48e38b423c1246cc35f04ee4fe418d46159ea23d7c30a48bb83a6245a454c6b10d522ff2445cb190545220e4418889858e3e6a441d3f111064dea402c77d1009220e9f880250652156243ac737268920163da88f889c72014271486b878a0ecc9444849858e4862421c2d7067920d65f88c3c8fdb1fb47c648238b424e02402c6ab0d522dfa152c36305491fee35486ab17491fb635486ab16cd0c863e083210b911fa63e084cc83e70b1c0f947d5987a470c62b42f984b2208c17c47aba7e235d23d0c329182d1e761948ca28f0b336c633476b8ed23b1c60a42b384ea0bea01ed495007a0aca3a8c51715911d3e3e080348e574cf45c586ab19dd1c6635686af16fd1c5e3248d0901bd143e287931a8e2335b434f8a168de723c448146898e861a22281c50322211bc633888a88ddb1b549f746cf9ad237fc2118e3e88a710c422945b38ea216ca14cc03b05311a7621686a91ab5111e22385b48d2b272c9fb466188ea1b6c455464f867a2e6412f841d119d19063da863f8eb61b541b486fc8c77174c599463991c6369231ac4350ade50442b2872d0f3a4272308c6ad0be71a9c65145b3911645722cac3691fdd16362c68cc10e9a33aa2c6c74f0ea237722b3cfc5208114ce1e0801289e3164c27845038a0614642868a0e8a07284c2888bc08a03345478e44f18f6219c445044ef8c92236c06f445788ae2ebc3548bfa899f133c50c86a91415133e35886ab14e5131e6e585111555101e183840689834a0c82f43718ebe0dc216dc6d105b512ee3a487471ba112d61e086790c2112ce21c939e87f7375c6d289bd1c390e6e7ef839b07f61c849f4447d9b4a145470e445f9d4e100c4004459837206ec34e44578d621aac6bd4453875e4172222c5a5274d10b670d86ad1abd10a63cf84390b810e7e84c839e84330d7410c8022884f1c8c79244258e861d046e844218ba6189a16ac6a705a9107e3578b8c883733843278cdc882f1a9c18386af0a262eea206c40d0d4e1abc5cd440d972e1aac69244079c361aac5ed43fb84f2008421c43f38eb61b54336839485b719fc91240e985b603a21f0c6cf0bd24e321e7c6ad0d5e2e921d4c9cb1aed0e7e6b586b117d90e762c086b31e310e562f4869922c618fa1c9c5790535) (ReplayFast.packedGroup 6 0x95c19484830f5228ba241c2570652240c0b680050b621d14357876f16d22d945b6848311fd240e12b8329030a1a9c3578c83110727445bd459f8d4e33da12bc2571fd6167a22ac4351c41095e12b859f0e723eac0b6425784ae167c44187b502da17d435086af14ee240c71e8ccb19aa32c464786eb161248d40ae845494ef1a9c666841f19ae32446598b0b1822057450acc9508ab23c422a4903800a2e1c5be8b8116c62b4c5c280cd15f60f6444c8f791705220e2cf816d108f15bc41bd17f0e2a3b622cfc1850d4e1abc67b89d1172101be0e6806f0ed5095e0b681cd02da06143b5859f120508ae0e6816c830b00940c2816d0bea1a843758329106d06160128a150652211c0b682570af21ce411586a70d5e29dc44186c9122a37b46318af718ae24041c58f51183a14140c24a7796ee4b545d448838d92220a0c2d1e10e62061404f4a15908e05b412b85790e721a9c50a86c919ae143446b8cbe942b095c0b68a1525aa2c5420f4a159ea2241c41486a7108e08ac0b682570af21ce43648cd7083e33345858c9111f60b1c93b8a76908f095c50a816c906f39d443f425784ae2b944238329106d095e12b816d004a29fc58d8b15858e09d48bd82b5042a0d1253fc3612589095e012825715ca29fc58a832916471a9c8024b158d4e3ff253fcae50456095c0128f51163623f48ab8a7f06521a9c4414a7f9ea223fc458822b0d4e324466b8ccd19662c2c3f4c15d1e01095e012816d04ae2c6c383c7c1058e484c64a42578aea0b3424a87070fd21acc0eb850526c21f7a115c5f5004a50241158257108d20de012923e845705b41159409004a29fc194883694ff05b411589ad083d21e621a8f6e84572b942fa802504560ca4920816d039217d40b68ae5164608ac194832b10f200943538c1d200a2c5243ccf2114fe21e2115cae50456211e2fa887e845717d40b68ae5164e07240128ae50d4e3044585884719663ff40668f5111fe213c44d82f70c0208aa593ca7f10fd2c8e0128b1f95ca2c6e58d8329145d2c6e572841f8d4e107a52ac7bf14a92c561a8839d8fbe0e744874b0fa062188c82241878af214e40c34b0787760eb241bc6a70d5e26b45bb44a38ba64b7a1dfc5e9077e10d441b809704e6128c0114af38da248920c2c277030909863df8b1b04c12b9673a816c95c3055ca084a1587762852547c50d11ae313a53fc5750f82458421a8389003a128a52ac56f086a4a5438d9452945f1a9c3578b768b3f075c24a85750b3d28563e091611a15283693b8cf2849f0174163824e938f12542cc43bf80ea0efc7a6428ba8960a2c7a449ad886a02747eb872d1fb1220e57b8c5718c60e2ca2593b9110630724c5caf718ae30f4631851315f6161478081810b6d05b62fa802502d923e616e85f384ea06120b6c8f90d5a05b419485f282db23e419488f90d5a1a84650842d0dfa05b247cc9610d5a23e42168a1091f3300419588f91441258635086ea91f31bf444848ad885a1bf2445c6d30df9211e1698fb48fb702bc8fb479d960e10b4585472795e610b457b4717883a3d22333c23723b5199606688ad1ea10b0e2f48da8849f0b0c12745098ba6142211cc04b0f6a08e457045f7804a241220dc42320950e7e324839b01bd0c16194872685ff0ca451b423986d23252100c6ad02db0ca43ed41058ca20412049c0030835012e02586490ff200bc1c2804b000600bc049802514e62412025c093005e012c0b682c7004a3094194832d193a2cf4536404b809605b41638093004a00bc50886a9065a23e4438416d8cca012e4e882cd005e024c012867f14e601fc48282552596458c02580d396e20cb450a409381260804163866d138d024e10082c701260174129829d167a453a049c093047214640b6802f01a508e6423816d0d5a1a9c6af42018cca05b64e88093005e05b428c8a7301e505b6356816d059a211c52a871682db00944d3409385fe037c00186510c9a024c0b692c301be29cc21685f682db0094641842d18f1024e17f864d0ca2000c06f809302da1e7406f8a73085a3c420b6c025185610b4613409385fe193432880030c9205b401787f901260ca411c8a7316162e3403f8539040108e600180df004a0c142168a0c8127192406f87f9000605b40128847005e0e7c182948118c62bdc5bb853901262584034807f189608e42c386c70b5241321cfc7f9004a1efc166842d0e12095412e807f16e6453c205903885ff0bfc1cf89d111190e7e17f802f073d0bfe3338f5111fe218417f802f070a47cc163917b053a097c196888b11f32cf4069466785fe27443334717865a29aa333c2cd005e29544d6442d8cce262a17fc16d004a211c54780251ea2241c44886ad1052308c4188c2126fe23ea0b6c02f14fe0bfc0b6871708591fe616389c68e2f000c379c025065221c42ddc6a9193910b601288f882db0bfc5178025108e00bc0b6850504ce3e1c02e8329206a50fc2c787f924e22b820b6c71705fe211c53f802f070a47cc34e9271058e45ec033829d0de6097c2168f5102d910b647f89071032218444d8829118e0d341bd81c50b7610b469e94b7162910b6354844d169608ac6d142ff94fe28bc01782ff0c92017412e82c707090bfe4238a7f085a1ab435382fe95c329fc3324ab784762582216c717108e29fc0178385058e))) (q (ReplayFast.packedGroup 6 0x1a9c0ce811d008a000c7b2808d1ea223fc44d80a7259606ec73a8ba10bea269c8038148814f1abc35382c1145e2f248038bba811b2ec473a8bfc80ab1ab43578045021a01540468133014e0f3a099c50d014e2e82046c6af0d4e0c1c2868bc880ab011408686af0d4e067408e8003011a01541178f5104820b8c9658bc902662f5a120cf5111fe22c435781bb04820b341298bcf17822e542c493c484a71cfc1a78243941a243a120c6af0d4e17d4183840d17924f845eb422f8d5e1a9c84c80a717f9023639c80450bea15b404686b5259607245f3408d833a14e404641bb95be2b5449e8adb127606ea089c7650226168c6cb42198b4e3c12046c80101aa12ac2b6808d1bee38848048237275d07f65f78bdd258e2f1a02ac75f091e3df41b38f05036a0dec804810f06e20b3411b823f0cae0154173823901ca08620ddcf51120e20a447e91570e7e4a742c3883906a633cc2da9413246106760cb8b2903b23994022800303fa1cfc35386af145e105c5dd8f5111fe06ec30085fb033907f60ec8e651f5a011435383fe8377233444d84c309921c3c82441ab85ca199a086c8d7238a043411c4193886a3afc39680eba82206ec74440a78cfe029a054d2ab0dd50116012804501371f044f54045858e01141b280c2808b0b1c04d80451e6203aa022c2c7013608e41518075053a407402289d10006515c0d5825d015203d43538d89040a41948458601080a41f2054c44313a20a0c001857922a6235c5b085ef0776102c1fc915908ce02c49f98fa3050207241ea85a906ca449c895913922964514154848103260afa04dc2c711760b1c04d80a9122e079e10a83650eca06d40d8831f29920c6c1ef822e8153407407a804513a2000c3b480430a8a1a9c102908a813703ac46b80eb008a407448b8215040e454c4df801f0af21ce4a2b89d1000606d436f83e70152000c18181af0362158c18d83d50482452c89c8fe5224e437485f84810556026c0958eea815302a41bb40eba03a274407541ab846e081c12a41598ec608ec2388f55116e2ada086ce7d0a4607040da93850482163a077cb590355030e1bd81b1168101c62bc82b5076a10cc14b846c808b0114024c2c711750116022866d0cfe009400185f50092515c038901d01861a9c1028d890c2a23fc483884f113620a40779241187a318c3ea84c909623182077c6a71b120cb45568a8321be18044fe40c38f8214942ba8491099901c6a2b80450cda19fc01280030fc201c4353820502b21dbc47f889b021a0cb462594b5187901c633694570fc20b1c02480450cfe009400185f5060604740e686a722aa1dbc47f88fd120e226c4589157105203bc0389241065e312c6318c8315ee262c1ce8857093a52d42c392210d12030c2e6407191361a9c03885d3033a180417a84c8833b226c42788cd0c0627f417984bf11e503be6dc8d851b36161c94e92770b6d01c66ed8b53200e36aa024c0450cfe009411c824300e20124075c5f513c62242038d457004a000c35386ad111a22446a18b1713de3532024c765004a4ef423891f6808b012402282c700e2100c20780ef04a608dc2bd81e7058e49c40ce891680e3012416380450af601c40fe82370812109c12940718092011410381fc808b01c410a805b078603ac022440985ca08dc9d541fd8f9a51120d5c05d267214e478b83c307621cb439884af271e22dc11b81fd04a63b940d54049804a0b1c2d883bb013e012475281c908be103c204822d114e03bc14e921504a501262d8809f0af20eec336945711ae1f8402482c7004a000c1ea80ef24e2019c03a85ef0a0a103c3b7825311fe08dc40c81e70182245c0e28cf3032213d22f7d1e11882050204fc3bb1c66027a2d8c23901df0d940774295a2a61af20a8c2c7028e134c0de815083eb14e410a8207058e080c771409f8af20eec02e85391852135425680d50e5a1cc404f88b7046e07d412982952699012633f85f50a6218c437a91f30a6215cc01288d7077647840a080491cae21ea0d5c0e1035501ce2be807324f106162be877f0b6238240c245b182e618d21d7c0250401066e21983af0bde066a03bc07724e214641dd905d13c210cc6bf451980ee49c42be81d31d79080628c820100de2c7c1f9c1d307e5146628c8b1f00de0764680889100de076458f85191a02285a28ccb1f00de120e0ec83f38afa01dc0d481b90dd10806100902906561ab4510426182de03440d34257858e04ba0c2c4351f0505b63f185170a3230d2082c57d10f1029e2498b0680df009403780df0c9205b42fa80a715e61ea40828fa907e5029e0b6806f0ca2061405389d11bda093c29c8c29040e12b441d40a7830a05b403780df0eda194432482611bda07341dd88d70a722f4c2d480a70bfa44c20c2c16d00de037c32686510bea2c7c4e88ded049e07340ff8215030a09d415a822ba6a217ca0c2cded0eda037c0c283290e4e320c63a8c63183a0efc1c58c56830b037c3ce8c91182232cc67482d31c8221cc65f406f804a120c12b8329030a05b403787390af245fc0b6822b151e1e12037c48304ae0ca40b6818500de39d4591406f8aea01ba241c4831fd6240a115c22b0ed5120e0b684830e7215e48bf85b104ae0ca40c286a7190516c6241873902da15e48bf82570652061435788828907095c19489611206) (q (ReplayFast.packedGroup 6 0xecc11f88d91dc1029e39b87631eaa1b0c5ae823b0bc24cdc053802e80db08dc196819d023201b435586b10d4a35347968de080db1cfc33c80030a1a161c487862919e61c0435586b1069a0adc0e280a108ee0a441bd93b3021624dc49a806c823319e400182551792283c5e2822f0d762ecc314834f0d3e1aa408c42558e7e000c2868587121e18a46798701069a07141bd86790dce0a449d9810b14310676639823727aa095427b802d01a606743558c6c84ab08dc001802d04aa400c12c802d04ba1aac722425d805a000c21286ab0d623a044eb89d51baa38dc286890f0c5233cc38082b70d8a4caa12ccbe917da2f0c5888be484ab08dc00193d5005a060c0b1873f0ede23f48ab819d18da311c9638587107231a435987630cda4bc41ca93410dd508de639823684a732043558b7881771ffc9f88d0f07663572053c0a7063a35743f980bb0621090e3b18b5d057509061de87ff12ed08de11693d51b7a1ffc1de8456845f14e41c684b50fb23d5413785e104160c62116d3d50345081635f86ea83f715bc21a838883f307e41968af109c2314a0fcca9b156623ec93b8b928307060c63841e78ede23fc45881e70bd6090a0f3cdd9169e34a49f08e0083c7055c44b41e1819a39b43f441dda07e00ba0e7c7430e8237220d5c4ad18721fc4a27419d83460cb4074418395760cb472341498bc64272099c587018504665d08bc70bca342407584b91ab9030e2da89a92591015e56c86ab040901565a78c71019a369a022c9bd238e143a016c04528de00b2022c02d0f8201142fa93d500aa077477d81a280ab4f5402b8025008a015435381e080ab011401693d500aa1f0464a835f1df607141a6802528ee0b1c06186a71a6d030e06186a716bd030e061854703fe0a8c14e806704be064468c88c681872134429885f1022231c0c8825f00ce0a7a02ad3d5035500b6022802d00aa30ec4e88bf680ab00b402285f527aa1302016cc73232200b402293d5041201540ce82c7122d015616186df231a06740f381b324e206c403a94c8805b015401687bf166100b601693d5029100b602b802d27aa015402280250bea060a02ac05501860b3448b40c3808a01541b293d50bea08a41bd405580ae00b49ea80430a8a009407a804511263b0c08c80c3036a04cc1b280450bea48d402a41338efe15bc74483770362073a061d3d5008a030ca2b819c8187015c01693d50086151401280f5008a224c7618119036a08243bf856f1e320de41bb80c30dbd0466016805727aa01142fa8119026639941048e65004a060e28c81a28267074c08cd3d50a8a010c01285f501ea224c08c85a928ae0d040d141199e0a0b1484440dd85c60d7c0c1402da7aa31cc01640d7845a202a016c0450bea130402b804503f2035c0e480dd06be00b206ece7500b60d943bf873902661d94254811901ba4ec49c88fe90af2009436f8e711d7e463468888b7050a00e49384133839217d40999457034504ce02d8365033a0b1c48b81c503624ec475f841d0d4e38bc56581e31bcd016e1b28579004a1d8c11d8c0726ce016c4df40d783f2015c099836501ae00b67d192f1259619540db93b1005a3afa06bc365004a035c1669235028e245c0d881cf06364ec411b939f0b1612ca06bc0d723220d9401286df03f60b1c0a389170362073c9d885c1089610e411684da83f71b7c0fd82e10871035e1b2877f0e721d8c11d85e9180e0c743eb80c3058e09e406b918b0d2d04ce022856d026507e6022805703f108a616381a283f307e439c857b0d9200942fa8077034504ce39c813283f31ce42bd81338d92082206ec77f05ca08dc0f881f917e9016e336823b0ec6016c1e193ab04b21cc406e405791be015a079cc810c9631da02bd3d500ae515c59f81aa80af2cfc09984f720064f54022822900ae1a9c7174057804a011408e830306624f540d582c7050601743f287e7106621142fa86a70412130472d8de71d16393c07994710b0e1fd41d38d3706a6064c02b82bd0b523f52114c0451689086618a883881e7174c0228db71c5e32042fa8e8b1bce12743a68faf1132204c9eb8d3705c6068c260871301e6341417990111cb506ee6329087187d04ce59f901d026606ae022819d8bea068a0a9c78b06fd05260228208826714ec8e8411383f201ea079c2e306da341202ac38518763222022c025008a01545178e75134d015602280550bea0cb40798e7501d1029e11d9296811b506c514922714410156012805503be01142fa80a70a0a02342ba8e650709029e02a8045033a1fbc00180a702a60524089813282a71abc3538f6d2132044c5fe40a780aa3db4022819d0fde000c2b587bd02a63d4447f889b0bda029a0a9c6af0d4e42644e38bfc8227077c166862f038252ea087c2390fb63482086c4351e9a4e7c00c8078811b077c1909009021e054a02ac0450bea1abc02a808d082e2ed49de8a73035600fc113408d80aa06740228003021a023408981331cea052635686af0bea269c0a48ba30cca2b5a099c6af0d4e0b045178bd70cca2eea046c2190d5e1a9c04641138a5a044a086c0550d5e1a9c0ce811d008a000c0868133011a3d4412088ff2596226c05341338d5e1a9c0018f7d06ce3c1435981b506f640241b882cd045208ec1678bc917ae0b543a184a50c75043602a86ad0d5e) (ReplayFast.packedGroup 6 0x3b7a007c6710e6e17d40bf81ed04761dfc46d85e307663d1c052824328860fa41fe84011dbe0ccc435816f037a06cc1b584fb006607040b481a9016605c43c58439001e1be4746400f8dc633ec592876723021da4008800f0cb223543fe92090fd6058404a8fb7152e434c02c8fc2812b430c8639013218a432c23d815a801f3bc47dd800f152e04e40b08815024a429c8508479012a4412092c129025a3f2a007d1271fca42fc89c8eef001d00460ac8659226e413c7f19147221642ec092801082b32354469920902c2432486b90d9212a3edc0ac424383da09e418b8e0e8477053c13f422f83da0094113422d8a1a2b8a0c2c7b506c60dba054c185086a417405442138d4e338a0fcce830e5e02720f8c2d302ba07c4478841d067a097c4674071841e15e4038883b204d07d61658f7a83e303340ae854710a22e620f3c5e30b221b0c75f41c7893a1d1c2c38507107208646e38913122a246444d883d105226f427485b7006205941e983aa823f141c2c3849d1072371c4898919113620a408f8f08832714c40a0418389223e220b1c8ff11fa22c48ab828a82b348842a484e708fe3ca488b41518bd6096a09ec2c7042e3cc209ac4cb0722104a08cc01d002e089a08bc2cd0f7e234495e402d804a00b2089c1351f81043e1e080d9232903be2f3820f0c1d034e975850d0dce1c0205bcbd30d8e12ac00c81f10225026e3c0856f1a55012e07788fa805b012c4e8809b009602dc0168049842e0152016c04909ee02dc01682b901a6278c50840d3805a034c34f8f851569034e02582c72322012406988d70a31034e016876903061cfc087800311ae0b0c11d8b1d0fa21f7430a849b11fe23f4483889b22ae20a42648c6103f102ee0e38a9a816f012c02480d30eca02ec33c829126aa02da077d1c72385034e06993d50435034e02484f70096012406988d70a32235c260802d1c3a2ae45a681c708fa51c483c84b101d5034e1b28840813f3cc401740498092274402540558c6600ba024c04b00aa012402e86790b950156024804b1e420154024811d005a0c0c07780d3013e386c6ea89d71ace390c7458da32322000c986876f093a3a0472292eb121e23fc3808689056e11dc44d8489015a256204fc0d301de0154024804b02b2027c01691910d5235aa04fd46d005a1a7401684bb00ba045c163809e822f099c2838da4813f161c016809f27fa0d349e387f51f2d027e016809f022e367c001811881df012402580ef01a60154024804b027a08e410d413d8a720174103821503ea054414a40d3a79e012202ac04900963c8402580490906015204fc1170d76000c97540558092012c04f802d02b24f3c02e9191058e01546ea8c6d1696390c6d18e45019a000c6994055805a01546eb8dd90fc2099c069869f1ba50156016805504ce045c7234055a3c600b40b18e471b4e015409e93d282c7478c016811700061dbc47f889b01a6058c08c8c5d200e2cea08cc49d0232161c15741639b2a084c97540d3805a000c3b788fd22ae51c40c980d2822f38746378b4d1b4a38e406692c712ea26f2069c5eb03ce034a024c0490137026c02540b787ba02dc140405b8f763ab2024c05b0092012a087cc5d154e0cb470e406d8d5235a202dc04b2322016c9ea806d042e19e43fc406d805a060c10d802d00060ae40b18f51120e20a434e86a90ea1016e0259191005a016c9ea80430c6e2c740c1806d1c3a375c5a68ab91c620fea036c02d00061b04699823a80b7012c1639191005a18dc9ea818300b601b400182b902c61b0430a88fd120e455c414810f0392045c70b8ab326362d1a08bd2c70d3e3862087c16307aa07e4069d2c91c2d01b670e8dd7169a2ae47218e390a1e26a4963404b80da012c11687ef03be065c0e6853f00ba043a025d19100da08b402582cd01a61bc401689c281a739d4025c06d0f822cc411680d3009601b41c2820b0f8208bc1218d750bc639c2069c06d0f822cc403680d3022e034c036867903f9034e116802d01a60ae211dcb43186d034e01686ab01a503862bb80e1078e511a08bc6790a4a1d9408b415f8a3a057a116c06d045a149c11d80bb28de36f211dc06d045a149ca3781a2845b08b41668c7b00d907f636181fc845b01b411687c104862cc433c93d503fa115a11bc0691395073e0e78a1a845f3e8c1af81b704d107f624887c9077a2eac8b941cf94ea03d4449807f1dea28020cec6710f7e0ef444788db114102a62f18013086a2b9a053c6ab190101b663980a709ee01b411d8236814f01b40ce823727aa08ec1179191014e02a474586ab176902a60e780030ede23fc47e889b22ae4cc40fe8dcd1b3602a471441fd8d561fec5f18f2d03f908ee11d832d047f318c3558b6e8477284c3558aac833b101c036d19118e601b208cc73f0b0e34cc8218cf281530c4c3ff406d833a08dc03680bb09ee02a4085c6eb0d3e182437540a9865a1c42036c06d0152320c3558b7a815308dc0ce806d01522f343558de881530cb405387e1000614343b788ff113602a4566822f04fa0e8408c40a99152029c3f080030a1a1dbc47f889b065a02a4117810b02331ffc646410b87420ef47d78d4681531aac50e406d846e0674053806d0152312c3558b6a81531cfc001850d0b0e243c3148cf3069a1acc05481c50ffe4fc49f7837b078a))))) (q (q (q (ReplayFast.packedGroup 6 0x95a0afc0e10c6e057a0ccc2010efa02a4070807103321ed4121810b1a263c8431b857e84871bac070809f0c1108061008b771906079c60e8071187a02a462b80e1005a30441a886a50dd609746319005048509760388c3d0152315c1008b771906079c60e802d18220d4435286eb0332038443a8af702ba232c6aa87ed0b02312c2ba82f88487178c39f80e50486058c3b742019906079c60e80e100e2080437580df005a066460880531e420d448028e2c84033b2c07041e781c2079c3758201042e00f2100cb7701c21e0c39b82010f82457c306422d950e00ba100c071200a03840168c110e8a080447f876f09de0ef43f64201805a30443a28071200a318c07081e70dd6178c0548c57187a226c41a83a1232a13bc009824d0ede122c0728c8283cf18240f38071200a1a0c06f802d18221d143b78907105223fc458889b0152038404f82c71316122c64141e781c21cdc3c187c122be27ea0d6c5e3013a083c11182eb086e008a054c0e1015200bc10b87ec82c70e84277415f81c203ee10b802e8153038407d815f077a02a20afc0fb086a079c07040a981520f6a07dc071187a03ec8028517039a28c207dc0df0ade0384221873712f225ec0af810515ee0d0c7b18c630f6a320c0b18c11035a312c0bc80fa835b3d44483882911fa455c94e858725d64a141aa870128264b720b1c1791f4504163c08737027a4c5c082415f983a00b460882d701be1bac0af8c831ea20d4447f842f0fbd057e2b78d1f01c1039624f816280e3038403880e50472085c03887ec81e30f0427740e5840231b4038802d033222240d6407180e203861008c6c80e30f1c0388c6301c203941ed8c57045a0972070cb29033101c603880e1033101c60af83c701ca004c0cc80711861039607280f1078e37dc29a819881cb03c40cc8567078e15e429a80e5095a403c03c934c81e3159c3758af701e2097662588e1033103c663180f1078e13bc2bc87390e861dbc48386a510522ddca49822d18ae45fc64185870a1e16d45188485076e20ea116c743078e13bc7bb822d090a10748cf4199805a37b2078c50d11ae312a058c03901620664078425b8cde3d04390859084af178437686471dbe2202112c02d1dd100ce384824b1d8226c41cc80328127096c12b869f0d4e1b8c112825d04ee00b466f90011976127413e8ce5004a1ed460582790fba18fc049427d804a1a9c60582791a661b943778f212676334a13cc0c1019a23945824277844a1a9c0168cae84d3107404e425d839a099a112c22504b61a9c01287a91e29089612d82570d4e009479082250d4e034c937425b8d561a9c0128b71005a48f212bc02504ad096624f893284af1a9c115422787a6176c312401b8042006c11340f3a90203ca11dc025186a08ec0168cad064e4b9453d423b9b3a00b4656832904750956774840b0e1108ee0128c348377125c0dd40b581ea03c405a84d4840300b410042218f7619d44474105820a053a0f2c7ad07b6178c04b827707963f22087c6710b26079446d40a384aa08ec1108e4f021e34bc05186a70d3e38e472585e324be341413a82b526a108ee11d8e4e845f4f347eb834925ae1b7a110ce4f021e34bc051836304b638e475481db84ea34b2087c1db1c9e1efc08780a3059208ba0edc10f16aa028c117873703b61df401287b518ee1a7c3548e4b1ae2178c94a837304d6381c7128dad02ba07c44788ced03fe097c17d801283b7394c371810f16aa08bc0168ceb0d3e1aa47258d710efe178c7678e07071609b4712410f814608bc087822118ed043e051802d19d6043c72987b5064e095c560410f845e028c0ed8dad021e3b2c12c410f8ce2043a12cc2591c95076e117873703b6381c11987bf1c9e3aa4117873703b6381c11987bf1c9e1e44768823b8d5235c20edc02d19d60d443a5822f05ae127c0ed8e25277216144898aef10c222c419b92a304be1a2c20e88cf1c95076e1178737268a392c11d8ac103b6096634f8e4e847700b41938cea845f38e412d823b045e00b4675832727122b02117cb55004a31dc12c80a3005a33ac790822e84b309646d6825d1c0e0574051802d19d638941c58e53004a1ed450a8c7684b3097470380a304b200b467586f51c4a0e2c72987b5072635c42ca86a91c9d097612c8e3904ba29543568d7084bb38e412dc6a71c9d096671c86a11c95095611d802d19d60c9c37e8ac081472fcc05182551c722fcc19185e317e61aac2c88e4e84ab1abc5f942439f324ee211dc02518ed040e3a58102845f0c9c56040d38b0e0f94069422b805a24120f7c5871f2620e20d4c4d125b506965158a2d0c9628c20b8c50b0a0e28a2079c0f318dd026604c887c82df33d41008ce0801f003c250416b9d1a462c95c41698e6e1df43da916482c3178c92f8275212e08aa0adc4a50b1223ba01ec5e326a609d400982b3012e00f20acc6771e81054604f82c882730d8c3da8cfb070206bc8d2409f858e085c04f412d8b5a1912081c10306a24922094c223041e008a092c0a50e65048e5868b8f25f2329205ccb0300d22e1a052c1ef01710256770870280e70cd4091837480b300b41d7400f83da003c2498073045e16442f1827a80770b141d7801182a217ac6ec400f801e08bc01f803b00223b7a019c3e7082900460e9816b0349003e39b800f1d22) (q (ReplayFast.packedGroup 6 0xb47a187bb0eea058c01b87a5004a029c5148f4318be3d043ab8775024f141429b8c6718c61aec62280ff0f761cd411d849d1b8e314411984f51e6e22648ab86ab20ae062c5b740a7806e00b405381270362054466c41b1805a0cb40128c0882a33d043908037005a049c0a889d119ae1a9c4428cd283170d344204151806e00b40938b8702a21abc6694151824e00dc01686b10d56326c12d8cd6824f00940538151031601cc0d88f410eae1c7c3dd802d0d4e075c4e88127197d075e016841f1cea1c62093c6a7005a27443088c1104d6049c65941b18eea3d043ab802d197606c460581270a6e32ba0d8c02d1e821d5c65d8f4319ba1dd428287250f760bf429b80c1195e26f408f889b0d7618b4670407382a201cc0c8c025033101ce0a8802d00e5062e0c58025036232f40c841b182a200b40c58025033233d40a8802d031600941098199805a0ebc4824191805a1dac67c418b82a200b43d28ce50b3e059e0168f430eea1eec0b1c2cd04a90546012816702a23d043ba872107fa46520a8c0a7005a062c609815102c600bc10b86b116c5062e01680a7065a222467f81510d62058a0b3c1511e6600b444484e282c700b4600832d1949054673a80a7005a0ef446d91950e423d0431b8dbd065a25dc6f641278a2a161c3a4921b01c2226c09386b881c31a1490d40d985120f1c06c40a7814e00b40708a4302a239e45234151805a1a9434f815081c300b40b140a7805a00dc5208a3b014e292c3d28fb9149a28f40708a4302c71abc3538151940e274452440e18b0e127428380e10b6a230445f889b22ae130c1d092cd11b6291497f8a4681c317d428380e104320e8422692cd038e2912070c4850d661b9c80d8a48814f009407080a6827f0b34384802d01be13bc216813788023b4a053c02d075e290c0538ded02a239d450386b11471038601683af14861efc52480a78d561aa45038637147100de42d80e1014e00dc53a8e991596523401b80a701c229d474c8637159604c63558a1a81c300dc42d80a701c22744095c6a91595038605380370d62216c50d40a7804a0384016806f006e08ac0538329025608e451c8217210a3dac43689f101ea2d5c51d412b814e00dc01680e1065201bc1158e990c6e29243558a06814f0384016806f045600dc05381239cea18dc51886ab1409029e01b80e1005a01bc11582390103288410b80678d622812027c02d236230b2026c8931a6100de01b85250f8201340eb859d0b8e0dfc1fa84fa809b14943e081d720a6059a01bc025009e013442d8067064e00dc5bc89d100a6522a01bc067009e216c19380e102c60a0c01b889301ea06c473a80a6806f03842b980810a62124401b85ee8103216c0338327009e1ac46164067809e216c0168067010221b467140818bea00b404080f38d5e33fa063c6a319e102064e886f50981019e016804f10b6019c039cce30d5e2e3c4e880698d4e33d2033c0e101ea00b4027885b1826058c063804d00a633fc13786c301023292027c04d01c2216c0b1802d00de0cb4195804f004a302c07a815f00a642343618b631802421477a404f804a0cac19680e1005a01bc4368c0a809b03840168069004a0134037832d1816013c4368c02809f0094034802d009a0cb46028c0d01c201bc60588f710b6058c79b8813120e2cdc3d58dec809b009403480e110b6058c01680a30b1a304c66080c70332354c07a8cb5093a3cdc44c88a322ae2294410804d009e019c07982cf05a601cc64940f3893a21cc3e581ff0bb2174c6788d0919c501ce0168cc10b1a028c0918cf906960d1c8a7834d037a41ac079862309ce1e6a033c0c702ae06dc0c5812720b1013e42d80a3005a16340128069182603840b180c70332354c07a8cc1196a127479b8899114a228c410804d00ce20343e086170c3a4f5c64987cb059e0bc40278157036e062c0e28131024e0e0c1229054809f028c30e8163004a00b460980c719820d2c8a79061009e01ca091d34f03c62172027c7c1009e092c1c181c50b7a3cf409f407382c600940168c13018e028c7748ed31f6233d416381370c96048a033c02d2116185c30e87cb20ce0bc48c09062809b00940168c13018e33042c684ed01fa04ac093819100ce07f4a0c8237009a0fbc1fa8073040108de1f883f907d60e1c100c469194907f603390811f66102c202907f20ee113c8b98ca48333216c012802d00d221b4a378ce30d4e05ba091c12303fa338a079d0590c3a4152034c85b005a0cac19380e102c6009462680ff033230fc44980f51e6e142c78388a30b0220340348ee9004a1f04070802d190203cc67f8201036308dc61640f3804a3bec2e581b101e64162100c1fd03cf1a9c6374069804a0cac19381630f8200b4027813f038a3bec67f925d000201a4616857524a50666012832b064e216c436946f2915058e0b183270656009457c4163805a2c34196802515d1057e06480c7180503861cb8d23038206e474f8491122102a61158ce3204631ba038c0e104021df40548c570e6e01c461e8257113a057c98b8af702c628c428b94b282c700ac0afc257113a240407081e7040206640af824318ea02a40389005106a058c7af425783ce30740708199005a304416b815f040202a462b8071187a095c0ae8af702d21fb212bc8b310c6193a121c6d50eb6) (ReplayFast.packedGroup 6 0x49c3538c5d03d6012463241eb824e1a9c62e81e3858e0f7410b93fe8317226c4588258824f062c63287bb03c607ac62f868125ca4f542288f9f0f4a02040938c0883d7062c8d58c6483c7062c632867d128a150c075418b847e07ac0f18ecd031507ae02c8c5c8317062c5b741e383c60ef461141e38d622dba0ebc3b31e69043e1a88d54801f1cdc2f1800f0466043a0d8c02d049d06b60d6803c82f3009460b81b11a3a4b940bc41b1805a322c01287a0834b15e4813417994ae00b41938c8a82e72c3c82841718ad61ecc0b8829b0e2a0bb20b8c5970f6605c40d785990db20ac20b8c5970f6615aca0785650e3612dc8b0829b087505b635b81ee81b319e406c41518f6a3bea09fc28d18b1048e108915c806703ec01985370a7204fc01985370a72048c7fd8ab8824714e429b803301f61ce4091413f94361abc3528ab91cf62b1a091c6ad0d4229d456385790d9103ee01985370a722b2ca4680330a6e14e456583c10d3e1ffc56340e385ee00b41688a4a811b1a7c56340338a72023401980e281ef207401740e3805a166a019c7bf0a3e14e40c886711dfa4cb41e0803308160892061c025015b0ca404040a1800e1102046c5310a6e14e407b8539011a4fac0c8408d8a720234354869f15921ce47d58a70811b14e4282873f0d5202343b788fd22ae028405680c301c64b1c53886c31579030e28f85390d3e2a42056d3eb01430164282873f011a1dbc47e915711fe22c4354851f0a7229b454692eb01c64b1c3598ab515662c040e4841d1c99023629c80030ca203c42fb40818102019c0918a2a81030204515806780ce06c48ef8a32810305e45188673011a28cc040802e811b1e94033c0671462023451981b1145609040bc408da64a023451080670d5228c2046c0671462110c0508a35015a02340618a2b0cea216a061c067290d02b60618a2b015a1d5c0338a350d021ee40d240c38d9a02b622180671462028651981b102e628aa033c0a1146a019c05681d70d960232056c7b70f5619bc1ac808c80cf028451a8a33036228ac3d580670119028651a8067014228cc0d88a2b0f5619c499683c128364d7c46d8a2d09de07f2050c13b0a6e078c51540678ef628cc0d88a2b0ce21eac033850502da27e41e08a2111b62afa033c77b146606c4515867100ce288c46b851f07820ee480c8a2109de236c51384410dd6108c89f40678f7e1dec51981b1145606745108abf0ef628cc0d88a2b0ce202840ce8a210f5628a439b85e311b603940a883b3144e3d6c07d8066814319c409f8f50811b288c5148791144a506c0b8849d011a030c3db867b03d628ac05084c3113618b2050c67b0f6e1b8c24e8749123e24741d183a7074a28848e4862d0d66226c41c81ef1b8e26f448a8919015a20f441493dd0b6e11cc050848d112a48cc3e381650bae0b620f5ca250c5a226c7d783a11e6a3e0446d8a2d00661bac24286bf03dd030e5128a33036228ac33880c3145a07ac1d084ef11b607f6102862883d739a410c40c3946606c451586c30f7e07aa046c0c3145628c4046844302e5030e0d881a5146502365118a2502e21e44a0d8a291442023424388c1018607bc44d8a2d0d6e10ac7d786eb14560e8432f88da83d728940d88a2b0ce200bc316889b1f5e0e842778f350e02121401941a58bea288c5148791146246fc512941b0e9205c424e91ab27aa28b40d28a1f0ba61aec9638dc7122624544798855061a10820f1c1b11f3e28ca0ebca2b03621dec51940fb94660ebc07d8a2a836317d40cc41798d5228820b9c241144105468b8860a812b14fc9cc404194ea509c5004009812a4fba003c7bf0f0215bc74a800902f2010421880070bfe0542020c493008200240bc81730ade11aa0bcc179089105ce0b980192791054632280198e3a0d2a004c56f02a210d400487810aba1e3c39d8006801301040a884350ade10c4004827b003207049ab40098f023824004415182a215bc32241518e3615bc7ae4041808215bc3c08d590e3a40f2020c9ad02a2001c118804082a315bc26c404182f215bc3c089ad000e0b7439d84310f5a0d2c2b191af04e21c8c39680231cce087c03a83010546010437f846e81e715cc29887d91d2d013e08e802d004a06c467f80f318de054433c811d1cea013a096c737059a04b2079c02d004a03cc0d8c02502ce31bc4e8947681e70474079418b8d4a1baa0b3c02d1111013e05383270656009464086a718de0094053832b064e3204354804f0c6e094a0a8c6b1009d03ae053803701d603dc193832b004a319207bc02d155e4adc0128a2881d71dd429b80a702a20c9c01b8f410eae2a2c3d28ab10eea141439e8f4315520b4453d849d0316059c185830901ee06c455580eb152e075c82b879b1cd22ab20ebc9130e1624520d8c2d10bb21afc42c87cf122a201c3cd84e70c5503de0538151064e00dc53d818b02ce0c2c7a08757151612743d28ab10e7a3d0c55482d1004a03dc0758aab0bb21afc59940eb814e05441938037005a1dd47a087231e861eec0758a6b0d52058c55640f7814e0c9c01b802d152e16a4886823d003200740f580f721f60bd4847418b8f76251a0b3c0a702a20c9c01b8f410eae2a2c53d849d0eea141439087231e862aa43d28ab102ce2ab435d8dc7152e1aa45358eab01d6092436b90c082a3))) (q (ReplayFast.packedGroup 6 0x6fc77c4029a4220b1c10140218052484446b851f1d6a38cc010843d01aa1e2c2548f710dc24714016824f1df622dc8c283df048e13fa010c02911ae38cc010807b07c200b437e4021804202da03dc029046a00a41ef85550a3e235c03e80290952155437091c511ae01ec139823507be126409b40b78be208da014c2070e7202dc3648028816f02dc3c581b31df502de0f693fb02a600a610383b109521b8439c8ea322fe03541ae8023040e0ec48e2802911ae1ce413984e5046202dc3b086de83db0ec425486e1238a00a446b873916323c0c751837901aa0a7c15181ed004508de1398230840f0f048e2851f11ae081c11c8f9f0d29081e02e83b1040e12a4370880880531dfc46b87810f0e484421f8849005108c621c8696843f25dc10842018b420f249ec41dd89824eec09e8dbc838f1d743da85a128fa3e9a0d0c1a11d71057e6c1869b1bd5043635486ad19c103cea44815f15fe032c57440b9804a320a01fc5b7069a07147934037807e00ac01b403f807e00943b481bb005a0c1201fc025006e00b405c850d007d02e601b80b9078219e4872838c817300b41d78025243900fe0938329017100de02c810d006e00943b486a50456140a01bc1c70a0a064411885730c6200dc30380f3007e3b6a086c4c700b2043443681c78ed2010c02c80370cf2200a086cdd30a222ad205cc0b925ca336205cc539075e334c3e29363078203c40ee8cc5201a19e49f5805d042e01fc1d68c9b19aa1bec05c841a81772e241d78b8e81371aa405d809b043e034c8d586e3098102ee0e3809b043e1a9c34f8e348137071c10f82010b0e08dc05d809b048a2304489850f10961a9c55993cf19b902ee11b86690eaa08042f4817f066602ec1df809722c6043432183eb0ad102ee11b86690eaa17a410f80bb02ba4f8463588b30d6620f431e83d1183621a205dc6691c1619a42c387491f221a9c66383510cd602ec4da4245838e087c45886a727c237e211bc201038e034c051821f0dc6161c11b82451226212c3538249805a338a122c0d311621a9c9f08dfe846f0efc0d141c7843e080406986e302fe0ccc30986bb258e1a9c489891910c2226c458882927c2143c0e38237048a36946ff803308a909161228d8b15363d5c3918776848b1e440e48ecf14fa1c847974237a58e244c44d88610d4e1aec48c8829038e22c49f0821f0402034c34f8da11bf64c2471f421f8402087c04d821f040217143618237048a05741c58c6b0d6e016c67342458d3e380a11bc201043e171409d85f50d764b1c489891910c2226c45888290d3e4f840e38d8e843f080436183bd0bea034c371879101461aec96389131232218444d8829038e087c3ff86d6843f1b0c06980a3258e2464414850f122622c49f08861077a0ccc016821f066e097c9f7823f046e194c150423f8d3e383211bc0331f49087e6678a4b26c632d2100c237043e05fc2c384df0402091411f884a848b1a9c6b18793193908fe48c86a71052358c3358750846f087c2c38201046e04ec69f867513ba016c5378f07193d08de10f8237027608fc94e89191052143c3358a64847f04ec1a8805b192d087e069821f0402028c11b922d1a8908de2c387490a0e08dc46089130b6a1b9c3ca4237913649347d7421f81a6036a100c6bb258e1a9c48989151232218444d88b1120220a49f0821f0a1e071c1008d5714ea35a49b18d4484031aec35392c71226218444d89191052071c287820100663e7a0e3c5870a0e12740e384c51fe216da100cd3d04022992112c75502d5087e3a4850d07ca1dba09bc05d0a5a104a080c1d526b100c63df8737001e4f2200ac243044a298c018875514b6005452f81e914b204dc52e86bf0bb204020f4c23f048600c43aa877114b6005452f85d31cd2040612180310eb228dc1128237047e1d5c0bc8a6314a6009404082d10e7a20e448988f3093a00cc5284031806246ac12140318486296c00a8d6514bd005611f823702f208945318243002a161c2958a52802b089453186bb0e8e08fc282823702f20404121892512464b2448989151232226c41e885510521aa4019852b14a2294c4de85b7093a3ebc10f84a70062371c34388f30c4e07a41868014847f3e7c12142378d96090a01fc03f0169089611b8681048504061218101044a04ec52c422582021924121822514be192c52d80330ef108963248243020200cc41f4101844a2974080869f14bd04060808a59044a2974121825b0d46293a11bc7a5048504061218101047e297a080c22514ba1754528864904861edc0128c3b010228dc1ac8a53093a379440989451cea14140808a4e844b091452c8a5104860094040823714be1edc3d78c3b14c628dc168874b044a294c365824902f1089611282428493192424e85070c5a226c47985f91f5d08de1228a590c9608dc1214245826e091452f4137826e090a122c243110e1aac504424394c20094040802d05fd08fe3258237a356296a115c167045502d605a84dc826f150433788db085a0b3409b8212846330e4017422786a21e5a112c7b71af10286050843a843f1d3411342138ce63cca0bbc1770b1908460388c80840b1c8421441eb805a21c20bacaef122617ec9e840098012342200bc01705964fec0ba84631f41049e09381eb13a2318a100c67513b907f61a6822e83d7) (q (ReplayFast.packedGroup 6 0x265200cc0230101002e00586cb001600a44ed87ab13d2006403d402980321a844f24019816e00644b180290efe01a44a5800b0f820184032805f0f1e1d3c2b989c5135e2e644578dc480531cdc014401980d2252c00587c100be018c37a89af00ee219403e899f04ea021401a873b00323a3c4be817b297e0334758408592960184032805f138a2e6445c88211b8a23e44be407d80d2002c3e0806100be018c199922906760cf44be834d05ae1cec4c8874f11d6474c0be837d25660a4c80b407780d2252c00587c100c2019402f8811104a37145cc897d138a1cec01a4069801601dc4f2887513b601a435389e880d301a40fa800a80ef01dc35089da80ef1a0c00587ab03b901a64b180690d4a2792034c963001621d4014c6af13b5002e030806500be01a40148077138a045449c807d135e2e6445c88210196267c005802506c625f46e291771295002e034802900ee02dc032806100d200a403b89c500fa26bc5cc8825123227b404281151272032c4cf80dd137212f44c8874b0f2a1acc9dc834d11722084459849f00be371442c894b03b2048c00593cd27f602a2005c05f00c201945cc88b9104237144a5800d0016258c0a786af01121a0c2ef88e88113022c0449414824701a4014807700be018403289c500fa26bc5cc88b9104237144a589ed022a24e4065899f01ba26e425e89911166127c42c8825123202143a587950d664ee41a688b5101e018c34792c90ba627944f489db279a00c206ec02900d201dc065899f010a019403089c500fa26bc5cc88b1118222e441088b3107a127c08a8083001a022c02f850718d61d2444f940110d236c4060899b12fa37140e5882724aa48cc1eb81650c3e2162065c06500c201a40148077138a01f44d78b99117220bc91480b6810b01940308069005201dc4e2807d135e2e6445c882f0b02160c2c289b913da4e04012899f245225f203ec069005201dc08a8939138a0184032805f0e5225f403e89ed100a252c042818d105a205c25291b310be26e42a892290eba16049a3899e810b00a40348077138a045449c807d13da1ed439c806100ca018c0e280850aa645342a8849b137216042d785230eba00849c084591daa4342042c069005201dc03e89ed022a24e4394897d117220bc914934f133d01f6034802900ee045449c872912fa2714030806500be329c2c288b9104a208441789192452267c03e894b031e030404289e5005a26443a593b90f2a0d3435993cd12c61abc35586b113b627a44d286731dad0216351869f134a4b544f4407d80d200a403b811512721ca44be89c500c2019465388b9105e48a44cf8825123216148e28085137227a463586ab25921a7c359896303124f9c4f24077804a3e7c972807700fa008c29b892880fb3e7c282806100ca018c5cc92931cde22d41d0880f00fa0204064893f019625ac2be89f71a561bac3be86a112fe25cc34792cd0311032e7cf850500ca018458989730a56016c4b7812312cd01f60328061173222e441788b3113a3e7c282929307422094737849f0f761cd443b80cd2452249448d80dd25fa24844938b130d5224c449b852b1d8224ac2e88de480ef4b94011892c805301a44e689bb237e26cc252806100ca00942a98127117220bc91481791502273c7cf850501ba00944c38127005226cc290852f047624bc0658e6e80533e7c28280610b12346c014406980fa3e7c08a8029022a00947cf87bb0e6a01a4119807680d33e7c3dd91b9026e01a47cf806100be03346e2881b113a26f42a1852b125504de7cf854301010456012802281ab0624030805f00c6045406a9015205640b44848619206504560c480b900c2017c0319021207624240b940d580be186c30e90470d2633f205cc06500be2314817407d8f0201f44a585710172279434f86a113d238144ed40b98172276c35389e914aa1ab44d240b980fa252c2b887811c0a27a405c813d0d52269205cc07d12961e042b88e0513d21aac4b1407d80fa02de012897c80fb01f44b186ab0d6227a473a89a480fb02dc03e89ae816f018402f8dc5102e217c914899f016e269435186ad13ca06b44ed40b7800e26b4054c07b13d101f641889e90d5226940e4807b8d3e279203bc543123501a62a189288053150c4974023805a008c193832b009e00a43db86630cfa058c4a2402980460c9c195804f005219dc0b381590e423aac3f6402980460c9c195804f23be008c193806918da0cac0278f9f0052047405c807b1896161c29b8c3d1e0e28449208a2f00ee2bda03dc023064e0cac8df804e80d3008c193832b009e3e7c8d586a718d201a4638807b0a56311a03dc6bb0052008c193832b009e047c29b8c3680d3008c193832b23be013a014c023064e0cac02786cb024d008e011811d0d02029a011c11d014e19e4011832d023a00b467180a70cfe01a2011c11d014e1a0408e80a7009e19e40cc4021804a00a41e08021005a1ce403e80a9075e008c09b86c90d4e0354987816e804701f401680a9075e00a41e183b111ae15b403d8023016e0ea203dc02909a601f401680a9075e0f0428f88d7095206cc392821b141601ec08a916a8367086c50583e9022a13fa09bc02d01520ebc03e88d7075102a601483c10042009403e802d01510356353821080fb00a428f84a90eae13e41f6856880f7) (ReplayFast.packedGroup 6 0x4a74283817480c3008c09b4047804629e200bc04700c2005c0418e11004a170c2a180231541020e0238061002e44ec02386d3004a00b4011807d8dfa003a027c04f15b901a604888e6802f1ed400b802786d213ca00bc07d0106084c03e808320b601f4041867109e20e6c1ec8037002e0da43da8239231e2bd436980690df2009c048837a810b0ff42008106804f1be433887210ebe3b048c083fd0802442c88d9125209e3f8c1438027054d005e3388d1f051e4d541b4801711b9020e012802d010501a6034839e81070ebc97d407d804a315c03dc02d266900263d886d1001101a63248af301bd0186023806900f601840249457075e018a03dc069008e477c11f8ecb00f31a9c6ff407786c616e41174069808e01848ef806900d501ce33c85e30ffe2b9c7558f7e80d71aac5ec4069865200b4032c6ab1709018e1948cc680c3477c01286e30d4e087c3548c530ffe0ef4610405f864e3312027c1f701e60c9c4fa404d94f20c9c6554047808e38547cf802518b600b466880471c2a150c6a04047808e009462d4047805a4c72020cfcf1fb6188c7f3403d80e6030c00740358d52390a018c23b1a76121c6c840298046003a00ec74b24950056177804e801f00a40188acb002a003c5638e9d001e237400e84610501005601483dd002900c6007808c8053286c0078046802b2ae4035800f801e0184557400f804a02040188015008207fc01a803d1126151c429881314022a140148ab90bc61cdc0078acb03e226f43558aa3152a1aa450d84b114ea088c107941103f611d476780bd1fd900f601e8035140200c400a802915721cdc0128081078e15e41ed8aa302ba013442691b310be33b412f88cf0dea45fc20e8aaf194e2b3a026c025006a035c0148ab9078e01040ff808101c603043f89158808300a455c853300be00a455c85e30abe00d40148ab9004a01047a2804c80c3017c3e0803500522ae439b877f004a09b43c780411e8a15cc026405f8052059c55c4035801e2b2c0148ab9006a29d409e8130806300c401eca75006b003c0954031801e2b2c0148ab902c204c2014d479001f274450d808f13a239d473d87bf004a003c0e7401f80660502006cfdd0385002e01a802d001a002c0128029007a01dc10b821d003e002c032805f00c604b4339821327123b7c03c903b206e45a42774029804600b400580ad12410036005802d075e01ec014800b06560ca40068031005a0ebc03d801f00c201940128971010200f410b867905220174034876f09de03c41d0929312d901a6005806100be14143b680af03b2499c16f9020807b0154005403180161d14018802d004a259a018c00b0e7e1d1439e8031005a264c2478980806300b49148865104a002c3a2870d003e018403285531309007e005802d075e007c0128769006225cc10880490d56253a018c00b005a0ebc00f800b0652263c4c4802980921aac4a8401f9cea00b4012800b075e00c43df800b0e6e19c4017823315ea0124109905b04160a4400f802901be13bc2f1842d01060fa49cf918101a900a6032805f00c6412c9f1903a801b00a40068035804a00b400583af006300f44c4400d804a00d447f802d00fa00343df82cb256100363df88b11032002c018800d0106001c1c9806906520222041c5e300621cdc3df8f6300c2017c0318f450106117404282310ab6405a042c0830d26416a041c00b00623d1401785e3286e17047788189230206e404181170171020e3df86f706f9003600580310e6e1efc7b18085001a020c8c7802e81071efc39b8f63001600c4042800d01be019402f80830ce6412a044c06100be25046e28982810711945a4400d8bea020c006806100ca017c03190cf206e497403f8fd3088611940db911523ce428c812812120d9021622e80a080fb002c03bc97b0652263a01ac8ff005a009401a406980c20194034402991fe2184005802d075e01dc34f8029004a01f468f8085030a00d6430806100c600d44b3884312d102164588089138215bc042408980c201945cc8553094a26ac01089b680fb00944e98973245206144cc402980160ebc014807b9312002c012803d865225ca014c0770d3e1b8c47e9157004a00a4359807d0dd6259c4bf822712d201ec0b0803d05d6075c094407d805201f403b40858d52268a03ec6e311fe00d4029807b83b61b5a01ac8612452002c1948980805300d403b88ff0d3e21840148084806b002c03b802511fe1a7c47e915710c21cbc2f185e113ce00d40c49057069a0d1c9488217036202c403d402991fe2184914881900c2017c354802900fa37140c780c1011234344d581a5134502264ca81a5132d0216012806100c61bac4b3897f19860cfc4b44029827a00a468689a280fb2524661894280ef1a7c0058077131a0094437407b805e01ec87389aa80f7019403088b117322704430881900be1bac01a8dc5020a252203bc061028a002c1d788ff1162218440c806500be1aac4af89510bc601dc012802f01ee253c4ab92291b8a2e644a9893d020a256a03bc8ff11620184032807712b62e644ab86a912aa01ec3da87c112ca329c4ae407b8af2002c74a8329129d01de47e915700ee1aa44aa40778bc61cdc00581490ade025c3598edf1f7a04143da81e5270e2592034c96d173225c201ac6eb24522672014c13d0d52)))) (q (q (ReplayFast.packedGroup 6 0x1ed40028efb08ad002e02187530eb6028c01e875f0eba1cf439088c9001a002c6c38cc105a2006c78f85d30bb2375c6f180091d96379c3558bca8037353c1d083a51bae1ffc7608112801700343a9875d119200f43af800b196a33646678ca50b06006c2618899113646cc460914d1e1a489c20e8cf11fbe33d200dc3a1074a338c3ff80c680171e4400b87530eb6028c021875d1192003400d800b0ba60b442d9800f0412004e3af8036801700343a98721001636946a286a91b6e0244250400b8f22005c00d804305a200343a9875d11921d6c051803d0ebe1cf439085830fa6003c0138d6913b2004c02b85dd0bb600d436893e90b82453c20e9419113e033c062805d0cfe002c47a804080af35a42c182d118fe3c7c4ef88ee80271b3c00988ee804f003401387530e4219e4764901e804f1d4c021801b0b060b44006875d11921d6c051803d0ebe1cf433c87ff232e0e841d9823d1e3e46a410286210c2e443200dc043001a1d4c3ae88c90eb6028c01e873d0476358400d85d30bb238747158753001a358400486a91c5d006e1688f1f07420e9470e87ff0d4638aa009c5d30bb238fa006c753001a009c73a84c0801b1c849b580130ea61d7446480430eb6028c01e875f0e7a1c8400d82db1c5e33d46f38e431c220b442e9858318fe37942d988ef1166204c40f800f083a4b044de84eb0b82055c92180fd0f3e0744006401b80261d4c16d8db680271d4c390801326d61a9c6d240138ea61d74021803d0ebe006c6608dc305a21a9c6eb8169165e023c0ff86ab00262f2a00dc6e30ea6006c01381a280371d4c353801b0c6e387200dc791002e010c01e872126d61d4c3ad80a30ebe1d74012801b280207140a8401b918222fc44d818b1d8a006a021c753004a010c10881e70e42015c33c8ec880af00943a9825300871d4c0128c3f0eba31343af8c130eb6028c01e873d0e42010c02b8c6f001219cc76086eb074217647a582d7059a04e460f4057804a1d4c73a86ad1859010e3d88753004a16543759475260900f63ae8753007a3a2c02b80430d4e18e2021c7210ea600f402b80430cf23aac22b40438ea61d743af8043042e093a02bc75d0ea600940dd875f060900f63a9875d0ebe010c01bc75b0df900be08a800e800b001434080050cf20014000867f0435006e5a68af9165e14245864005804a1e940ea80d480030014024801b00021ed40168057059a443a00dc0011e5a0012000c02d000a000401b806900ad00060008005005e00f476f801b0e6e00943be85e315ce242c0168528806f00b401b8056810b02bc07c403781be021c002802f043a082c00d87b508b2009401682cd042619cc3699181158a03d42808369285e0f640da81bf017e00dc0428ec0810f021c002802f043a006c3da81d9025e0a6412580971a2a03449ad40978f6a04bc126824b0416087439b877d232a3d1c05980aa810f00143b480250cf2035201ec48f00373fac002801b000200f4039c073005d00f600280278e424daa00dc01b004a008c00287690ce62b1401e401b8ebe015a002c7b5004e00b400d8feb032200140438239012e1bf41c240878f6a006c31f81910dfa0e4c6b98025075e024c0f54005875e006c05280050efa1ed40128d73010e07aa052c7b5003618fc1d78191004a1bf405e401b803600b4052401b804a066401686fd06d2006a052c02524820ca443f401b8f4e2f9c3da801b06490226194821e80371ed464a87a31db100062d28001285e1c8c22240018f6a50b43da8369192a02943da836900021c8c7448239015a05c4782875d004a3d8400d83e7016246bc2b194c1028e054c24c824d01120662058c0250232006c0d7849906f609341258415298200941bd824d0496106420a80b101f502f63798a108173043464e40ad86d2098a052c0a5015a3c141d780010652146c66f40ad8f6a02b2052c7b5014a02b62b7917f0e2a50b2052cf05075e0004012894c810f09ac049400180020a442d2836903aa042202bc025000500666ae805d015d000e3b4821f06521caa000c7b50e6e08cc05e80b902e21da4000854511c6208c2d084b100061ed42f08019033a198200cc5e10bc61ed4455875d010e1a4410083f1062e1b6a001c0030eba1cdc012877d232a1ccc0528f2a80071d7439b80250efa181409284fc800300942fa822b0172015c01280f5017a032c84280010006008c0568e488007035c05c80c300ae347c01280f5017a000c782908b0aae1814573801881af02f43b480250046122c126803c80af009405c80570bea08aa061c1710ed2071c0214057804a030c004805681ab008c01e4019804a03d413f801881971cdc9454019a0de032c00c8329005a008c50340cb804a00643b48025065200b40118a4704ca090a061cad90d4a2c8205ec737251600ba05cc56d1a3d02de0128033804600ca020c9c9008102a616680a8816304740d4811a815319bc3db916f0cde1edc38483fd11d901a61e0836901521ec403440a98e423b02004c2a50ce20022038ca2f16e21aac03840a19b1e1adc6c840978daa17a476f86988123085c5de8e750d623512009c7b5192a4a441ee863706c62c64009400b80161f0a047c0cd10560bda046d45b0145004e07780130501022e7238b4d1c3a0e2c6934089882a052c208408386a20b5c3a5849d0b0e) (q (ReplayFast.packedGroup 6 0x387463782d11c8e1d2c72181a304ea00ec3ca8913116223cc7a485d104d101161b08f388053011c5a68045000a391c6eb87490f06068c6448007258a00a496a800b09ae0d3470e80351aaa3b9c0c089b4808f01140d18b5119110116022804700ae001c2604047808a38fc0128c6f1bae1e0c0028e470016011c70e804d00c62d3426092d51b4a00d406691bd1fea012a031cb5124e5011e01c8046808b00946378dd7000a00b467182d1008a135c0318d230dea2d346d28f071e422ae2031c00b04ea001472387491c3a016c359868d083a34342e8815a80bf0d849e6405b894a20e4635891302ae22c438b81f8808b26b402b401f8016068c64484950c5e15d42e785810a0a22f420e846a800b001402d81a2800b001402d8077098100160028e1d1e420112002c05b1c860014423806c800b00946378d2705a6016c3da877d0016007c5a6815d043609ac6d2800511e235bc19c401f80b61ed43be801f0435016e012802d111600f202bc051009e322434a82cb04ea2caa028c05100661efc0d14053832e00f2028c05100a6120c01e405388a60832028c21b0f7e00ca027c1a3098226b410d404d9c7e011e3518d68808b009401e4043804a31ba020c2ef007900fe0088021191100e62ba8014801b00343644033801a08ca018c00d053500a600682ac803f00348b24015801a3212008d325004a0044019801e802300540088190802b004400780150051007e008801f077615e426a8141016a1cb41e6402980520046008802d007200fc02c88d7006200041948e75006d004601f8c2901ce0eec00885390082124c7394041835601c201fc011006239d40d140318a7206aa008c00d0af245fc1dd818701de30a40738039005a235c01f84930022130402c8089006d004601c88d7005a00c41dd80ef1852039c2bc853909aa1cb424d827309ca1a5c359841d002100fe46b802d006200e42bc83bb030e03bc61480e70a72135424d8467083a00fc27286b300230034008800b0d9201040af854d104a24643ca83f71cb501060058059006e1534412891921563c5201fc3bb0af2119c46b8031185214e426a918900ba04d201cc039092215e45ea4039832615e40c180390a62007c01285ee803f3adc01f8023003d00fe06c80ed07764ce401ec199005100de6728ce119a6034c65d4031816e3a92015c0e50015005e2b7800a802700343a7400b807a46fc00b803d0016004c09d867500b608847cf92e50a0a14f40158031196e00941938c42806300f47cf8505005602a401b80eb023e00c40f74037807a02a435980371be61aec35b8def044a37c201bc749007a3e7c2828587006e207c41e8919118600fc3cc40378b0e00f405485f50082010c35d80371b2237048d14043999247046c640418d661d2401e80a90eaa19740b583d127ba0282015c03d01522a645448aa114d2121c09981ef02da2a743598225153d004e01e86cb004a010401e92e50026008c0334013807a4b940168013007a3e7c29b92e50082005c015804300462a92021c74b007a3e7c282804304762a6407f80e0808700f43dd8047248e010c04181e880870034923800b25fa1ab45344041807a4b9408a8a9a807b00f4005802d075e00940118041147e331c9c4809f00ca3332020c0250652002c01180812712315c0ec802d075e314c0208055043a25dc7968291008609846e78ee503410106012800b013e2db435286eb0bc64dac039403d808200f46ab86a913a23842021c5e3119e08c41c787fe80830c3c01ec00d007a3844005857d0d9238342df86a517b100f600686a71bfe00f4005813d00821e0c98b814e8083005c01e8e0d0d6e002c3538dff027a2f6468b802d0206333a01ec6a71e5a37fa01dc6b30d76023201bccc701523332009c023147d002e016800b002600dc03c800b006e004c035863700a6085c1ee81f3252100de01d8049006d00ee009802500ca0ca43558b6c806f01bc01292fa8027002c01b80131c2201bc6fe4013802600ec01b806f00c500ee01b800b1bfe002c01d86a11c1900ee216800b004a04fc03e4037801600ec708803700162744187403b802600ec03d89d106522e143588c988077004c03d803793a2009a009c0250016315c62c806f18a62744013802513a22db43588c2080173e7c29b853d25ca14ac009804d002e009402785050d023c8c39e800b0057008c544400b893a131444c88a50016161c4d084eb0612029a005c79109ea002c54c4013802e00940098aec8017002c02f40278ce23efc2498591077a17942f1926706ad004e7cf92e50a6e14f429580811866049c0058c42801b00343c4854e801b009c0098037005600b4006403780ba004a01ac2670c7100ae3c687890a7e02542e4402783aa004a00dc30905d10046162805900210036163811d001a1e3438a87890e363b640ea837f038206f40dc814d0ac6006c78d8e771dfe0264028817f23ce3a8200dc7370e6a00ea009c73b00461cdc39a8199001d003639b873b0026066400682510a5a0402009c737059a1cd4114400d8e6a1cec06a852d00ba51ac9ac400b81920112004c585093e2bba002c7530002001401280230056003a002c0010016001438a928a800b1d4c3af8005194a00243548cf480131d4c3af8ca50d5a338c39085ab0012407a002c75300860c9c00780130ea6) (ReplayFast.packedGroup 5 0x2d7a014c0011c5d009e0008e5a8043000469b401f800233d200cc0011b6d001e0038001001239d431b84c0801300044e893ba800f00046de80011cea407a001c45b00150006012802300060ca4040802700023c840934001804e012400183290ed20064108800100b2002400380d3188d001e00f817f000e08e401382150046000c194808100ba14b40ea80210109009e0038003065200643f6400780060ca43b4801904220904003800306520064038400780060ca4011808100221da400c82110092001ca408e410125001e0018329004602040e681270022016402480070a2600040048769003208443a2876f0d3e1bac01383bf0bd200aa013c0590ed20844634877324a207f460c40199cea008c0018329010200b44e886fd085a1562001c02d0006064400c89d10dfa10b471e4019803e016401680030002064402e817f19c2006401b852d03aa05540578027002247dc355824f1711009e016800300b202e200cc02d00b2000c3b48191039a3c8464e86b10175000e01687690cf2012402a80d50006138c37e82130cb6075c1fe81d50031000e0168049003e05fc0138f2d0005007e0168059003e00a4582804915a61a943588b091e5a2bf2014c01f005a01640148191271233843558b89005a01640c8938919c2120c2dd4029805a1da404f867901aa4e240178002803f008c3b483290102007c01493890d520842014c3290046020402c876900524e24108802f184a120c3558b70805f0174116809f043a0a4406880aa80530ca401180810ed24e2410f401f865201645788049003e2bac0138f2d0215007e194805915e201243588ad0803b15f401840138066002a006c561001500260128c70800f009461b400580860bbc0028053000a010c02087ef000a010c02081df169a36940038f21003d001e009800580860bbc01e8e1d0012375c00e800b005200146d28011191100160038d2700860014723850703c22d34644857d18fa00340d14029803a002c70e80051c8e00246eb8587000e349c0168ce3021e219c0458157123207640ca8ff31052369401a84471ad100760048dd71c3a010c0038d27000a391c0288b4d0136390c4188da5237a0d441244009805a00140038ce30012022c00584b10052028c37e80071a4e00147238e4301b61aec2608ae1003900a61f181108013001c69380051c8e338c1a8874b1c3a010c1698051238a002c6d280092772127c2e8891310c222c44638f4904be1a2c20e86971c7d001e0148057000e013a014c02f004a00a463e8047098100a601484bd19c6002c0028e47008a00fc77b8a7f0075011e3df81d51df500ee6d2849f000a))) (q (q (ReplayFast.packedGroup 4 0x6e4000800b004a15f497287bb06fe0fcc4fb86cb044246ac8df834d0fee3e7c0d387050182003408c8681294608f43d2814303821b741fc8013004a002c01180eb000a3e540cf401380021eec009401180020094030400f8002056433b8721232900360128b2d00174c940004005800a152c55840058b120012003c6cb000100162c28a8a80030004008800480030004002c007000a27447658034800f00dc0188115001e00b4456400380364a72000c0430002001c3bf803f0006002c65e8019005e00cc24e80390052515c02087b5030a00743208177003e160c010802b1ece00ea005ce750006010c000803f003200cc022802f000e1dfc01e8017002a002c00b8027005e00a40418021013a3f5c39681c1001900f6013877f007200a4041802100b61acc02f40039ae6010c73a80330e0e00fc73a8027008600cc003819b0052000c13a82c71cba01d41a24003804a39d402180330006120c28c40039cea00fc016801f0042001c015838b007a000a022c02d003d010e7968006807f1a9c00080071d9600fa020c017106d00fe371800700663cb401b400b886a002a01ec5a3001500262838218800b0024018400180020012007c001001d00ee00080a2806f000422b40358002086a019c001034500c6000901e805f00046f3402b8002) (ReplayFast.packedGroup 3 0x1274004890d149a2b0c50189bd05a2226443981ff09462aec0f193f1143a1a9456440098002000ca048f230e424b948df8013001a0014012800b0f761aa4004835b033e29bc1a6936b192a03a2004c001000e000c791872125ca002c00280250d764b1c353800912260e8444d9315163a26f2003c00100064b9400581150d521a9c5328a7d077a003a001c00128124b94016801100163544000811525ca46fc0168007001a00140088f9f0a0a2a4c5248aad159a27fc762849d113222948ab85870005004e8d58000801b477c000400583a60004006800525ca1fdc0128023099d003600087bb1df5001600087bb06fe)) (q (ReplayFast.packedGroup 1 0x4008800725ca46fc00289f3019a3c8c3908025001603d40f1936b141e01fc77a8a66801300040038005004a002c972802d002600340088f9f0a0a) (ReplayFast.packedGroup 0 0x9401180010d024b94075800100064b948df800928f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41165 : (runProg 6 (evenMask 217) (s41165,get4 s41165 0) p41165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h79 h84 h94 h96 h100
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s41165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z6897,(R u1 Z4 1)⟩,⟨Z882,Z4749,Z882,Z882⟩,⟨(R u100 Z1857 100),Z5316,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u54 Z2579 54),Z5827,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R Z298 u69 69),Z3645,Z7154,(R Z298 u69 69)⟩,⟨(R (R Z1075 u69 69) u87 87),Z4864,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z5415,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6032,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R Z514 u15 15),Z3860,Z7601,(R Z514 u15 15)⟩,⟨(R (R Z1340 u92 92) u94 94),Z4958,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z5538,Z2240,Z2240⟩,⟨(R Z2925 u118 118),Z6284,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z653,Z4315,Z653,Z653⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5212,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6636,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3458,Z6930,(R u65 Z33 65)⟩,⟨Z908,Z4788,Z908,Z908⟩,⟨Z1876,Z5365,Z1876,Z1876⟩,⟨Z2629,Z5843,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z3713,Z7225,(R u7 Z343 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4880,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),Z5460,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6090,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z548,Z3991,Z7724,Z548⟩,⟨(R Z1391 u92 92),Z5017,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2271,Z5572,Z2271,Z2271⟩,⟨(R u121 Z2955 121),Z6348,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z693,Z4535,Z693,Z693⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨Z2439,Z5775,Z2439,Z2439⟩,⟨Z3255,Z6713,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,Z7012,(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z4806,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5381,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2662,Z5859,Z2662,Z2662⟩⟩,⟨⟨Z440,Z3759,Z7292,Z440⟩,⟨(R Z1206 u32 32),Z4896,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨Z2839,Z6152,Z2839,Z2839⟩⟩,⟨⟨Z573,Z4063,Z7843,Z573⟩,⟨Z1484,Z5039,Z1484,Z1484⟩,⟨Z2287,Z5713,Z2287,Z2287⟩,⟨(R u57 Z3020 57),Z6432,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4635,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1752 100),Z5278,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2498,Z5793,Z2498,Z2498⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6775,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3591,Z7082,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z4824,Z1025,Z1025⟩,⟨Z1963,Z5399,Z1963,Z1963⟩,⟨(R u84 Z2696 84),Z5968,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z479,Z3806,Z7464,Z479⟩,⟨(R u121 Z1271 121),Z4931,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z5496,Z2194,Z2194⟩,⟨(R (R Z2877 u87 87) u103 103),Z6220,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R Z620 u15 15),Z4235,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5055,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2342,Z5736,Z2342,Z2342⟩,⟨(R u121 Z3058 121),Z6512,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨(R u100 Z1794 100),Z5296,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2535 121),Z5811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z6902,(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z4770,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1861 100),Z5320,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2607 u118 118),Z5831,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3661,Z7167,(R u7 Z309 7)⟩,⟨(R u54 Z1080 54),Z4868,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2045,Z5423,Z2045,Z2045⟩,⟨(R u54 Z2723 54),Z6044,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u79 Z520 79),Z3866,Z7627,(R u79 Z520 79)⟩,⟨(R u28 Z1347 28),Z4962,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2245,Z5551,Z2245,Z2245⟩,⟨(R Z2930 u118 118),Z6300,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R Z674 u46 46),Z4347,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1666 1),Z5216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z5760,Z2413,Z2413⟩,⟨(R u126 Z3200 126),Z6656,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,Z6957,(R u1 Z37 1)⟩,⟨Z917,Z4792,Z917,Z917⟩,⟨Z1893,Z5369,Z1893,Z1893⟩,⟨Z2638,Z5847,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z392 1),Z3719,Z7261,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z4884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z5464,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6108,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z553,Z4011,Z7792,Z553⟩,⟨(R u28 Z1398 28),Z5023,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2275,Z5576,Z2275,Z2275⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4571,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u36 36),Z5263,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2448 u103 103),Z5779,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3260,Z6725,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,Z7023,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1006 84),Z4810,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,Z5386,Z1928,Z1928⟩,⟨Z2666,Z5863,Z2666,Z2666⟩⟩,⟨⟨Z453,Z3764,Z7303,Z453⟩,⟨(R u84 Z1221 84),Z4900,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5483,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2848,Z6168,Z2848,Z2848⟩⟩,⟨⟨Z585,Z4107,Z7850,Z585⟩,⟨(R Z1497 u94 94),Z5043,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2308,Z5719,Z2308,Z2308⟩,⟨(R u57 Z3030 57),Z6452,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z773,Z4655,Z773,Z773⟩,⟨Z1756,Z5282,Z1756,Z1756⟩,⟨Z2503,Z5797,Z2503,Z2503⟩,⟨Z3320,Z6790,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z267,Z3606,Z7104,Z267⟩,⟨Z1044,Z4851,Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z5403,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u100 Z2700 100),Z5984,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z483,Z3821,Z7483,Z483⟩,⟨(R u121 Z1279 121),Z4937,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5500,Z2210,Z2210⟩,⟨Z2884,Z6236,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z626 79),Z4259,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5198,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2347,Z5741,Z2347,Z2347⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z825 1),Z4723,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1845 100),Z5300,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2544 121),Z5815,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z6912,(R u1 Z16 1)⟩,⟨Z899,Z4776,Z899,Z899⟩,⟨(R u100 Z1865 100),Z5324,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2612 u118 118),Z5835,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z3689,Z7171,(R u7 Z335 7)⟩,⟨(R u54 Z1095 54),Z4872,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u100 Z2067 100),Z5428,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2757,Z6056,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z526 79),Z3881,Z7639,(R u79 Z526 79)⟩,⟨Z1379,Z4976,Z1379,Z1379⟩,⟨Z2252,Z5561,Z2252,Z2252⟩,⟨(R u57 Z2947 57),Z6320,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4363,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5221,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u15 15),Z5765,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z6969,(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4796,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z5373,Z1902,Z1902⟩,⟨Z2646,Z5851,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z418 65),Z3735,Z7272,(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z4888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z5469,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6122,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u28 Z558 28),Z4027,Z7812,(R u28 Z558 28)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5030,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2279 100),Z5580,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z2963 121),Z6396,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4587,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1740 100),Z5267,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2463,Z5783,Z2463,Z2463⟩,⟨(R u126 Z3292 126),Z6735,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3566,Z7036,(R Z162 u20 20)⟩,⟨(R u84 Z1015 84),Z4816,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1946 u46 46),Z5390,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2677,Z5867,Z2677,Z2677⟩⟩,⟨⟨Z467,Z3789,Z7339,Z467⟩,⟨(R u57 Z1239 57),Z4921,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5487,Z2177,Z2177⟩,⟨Z2853,Z6184,Z2853,Z2853⟩⟩,⟨⟨(R Z596 u92 92),Z4195,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1566,Z5047,Z1566,Z1566⟩,⟨(R (R Z2319 u46 46) u61 61),Z5724,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z785 79),Z4675,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨Z2507,Z5802,Z2507,Z2507⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z290,Z3611,Z7116,Z290⟩,⟨Z1054,Z4855,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5407,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2704 100),Z6008,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z487,Z3833,Z7510,Z487⟩,⟨(R u28 Z1290 28),Z4946,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2220,Z5504,Z2220,Z2220⟩,⟨(R u54 Z2891 54),Z6252,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z632,Z4283,Z632,Z632⟩,⟨(R u79 Z1598 79),Z5202,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u126 Z2384 126),Z5745,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3105,Z6584,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z847 65),Z4736,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),Z5304,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2551 121),Z5819,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z6923,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4781,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1869 100),Z5334,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2619,Z5839,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3707,Z7198,(R u7 Z339 7)⟩,⟨Z1114,Z4876,Z1114,Z1114⟩,⟨(R (R Z2080 u72 72) u103 103),Z5456,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2767 u118 118),Z6076,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u79 Z538 79),Z3885,Z7682,(R u79 Z538 79)⟩,⟨Z1387,Z5011,Z1387,Z1387⟩,⟨Z2261,Z5565,Z2261,Z2261⟩,⟨(R u121 Z2951 121),Z6336,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z683,Z4399,Z683,Z683⟩,⟨(R u65 Z1701 65),Z5231,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u79 Z2431 79),Z5770,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6692,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z6978,(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z4802,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5377,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2657,Z5855,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z427 65),Z3741,Z7287,(R u65 Z427 65)⟩,⟨Z1182,Z4892,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2829,Z6140,Z2829,Z2829⟩⟩,⟨⟨Z564,Z4043,Z7830,Z564⟩,⟨(R (R Z1470 u30 30) u61 61),Z5035,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2283 100),Z5708,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4615,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1746,Z5273,Z1746,Z1746⟩,⟨(R (R Z2478 u46 46) u64 64),Z5787,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u126 Z3302 126),Z6749,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3583,Z7051,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4820,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1955,Z5395,Z1955,Z1955⟩,⟨(R (R Z2692 u20 20) u36 36),Z5871,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z473,Z3799,Z7392,Z473⟩,⟨(R u57 Z1250 57),Z4927,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2186,Z5492,Z2186,Z2186⟩,⟨(R Z2873 u87 87),Z6204,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z605,Z4221,Z605,Z605⟩,⟨(R (R Z1577 u15 15) u32 32),Z5051,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2326,Z5731,Z2326,Z2326⟩,⟨(R u121 Z3048 121),Z6488,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u96 Z796 96),Z4685,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1789 u36 36),Z5290,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2518 57),Z5806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3331,Z6858,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3633,Z7146,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),Z4860,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z5411,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6020,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z491,Z3840,Z7562,Z491⟩,⟨Z1322,Z4950,Z1322,Z1322⟩,⟨Z2236,Z5508,Z2236,Z2236⟩,⟨Z2914,Z6272,Z2914,Z2914⟩⟩,⟨⟨(R u79 Z641 79),Z4301,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1652 96),Z5206,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2391 126),Z5749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3121 u92 92),Z6600,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z854 65),Z4745,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1853 100),Z5309,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2563,Z5823,Z2563,Z2563⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z6898,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z4750,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1858 100),Z5317,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2584 u58 58),Z5828,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3647,Z7158,(R u7 Z302 7)⟩,⟨Z1076,Z4865,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z6036,Z2719,Z2719⟩⟩,⟨⟨(R Z515 u15 15),Z3861,Z7602,(R Z515 u15 15)⟩,⟨Z1341,Z4959,Z1341,Z1341⟩,⟨Z2241,Z5539,Z2241,Z2241⟩,⟨(R Z2926 u118 118),Z6288,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z654,Z4331,Z654,Z654⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5213,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2402,Z5757,Z2402,Z2402⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6644,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3469,Z6931,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z909,Z4789,Z909,Z909⟩,⟨Z1879,Z5366,Z1879,Z1879⟩,⟨Z2632,Z5844,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3715,Z7232,(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4881,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),Z5461,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6092,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u28 Z549 28),Z3993,Z7727,(R u28 Z549 28)⟩,⟨(R Z1392 u92 92),Z5018,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2272,Z5573,Z2272,Z2272⟩,⟨(R u121 Z2956 121),Z6352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z696,Z4539,Z696,Z696⟩,⟨Z1720,Z5260,Z1720,Z1720⟩,⟨(R u79 Z2440 79),Z5776,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3256,Z6715,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7016,(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z4807,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,Z5382,Z1924,Z1924⟩,⟨Z2663,Z5860,Z2663,Z2663⟩⟩,⟨⟨Z447,Z3760,Z7294,Z447⟩,⟨(R (R Z1207 u20 20) u32 32),Z4897,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5480,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2840,Z6154,Z2840,Z2840⟩⟩,⟨⟨Z576,Z4067,Z7844,Z576⟩,⟨Z1487,Z5040,Z1487,Z1487⟩,⟨(R u100 Z2288 100),Z5714,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u57 Z3021 57),Z6440,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4639,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1753 100),Z5279,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2500,Z5794,Z2500,Z2500⟩,⟨Z3317,Z6776,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3593,Z7091,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,Z4825,Z1027,Z1027⟩,⟨Z1965,Z5400,Z1965,Z1965⟩,⟨Z2697,Z5972,Z2697,Z2697⟩⟩,⟨⟨Z480,Z3808,Z7465,Z480⟩,⟨(R u121 Z1274 121),Z4933,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z5497,Z2196,Z2196⟩,⟨Z2878,Z6224,Z2878,Z2878⟩⟩,⟨⟨(R Z621 u15 15),Z4247,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1583 96),Z5193,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2344,Z5738,Z2344,Z2344⟩,⟨(R u121 Z3059 121),Z6516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),Z5297,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2538 121),Z5812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3352,Z6879,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,Z6906,(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z4773,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1862 100),Z5321,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2608 u118 118),Z5832,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3663,Z7168,(R u7 Z310 7)⟩,⟨Z1082,Z4869,Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z5424,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u54 Z2726 54),Z6048,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z522,Z3868,Z7628,Z522⟩,⟨(R u28 Z1349 28),Z4963,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2246,Z5552,Z2246,Z2246⟩,⟨(R u57 Z2939 57),Z6304,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4351,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5218,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z5762,Z2415,Z2415⟩,⟨(R u126 Z3202 126),Z6660,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z6959,(R u1 Z38 1)⟩,⟨Z935,Z4793,Z935,Z935⟩,⟨Z1894,Z5370,Z1894,Z1894⟩,⟨Z2639,Z5848,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3722,Z7262,(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z4885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5465,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6112,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4015,Z7794,(R u28 Z554 28)⟩,⟨(R u28 Z1404 28),Z5025,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),Z5577,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2960 121),Z6376,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4575,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1735 u36 36),Z5264,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,Z5780,Z2454,Z2454⟩,⟨Z3261,Z6726,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3551,Z7025,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z4811,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,Z5387,Z1931,Z1931⟩,⟨Z2667,Z5864,Z2667,Z2667⟩⟩,⟨⟨Z456,Z3769,Z7304,Z456⟩,⟨(R u96 Z1223 96),Z4901,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2166,Z5484,Z2166,Z2166⟩,⟨Z2850,Z6172,Z2850,Z2850⟩⟩,⟨⟨Z590,Z4115,Z7852,Z590⟩,⟨(R Z1498 u94 94),Z5044,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2310,Z5721,Z2310,Z2310⟩,⟨(R u57 Z3031 57),Z6460,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4659,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1757,Z5283,Z1757,Z1757⟩,⟨Z2504,Z5798,Z2504,Z2504⟩,⟨Z3321,Z6791,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z268,Z3608,Z7105,Z268⟩,⟨Z1046,Z4852,Z1046,Z1046⟩,⟨(R Z1974 u118 118),Z5404,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u84 Z2701 84),Z5988,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z484,Z3823,Z7484,Z484⟩,⟨(R u121 Z1280 121),Z4941,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨Z2885,Z6240,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z628 79),Z4271,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u79 Z1591 79),Z5199,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2377 126),Z5742,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u28 Z3080 28),Z6572,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z840 65),Z4727,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),Z5301,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2547 121),Z5816,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z6917,(R u1 Z17 1)⟩,⟨(R u84 Z901 84),Z4777,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1866 100),Z5325,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2613,Z5836,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3690,Z7172,(R u7 Z336 7)⟩,⟨Z1103,Z4873,Z1103,Z1103⟩,⟨(R u100 Z2068 100),Z5429,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2761,Z6060,Z2761,Z2761⟩⟩,⟨⟨Z529,Z3882,Z7641,Z529⟩,⟨Z1381,Z4978,Z1381,Z1381⟩,⟨Z2254,Z5562,Z2254,Z2254⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6324,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z679,Z4367,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5227,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u15 15),Z5766,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3231,Z6680,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z6970,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z4797,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1903,Z5374,Z1903,Z1903⟩,⟨Z2649,Z5852,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),Z3737,Z7275,(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z4889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z5470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2825,Z6124,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z560 28),Z4031,Z7823,(R u28 Z560 28)⟩,⟨Z1447,Z5031,Z1447,Z1447⟩,⟨Z2280,Z5581,Z2280,Z2280⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4595,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1741 100),Z5268,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2472,Z5784,Z2472,Z2472⟩,⟨(R u126 Z3293 126),Z6741,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3569,Z7038,(R Z163 u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4817,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1951,Z5391,Z1951,Z1951⟩,⟨(R (R Z2689 u20 20) u36 36),Z5868,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z469,Z3793,Z7350,Z469⟩,⟨(R u57 Z1242 57),Z4922,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5488,Z2180,Z2180⟩,⟨Z2856,Z6188,Z2856,Z2856⟩⟩,⟨⟨(R Z597 u92 92),Z4199,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1568,Z5048,Z1568,Z1568⟩,⟨(R (R Z2320 u46 46) u61 61),Z5725,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z3045 121),Z6476,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4679,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1779,Z5287,Z1779,Z1779⟩,⟨(R u57 Z2509 57),Z5803,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z291,Z3613,Z7126,Z291⟩,⟨Z1056,Z4856,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5408,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2705 84),Z6012,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z488,Z3835,Z7518,Z488⟩,⟨(R u28 Z1291 28),Z4947,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2226,Z5505,Z2226,Z2226⟩,⟨Z2897,Z6260,Z2897,Z2897⟩⟩,⟨⟨Z635,Z4291,Z635,Z635⟩,⟨(R u96 Z1640 96),Z5203,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2386 126),Z5746,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3118,Z6588,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z849 65),Z4742,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1850 100),Z5305,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2556,Z5820,Z2556,Z2556⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z6924,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4782,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1870 100),Z5336,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2620,Z5840,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3708,Z7199,(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z4877,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R Z2769 u118 118),Z6078,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R Z543 u67 67),Z3975,Z7683,(R Z543 u67 67)⟩,⟨(R Z1388 u92 92),Z5013,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2267 u36 36),Z5568,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z2952 121),Z6338,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z685,Z4403,Z685,Z685⟩,⟨(R u65 Z1703 65),Z5232,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2433,Z5771,Z2433,Z2433⟩,⟨(R Z3237 u61 61),Z6700,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,Z6980,(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z4803,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5378,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2658,Z5856,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),Z3754,Z7288,(R u65 Z428 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4893,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2131,Z5475,Z2131,Z2131⟩,⟨Z2830,Z6144,Z2830,Z2830⟩⟩,⟨⟨(R u28 Z565 28),Z4053,Z7831,(R u28 Z565 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5036,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2284,Z5709,Z2284,Z2284⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6420,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4623,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1749 100),Z5274,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5788,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6757,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3585,Z7077,(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4821,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1957,Z5396,Z1957,Z1957⟩,⟨Z2693,Z5872,Z2693,Z2693⟩⟩,⟨⟨Z476,Z3800,Z7393,Z476⟩,⟨(R u121 Z1265 121),Z4928,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z5493,Z2187,Z2187⟩,⟨(R (R Z2874 u87 87) u103 103),Z6208,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z606,Z4223,Z606,Z606⟩,⟨(R (R Z1578 u15 15) u32 32),Z5052,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2330,Z5732,Z2330,Z2330⟩,⟨(R u121 Z3055 121),Z6492,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z797,Z4687,Z797,Z797⟩,⟨(R Z1790 u36 36),Z5292,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2521 57),Z5808,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3333,Z6867,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3635,Z7147,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1072 u69 69) u87 87),Z4861,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),Z5412,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u100 Z2709 100),Z6024,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z492,Z3854,Z7564,Z492⟩,⟨(R (R Z1336 u92 92) u94 94),Z4951,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z5534,Z2237,Z2237⟩,⟨Z2921,Z6276,Z2921,Z2921⟩⟩,⟨⟨Z644,Z4303,Z644,Z644⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5207,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),Z5750,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3123 u92 92),Z6620,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z856 65),Z4746,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1854 100),Z5310,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u54 Z2566 54),Z5824,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z6899,(R u1 Z6 1)⟩,⟨(R Z888 u20 20),Z4768,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1859 100),Z5318,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2590,Z5829,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z305 7),Z3649,Z7163,(R u7 Z305 7)⟩,⟨Z1077,Z4866,Z1077,Z1077⟩,⟨Z2030,Z5420,Z2030,Z2030⟩,⟨(R u54 Z2720 54),Z6040,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R Z518 u15 15),Z3862,Z7615,(R Z518 u15 15)⟩,⟨(R u28 Z1342 28),Z4960,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2242,Z5541,Z2242,Z2242⟩,⟨(R Z2927 u118 118),Z6292,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z657,Z4339,Z657,Z657⟩,⟨Z1659,Z5214,Z1659,Z1659⟩,⟨Z2404,Z5758,Z2404,Z2404⟩,⟨(R u126 Z3195 126),Z6648,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z6942,Z35⟩,⟨Z910,Z4790,Z910,Z910⟩,⟨Z1885,Z5367,Z1885,Z1885⟩,⟨Z2634,Z5845,Z2634,Z2634⟩⟩,⟨⟨Z387,Z3716,Z7243,Z387⟩,⟨(R u7 Z1132 7),Z4882,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6100,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z551,Z3995,Z7728,Z551⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨(R u100 Z2273 100),Z5574,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2957 121),Z6356,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4547,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨(R u79 Z2443 79),Z5777,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3258,Z6716,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z87,Z3547,Z7020,Z87⟩,⟨(R u84 Z1002 84),Z4808,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z5383,Z1925,Z1925⟩,⟨Z2664,Z5861,Z2664,Z2664⟩⟩,⟨⟨Z450,Z3762,Z7296,Z450⟩,⟨(R (R Z1208 u20 20) u32 32),Z4898,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5481,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2842,Z6158,Z2842,Z2842⟩⟩,⟨⟨Z579,Z4083,Z7846,Z579⟩,⟨(R Z1495 u94 94),Z5041,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2291,Z5715,Z2291,Z2291⟩,⟨(R u57 Z3022 57),Z6444,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,Z4643,Z758,Z758⟩,⟨(R u100 Z1754 100),Z5280,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2501,Z5795,Z2501,Z2501⟩,⟨Z3318,Z6777,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3595,Z7093,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z4849,Z1032,Z1032⟩,⟨Z1968,Z5401,Z1968,Z1968⟩,⟨(R u100 Z2698 100),Z5976,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z481,Z3809,Z7475,Z481⟩,⟨(R u121 Z1276 121),Z4934,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z5498,Z2198,Z2198⟩,⟨(R u54 Z2879 54),Z6228,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R Z623 u15 15),Z4251,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5194,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2345,Z5739,Z2345,Z2345⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5298,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z5813,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3353,Z6881,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3439,Z6909,(R u1 Z14 1)⟩,⟨Z895,Z4774,Z895,Z895⟩,⟨(R u100 Z1863 100),Z5322,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2610,Z5833,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z316 7),Z3666,Z7169,(R u7 Z316 7)⟩,⟨(R u54 Z1083 54),Z4870,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2053 u36 36),Z5426,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2735,Z6052,Z2735,Z2735⟩⟩,⟨⟨Z523,Z3875,Z7630,Z523⟩,⟨Z1355,Z4964,Z1355,Z1355⟩,⟨Z2248,Z5558,Z2248,Z2248⟩,⟨(R u57 Z2940 57),Z6308,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4355,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5219,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u15 15),Z5763,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u126 Z3205 126),Z6664,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z6964,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4794,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z5371,Z1895,Z1895⟩,⟨Z2644,Z5849,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z402 1),Z3732,Z7266,(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),Z4886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5466,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6116,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z555,Z4019,Z7804,Z555⟩,⟨(R u28 Z1410 28),Z5026,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2277 100),Z5578,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z2961 121),Z6380,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4579,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1738 u36 36),Z5265,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2459,Z5781,Z2459,Z2459⟩,⟨Z3263,Z6731,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3563,Z7031,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1009 84),Z4812,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1936 54),Z5388,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2668,Z5865,Z2668,Z2668⟩⟩,⟨⟨Z459,Z3776,Z7305,Z459⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4902,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2171,Z5485,Z2171,Z2171⟩,⟨Z2851,Z6176,Z2851,Z2851⟩⟩,⟨⟨(R Z593 u92 92),Z4119,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1553,Z5045,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z5722,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3032 57),Z6464,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4667,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1758,Z5284,Z1758,Z1758⟩,⟨Z2505,Z5799,Z2505,Z2505⟩,⟨Z3322,Z6811,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z269,Z3609,Z7112,Z269⟩,⟨Z1047,Z4853,Z1047,Z1047⟩,⟨(R Z1975 u118 118),Z5405,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z5996,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z485,Z3824,Z7485,Z485⟩,⟨Z1282,Z4944,Z1282,Z1282⟩,⟨Z2213,Z5502,Z2213,Z2213⟩,⟨Z2888,Z6244,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z629 79),Z4275,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1592,Z5200,Z1592,Z1592⟩,⟨(R u126 Z2380 126),Z5743,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u28 Z3091 28),Z6576,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z843 65),Z4731,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1847 100),Z5302,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2548 121),Z5817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z6919,(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z4778,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1867 100),Z5326,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2614,Z5837,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z337 7),Z3691,Z7184,(R u7 Z337 7)⟩,⟨Z1105,Z4874,Z1105,Z1105⟩,⟨Z2070,Z5430,Z2070,Z2070⟩,⟨Z2764,Z6068,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z532 79),Z3883,Z7661,(R u79 Z532 79)⟩,⟨Z1384,Z5006,Z1384,Z1384⟩,⟨Z2255,Z5563,Z2255,Z2255⟩,⟨(R u121 Z2949 121),Z6328,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z680,Z4379,Z680,Z680⟩,⟨(R u65 Z1698 65),Z5228,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,Z5768,Z2428,Z2428⟩,⟨(R (R Z3232 u61 61) u64 64),Z6684,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z6975,(R u65 Z62 65)⟩,⟨Z943,Z4798,Z943,Z943⟩,⟨Z1905,Z5375,Z1905,Z1905⟩,⟨Z2651,Z5853,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z422 65),Z3738,Z7278,(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z4890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2826,Z6128,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z562 28),Z4037,Z7827,(R u28 Z562 28)⟩,⟨Z1461,Z5032,Z1461,Z1461⟩,⟨Z2281,Z5583,Z2281,Z2281⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4603,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1743,Z5270,Z1743,Z1743⟩,⟨(R (R Z2475 u46 46) u64 64),Z5785,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z6744,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3570,Z7040,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4818,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1952,Z5393,Z1952,Z1952⟩,⟨(R (R Z2690 u20 20) u36 36),Z5869,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z470,Z3794,Z7373,Z470⟩,⟨(R u57 Z1245 57),Z4923,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2183,Z5490,Z2183,Z2183⟩,⟨Z2862,Z6192,Z2862,Z2862⟩⟩,⟨⟨(R Z598 u92 92),Z4211,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1571,Z5049,Z1571,Z1571⟩,⟨(R Z2321 u61 61),Z5728,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3046 121),Z6480,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4681,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1787 u36 36),Z5288,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2512 57),Z5804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3326,Z6836,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z292,Z3620,Z7141,Z292⟩,⟨Z1058,Z4857,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5409,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2706 100),Z6016,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z489,Z3837,Z7520,Z489⟩,⟨(R u28 Z1302 28),Z4948,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2230,Z5506,Z2230,Z2230⟩,⟨Z2910,Z6264,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z637 79),Z4295,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1641 96),Z5204,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2388 126),Z5747,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3119 u92 92),Z6592,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z851 65),Z4743,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),Z5307,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3455,Z6926,(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4783,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5337,Z1871,Z1871⟩,⟨Z2623,Z5841,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z3710,Z7223,(R u7 Z341 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4878,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z5458,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2770 u118 118),Z6080,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z546,Z3985,Z7713,Z546⟩,⟨(R Z1389 u92 92),Z5015,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z5570,Z2269,Z2269⟩,⟨(R u121 Z2953 121),Z6340,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z689,Z4407,Z689,Z689⟩,⟨(R u65 Z1704 65),Z5233,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u79 Z2434 79),Z5772,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3245,Z6708,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z6988,(R u65 Z68 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z4804,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5379,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2660,Z5857,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z430 65),Z3756,Z7289,(R u65 Z430 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4894,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2136,Z5476,Z2136,Z2136⟩,⟨Z2833,Z6146,Z2833,Z2833⟩⟩,⟨⟨(R u28 Z566 28),Z4055,Z7837,(R u28 Z566 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5037,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2285 100),Z5711,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3018,Z6424,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4631,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u100 Z1750 100),Z5275,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2487,Z5790,Z2487,Z2487⟩,⟨(R u126 Z3304 126),Z6760,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3586,Z7078,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4822,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1959,Z5397,Z1959,Z1959⟩,⟨Z2694,Z5956,Z2694,Z2694⟩⟩,⟨⟨Z477,Z3803,Z7395,Z477⟩,⟨(R u121 Z1268 121),Z4929,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z5494,Z2188,Z2188⟩,⟨(R (R Z2875 u87 87) u103 103),Z6212,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨Z609,Z4227,Z609,Z609⟩,⟨(R Z1579 u15 15),Z5053,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2336,Z5734,Z2336,Z2336⟩,⟨(R u121 Z3056 121),Z6500,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u96 Z800 96),Z4695,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1791,Z5294,Z1791,Z1791⟩,⟨(R u57 Z2522 57),Z5809,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3337,Z6868,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3642,Z7150,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1073 u69 69) u87 87),Z4862,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z5413,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u84 Z2710 84),Z6028,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z493,Z3858,Z7566,Z493⟩,⟨(R (R Z1337 u92 92) u94 94),Z4955,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z5536,Z2238,Z2238⟩,⟨Z2923,Z6280,Z2923,Z2923⟩⟩,⟨⟨(R Z650 u69 69),Z4307,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5208,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z5751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6628,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z859,Z4747,Z859,Z859⟩,⟨(R u100 Z1855 100),Z5311,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u54 Z2572 54),Z5825,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z6900,(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z4769,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1860 100),Z5319,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2602,Z5830,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),Z3651,Z7164,(R u7 Z306 7)⟩,⟨Z1079,Z4867,Z1079,Z1079⟩,⟨Z2044,Z5422,Z2044,Z2044⟩,⟨(R u54 Z2722 54),Z6042,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R Z519 u15 15),Z3863,Z7623,(R Z519 u15 15)⟩,⟨(R u28 Z1346 28),Z4961,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z5549,Z2243,Z2243⟩,⟨(R Z2928 u118 118),Z6296,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z663,Z4343,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5215,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z5759,Z2407,Z2407⟩,⟨(R u126 Z3198 126),Z6652,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,Z6955,(R u1 Z36 1)⟩,⟨Z915,Z4791,Z915,Z915⟩,⟨Z1888,Z5368,Z1888,Z1888⟩,⟨Z2635,Z5846,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),Z3718,Z7246,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z5463,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6104,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4007,Z7730,(R u28 Z552 28)⟩,⟨(R u28 Z1397 28),Z5020,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2274,Z5575,Z2274,Z2274⟩,⟨(R u121 Z2958 121),Z6360,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4563,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,Z5262,Z1732,Z1732⟩,⟨(R u79 Z2446 79),Z5778,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3259,Z6723,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3548,Z7021,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),Z4809,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1927 54),Z5384,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2665,Z5862,Z2665,Z2665⟩⟩,⟨⟨Z452,Z3763,Z7301,Z452⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4899,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5482,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2843,Z6160,Z2843,Z2843⟩⟩,⟨⟨Z583,Z4103,Z7849,Z583⟩,⟨(R Z1496 u94 94),Z5042,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2295,Z5716,Z2295,Z2295⟩,⟨(R u57 Z3029 57),Z6448,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z771,Z4647,Z771,Z771⟩,⟨Z1755,Z5281,Z1755,Z1755⟩,⟨Z2502,Z5796,Z2502,Z2502⟩,⟨Z3319,Z6789,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z247,Z3596,Z7103,Z247⟩,⟨Z1038,Z4850,Z1038,Z1038⟩,⟨(R Z1971 u118 118),Z5402,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u84 Z2699 84),Z5980,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z482,Z3818,Z7476,Z482⟩,⟨(R u121 Z1277 121),Z4935,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5499,Z2207,Z2207⟩,⟨(R u54 Z2881 54),Z6232,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R Z625 u15 15),Z4255,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u96 Z1586 96),Z5197,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2346,Z5740,Z2346,Z2346⟩,⟨Z3069,Z6528,Z3069,Z3069⟩⟩,⟨⟨(R u1 Z823 1),Z4719,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5299,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2542 121),Z5814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3355,Z6883,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z6911,(R u1 Z15 1)⟩,⟨Z897,Z4775,Z897,Z897⟩,⟨(R u100 Z1864 100),Z5323,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2611 u118 118),Z5834,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3675,Z7170,(R (R u7 Z317 7) u15 15)⟩,⟨Z1088,Z4871,Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z5427,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2745 u61 61),Z6054,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u79 Z525 79),Z3880,Z7631,(R u79 Z525 79)⟩,⟨Z1358,Z4968,Z1358,Z1358⟩,⟨Z2249,Z5559,Z2249,Z2249⟩,⟨(R u57 Z2945 57),Z6316,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4359,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u15 15),Z5764,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),Z6668,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z6965,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4795,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5372,Z1897,Z1897⟩,⟨Z2645,Z5850,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z415 65),Z3733,Z7267,(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z4887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5467,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6120,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4023,Z7809,(R u28 Z556 28)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5027,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2278,Z5579,Z2278,Z2278⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4583,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1739 100),Z5266,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2461,Z5782,Z2461,Z2461⟩,⟨(R u126 Z3291 126),Z6733,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7032,Z141⟩,⟨(R u84 Z1012 84),Z4815,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1937,Z5389,Z1937,Z1937⟩,⟨Z2671,Z5866,Z2671,Z2671⟩⟩,⟨⟨Z460,Z3787,Z7337,Z460⟩,⟨Z1235,Z4903,Z1235,Z1235⟩,⟨Z2175,Z5486,Z2175,Z2175⟩,⟨Z2852,Z6180,Z2852,Z2852⟩⟩,⟨⟨(R Z595 u92 92),Z4191,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1564,Z5046,Z1564,Z1564⟩,⟨(R (R Z2318 u46 46) u61 61),Z5723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3033 57),Z6468,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4671,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1763,Z5285,Z1763,Z1763⟩,⟨Z2506,Z5800,Z2506,Z2506⟩,⟨Z3323,Z6816,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z270,Z3610,Z7114,Z270⟩,⟨Z1049,Z4854,Z1049,Z1049⟩,⟨(R Z1976 u118 118),Z5406,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2703,Z6004,Z2703,Z2703⟩⟩,⟨⟨Z486,Z3830,Z7508,Z486⟩,⟨Z1288,Z4945,Z1288,Z1288⟩,⟨Z2214,Z5503,Z2214,Z2214⟩,⟨(R u54 Z2890 54),Z6248,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z631,Z4279,Z631,Z631⟩,⟨(R u79 Z1595 79),Z5201,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u126 Z2382 126),Z5744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6580,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4734,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),Z5303,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2550 121),Z5818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z6920,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4780,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1868 100),Z5333,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2616,Z5838,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z338 7),Z3696,Z7191,(R u7 Z338 7)⟩,⟨Z1108,Z4875,Z1108,Z1108⟩,⟨(R u100 Z2073 100),Z5454,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2766 u118 118),Z6072,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z535,Z3884,Z7663,Z535⟩,⟨Z1386,Z5009,Z1386,Z1386⟩,⟨Z2258,Z5564,Z2258,Z2258⟩,⟨(R u121 Z2950 121),Z6332,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z682,Z4383,Z682,Z682⟩,⟨(R u65 Z1700 65),Z5229,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2430,Z5769,Z2430,Z2430⟩,⟨(R (R Z3233 u61 61) u64 64),Z6688,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z6976,(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4799,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1914,Z5376,Z1914,Z1914⟩,⟨Z2656,Z5854,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z424 65),Z3739,Z7280,(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z4891,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z5473,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2827,Z6136,Z2827,Z2827⟩⟩,⟨⟨(R u28 Z563 28),Z4039,Z7828,(R u28 Z563 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5033,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2282 100),Z5584,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4607,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1744,Z5271,Z1744,Z1744⟩,⟨(R (R Z2477 u46 46) u64 64),Z5786,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u126 Z3301 126),Z6748,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3581,Z7049,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1019 84),Z4819,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,Z5394,Z1954,Z1954⟩,⟨(R (R Z2691 u20 20) u36 36),Z5870,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z472,Z3795,Z7379,Z472⟩,⟨(R u57 Z1248 57),Z4926,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z5491,Z2185,Z2185⟩,⟨(R Z2872 u103 103),Z6200,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z599,Z4215,Z599,Z599⟩,⟨(R (R Z1574 u15 15) u32 32),Z5050,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2323,Z5730,Z2323,Z2323⟩,⟨(R u121 Z3047 121),Z6484,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4683,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1788 u36 36),Z5289,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2516 57),Z5805,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z293,Z3632,Z7145,Z293⟩,⟨Z1067,Z4859,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5410,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u84 Z2707 84),Z6018,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z490,Z3839,Z7561,Z490⟩,⟨(R (R Z1313 u30 30) u58 58),Z4949,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2232,Z5507,Z2232,Z2232⟩,⟨Z2911,Z6268,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z638 79),Z4299,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1642 96),Z5205,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2390 126),Z5748,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3120 u92 92),Z6596,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z853 65),Z4744,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1852 100),Z5308,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u54 Z2561 54),Z5822,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,Z6929,(R u65 Z32 65)⟩,⟨Z907,Z4784,Z907,Z907⟩,⟨Z1873,Z5338,Z1873,Z1873⟩,⟨Z2625,Z5842,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z342 7),Z3712,Z7224,(R u7 Z342 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4879,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5459,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6084,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z547,Z3987,Z7714,Z547⟩,⟨(R Z1390 u92 92),Z5016,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2270 100),Z5571,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2954 121),Z6344,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z691,Z4415,Z691,Z691⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨(R u79 Z2437 79),Z5774,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3254,Z6712,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,Z6990,(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4805,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1922 u69 69),Z5380,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2661,Z5858,Z2661,Z2661⟩⟩,⟨⟨Z436,Z3758,Z7290,Z436⟩,⟨(R Z1205 u20 20),Z4895,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z5478,Z2145,Z2145⟩,⟨Z2836,Z6148,Z2836,Z2836⟩⟩,⟨⟨Z568,Z4059,Z7838,Z568⟩,⟨(R Z1473 u61 61),Z5038,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u100 Z2286 100),Z5712,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u57 Z3019 57),Z6428,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4633,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u100 Z1751 100),Z5277,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2495,Z5792,Z2495,Z2495⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6761,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3589,Z7079,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4823,Z1023,Z1023⟩,⟨Z1961,Z5398,Z1961,Z1961⟩,⟨(R u100 Z2695 100),Z5964,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z478,Z3805,Z7463,Z478⟩,⟨(R u121 Z1270 121),Z4930,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨(R (R Z2876 u87 87) u103 103),Z6216,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z618,Z4231,Z618,Z618⟩,⟨(R u96 Z1580 96),Z5054,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2339,Z5735,Z2339,Z2339⟩,⟨(R u121 Z3057 121),Z6508,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4699,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1793 100),Z5295,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2530,Z5810,Z2530,Z2530⟩,⟨Z3341,Z6869,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3644,Z7153,(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1074 u69 69),Z4863,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z5414,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6030,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z503,Z3859,Z7584,Z503⟩,⟨(R Z1339 u94 94),Z4956,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z5537,Z2239,Z2239⟩,⟨Z2924,Z6282,Z2924,Z2924⟩⟩,⟨⟨Z652,Z4311,Z652,Z652⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5211,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2396,Z5754,Z2396,Z2396⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6632,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z864,Z4748,Z864,Z864⟩,⟨(R u100 Z1856 100),Z5312,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2576,Z5826,Z2576,Z2576⟩,⟨Z3390,Z6896,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41165 ok41165)
