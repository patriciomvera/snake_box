import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s40896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 936830091722391564) (lf 57349)) (node (lf 90673421238057828838834188) (lf 7822230218754297856024) (lf 792724797103882278) (lf 90673421238057828838834188)) (node (lf 119311441748167) (lf 8412724198492798189612) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913457) (lf 138000521404464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 3539325) (lf 6979928076) (lf 29139004497941)) (node (lf 434201) (lf 7822176177757792567324) (lf 96764003172400) (lf 434201)) (node (lf 6510321755) (lf 9371999930721760002100) (lf 6510321755) (lf 6510321755)) (node (lf 2040055) (lf 1130494776672829472) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501148690) (lf 126455380754476) (lf 7969714098252183502870) (lf 10404369013426501148690)) (node (lf 6644392003) (lf 8634058096983858167836) (lf 6644392003) (lf 6644392003)) (node (lf 9445746397716005191840) (lf 9150566957436944203852) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249067257) (lf 1130517868967493702) (lf 17249067257) (lf 17249067257))) (node (node (lf 125356406571173) (lf 128657491050586) (lf 114354578604058) (lf 125356406571173)) (node (lf 5436465227) (lf 9371909852132142661672) (lf 5436465227) (lf 5436465227)) (node (lf 13282196226605860044840) (lf 9150593984532266614870) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162407) (lf 999873890375385096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 4966268940) (lf 2483200005)) (node (lf 4228243495) (lf 8043699234030272217112) (lf 936839987327483942) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919390896) (lf 137997836697608) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517438318590189256710) (lf 112160387203096) (lf 855765297221812244) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 8855211860285916020764) (lf 936853183077679166) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 8634031091878768312378) (lf 15101304989) (lf 15101304989)) (node (lf 140754200461528) (lf 1130500274633703462) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 120958896808084) (lf 136351522422836) (lf 882787995303313430) (lf 120958896808084)) (node (lf 12027736550504384708614) (lf 8855473069064303984668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 107598678076773038304280644) (lf 8855491109851092566092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3482023) (lf 1130534362850115672) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128487) (lf 136354877866086) (lf 972865486348173344) (lf 57727649128487)) (node (lf 101553901350691461298487312) (lf 9372026945722454507560) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 137454793089250) (lf 8412724223781565628506) (lf 137454793089250) (lf 137454793089250)) (node (lf 3211569) (lf 738665112659066888) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42333143932933) (lf 3539307) (lf 972867685371379724) (lf 42333143932933)) (node (lf 1466419) (lf 8486466127796380549144) (lf 104458571202602) (lf 1466419)) (node (lf 14564384981) (lf 8855355988668131672116) (lf 14564384981) (lf 14564384981)) (node (lf 2007267) (lf 16844931084) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 116558702215196) (lf 8191075026037589147668) (lf 2214797333)) (node (lf 4094074925) (lf 7896044218846057807900) (lf 972891874627551306) (lf 4094074925)) (node (lf 105785658228184424664121374) (lf 9150593969139103825978) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105595) (lf 7852343338) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 139650460008506) (lf 855771894291628058) (lf 6509830173)) (node (lf 972891882010476680) (lf 8855211866882985787432) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 65427989127239) (lf 8855419056655101018196) (lf 65427989127239) (lf 65427989127239)) (node (lf 3244303) (lf 74773770108936) (lf 3244303) (lf 3244303))) (node (node (lf 97318121824393) (lf 8264843990133075312664) (lf 999887084515311648) (lf 97318121824393)) (node (lf 1744981) (lf 8486340038001930223660) (lf 1744981) (lf 1744981)) (node (lf 15906726061) (lf 9371999951612480929882) (lf 15906726061) (lf 15906726061)) (node (lf 3375425) (lf 7674638242969750470664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2214731789) (lf 3252619) (lf 855780690384781324) (lf 2214731789)) (node (lf 1098977826827436180) (lf 8634103130781108699160) (lf 1071971067906097194) (lf 1098977826827436180)) (node (lf 136904298930329) (lf 9150548929844295155764) (lf 136904298930329) (lf 136904298930329)) (node (lf 958549) (lf 1130534358420930582) (lf 958549) (lf 958549))) (node (node (lf 119307817394313) (lf 119858042454056) (lf 855765300040679444) (lf 119307817394313)) (node (lf 11732696719070832476190) (lf 9150503880653881835548) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332287299617) (lf 7896161338824648720460) (lf 53332287299617) (lf 53332287299617)) (node (lf 69826975227967) (lf 1130525564072607792) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1351717) (lf 128657088397396) (lf 96760244813850) (lf 1351717)) (node (lf 59928820162635) (lf 9371783751342576058408) (lf 59928820162635) (lf 59928820162635)) (node (lf 1071983720075411622) (lf 9150621005030519259220) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244315) (lf 7305586267904576503816) (lf 3244315) (lf 3244315))) (node (node (lf 10994736881380318609451) (lf 8486258962213521129496) (lf 7010555471708161441828) (lf 10994736881380318609451)) (node (lf 9002984002601856041108) (lf 8486457131592242069548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324303) (lf 9150621013826612281444) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490125) (lf 74773770616840) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 882787994900283404) (lf 548871)) (node (lf 103365905588388) (lf 8633886957998994522136) (lf 1071947978161602598) (lf 103365905588388)) (node (lf 119311441649815) (lf 8486529189186280128556) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992432) (lf 137997836189704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 999917870841004044) (lf 83417800140907063963435012)) (node (lf 335897) (lf 8633832917002489233436) (lf 972874283515314224) (lf 335897)) (node (lf 6510321749) (lf 7822338323837052616762) (lf 6510321749) (lf 6510321749)) (node (lf 16577781975) (lf 1130512368859136032) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 139649520484396) (lf 738672809240461334) (lf 15944730714125)) (node (lf 55531042086981) (lf 8412724189696705167388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 8634085144969901506636) (lf 1859683) (lf 1859683)) (node (lf 17249018081) (lf 114357061681226) (lf 17249018081) (lf 17249018081))) (node (node (lf 10847144904496058220550) (lf 125359358771296) (lf 999913472794427418) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 8412724196293774934056) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084331) (lf 8855464093750886432854) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309863) (lf 6125039683181291503624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3359079) (lf 738678302235164684) (lf 319495)) (node (lf 7583703087) (lf 7896161310237346398232) (lf 1071947978161864742) (lf 7583703087)) (node (lf 48934106603545) (lf 8264979113515059462196) (lf 48934106603545) (lf 48934106603545)) (node (lf 974965) (lf 137997836943368) (lf 974965) (lf 974965))) (node (node (lf 14429659287) (lf 123155503644696) (lf 972858889278275604) (lf 14429659287)) (node (lf 1126004373065261234) (lf 7527082315773431414812) (lf 107759119450180) (lf 1126004373065261234)) (node (lf 8265136760400524181660) (lf 8043744288718243676218) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1007707) (lf 134701315080230) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 116560715481146) (lf 936831191234461718) (lf 4228128799)) (node (lf 15436792007) (lf 9371999917527620468764) (lf 15436792007) (lf 15436792007)) (node (lf 125909316706469) (lf 9372062994310682837068) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227913) (lf 666607512983797768) (lf 3227913) (lf 3227913))) (node (node (lf 3288670245) (lf 139653681234026) (lf 792721502327144480) (lf 3288670245)) (node (lf 16174948557) (lf 7822230229749414133804) (lf 16174948557) (lf 16174948557)) (node (lf 7315742821) (lf 9371954915616207143002) (lf 7315742821) (lf 7315742821)) (node (lf 3424565) (lf 7969741112153366380552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9887797112474236461060) (lf 3309935) (lf 891803990382395404) (lf 9887797112474236461060)) (node (lf 12550840499) (lf 9371909843336049639448) (lf 107757106135082) (lf 12550840499)) (node (lf 136904298930391) (lf 8043735278220454035508) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023651) (lf 138004682096652) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233353) (lf 125354795368476) (lf 738671707715567636) (lf 48930482233353)) (node (lf 12685107373) (lf 8486340029205837201436) (lf 118754235842634) (lf 12685107373)) (node (lf 140202833862875) (lf 9150611983537613340730) (lf 140202833862875) (lf 140202833862875)) (node (lf 2105581) (lf 138002668585002) (lf 2105581) (lf 2105581))) (node (node (lf 10805805208) (lf 123158993305676) (lf 999887084514967578) (lf 10805805208)) (node (lf 118761216049288) (lf 7527082322370501181480) (lf 118761216049288) (lf 118761216049288)) (node (lf 108203214782563847118798918) (lf 8486511196778003169364) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 6124985639985762959368) (lf 3178773) (lf 3178773))) (node (node (lf 792726454291169416) (lf 8855139800492854706200) (lf 972865487422292000) (lf 792726454291169416)) (node (lf 102762974726248130400632852) (lf 9371783753541599313964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676941) (lf 8855464099248444571744) (lf 15906676941) (lf 15906676941)) (node (lf 3227973) (lf 7231979435594699227144) (lf 3227973) (lf 3227973)))) (node (node (node (lf 3288473609) (lf 3449251) (lf 1071953475719790604) (lf 3288473609)) (node (lf 12819259543) (lf 8634112137980363456536) (lf 7305766433879904206896) (lf 12819259543)) (node (lf 51133398212635) (lf 8634058110177997701172) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007253) (lf 16844668954) (lf 2007253) (lf 2007253))) (node (node (lf 972865490711134344) (lf 128654135607336) (lf 936830091722833940) (lf 972865490711134344)) (node (lf 4228358177) (lf 8412670146501176623132) (lf 4228358177) (lf 4228358177)) (node (lf 12986944727638820388896) (lf 8486457149184428113996) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14093884496544902529086) (lf 1130511271360757822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 119861129461846) (lf 130849266024474) (lf 55528894341157)) (node (lf 59928820162629) (lf 9371864816135868874792) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454243941) (lf 9371999948313946046548) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391773) (lf 8191029983444245594120) (lf 3391773) (lf 3391773))) (node (node (lf 26941055131685) (lf 9371702677753190219800) (lf 792723701350400036) (lf 26941055131685)) (node (lf 52232775721031) (lf 9371900847131911159852) (lf 52232775721031) (lf 52232775721031)) (node (lf 110621361578709332299202606) (lf 9371999957110039068772) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3342673) (lf 8781650052977196253192) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 82470351585292) (lf 9518817198302440767492)) (node (lf 129754989961380) (lf 7527109335172172431384) (lf 7969786164642314584102) (lf 129754989961380)) (node (lf 118211661586583) (lf 9371972904725949218860) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107185) (lf 134699301552136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 12482723847) (lf 675621310784782356) (lf 117110136316053)) (node (lf 1405189057927249944) (lf 7527046286976412385308) (lf 891817184790626366) (lf 1405189057927249944)) (node (lf 6241820701) (lf 8855355991966666555450) (lf 6241820701) (lf 6241820701)) (node (lf 8121147497) (lf 1130525562998865952) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663781805736280084) (lf 116560312827956) (lf 82470351749142) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 9150593952646429409308) (lf 15369609413) (lf 15369609413)) (node (lf 7181459523) (lf 8486529206778466173004) (lf 7181459523) (lf 7181459523)) (node (lf 3195139) (lf 138003608223818) (lf 3195139) (lf 3195139))) (node (node (lf 15436415143) (lf 136354475212896) (lf 738678302637850656) (lf 15436415143)) (node (lf 7449731143) (lf 9150611973642008690728) (lf 7449731143) (lf 7449731143)) (node (lf 58830516477995) (lf 8855473100950141190230) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244331) (lf 7969714090555602108424) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 855771894291628044) (lf 9739988966106397196292)) (node (lf 7583703081) (lf 8486457120597125791768) (lf 855780690384781354) (lf 7583703081)) (node (lf 66526963769429) (lf 8855274923874838855732) (lf 66526963769429) (lf 66526963769429)) (node (lf 974899) (lf 87969184874508) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 131951596797976) (lf 6125039689778361270292) (lf 48929945346069)) (node (lf 1548349) (lf 8264952078723155656732) (lf 108858631077958) (lf 1548349)) (node (lf 69825498701915) (lf 8265123232001670463546) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 1130522264866586662) (lf 2056411) (lf 2056411))) (node (node (lf 6375596059) (lf 1008908577555300359) (lf 936831192845123606) (lf 6375596059)) (node (lf 14564335815) (lf 6641602578033813061672) (lf 14564335815) (lf 14564335815)) (node (lf 1099004218327990436) (lf 8486466160781729382484) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178765) (lf 738665108095467528) (lf 3178765) (lf 3178765))) (node (node (lf 7046766629) (lf 6198808653873847435288) (lf 8191210140623480274976) (lf 7046766629)) (node (lf 1728595) (lf 8855247897879028072492) (lf 1728595) (lf 1728595)) (node (lf 7584194637) (lf 9150612001129799385178) (lf 7584194637) (lf 7584194637)) (node (lf 3359035) (lf 792708304429465608) (lf 3359035) (lf 3359035)))) (node (node (node (lf 253969) (lf 3441009) (lf 96760244813836) (lf 253969)) (node (lf 3557187605) (lf 9150566928849641881624) (lf 108858631045162) (lf 3557187605)) (node (lf 136903762043033) (lf 8855392017465150701620) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 136349911810076) (lf 747678908983590932) (lf 84122774184073)) (node (lf 12684992669) (lf 9371783744745506291740) (lf 999917871512141912) (lf 12684992669)) (node (lf 1144037465621479638) (lf 9150620990736868098106) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2007261) (lf 138004682096682) (lf 2007261) (lf 2007261))) (node (node (lf 123156108116120) (lf 131955086458956) (lf 792723697592205338) (lf 123156108116120)) (node (lf 58829979607107) (lf 8264952085320225423400) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526599) (lf 9371954912317672259668) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162391) (lf 666607516607741960) (lf 3162391) (lf 3162391))) (node (node (lf 32438747504683) (lf 6641584554839210524696) (lf 7969741127546529169444) (lf 32438747504683)) (node (lf 119311307530437) (lf 8633995055385167888428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1957999) (lf 9150621011627589025888) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5436219409) (lf 3187075) (lf 1071961172301299724) (lf 5436219409)) (node (lf 16577454231) (lf 9371999915328597213208) (lf 855780693203468336) (lf 16577454231)) (node (lf 104576584825608357357961242) (lf 8486511179185817124916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 7852343322) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 98967589650476) (lf 8191327227616722354196) (lf 32437539397651)) (node (lf 499745) (lf 9150539909450900865052) (lf 499745) (lf 499745)) (node (lf 141302345490641) (lf 9371900864724097204300) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 138001460576318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 128657222615126) (lf 104458571202586) (lf 99517413531813)) (node (lf 100344827939107644646129676) (lf 8634031081983163662376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 8265123247394833252438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 738665108095582216) (lf 3178785) (lf 3178785))) (node (node (lf 24741897609229) (lf 7895981166252251250712) (lf 855774096133701668) (lf 24741897609229)) (node (lf 47834326425623) (lf 8486466138791496826924) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773485287) (lf 9371999958209550696550) (lf 140203773485287) (lf 140203773485287)) (node (lf 3490133) (lf 738671705165299724) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 4630585349) (lf 3490145) (lf 2818785292) (lf 4630585349)) (node (lf 7449485359) (lf 8264979098121896673304) (lf 882796791396335654) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 8855491092258906521644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057660081) (lf 1130512367248523272) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 116560313385109) (lf 92369177608216) (lf 720657306387431444) (lf 116560313385109)) (node (lf 33539064422427) (lf 8264916049926136627228) (lf 999903577189728318) (lf 33539064422427)) (node (lf 14832853197) (lf 8043735281518988918842) (lf 14832853197) (lf 14832853197)) (node (lf 1153058410315284696) (lf 792723702625468452) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506840682645) (lf 125356405981236) (lf 8781442895090918227990) (lf 121506840682645)) (node (lf 1630279) (lf 8855464061865049227292) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 9371972922318135263308) (lf 15772475619) (lf 15772475619)) (node (lf 3260675) (lf 1130525566220091472) (lf 3260675) (lf 3260675))) (node (node (lf 22542605918217) (lf 136354743648356) (lf 747685504040091680) (lf 22542605918217)) (node (lf 62128917192781) (lf 9150620980841263448104) (lf 62128917192781) (lf 62128917192781)) (node (lf 109412288167125515646877738) (lf 9150639020528540401750) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391789) (lf 6493992579054663139336) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11342651529) (lf 3391851) (lf 999887084514967564) (lf 11342651529)) (node (lf 131953275011240) (lf 9371900836136794882072) (lf 936845484885409834) (lf 131953275011240)) (node (lf 12691900407449987498068) (lf 8043699249423435006004) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 811059) (lf 138000520839180) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 94568469331996) (lf 7305631310497920057364) (lf 1677910025)) (node (lf 4094124061) (lf 9150395794262824747036) (lf 972886378143219782) (lf 4094124061)) (node (lf 69825364451415) (lf 9150566947541339553850) (lf 69825364451415) (lf 69825364451415)) (node (lf 893021) (lf 138000520839210) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 1053944574500093959) (lf 738678302235164698) (lf 1318945)) (node (lf 14027366537) (lf 8264916056523206393896) (lf 14027366537) (lf 14027366537)) (node (lf 57731273482311) (lf 9371909876321398472788) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293453) (lf 891787497707765768) (lf 3293453) (lf 3293453))) (node (node (lf 57727649128457) (lf 7526974227183351070744) (lf 891800692116209696) (lf 57727649128457)) (node (lf 14430150867) (lf 7822257251347178405932) (lf 14430150867) (lf 14430150867)) (node (lf 7315497005) (lf 9150621008329054142554) (lf 7315497005) (lf 7315497005)) (node (lf 3506491) (lf 936823494652805128) (lf 3506491) (lf 3506491)))) (node (node (node (lf 647199) (lf 3391859) (lf 118753161723916) (lf 647199)) (node (lf 99517816152213) (lf 8855446045267516456984) (lf 122052099522602) (lf 99517816152213)) (node (lf 14564368537) (lf 8265105214304626065460) (lf 14564368537) (lf 14564368537)) (node (lf 1728691) (lf 137998776221718) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507017) (lf 102265856147496) (lf 792714903244111892) (lf 119307280507017)) (node (lf 4228341791) (lf 8412634117704157593628) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 9371999934020294885434) (lf 1843297) (lf 1843297)) (node (lf 1810621) (lf 96765278240816) (lf 1810621) (lf 1810621))) (node (node (lf 2886000675) (lf 119860995244116) (lf 90166933094426) (lf 2886000675)) (node (lf 12175328519692063694914) (lf 9150395800859894513704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131407143297191) (lf 9150611997831264501844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293463) (lf 5903633718300100444168) (lf 3293463) (lf 3293463))) (node (node (lf 58827831877675) (lf 7895963151853741735960) (lf 891802890870800420) (lf 58827831877675)) (node (lf 119311307415701) (lf 7896161321232462676012) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856897071) (lf 9150666047623862812768) (lf 62129856897071) (lf 62129856897071)) (node (lf 3195211) (lf 8781541966586139164680) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1071965570347876364) (lf 1812127763)) (node (lf 135251876954262) (lf 6346436651858344083484) (lf 8781541988576371720240) (lf 135251876954262)) (node (lf 137453853442267) (lf 9150611980239078457396) (lf 137453853442267) (lf 137453853442267)) (node (lf 7986798679) (lf 138003205521434) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404224882845128286226) (lf 117659287601196) (lf 82468338352150) (lf 10404224882845128286226)) (node (lf 5033730115) (lf 8634040082585348653084) (lf 5033730115) (lf 5033730115)) (node (lf 141302345441441) (lf 8265123241897275113548) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099734106302) (lf 138001460822078) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 98967590600869) (lf 123159932829786) (lf 107757106135066) (lf 98967590600869)) (node (lf 129756332400836) (lf 8412679160297501147176) (lf 129756332400836) (lf 129756332400836)) (node (lf 66527500738601) (lf 8412724221582542372950) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178789) (lf 882780298318921736) (lf 3178789) (lf 3178789))) (node (node (lf 26941055082509) (lf 9150359763266782461976) (lf 90166933405732) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 8412697176895033917484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139654084813030) (lf 9372026982006338224234) (lf 139654084813030) (lf 139654084813030)) (node (lf 3178841) (lf 855765297221763084) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 972858889278226444) (lf 155653)) (node (lf 90673421238059478307602444) (lf 7896017195049270280216) (lf 882796790993469478) (lf 90673421238059478307602444)) (node (lf 119311441748119) (lf 8634085127377715462188) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856716849) (lf 138001460928574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 3359103) (lf 130849266286604) (lf 46731190542357)) (node (lf 991285) (lf 8043537106642709839900) (lf 1071953475720003632) (lf 991285)) (node (lf 6241869909) (lf 9150666023434607001652) (lf 6241869909) (lf 6241869909)) (node (lf 17114783975) (lf 137999447048224) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 128654404042796) (lf 8191075027137100775446) (lf 1286173)) (node (lf 1613893) (lf 8855419025868775440412) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 9371927886321861476428) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249067249) (lf 1130522267014070342) (lf 17249067249) (lf 17249067249))) (node (node (lf 1368103) (lf 131956025983066) (lf 118753161986074) (lf 1368103)) (node (lf 5436465223) (lf 8265123222106065813544) (lf 5436465223) (lf 5436465223)) (node (lf 13282196226605860028456) (lf 9371954913417183887446) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211559) (lf 74773770223624) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 118753161592844) (lf 4630683653)) (node (lf 7449468967) (lf 8265060162915189489688) (lf 972868784883318822) (lf 7449468967)) (node (lf 1777753) (lf 7527109350565335220276) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 1130517864806744072) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777027746147745798) (lf 116558433779736) (lf 891794094777647124) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 9150359765465805717532) (lf 972881980096708670) (lf 94905178124558541550665754)) (node (lf 14832804045) (lf 8855392020763685584954) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 1130507971215212582) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224596) (lf 139650057355316) (lf 7674728322658879438870) (lf 990895282853224596)) (node (lf 12027736550504854511622) (lf 9150620974244193681436) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 107598678076773038304280612) (lf 9150639015030982262860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 138003608305758) (lf 3514795) (lf 3514795))) (node (node (lf 2751782921) (lf 139653412798566) (lf 87967909888032) (lf 2751782921)) (node (lf 12396716473473078771728) (lf 9372062974519473537064) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 137454927306978) (lf 8486511200076538052698) (lf 137454927306978) (lf 137454927306978)) (node (lf 3309873) (lf 747672307753074696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 42334217674757) (lf 3162479) (lf 999889283538255884) (lf 42334217674757)) (node (lf 3959857203) (lf 8634040080386325397528) (lf 104460584468522) (lf 3959857203)) (node (lf 136903762043093) (lf 9150503893848021368884) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007251) (lf 138002668584972) (lf 2007251) (lf 2007251))) (node (node (lf 1677893641) (lf 117658213859356) (lf 720657311219318804) (lf 1677893641)) (node (lf 4094074909) (lf 8043618171436002656284) (lf 999913472794427466) (lf 4094074909)) (node (lf 105785658228184424395685918) (lf 8486529196882861523002) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056429) (lf 16442277930) (lf 2056429) (lf 2056429))) (node (node (lf 6509830169) (lf 116561923440716) (lf 891800691847462938) (lf 6509830169)) (node (lf 114362498449544) (lf 9150359772062875484200) (lf 114362498449544) (lf 114362498449544)) (node (lf 65427989127207) (lf 9150566961834990714964) (lf 65427989127207) (lf 65427989127207)) (node (lf 3260687) (lf 5534689829625983565832) (lf 3260687) (lf 3260687))) (node (node (lf 97318121808009) (lf 8412417942723020161048) (lf 87967910150176) (lf 97318121808009)) (node (lf 46734814781461) (lf 8633913990591875072044) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177957) (lf 9150666044325327929434) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 7969786148149640167432) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3288473613) (lf 3375481) (lf 96761989693452) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 8855464059666025971736) (lf 999917870841004074) (lf 9002857884217955877012)) (node (lf 16711884953) (lf 9371909858729212428340) (lf 16711884953) (lf 16711884953)) (node (lf 958517) (lf 137999446966298) (lf 958517) (lf 958517))) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 882786895791685652) (lf 720660063086346376)) (node (lf 17114325179) (lf 9371864809538799108124) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 8043735291414593568844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 69826975096895) (lf 96765278486576) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 29140078370853) (lf 131955623329876) (lf 104457765732378) (lf 29140078370853)) (node (lf 44535388921869) (lf 7822338313941447966760) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108012517094375590) (lf 9371981933915436531796) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277083) (lf 675614715862499336) (lf 3277083) (lf 3277083))) (node (node (lf 10994736881380184383522) (lf 8633832914803465977880) (lf 792723699337134116) (lf 10994736881380184383522)) (node (lf 9003002017000365523092) (lf 8634031084182186917932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291535) (lf 9371981942711529554020) (lf 69826438291535) (lf 69826438291535)) (node (lf 3178833) (lf 1071931485487448072) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 82468338319372) (lf 286739)) (node (lf 1062952877965025444) (lf 8855247886883911794712) (lf 7010555472807673069606) (lf 1062952877965025444)) (node (lf 135804250415255) (lf 8634103141776224976940) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488510795824) (lf 1130485978969063432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 118754235842572) (lf 83418980732527781374738436)) (node (lf 991273) (lf 9150341751067296202780) (lf 8781650074967428808752) (lf 991273)) (node (lf 6510321741) (lf 8043699252721969889338) (lf 6510321741) (lf 6510321741)) (node (lf 2023655) (lf 137999447310368) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 102266661453876) (lf 747680006481952790) (lf 33537051025421)) (node (lf 55531042021381) (lf 8486511165991677591580) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 8855446073854818779212) (lf 6913040483) (lf 6913040483)) (node (lf 17248952545) (lf 138002668585034) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144907794660253702) (lf 126458870415456) (lf 114356189265946) (lf 10847144907794660253702)) (node (lf 6375989323) (lf 9150593959243499175976) (lf 6375989323) (lf 6375989323)) (node (lf 59930564976683) (lf 9150611998930776129622) (lf 59930564976683) (lf 59930564976683)) (node (lf 3326247) (lf 6493974564656153624584) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3408231) (lf 747685501624123404) (lf 581639)) (node (lf 3288703017) (lf 8043735262827291246616) (lf 8781587019075087368230) (lf 3288703017)) (node (lf 66526963769431) (lf 8412553066105004310580) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 1130534357481406472) (lf 1007735) (lf 1007735))) (node (node (lf 14362542231) (lf 125354526933016) (lf 81370839990292) (lf 14362542231)) (node (lf 137451705696443) (lf 7822230220953321111580) (lf 8191291225207982391364) (lf 137451705696443)) (node (lf 1826911) (lf 8265105217603160948794) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 91267720101926) (lf 1007675) (lf 1007675))) (node (node (lf 6375612447) (lf 117660227125306) (lf 972859988790296598) (lf 6375612447)) (node (lf 14027382981) (lf 9150666010240467468316) (lf 14027382981) (lf 14027382981)) (node (lf 130307497435301) (lf 8043744303011894837332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260681) (lf 675614712372756488) (lf 3260681) (lf 3260681))) (node (node (lf 26940786647049) (lf 136355548954736) (lf 7305766425083811184672) (lf 26940786647049)) (node (lf 132506252353741) (lf 8043591158634331406380) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315742797) (lf 8486529214475047567450) (lf 7315742797) (lf 7315742797)) (node (lf 3473717) (lf 8191102041038283653128) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9887797121270329483268) (lf 3342703) (lf 91264431472652) (lf 9887797121270329483268)) (node (lf 1532083) (lf 8265123213309972791320) (lf 107759119401002) (lf 1532083)) (node (lf 123709622509721) (lf 8265096207105371308084) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023635) (lf 137998641610772) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 126454307012636) (lf 7674584206371291693076) (lf 5972959257)) (node (lf 12685107357) (lf 8633913981795782049820) (lf 1071978764487606346) (lf 12685107357)) (node (lf 140202833862871) (lf 9371972912422530613306) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105565) (lf 138003205521450) (lf 2105565) (lf 2105565))) (node (node (lf 123156108116120) (lf 125358016593996) (lf 87967909806106) (lf 123156108116120)) (node (lf 50033081294923) (lf 7822230227550390878248) (lf 50033081294923) (lf 50033081294923)) (node (lf 108203214782563847118798886) (lf 8634085149367948017748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 666607514460258312) (lf 3195157) (lf 3195157))) (node (node (lf 92919873962120) (lf 9150287705672744402968) (lf 1071944679627227168) (lf 92919873962120)) (node (lf 102762974726246480931749908) (lf 8043699245025388494892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906676909) (lf 9150612004428334268512) (lf 15906676909) (lf 15906676909)) (node (lf 3162439) (lf 7305766411889671651336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5435957257) (lf 3473785) (lf 104458571202572) (lf 5435957257)) (node (lf 12013854871) (lf 9150620972045170425880) (lf 855780691190202416) (lf 12013854871)) (node (lf 52232909840411) (lf 8855419039062914973748) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007221) (lf 138000520839194) (lf 2007221) (lf 2007221))) (node (node (lf 972865490711117960) (lf 131952670539816) (lf 972858889278668820) (lf 972865490711117960)) (node (lf 516145) (lf 8486457122796149047324) (lf 516145) (lf 516145)) (node (lf 123710025212113) (lf 8634031101774372962380) (lf 123710025212113) (lf 123710025212113)) (node (lf 14093884496544902398014) (lf 1130512370872401982) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88253503491431971867082756) (lf 123159664394326) (lf 96761989693466) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 7896161319033439420456) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 9150666041026793046100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440925) (lf 675614717875765256) (lf 3440925) (lf 3440925))) (node (node (lf 33538393350187) (lf 6641602569237720039448) (lf 8781442902787499622436) (lf 33538393350187)) (node (lf 52232775720983) (lf 8043744281021662281772) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192090855) (lf 9150666049822886068324) (lf 132507192090855) (lf 132507192090855)) (node (lf 3375445) (lf 675621309442588684) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 87963077918732) (lf 872488965)) (node (lf 3288719403) (lf 7822257240352062128152) (lf 792724800862027814) (lf 3288719403)) (node (lf 135804653068487) (lf 8634112148975479734316) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363537) (lf 137997836435464) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136348821) (lf 15704342535) (lf 675621312932266004) (lf 117110136348821)) (node (lf 1531963) (lf 7822194192156302082076) (lf 891817186803892286) (lf 1531963)) (node (lf 6241755165) (lf 9150503897146556252218) (lf 6241755165) (lf 6241755165)) (node (lf 8121147481) (lf 87968782811168) (lf 8121147481) (lf 8121147481))) (node (node (lf 85837127663780156267462668) (lf 117659824472116) (lf 792716002755739670) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 9371954881531346681884) (lf 15369674949) (lf 15369674949)) (node (lf 7181459491) (lf 8634103159368411021388) (lf 7181459491) (lf 7181459491)) (node (lf 3219847) (lf 16845176906) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 126459138850916) (lf 738678304785334304) (lf 1384489)) (node (lf 7449862223) (lf 9371972902526925963304) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 9150621006130030886998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3260715) (lf 720650714149552136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 891800691847462924) (lf 9740061023700435124228)) (node (lf 91882494582086001678942224) (lf 8634031073187070640152) (lf 882802288551657514) (lf 91882494582086001678942224)) (node (lf 53332287332377) (lf 9150422829054728552500) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007715) (lf 137999446966284) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768329) (lf 136349643374616) (lf 720657307058569236) (lf 18143619768329)) (node (lf 499771) (lf 8486313007608072929308) (lf 1071965570347909190) (lf 499771)) (node (lf 53332690034719) (lf 8412697184591615311930) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056379) (lf 1130525563401519142) (lf 2056379) (lf 2056379))) (node (node (lf 4228112407) (lf 123157785346106) (lf 8191327228716233981974) (lf 4228112407)) (node (lf 14027382921) (lf 6862963506918730334248) (lf 14027382921) (lf 14027382921)) (node (lf 9003074083391570215076) (lf 8634040113371674230868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 747672307484426248) (lf 3195149) (lf 3195149))) (node (node (lf 57727112224777) (lf 6346382606463792283672) (lf 855771897110446112) (lf 57727112224777)) (node (lf 5839167571) (lf 9150395803058917769260) (lf 5839167571) (lf 5839167571)) (node (lf 7584194605) (lf 9371972930014716657754) (lf 7584194605) (lf 7584194605)) (node (lf 3391803) (lf 855758700152176648) (lf 3391803) (lf 3391803)))) (node (node (node (lf 385041) (lf 3457393) (lf 104457765732364) (lf 385041)) (node (lf 4094074901) (lf 8412724187497681911832) (lf 1071965570347876394) (lf 4094074901)) (node (lf 15101272277) (lf 9150539922645040398388) (lf 15101272277) (lf 15101272277)) (node (lf 2056371) (lf 137998775959574) (lf 2056371) (lf 2056371))) (node (node (lf 119307280507029) (lf 139648446742556) (lf 81368826855444) (lf 119307280507029)) (node (lf 851282596235411612) (lf 7822338307344378200092) (lf 8781650096957661364312) (lf 851282596235411612)) (node (lf 139653010940122) (lf 9371981919621785370682) (lf 139653010940122) (lf 139653010940122)) (node (lf 2007229) (lf 1130507971886301232) (lf 2007229) (lf 2007229))) (node (node (lf 2617548835) (lf 136353133035596) (lf 855774093314916378) (lf 2617548835)) (node (lf 12175256455500821782594) (lf 8486313014205142695976) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 131407143526567) (lf 8486529211176512684116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211543) (lf 7969660047360073564168) (lf 3211543) (lf 3211543))) (node (node (lf 58827026571307) (lf 6862945483724127797272) (lf 747687705076613156) (lf 58827026571307)) (node (lf 119311307530389) (lf 8855355984270085161004) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856929895) (lf 9371981940512506298464) (lf 62129856929895) (lf 62129856929895)) (node (lf 3293511) (lf 882780298721918984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543675923) (lf 3219847) (lf 107757106135052) (lf 1543675923)) (node (lf 104465551376534) (lf 9150666008041444212760) (lf 882802288954474544) (lf 104465551376534)) (node (lf 104576584816600607743361050) (lf 8855446060660679245876) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147479) (lf 16442277914) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 102266124582956) (lf 972858890352525332) (lf 50031738724379)) (node (lf 401441) (lf 9371900838335818137628) (lf 401441) (lf 401441)) (node (lf 123710025113761) (lf 8265105227498765598796) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204310388927) (lf 1130517868430622782) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125905692598437) (lf 131955757547606) (lf 972881979022753818) (lf 125905692598437)) (node (lf 100344827939109294114897932) (lf 9150539916047970631720) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500754985) (lf 8412697199984778100822) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211553) (lf 747672307484540936) (lf 3211553) (lf 3211553))) (node (node (lf 33538124898317) (lf 8264916047727113371672) (lf 936838887815856164) (lf 33538124898317)) (node (lf 65427317907527) (lf 8634040091381441675308) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144046262788374758) (lf 9150666050922397696102) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3359063) (lf 747678904554258444) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1409392645) (lf 3514795) (lf 96760244682764) (lf 1409392645)) (node (lf 3154468903) (lf 9150422813661565763608) (lf 891803990651093030) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 9150638997438796218412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419117745) (lf 74774643032072) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 116560313417877) (lf 94568200896536) (lf 738671705165348884) (lf 116560313417877)) (node (lf 34638576115739) (lf 8412490002516081475612) (lf 104460584566846) (lf 34638576115739)) (node (lf 14832853149) (lf 8265096210403906191418) (lf 14832853149) (lf 14832853149)) (node (lf 140754200477940) (lf 1130500274499485732) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 103364831715476) (lf 126455917625396) (lf 855766397539041302) (lf 103364831715476)) (node (lf 56630687883331) (lf 9150611967044938924060) (lf 56630687883331) (lf 56630687883331)) (node (lf 128658297356515) (lf 8634112166567665778764) (lf 128658297356515) (lf 128658297356515)) (node (lf 3293443) (lf 138002668781648) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 139653278580836) (lf 747685506053357600) (lf 57727112241189)) (node (lf 12396716473473078771788) (lf 8855491090059883266088) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131407546245347) (lf 9150666042126304673878) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457325) (lf 7010501413119470108680) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11275534473) (lf 3441003) (lf 87967909806092) (lf 11275534473)) (node (lf 16107577516) (lf 8043744270026546003992) (lf 972874282441244714) (lf 16107577516)) (node (lf 12691792317210438565912) (lf 8265060178308352278580) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 679987) (lf 138001460477964) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 98966515908636) (lf 720657309206052884) (lf 48929945346057)) (node (lf 499765) (lf 9371756723147742019612) (lf 999907975907491910) (lf 499765)) (node (lf 52232909938719) (lf 9371927876426256826426) (lf 52232909938719) (lf 52232909938719)) (node (lf 892989) (lf 138001460477994) (lf 892989) (lf 892989))) (node (node (lf 2214830105) (lf 128655343566906) (lf 747685501624123418) (lf 2214830105)) (node (lf 14564237449) (lf 8412490009113151242280) (lf 14564237449) (lf 14564237449)) (node (lf 65428391796839) (lf 8265123246295321624660) (lf 65428391796839) (lf 65428391796839)) (node (lf 3326221) (lf 74771756843016) (lf 3326221) (lf 3326221))) (node (node (lf 7046766601) (lf 7822122132363240767512) (lf 891800694129475616) (lf 7046766601)) (node (lf 14698586323) (lf 8043618180232095678508) (lf 14698586323) (lf 14698586323)) (node (lf 16175177963) (lf 9371981937213971415130) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 999873890375516168) (lf 3522875) (lf 3522875)))) (node (node (node (lf 647215) (lf 3424627) (lf 122052099260428) (lf 647215)) (node (lf 103915996881045) (lf 9150593950447406153752) (lf 6979928106) (lf 103915996881045)) (node (lf 136903762026649) (lf 8486466143189543338036) (lf 136903762026649) (lf 136903762026649)) (node (lf 9224480056518695862450) (lf 1130517865746268182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954912905) (lf 112161460944936) (lf 792714905257377812) (lf 88520954912905)) (node (lf 8523341883) (lf 8486421093999130017820) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018385) (lf 9150666026733141884986) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445858999802391134396) (lf 138000521052208) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6644097059) (lf 123159530176596) (lf 891803990382395418) (lf 6644097059)) (node (lf 1679437) (lf 9371756729744811786280) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 9371972926716181774420) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326231) (lf 675614713715015688) (lf 3326231) (lf 3326231))) (node (node (lf 58827831894059) (lf 8043537104443686584344) (lf 90164919877668) (lf 58827831894059)) (node (lf 121510330671253) (lf 8043735273822407524396) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438324327) (lf 9372063005305799114848) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244363) (lf 936823494653067272) (lf 3244363) (lf 3244363)))) (node (node (node (lf 3422773267) (lf 3441021) (lf 114354578604044) (lf 3422773267)) (node (lf 135252682260630) (lf 6641584557038233780252) (lf 936845484885622832) (lf 135252682260630)) (node (lf 137453719216338) (lf 8855473082258443518004) (lf 137453719216338) (lf 137453719216338)) (node (lf 17114800375) (lf 138003608223770) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404368998033204142098) (lf 119858310889516) (lf 999881586956779542) (lf 10404368998033204142098)) (node (lf 5033746499) (lf 9150548916650155622428) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 8412697194487219961932) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099733975230) (lf 1071961172771455038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682631073957) (lf 125358956118106) (lf 108856617779226) (lf 1026919682631073957)) (node (lf 129757137731789) (lf 8486466136592473571368) (lf 129757137731789) (lf 129757137731789)) (node (lf 66528037642281) (lf 8486511197877514797142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 891787497707880456) (lf 3195173) (lf 3195173))) (node (node (lf 33538393350157) (lf 9371720692151699734552) (lf 1071946878650236964) (lf 33538393350157)) (node (lf 103366625961301253300994070) (lf 8486484153190006341676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139654017663206) (lf 9372063010803357253738) (lf 139654017663206) (lf 139654017663206)) (node (lf 3227993) (lf 882786895388639244) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 81370839941132) (lf 286725)) (node (lf 103915728511141) (lf 8043591147639215128600) (lf 891803990382428198) (lf 103915728511141)) (node (lf 122610110881991) (lf 8855446056262632734764) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129454063665) (lf 16845283402) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801155093) (lf 3383707) (lf 999913472794427404) (lf 46732801155093)) (node (lf 8120606761) (lf 8264898035527627112476) (lf 936845486496284720) (lf 8120606761)) (node (lf 6241869901) (lf 9372026952319524274228) (lf 6241869901) (lf 6241869901)) (node (lf 17114783959) (lf 1130500274231050272) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 131952938975276) (lf 720658410730946582) (lf 18143888236565)) (node (lf 46734412128323) (lf 9150566931048665137180) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397715736690848) (lf 8412724216084984234060) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249067233) (lf 1130525565549002822) (lf 17249067233) (lf 17249067233))) (node (node (lf 10846892702916925472774) (lf 136354072559706) (lf 122052099522586) (lf 10846892702916925472774)) (node (lf 6376005711) (lf 8634058103580927934504) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8486529212276024311894) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 1071931485487054856) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3506533) (lf 6979534860) (lf 73735)) (node (lf 7449600047) (lf 8412634115505134338072) (lf 999890383050194982) (lf 7449600047)) (node (lf 53332287348821) (lf 7822257255745224917044) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153054011731607728) (lf 1130522262853320712) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10256777031044749778950) (lf 117657945423896) (lf 81368826724372) (lf 10256777031044749778950)) (node (lf 94905178124558541550600218) (lf 9371720694350722990108) (lf 8781623061066245931070) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 9150539925943575281722) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 1130512369261789222) (lf 1040507) (lf 1040507))) (node (node (lf 2214846491) (lf 918836583665713159) (lf 882787997316579350) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 9371981903129110954012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 9150666036628746534988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 1130534363252768862) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 131957099724906) (lf 792721500313878560) (lf 7046766631)) (node (lf 12396716473473078755344) (lf 6862999537914772619308) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1941613) (lf 8634085152666482901082) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 6494001586253917896712) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3244399) (lf 90166933094412) (lf 42334217805837)) (node (lf 11289668610479358230546) (lf 8855401009271242670104) (lf 1071961172301299754) (lf 11289668610479358230546)) (node (lf 119311441764505) (lf 9371864822732938641460) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007219) (lf 138003608223756) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 119857237147676) (lf 8781370836397368541204) (lf 5972893717)) (node (lf 4094009373) (lf 8264979100320919928860) (lf 114356189265994) (lf 4094009373)) (node (lf 105785658223678075989245982) (lf 8634103149472806371386) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2056413) (lf 8254996522) (lf 2056413) (lf 2056413))) (node (node (lf 87046200935750735069642768) (lf 117661435084876) (lf 87965896540186) (lf 87046200935750735069642768)) (node (lf 118760544960648) (lf 9371720700947792756776) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273252903) (lf 9371927890719907987540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293455) (lf 666607513386516488) (lf 3293455) (lf 3293455))) (node (node (lf 792726454291169416) (lf 8486204919017992585240) (lf 936836690403262496) (lf 792726454291169416)) (node (lf 48933972254741) (lf 8855274919476792344620) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177933) (lf 9372026973210245202010) (lf 16175177933) (lf 16175177933)) (node (lf 3522881) (lf 792708308187611144) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5435957261) (lf 3408249) (lf 972874282441244684) (lf 5435957261)) (node (lf 1098981675319459988) (lf 9150611964845915668504) (lf 118754235842602) (lf 1098981675319459988)) (node (lf 9150593986187843240088) (lf 8265123228703135580212) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2040053) (lf 137999715434522) (lf 2040053) (lf 2040053))) (node (node (lf 972865490711134356) (lf 125355600674856) (lf 7674728321559367811092) (lf 972865490711134356)) (node (lf 17047216314) (lf 8043735265026314502172) (lf 17047216314) (lf 17047216314)) (node (lf 12986944728738600517664) (lf 8265096220299510841420) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 69826438225983) (lf 138000521297968) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528357437477) (lf 136353669906516) (lf 4966400026) (lf 55528357437477)) (node (lf 42336231399437) (lf 7896125290236420390952) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720617126) (lf 8855491114249139077204) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293467) (lf 7674521149379438624776) (lf 3293467) (lf 3293467))) (node (node (lf 10994736881380318601250) (lf 8855193843688383250456) (lf 7969786163542802956324) (lf 10994736881380318601250)) (node (lf 9003002018649834291348) (lf 8855392013067104190508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 110621361578709332567834670) (lf 8855491123045232099428) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3211601) (lf 8191327221019652587528) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 936831191234035724) (lf 548883)) (node (lf 129754184655012) (lf 9150395792063801491480) (lf 7305703377987562766374) (lf 129754184655012)) (node (lf 122609976631495) (lf 8855464070661142249516) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312604388730732592) (lf 137997836304392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516339658901) (lf 3506559) (lf 675621309711040532) (lf 99516339658901)) (node (lf 991257) (lf 6641602571436743295004) (lf 1071953475720249392) (lf 991257)) (node (lf 6510321693) (lf 8412634134196832010298) (lf 6510321693) (lf 6510321693)) (node (lf 2023639) (lf 1130517866417356832) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 918833285130780679) (lf 82468338483222) (lf 51129237069837)) (node (lf 11953940561512599404548) (lf 8634085118581622439964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181475939) (lf 9150593979034708475980) (lf 7181475939) (lf 7181475939)) (node (lf 1157564758855909600) (lf 138003205521482) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 10847144907794593103878) (lf 128657893703776) (lf 118754235842586) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 8486529186987256873000) (lf 7449731147) (lf 7449731147)) (node (lf 61030076801099) (lf 9371972927815693402198) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162411) (lf 7305631303900850290696) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3424615) (lf 87963749056524) (lf 1122313)) (node (lf 62125695672361) (lf 8265096191712208519192) (lf 972868785957175334) (lf 62125695672361)) (node (lf 53332287348761) (lf 8486340042399976734772) (lf 53332287348761) (lf 53332287348761)) (node (lf 974947) (lf 16844537868) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 126454038577176) (lf 1071938082556821524) (lf 1253401)) (node (lf 137451571470514) (lf 7896017197248293535772) (lf 8781623064364780814404) (lf 137451571470514)) (node (lf 53332690034775) (lf 8855401027962940342330) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 137999849963558) (lf 2089211) (lf 2089211))) (node (node (lf 2080595991) (lf 981886979388424199) (lf 999881586957172758) (lf 2080595991)) (node (lf 14564253893) (lf 9372026939125384740892) (lf 14564253893) (lf 14564253893)) (node (lf 1099008066820260036) (lf 8265105231896812109908) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293449) (lf 74768535617544) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128485) (lf 139654083887216) (lf 855771895097180192) (lf 57727649128485)) (node (lf 16175079633) (lf 8486313016404165951532) (lf 16175079633) (lf 16175079633)) (node (lf 7315742765) (lf 8634103167064992415834) (lf 7315742765) (lf 7315742765)) (node (lf 3522869) (lf 747672311913824264) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9887797121271134814221) (lf 3375473) (lf 91266444738572) (lf 9887797121271134814221)) (node (lf 1482805) (lf 8412697165899917639704) (lf 108856617779242) (lf 1482805)) (node (lf 16711885015) (lf 8412670159695316156468) (lf 16711885015) (lf 16711885015)) (node (lf 2023603) (lf 137998775828502) (lf 2023603) (lf 2023603))) (node (node (lf 5972893705) (lf 128653330300956) (lf 6494001592850987663380) (lf 5972893705)) (node (lf 12685058221) (lf 8855274910680699322396) (lf 130849266532426) (lf 12685058221)) (node (lf 140202699612375) (lf 8634112156672061128762) (lf 140202699612375) (lf 140202699612375)) (node (lf 2105533) (lf 138003608223786) (lf 2105533) (lf 2105533))) (node (node (lf 15033704604) (lf 126457528238156) (lf 1071944679626637338) (lf 15033704604)) (node (lf 58829979623499) (lf 7896017203845363302440) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118569510) (lf 8855446078252865290324) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227925) (lf 6493920521460625080328) (lf 3227925) (lf 3227925))) (node (node (lf 96768366002312) (lf 9371648634557661675544) (lf 6494001601647080685604) (lf 96768366002312)) (node (lf 102762974726248130400518164) (lf 8265060173910305767468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906480301) (lf 9371972933313251541088) (lf 15906480301) (lf 15906480301)) (node (lf 3211591) (lf 855758700957646856) (lf 3211591) (lf 3211591)))) (node (node (node (lf 3288604689) (lf 3506553) (lf 972881979022753804) (lf 3288604689)) (node (lf 12819161239) (lf 9371981900930087698456) (lf 7969849220534656024624) (lf 12819161239)) (node (lf 50033349713947) (lf 9150566944242804670516) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 138001460477978) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 136350717116456) (lf 81370840383508) (lf 32437673631771)) (node (lf 516129) (lf 8634031075386093895708) (lf 516129) (lf 516129)) (node (lf 123710025179345) (lf 8855392030659290234956) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544365527102) (lf 104461456982078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 96764002959386) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 8265096200508301541416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273498665) (lf 9372026969911710318676) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490077) (lf 8781325793804024987656) (lf 3490077) (lf 3490077))) (node (node (lf 26941055131661) (lf 6862963498122637312024) (lf 7305766427282834440228) (lf 26941055131661)) (node (lf 48934106488855) (lf 8265105209906579554348) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735787) (lf 9372063007504822370404) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391829) (lf 81365605449740) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 90162369609740) (lf 1409359877)) (node (lf 3288719399) (lf 7896044216647034552344) (lf 8781442903887011250214) (lf 3288719399)) (node (lf 122609976533143) (lf 8855473077860397006892) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363505) (lf 1130500272620437512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 98966516727957) (lf 16643981319) (lf 7969669061156398088212) (lf 98966516727957)) (node (lf 34638710399003) (lf 7895981168451274506268) (lf 936853181467017278) (lf 34638710399003)) (node (lf 15101305051) (lf 9371864826031473524794) (lf 15101305051) (lf 15101305051)) (node (lf 8121032793) (lf 1130534359092019232) (lf 8121032793) (lf 8121032793))) (node (node (lf 85837127663781805736230924) (lf 119858847760436) (lf 7969786155846221561878) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 8486529180390187106332) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 8855464088253328293964) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 138004682096714) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663461) (lf 128658162139236) (lf 6494001599448057430048) (lf 26940786663461)) (node (lf 1712209) (lf 8634112146776456478760) (lf 1712209) (lf 1712209)) (node (lf 109412288176133265261609002) (lf 9371981935014948159574) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309867) (lf 6125057697579801018376) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 87965896540172) (lf 9740061028098481635332)) (node (lf 132503030833321) (lf 8855392002071987912728) (lf 891809487940616234) (lf 132503030833321)) (node (lf 66526426865689) (lf 7822338320538517733428) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007699) (lf 137999715434508) (lf 1007699) (lf 1007699))) (node (node (lf 2214797335) (lf 139648178307096) (lf 6493974571253223391252) (lf 2214797335)) (node (lf 4094124085) (lf 8633886960198017777692) (lf 936857581124190278) (lf 4094124085)) (node (lf 69825498701911) (lf 8634058113476532584506) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007709) (lf 1130534359494672422) (lf 1007709) (lf 1007709))) (node (node (lf 6375596055) (lf 125356808634426) (lf 972859989864153110) (lf 6375596055)) (node (lf 14564253833) (lf 7527046293573482151976) (lf 14564253833) (lf 14564253833)) (node (lf 1099008066820014244) (lf 8855401042256591503444) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244301) (lf 74769609359368) (lf 3244301) (lf 3244301))) (node (node (lf 3288670217) (lf 6641530511643681980440) (lf 7305793446681575456800) (lf 3288670217)) (node (lf 6107603027) (lf 9371756731943835041836) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 8634112174264247173210) (lf 7315693645) (lf 7315693645)) (node (lf 3440955) (lf 891787497708011528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 647185) (lf 3482023) (lf 108856349114380) (lf 647185)) (node (lf 3557072917) (lf 8486511163792654336024) (lf 114354578604074) (lf 3557072917)) (node (lf 123709622493337) (lf 9371900851529957670964) (lf 123709622493337) (lf 123709622493337)) (node (lf 1859795) (lf 1130500273559961622) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 94569274638376) (lf 936830091722571796) (lf 88520954929289)) (node (lf 1564735) (lf 8043699236229295472668) (lf 1071975465952804952) (lf 1564735)) (node (lf 139653010940118) (lf 8855491099955487916090) (lf 139653010940118) (lf 139653010940118)) (node (lf 1941725) (lf 1130512369932877872) (lf 1941725) (lf 1941725))) (node (node (lf 2885984291) (lf 139651667968076) (lf 90164919828506) (lf 2885984291)) (node (lf 12175328513094859710530) (lf 8633886966795087544360) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 127008828350631) (lf 8634103163766457532500) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227927) (lf 666607518621007880) (lf 3227927) (lf 3227927))) (node (node (lf 32438613270563) (lf 7527028270378879615000) (lf 792723697592254500) (lf 32438613270563)) (node (lf 117112149942421) (lf 9150503889449974857772) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574827) (lf 9150639026026098540640) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342663) (lf 891787497976676360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1812111379) (lf 3375485) (lf 108856617779212) (lf 1812111379)) (node (lf 135252682358950) (lf 9372026936926361485336) (lf 891809488209231920) (lf 135252682358950)) (node (lf 122610379350227) (lf 9150593965840568942644) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800679) (lf 16844931098) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 112161729380396) (lf 1071938082557460500) (lf 50031738740763)) (node (lf 1441185969645944864) (lf 8265105201110486532124) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709890896033) (lf 8412679180088710447180) (lf 123709890896033) (lf 123709890896033)) (node (lf 140203773386943) (lf 1130522266477199422) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 136353804124246) (lf 999903577189629978) (lf 125906229469349)) (node (lf 1062970472298815684) (lf 9371900844932887904296) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 66528037642341) (lf 8486484176279750525014) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244321) (lf 74769609474056) (lf 3244321) (lf 3244321))) (node (node (lf 59926403964941) (lf 8412490000317058220056) (lf 972867685371691044) (lf 59926403964941)) (node (lf 52232641372183) (lf 9150548925446248644652) (lf 52232641372183) (lf 52232641372183)) (node (lf 131957436268774) (lf 9372063008604333998182) (lf 131957436268774) (lf 131957436268774)) (node (lf 3408215) (lf 81366679191564) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 2483134469) (lf 3375461) (lf 104457765601292) (lf 2483134469)) (node (lf 4228243499) (lf 9371783742546483036184) (lf 7674737338654227218470) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 9371999926323713490988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153054011731837136) (lf 134699301814280) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237015) (lf 98966247473176) (lf 747678904554307604) (lf 1237015)) (node (lf 34638576050203) (lf 8486276978811053899804) (lf 1071961172301398078) (lf 34638576050203)) (node (lf 15101305045) (lf 8412670162993851039802) (lf 15101305045) (lf 15101305045)) (node (lf 1153058410315284696) (lf 1130507971080994852) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120957017759892) (lf 128654940913716) (lf 8191210135125922136086) (lf 120957017759892)) (node (lf 12027664488512300269574) (lf 9371972895929856196636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 8855473095452583051340) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1130534362313244752) (lf 3318163) (lf 3318163))) (node (node (lf 3288670247) (lf 128658296356966) (lf 855771894291709984) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 9150638995239772962856) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1126030764565946594) (lf 9372026971011221946454) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3522861) (lf 738665110645800968) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42333143965709) (lf 3457387) (lf 855774093314916364) (lf 42333143965709)) (node (lf 16107577512) (lf 8265105198911463276568) (lf 96764002959402) (lf 16107577512)) (node (lf 12691900407449987498008) (lf 8486421107193269551156) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 111830139851395718072385586) (lf 138001997414412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 102265050841116) (lf 7674566191972782178324) (lf 5972893719)) (node (lf 499757) (lf 7527109337371195686940) (lf 8781650087062056714310) (lf 499757)) (node (lf 69825364451407) (lf 8412724206189379584058) (lf 69825364451407) (lf 69825364451407)) (node (lf 761917) (lf 138001863180330) (lf 761917) (lf 761917))) (node (node (lf 53328528777241) (lf 131953878499386) (lf 87963749056538) (lf 53328528777241)) (node (lf 14564335753) (lf 8486276985408123666472) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616135) (lf 8412697198885266473044) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162383) (lf 972852292208394248) (lf 3162383) (lf 3162383))) (node (node (lf 97318121824421) (lf 7895909108658213191704) (lf 936836688792600608) (lf 97318121824421)) (node (lf 14698602707) (lf 8264979109117012951084) (lf 14698602707) (lf 14698602707)) (node (lf 15906726117) (lf 8855491117547673960538) (lf 15906726117) (lf 15906726117)) (node (lf 3277119) (lf 1071931485487185928) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9961593105864873607174) (lf 3506547) (lf 6979665932) (lf 9961593105864873607174)) (node (lf 1098981675319574692) (lf 9371954879332323426328) (lf 130849266286634) (lf 1098981675319574692)) (node (lf 16711950553) (lf 8634040095779488186420) (lf 16711950553) (lf 16711950553)) (node (lf 991349) (lf 1130522263792844822) (lf 991349) (lf 991349))) (node (node (lf 119307817394325) (lf 116559507521576) (lf 855765298027413524) (lf 119307817394325)) (node (lf 69823216705583) (lf 8633995046589074866204) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 9372026955618059157562) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089087) (lf 1130517867491098672) (lf 2089087) (lf 2089087))) (node (node (lf 3422904355) (lf 125358553464916) (lf 91264431472666) (lf 3422904355)) (node (lf 44535388921925) (lf 8043618178033072422952) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720846534) (lf 8634112170965712289876) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162395) (lf 6493929528659879837704) (lf 3162395) (lf 3162395))) (node (node (lf 10994520702001000833058) (lf 8264898033328603856920) (lf 972867685371428900) (lf 10994520702001000833058)) (node (lf 9003002018649834406084) (lf 8265096202707324796972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 61030076833871) (lf 8634112179761805312100) (lf 61030076833871) (lf 61030076833871)) (node (lf 3293515) (lf 972852292208902152) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5570256915) (lf 3473789) (lf 118753161986060) (lf 5570256915)) (node (lf 1107989973884518550) (lf 6862945485923151052828) (lf 972874282441457712) (lf 1107989973884518550)) (node (lf 137453853434066) (lf 9371981916323250487348) (lf 137453853434066) (lf 137453853434066)) (node (lf 16712130791) (lf 16845176858) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404369013426501156891) (lf 123156845821996) (lf 82470351618070) (lf 10404369013426501156891)) (node (lf 5570617411) (lf 8265123215508996046876) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005191888) (lf 8486484170782192386124) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099197104318) (lf 1130534361105285182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125355869667493) (lf 126458467762266) (lf 108858631045146) (lf 125355869667493)) (node (lf 129757137707204) (lf 8634040089182418419752) (lf 129757137707204) (lf 129757137707204)) (node (lf 13282160193960349040680) (lf 8634085150467459645526) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 74771756957704) (lf 3227941) (lf 3227941))) (node (node (lf 90673421238059478307651620) (lf 6862999526919656341528) (lf 999889284209819684) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 8855419034664868462636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 9372063014101892137072) (lf 1974385) (lf 1974385)) (node (lf 3277145) (lf 891794094777597964) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 1071938082556772364) (lf 548869)) (node (lf 130304007577765) (lf 8486313005409049673752) (lf 91264431505446) (lf 130304007577765)) (node (lf 122610110881943) (lf 9150593961442522431532) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 138003608412254) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 3408255) (lf 114356189265932) (lf 46732801187861)) (node (lf 8120606745) (lf 8412471988117571960860) (lf 8191327243009885143088) (lf 8120606745)) (node (lf 6241869853) (lf 9372062981116543303732) (lf 6241869853) (lf 6241869853)) (node (lf 2089207) (lf 1130507970812559392) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 136350985551916) (lf 738672807227195414) (lf 18143888236557)) (node (lf 55531042021443) (lf 9371927859933582409756) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746396616225063072) (lf 8486511192379956658252) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 17249018097) (lf 1130534361642156102) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 6979928090) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 9150566937645734903848) (lf 7449747535) (lf 7449747535)) (node (lf 61030211084363) (lf 8634103164865969160278) (lf 61030211084363) (lf 61030211084363)) (node (lf 3260711) (lf 6051252706886319079432) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3539301) (lf 130849265893388) (lf 188423)) (node (lf 1450033) (lf 9150503878454858579992) (lf 91266445033510) (lf 1450033)) (node (lf 66526426882133) (lf 8043618184630142189620) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153054011597390000) (lf 1130525561388253192) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10256777031044682629126) (lf 119856968712216) (lf 936830091722440724) (lf 10256777031044682629126)) (node (lf 94905178115550791936065562) (lf 6862999529118679597084) (lf 999906875724611652) (lf 94905178115550791936065562)) (node (lf 14832738461) (lf 9371900854828492554298) (lf 14832738461) (lf 14832738461)) (node (lf 1007723) (lf 91267317448742) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 112162668904506) (lf 891795196571336726) (lf 2214846487)) (node (lf 15503909063) (lf 9150638988642703196188) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304034852) (lf 9372026965513663807564) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211529) (lf 138004682096744) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241161) (lf 136355146301546) (lf 7969786161343779700768) (lf 57727112241161)) (node (lf 15101206733) (lf 7527082324569524437036) (lf 15101206733) (lf 15101206733)) (node (lf 7584194667) (lf 9150593986731289870426) (lf 7584194667) (lf 7584194667)) (node (lf 3277107) (lf 747672309900558344) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9887652997286160605188) (lf 3285391) (lf 792724797103849484) (lf 9887652997286160605188)) (node (lf 1482931) (lf 9150548914451132366872) (lf 891820483057057834) (lf 1482931)) (node (lf 15101272279) (lf 7896161325630509187124) (lf 15101272279) (lf 15101272279)) (node (lf 2056439) (lf 8255242252) (lf 2056439) (lf 2056439))) (node (node (lf 2214797321) (lf 123155772080156) (lf 6493992585651732906004) (lf 2214797321)) (node (lf 12685107381) (lf 8412553052910864777244) (lf 1071971067906097226) (lf 12685107381)) (node (lf 123710025195735) (lf 8855464078357723643962) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056381) (lf 16844931114) (lf 2056381) (lf 2056381))) (node (node (lf 123705863938201) (lf 119860458373196) (lf 972865486348091418) (lf 123705863938201)) (node (lf 118761216065672) (lf 6862999535715749363752) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029808136231) (lf 8412724220483030745172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326223) (lf 5903624711100845686792) (lf 3326223) (lf 3326223))) (node (node (lf 96768366002340) (lf 8633778871607937433624) (lf 8191327234213792120864) (lf 96768366002340)) (node (lf 102762974726248130400632900) (lf 9150422824656682041388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177901) (lf 9372063002007264231514) (lf 16175177901) (lf 16175177901)) (node (lf 3547567) (lf 8781442887394336833544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2214731785) (lf 3424633) (lf 96764002959372) (lf 2214731785)) (node (lf 12819259559) (lf 9371972893730832941080) (lf 1071975465952673834) (lf 12819259559)) (node (lf 1794139) (lf 8486484157588052852788) (lf 1794139) (lf 1794139)) (node (lf 2007269) (lf 137999849668634) (lf 2007269) (lf 2007269))) (node (node (lf 972861642219094152) (lf 126455112319016) (lf 891794097059708948) (lf 972861642219094152)) (node (lf 516157) (lf 8265096193911231774748) (lf 516157) (lf 516157)) (node (lf 12986944728738600452128) (lf 8412670172889455689804) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093884496544902529118) (lf 1130534360165761072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894308389) (lf 139652204838996) (lf 122052099260442) (lf 55528894308389)) (node (lf 51132458688525) (lf 8412634124301227360296) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870067985174806694) (lf 9150639019429028773972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375389) (lf 7969669054559328321544) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 9150341748868272947224) (lf 8191147092427720228900) (lf 1417261)) (node (lf 1761367) (lf 9150539918246993887276) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332567638062) (lf 9150639028225121796196) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3244369) (lf 972852293282758664) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 972859988789870604) (lf 548899)) (node (lf 129754989985965) (lf 9371756720948718764056) (lf 792724798848761894) (lf 129754989985965)) (node (lf 122609976631447) (lf 9150611975841031946284) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192107217) (lf 1130491476527284232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 12080021511) (lf 5903633724897170210836) (lf 117108525703317)) (node (lf 8120508441) (lf 6862963500321660567580) (lf 882809985535868990) (lf 8120508441)) (node (lf 6241820749) (lf 8633995063081749282874) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 1130522264463933472) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 112162266251316) (lf 972859988790034454) (lf 18143888187405)) (node (lf 14295867589) (lf 8855446047466539712540) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 9371954907919625748556) (lf 7181492323) (lf 7181492323)) (node (lf 3187075) (lf 122053643190346) (lf 3187075) (lf 3187075))) (node (node (lf 15503532199) (lf 131956428636256) (lf 1071978764487606298) (lf 15503532199)) (node (lf 6375989319) (lf 8855464068462118993960) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 8634112172065223917654) (lf 61030076604459) (lf 61030076604459)) (node (lf 3195179) (lf 720650712136286216) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 792721498568917004) (lf 79790579942186610048679940)) (node (lf 7583703085) (lf 8412670144302153367576) (lf 8781650069469870669862) (lf 7583703085)) (node (lf 66526426882073) (lf 8633913994989921583156) (lf 66526426882073) (lf 66526426882073)) (node (lf 974931) (lf 87968782221324) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 128653061865496) (lf 6051252713483388846100) (lf 1677910037)) (node (lf 137451705688242) (lf 8043591149838238384156) (lf 1071964470836527172) (lf 137451705688242)) (node (lf 53332690034767) (lf 9150548933142830039098) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056427) (lf 1130517866820010022) (lf 2056427) (lf 2056427))) (node (node (lf 4228112411) (lf 119859250413626) (lf 82470352011286) (lf 4228112411)) (node (lf 13356277897) (lf 9372062967922403770396) (lf 13356277897) (lf 13356277897)) (node (lf 1099008066820260004) (lf 8412679184486756958292) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 720650709317550088) (lf 3326217) (lf 3326217))) (node (node (lf 2751766537) (lf 139654620758136) (lf 7969849211738563002400) (lf 2751766537)) (node (lf 131956429430988) (lf 8633886968994110799916) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194661) (lf 8855464095949909688410) (lf 7584194661) (lf 7584194661)) (node (lf 3277113) (lf 8781397851398063046664) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9887797121271134789636) (lf 3408241) (lf 1071947978161569804) (lf 9887797121271134789636)) (node (lf 3557187621) (lf 8855419023669752184856) (lf 936857579513495594) (lf 3557187621)) (node (lf 14564384921) (lf 8486457135990288580660) (lf 14564384921) (lf 14564384921)) (node (lf 2056419) (lf 1130491477466808342) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929301) (lf 131951865233436) (lf 747678906970325012) (lf 88520954929301)) (node (lf 12685058205) (lf 9150422815860589019164) (lf 972891875701358672) (lf 12685058205)) (node (lf 123160269373654) (lf 8855473085556978401338) (lf 123160269373654) (lf 123160269373654)) (node (lf 2007277) (lf 16845176874) (lf 2007277) (lf 2007277))) (node (node (lf 15033704600) (lf 128656551526476) (lf 90162772344858) (lf 15033704600)) (node (lf 58829979639883) (lf 8043591156435308150824) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563297027211302) (lf 9150593983432754987092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 7010429355525432049672) (lf 3293461) (lf 3293461))) (node (node (lf 96768365985928) (lf 6346436649659320827928) (lf 747687703063347236) (lf 96768365985928)) (node (lf 121510599237843) (lf 8412634126500250615852) (lf 121510599237843) (lf 121510599237843)) (node (lf 8855504637150434525356) (lf 8634112177562782056544) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5436088337) (lf 3539321) (lf 104460584468492) (lf 5436088337)) (node (lf 16577454247) (lf 9150638986443679940632) (lf 8191210149419573297200) (lf 16577454247)) (node (lf 104576584825608357357961290) (lf 9371927873127721943092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 138001997414426) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029859676187) (lf 139649252048936) (lf 936830093333495828) (lf 50029859676187)) (node (lf 4228259873) (lf 8855392004271011168284) (lf 4228259873) (lf 4228259873)) (node (lf 123710025179297) (lf 9150539935839179931724) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358887647) (lf 134702925692990) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414891845003001860) (lf 126458199326806) (lf 1071953475719790618) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947084) (lf 8412670153098246389800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 9372062998708729348180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 720650709317664776) (lf 3522845) (lf 3522845))) (node (node (lf 33538124898341) (lf 7822194189957278826520) (lf 855774094120435748) (lf 33538124898341)) (node (lf 52232641470535) (lf 8412679162496524402732) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735783) (lf 9150639029324633423974) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424597) (lf 720657306387382284) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 2483101701) (lf 3473761) (lf 91262015455244) (lf 2483101701)) (node (lf 4228259887) (lf 8043618169236979400728) (lf 855775193632063526) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 9150620983040286703660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507191877809) (lf 1130507969201946632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 116558702772373) (lf 85772107743256) (lf 675621314945531924) (lf 116558702772373)) (node (lf 33539064487979) (lf 8043555121041219354652) (lf 972881979022852158) (lf 33539064487979)) (node (lf 14832853205) (lf 7896161328929044070458) (lf 14832853205) (lf 14832853205)) (node (lf 13872496543863466164312) (lf 137999715483684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103914654638229) (lf 123157382692916) (lf 792716004769005590) (lf 103914654638229)) (node (lf 125358554316997) (lf 8634103132980131954716) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772459235) (lf 9150611993433217990732) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 999913474338046032) (lf 3252619) (lf 3252619))) (node (node (lf 2751782949) (lf 131956697071716) (lf 7231871362397781671968) (lf 2751782949)) (node (lf 53331750412365) (lf 8855473075661373751336) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133265261412394) (lf 8855491115348650704982) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375405) (lf 738665108498317320) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061028098951421958) (lf 3359083) (lf 972865486348091404) (lf 9740061028098951421958)) (node (lf 11879678120) (lf 9150539907251877609496) (lf 96761989693482) (lf 11879678120)) (node (lf 66526963769369) (lf 7896125296833490157620) (lf 66526963769369) (lf 66526963769369)) (node (lf 811091) (lf 16844668940) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 92369446043676) (lf 7010483405318030360596) (lf 48930482233367)) (node (lf 4094124077) (lf 8855247889082935050268) (lf 8781587036667273412678) (lf 4094124077)) (node (lf 52232909938767) (lf 8855419042361449857082) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007677) (lf 96764875374634) (lf 1007677) (lf 1007677))) (node (node (lf 6375858207) (lf 126456320278586) (lf 1071939182069088278) (lf 6375858207)) (node (lf 14564335813) (lf 7895981175048344272936) (lf 14564335813) (lf 14564335813)) (node (lf 1892455) (lf 9150548947436481200212) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 792708304429219848) (lf 3260685) (lf 3260685))) (node (node (lf 7046832169) (lf 6862891440528599253016) (lf 882793494874718240) (lf 7046832169)) (node (lf 6107619411) (lf 7527109346167288709164) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 8855473103149164445786) (lf 7315693613) (lf 7315693613)) (node (lf 3473723) (lf 74771757088776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 385055) (lf 3359091) (lf 4966400012) (lf 385055)) (node (lf 93091568025196665124454420) (lf 8634085116382599184408) (lf 118753161986090) (lf 93091568025196665124454420)) (node (lf 16711885013) (lf 8043744285419708792884) (lf 16711885013) (lf 16711885013)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394327) (lf 98967321215016) (lf 999880487445282836) (lf 119307817394327)) (node (lf 4228341807) (lf 8265060165114212745244) (lf 1071978764487688286) (lf 4228341807)) (node (lf 139652943790294) (lf 9150639005135377612858) (lf 139652943790294) (lf 139652943790294)) (node (lf 1941693) (lf 96764875587632) (lf 1941693) (lf 1941693))) (node (node (lf 3422855203) (lf 117661971955796) (lf 999889283538255898) (lf 3422855203)) (node (lf 12175328519692063703115) (lf 8855247895680004816936) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 135805726941351) (lf 8855464092651374805076) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277079) (lf 675614712641273864) (lf 3277079) (lf 3277079))) (node (node (lf 58826892337187) (lf 7822176175558769311768) (lf 855774093314965540) (lf 58826892337187)) (node (lf 121510599237781) (lf 9371864818334892130348) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574823) (lf 9371999954911015813216) (lf 69826572574823) (lf 69826572574823)) (node (lf 3162443) (lf 8191246156226359771144) (lf 3162443) (lf 3162443)))) (node (node (node (lf 3422724115) (lf 3391869) (lf 108858631045132) (lf 3422724115)) (node (lf 135252682358934) (lf 9372062965723380514840) (lf 891809490222497840) (lf 135252682358934)) (node (lf 1126021967399051474) (lf 9371954894725486215220) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8523800663) (lf 138002668584986) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 116559775957036) (lf 855766396733440022) (lf 50031738707987)) (node (lf 4765294659) (lf 8486466129995403804700) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 9150548943038434689100) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099734106334) (lf 1130525565012131902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 139652339056726) (lf 1071961172301299738) (lf 125906229502117)) (node (lf 120960239378628) (lf 8265105207707556298792) (lf 120960239378628) (lf 120960239378628)) (node (lf 62129454227497) (lf 9150566962934502342742) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277089) (lf 855758700152045576) (lf 3277089) (lf 3277089))) (node (node (lf 33538393350181) (lf 8855211858086892765208) (lf 999889283538567204) (lf 33538393350181)) (node (lf 65426780905495) (lf 9371909854331165917228) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654084813034) (lf 9150666053121420951658) (lf 139654084813034) (lf 139654084813034)) (node (lf 3424599) (lf 792714901499052044) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 4630618117) (lf 3391845) (lf 108856348983308) (lf 4630618117)) (node (lf 7449468971) (lf 7822338305145354944536) (lf 8781541983078813581350) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 9150666019036560490540) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837104) (lf 74775045685256) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10256524826167014998022) (lf 102264782405656) (lf 81366679240724) (lf 10256524826167014998022)) (node (lf 32439015923739) (lf 8633850931400998748188) (lf 7969930293024530235454) (lf 32439015923739)) (node (lf 15101305037) (lf 8486457139288823463994) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437720) (lf 137999849701414) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120958896832669) (lf 131953475846196) (lf 855766399552307222) (lf 120958896832669)) (node (lf 12027736546106338197510) (lf 8634112140179386712092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 9150621000632472748108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 118755511042136) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 131956831289446) (lf 87965896622112) (lf 26940786663433)) (node (lf 12396716465226540220432) (lf 9150666016837537234984) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 137454927315179) (lf 9372062999808240975958) (lf 137454927315179) (lf 137454927315179)) (node (lf 3178801) (lf 7969732104954111623176) (lf 3178801) (lf 3178801)))) (node (node (node (lf 42334217707533) (lf 3506539) (lf 90164919828492) (lf 42334217707533)) (node (lf 131953275011240) (lf 8412679151501408124952) (lf 1071953475719790634) (lf 131953275011240)) (node (lf 123709622509781) (lf 8633995059783214399540) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056437) (lf 16442277900) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 112160655638556) (lf 7969714097152671875092) (lf 18143619751945)) (node (lf 499741) (lf 7822257242551085383708) (lf 1071965570348154950) (lf 499741)) (node (lf 105784551419033653416149022) (lf 8855446063959214129210) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020074998952721350716) (lf 138001997414442) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2214830097) (lf 136351925076026) (lf 792721498568917018) (lf 2214830097)) (node (lf 118761216065732) (lf 8633850937998068514856) (lf 118761216065732) (lf 118761216065732)) (node (lf 61029942616103) (lf 8486484175180238897236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211535) (lf 999873890375270408) (lf 3211535) (lf 3211535))) (node (node (lf 92919941079177) (lf 8043483061248158040088) (lf 972865486348435488) (lf 92919941079177)) (node (lf 119861130461395) (lf 8412553061706957799468) (lf 119861130461395) (lf 119861130461395)) (node (lf 15906726093) (lf 9150639022727563657306) (lf 15906726093) (lf 15906726093)) (node (lf 3350935) (lf 792708306174345224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140957193) (lf 3539315) (lf 130849266024460) (lf 1140957193)) (node (lf 1098981675319574676) (lf 8486529178191163850776) (lf 114356189265962) (lf 1098981675319574676)) (node (lf 15101272217) (lf 8855401024664405458996) (lf 15101272217) (lf 15101272217)) (node (lf 958565) (lf 1130525562327777302) (lf 958565) (lf 958565))) (node (node (lf 119307280490633) (lf 117659019165736) (lf 7969849205141493235732) (lf 119307280490633)) (node (lf 69823216705567) (lf 8855355975473992138780) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 9372062984415078187066) (lf 53332689952801) (lf 53332689952801)) (node (lf 69826975227999) (lf 1130522265537675312) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6644129827) (lf 126458065109076) (lf 1071947978161569818) (lf 6644129827)) (node (lf 51132727140427) (lf 9150422822457658785832) (lf 51132727140427) (lf 51132727140427)) (node (lf 1108016365720846502) (lf 8855473099850629562452) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195163) (lf 7231799291609604079624) (lf 3195163) (lf 3195163))) (node (node (lf 10994736874783114616866) (lf 8412471985918548705304) (lf 90166933143588) (lf 10994736874783114616866)) (node (lf 9003002018649834406036) (lf 8412670155297269645356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 61030076833839) (lf 8855473108646722584676) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457357) (lf 999873890375778312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220629) (lf 3506557) (lf 122052099522572) (lf 1220629)) (node (lf 434217) (lf 7527028272577902870556) (lf 999895880608333872) (lf 434217)) (node (lf 1810525) (lf 9150639001836842729524) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 138004682096666) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404369013426366930962) (lf 125355869110316) (lf 720658408717680662) (lf 10404369013426366930962)) (node (lf 5570650179) (lf 8412697168098940895260) (lf 5570650179) (lf 5570650179)) (node (lf 8302034753247350751392) (lf 8855419052257054507084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9408965512754617893054) (lf 138001997447238) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125356406538405) (lf 1053962166686400519) (lf 1071965570347876378) (lf 125356406538405)) (node (lf 1062970472298815684) (lf 9150548923247225389096) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13282196222757368004648) (lf 8855446079352376918102) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 972852292208508936) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238059478307651596) (lf 7527082313574408159256) (lf 8781650068370359042084) (lf 90673421238059478307651596)) (node (lf 103367511432038939215052822) (lf 9150566939844758159404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 16845283370) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359067) (lf 81368826675212) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p40896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28269d987748e27211c3c9469d8d3a392c38981930ca6191c504803b01a24e4c13b4a09941238329ffc6530c8e09d239dc7e90f7e1cea504ca091cf93a3e0ef80470f2a203c39c4a0983761c4a34ec71304fe01fc32986c70c7e097c50487130d5e1a741458c7e98bb117c22784d08d3b1ac43578c690d5a320431f86470d821a74228846118ba134425c8e7a941301fc363863f0ca63a3c12f8a089d1f09fc3894a098e2618fc32386c10d5e282414793fe9cbb203c38d4e4f8d7e219443c88769c17397472780c91c15397605d80b71c1d389672e8e8f01663892a01c2fb06394fee30b85f68e471c8c3f84e65910e200643c88009be34ecc3c847138d5e1c4c474486790d2219a3a2c74500b91fb643c87ec9bd33a1c1798ed28e27500c38993931cca18fc329864f0c8e1ab436186af1cda4fec11a82db1bf209d40de818f1cfa14bc6f885691bd150160c78274a7f739b473286ad0d5e0b6c60e4e65a726501a389d4030d661abc9fd89391cd23994733821b02b21c4c0f24e658d8e18fc329864f0d861abc35981bd1cca09742979405185d501e363863f0ca6191c36086af0d6609d40de825d0d3630bc1418cd6a80b05a46625403a7264ff69fe8e6c8dd719dc25a86eaa8033bc41c68efca7ff1a6c63f53fba7f60b6c9ff4019803200ca9ffd3ff1cca1b1c31f86530c9e1ab436186af04ba320429781691bd14ffe16a86530c8e09d40de93fd85d639aa9fdd3931cd9220e442888326c51d2e3a588730e4d4fe6734858f1ce94fde06a803aa6134c2470653f58d621ab436086c30d5e4c149f653f38d660b929f8c64f0c8e1ab435785630bf54fbe10982151d3d4fb631385f6a7c34f8472681251c9d3a5e02e939f0f1d1e36438878c9c6b3a5c71a8e36a7d705642a3818ca7d300a49c2818b0a8e3afa9f3c8610f093a5e0fc81ed1d2d1ca64308728a7bf00a40cf93dea7cb009c02e93b1014d1ec644287b0a7c713dc0a753e1824e04b47314e3583d238d29efc015005d4f7675685471dfd4f6e4398732a7074e0c11952fb8c7a1afc97d8856a7b34f5437553d78cba4d8c9eac6bf25f6220a9e9d2e510394f4678093b91e311c4e3c787130f064e129c8c63d272220729e7c02902b24efc0ef8783279b21cc3c753afa75e1e129e5c029277d4f2639e88710e612c5654e8ab302d22c529d6c6b30d5e1ab466985d519991d1e1c683911dfd1c7e3ea805d0e3e1d1a38bc74100b91c3e02e873d0e821c3c38b87250f9e4eb401953c780ba0c7c3a093c590c21f3a9e1c789101e1f4a9e0c2fb1e154efe0ac8186a77b0bec18f53bb85f60fd419253b98d621ab420a84d6a76f0e3476d53b5805e000c04f47a18e6621cc3d047a38f4601729d9c8610ea94ec63aa93af90c21d023d1c743264e027a38ec71d0f45397e09681311cbd4eb6003831e970b11ac5c253ab90e21d429c0c02f00ba4e0439253a9908e1d8a9d3c10302914e96096809e8f0321c43c053a390e61d7a9d0c8710f954e7e439873ea71b4e343a2539d8e2e1ca401b539b8eae211c3c35399813e00bc9cbc75110e21c929cac8730e954e4e35986ad05c94e464428856a71f041c45c538d830a4e2e38e8788a713221c41cc87910714e1e3c4805d0e3a1d129c2c15903094e0e02e879f270321c439e537f87163c529bec6c10c8e18fc34d537b9116214e30487218e42214a9bcc66f0dd24b9e9738696a6ef0e541ba53758d5e1ab42fd53738e0617bc37c53718cd20c3c25183dca6df19a4221869ca6db199422b86988e471c8c436536b807207329b4c48d027a13929b3c0a904f14d960798110a6c719bc9a75361859e02349afc66b048e097a9a9c6bf09ce4d4c43b535d889a4d6e340869ea6b3199438386988d3f199434f535789ca19841d988150fde0f229aac4e30fda4d4e43c8812a6a319a41dc8445094a023c1ef534f8d4a1baa9a6c6690492024412f485b90b618f29a5c76b0fdf21a43f753498cca19f434d5347900e206c3dc47ff910a1ffa9a2c6650d311fce44287f28f5321a43d453438b7e12641ba53418d4a1b9c303933f91062214426533d8d2e138c99dc86710d2205299cc6670a5a1b541ee53378e021a6a99ac1c300754cce12c8094a6631014267532fa65e4cc42b485751a3d4cc6692856b1a394cbe68b8d150ade3442350c7090d410ab635982c905594cb635982aca657105426753298fa24c9e4238756a64b0b1c124825ca647197c29393218d7e2084434887aa63f1a6433e867f06514c7606a8148a637127c1bd53198c92195420d4001800e000418e841f073d4c5e33e869e87430e041d0480990e2202298ac45d0d414c4e2e686daa6231994350530f8cca19ec34e441f8f9621c43f14419883e192c20c530d89f613d436d530b89e213ac36d53099c4211ac71353078cd605d429a530589e6134a981c4a705a21b6a980c4a70db54bfe24286a9069a16ac97ec46f0d7e1ffc97dc88510e94be635485ab069a165a97bc865103f21e440f52f58d5212142dc92f383fa4bc635f879b10aa21f2977c49f0db54bb632c864b031e09e2975c6a9090a0d3423952e9890211c2973c86325cb221444152e3a5c635342138d7ea5c710ac2188d34a5c30acc15f8acca5bf16cc117860ca5bb120435484ad076e11ba96dc5b109160db296cc22f0b6607f234bc65d0d2d) (ReplayFast.packedGroup 6 0x1ac435684d707ce39842c483a11c8a3bfc9dc8e588b131ac435684d309b21abc2fb85fb0b124fd4a114e618d621ab426b83e7004a3c1c730840500f2028405d8f208b13089c35686af28b217dc2fe83a287431ac40ae86ad09a6136426b83e71d620874097802500ba1d0443087550e7e21cc3c7873d10e21f8c14e84ab0d5e39440ac81e5069a3914730858925fa17cc2fe83a1075a396e9e88e5aa5fb009429b9387033e069c7724e619e0e4ee47304e45825e39122c4c02500ba1cf443887e305aa194c32385891c0a3c1c78dd3b904f9381601286ad0d5e17dc2fd86170a6e51c478d45898d621ab426984d907390bf6758821d025e009402e874110c21f3c39f8873053a057425586b10d461ab4a3e94811c0a135c1f3831d0f1e1d7c006800f05fa03e40f281dd090e0b142c492fca9030a7435786b328ff163c49d547d9d620874097802500ba1cf443887e3053a057435886ad0d5e51f478a85f728d6134c2fe8f0b09b20e8aa3eceb1043a04bc012805d0e8221843e7873f10e61e3c3af815d06a23a92a28c0250d621ab418e943107393ac60ae947928a251f4112812f02ba009435886ad00ba1d0443087cf0eaa3b1c7588ebf2772394c26b807907ce101405080bb1d953ac617d8ea5804a1ac4356947e9ca3009435886ad1d4a4ee472884d700f20f9c20280a101763ac276fc0251dbe395405d80a4a8ff135c1f3831ca7cb0894097802500ba1d0443087cf0d621ab47638e9f28fe3afc9dc93e51ca551fe01286b10d5a0bec2a3832507ce135aa3ec15d28f23b429f2c4d700f20f9c9f25479825e009435886ad0d5e134c26c9479285217dc75f947d0bfa500c3e587cf10e221843f187410746017410b9456a8f31ac435684d7025e3c8ca3d947928fa4ee42028e9f1d963ae472980bb033e4e62a3ecebf07123b1aa3dc21704423a82a3cc12f004a01743a088610f9e500c75f86b10d5a135c1f3812f2772391472954038d621ab426b83e7004a500c7634f238d621ab426b83e7025e193c32386af044e17dc2fd856327723b1c74f94571ca608841c08e4580f24f920aecf2302ba017c72254738ace397e2a38ccc82bb3c8c78894731cbe3c8c792838d004a04bc112805d0e7e21cc3af878f0fb23b342c7829d02ba51de0f2800b01f1519635686b305ca3a8a77ed3931df9512e1758eda9e4711ac72f8ec728c63c5435686b3053a1b944a04f138e521e4272fd4651e263c44a25802d0d5a1abc35985f70c2e3b8479181b91d9a51dc0978e5f1dee09b40e688d8a8ef084c0dc80690d5a1abc2fd8537004a51d478294291d6605649df93870f0a0d3c430879103c951d603483890e1d51967898f190d5a1acc7669475025e5192a3acf131e2251a4a39d3931ded51c60d39386a77b0e0401293bca8d31ab435785fb0a6e0e040358025043a017439f874110e621843af878f0f9e1e141a8946f1e0a50a475994691e4551be012831ea8db01a402f8e38a8c3017439e88710fc60e7a789c6ad1e265182a35c6af0d5a17dc30b8edb0d8e1b0c359946a9e2711aca2586c70d5a1b0c35786b31e2617dc30b8ec71db651ae720820f03da23caa2dc2ef1d153c4ea2d821d08d604c401286ad0d5e3c2c035838500ba1cf43a0887110c21f8c3e787850bee17ec2fe853728ce3bfca148ead1e2651a60d393bea8cf0e140358025074612b4191545f87ce02b4055544ba8961ab4359945f28cb0b9477b546188d65182a25d44b08d6518e35694618d660b94778545f853a3b32a2ec64f0c8e1ab435785fb04da158a9c6d38d00b9512e14e944aa8b711ac76354598d5a1abc2fb94291daa185c78054579d72185c7645455853a0402a13ce571cb2381e1a894488dc31b94a13415d890e0a7435186ad0d5e1acc2c7846b08da0d4466c81e103ca0d5470386e1058a0572a29cebf28525142a12d425043a087c77594291df9509675d8ebf28525092a28cec7071a3b429fcd42527f1513e35686af0bee50a430b8f05070a3c02a26cef708d63bc2a25cec708d63b329fccebb043e3bf20afc025016602820aec15f02ba16e497d4e7f8d3a4fe473f54498b1e0d62a12c21d2849511e16292faa8531ab4357942886a3087414e800d001e04041a881e48e1f06e4012870e8e8f1d1c78383891e29511639e805c806f009401b5443a85a085c75d54419cd205649c3543f871639d2a1ed43d04460894751543d9d6a088477e543b85de3a0aa1cc05d0e7a21c43928032a86f163c65a5387a70e061aa1ac38d1d1550ce2c78eba90b321e442c863c802f00940cc8017005d50c61f384d909a150be0128030a85b08741098ed2a8570bb474854298ab217eaa13c58f1e2150961128ed0a8471b04361861f0ab23b5474482ef1dd54ed626f83a2a73300949da880f0f120614005800527314ed6012872d0eb24ed29bfc39326fd4ebe9d7818a8f7b211c3de5421834e3be2a0fc1e7046d507603c812d053a03e4a0493b30ec14e7e008805d273e1c42a0dc80f0f295056a0a8e7ea8331f3c18e5417880e02aaa0ac29d1da11f2643087c88fab1efc3ea53c9a7920172a09c3830e89504639f805c8e9700540128067020a00c43a58088a81f3ae414e8ed29c4b382c712540d804a017c023803128171ca439a540980f2027aa03c29d03b9392e24083b7095a11c23d9c8790f65)) (q (ReplayFast.packedGroup 6 0x3c521cec12f04fa03bc01286b10d5a135c1f38e0b287a017439f874110e621843af878f0fb21f3c3aa8e59073a39849dc8e45284e4f921cec6b10d5a135c1f380ef1c1604bc012805d0e8221843e78e590e7a21c43f184d309b20e7477f83631c793966012815e9c171ac43598f230ca30a74497427d81de0094328827d1dee3a8c0988ef11cb250f477e805d0e7a1cfc43888730e4a1f647058e249cb31ab435785fb0a6e3aec10d8e588ca30e141c08f1084fb09f407786b10d5a397ca1e8f070ca23acc75a87518dca261a328c12f004a017439f88730ebe1cf44388725025e03bc012875127a20a7408080030ca14f463a18847101a1cfc43987d9025e03bc7688ecd0dca130426d8ec71d960d4c196835d1d793c1e35886ad0d663c1478386e519760a7475f4e5f825e03bc01286b10d5a1abc35993f10bee17ec2fe85371cbe3acc74f821d053a017465d873d064e21c465487e3096a0e8a72fc12f044239660d1802500ba1cf44388725006600149c34e25a8923aea705c025000e508401947578dca13123a8c73d10e21c9401280070ca3068c019427d81de0094358864f0c8e1ab4357831907064fc4a1e856704fa3bdc7518efd0262151c02e8dbb1b6a1cf43a085d510e221843f187cf074612d40af427d86324fc4a1e8383004a04bc02e874110c21f3c0af874110c21f3c39f88730fb2191c18c864f0ace0e0c077827d28de19449ee854728923a7a328c74110c21f3c1c180ef0c8e0c64327856704fa51bc75a85451e4d09f635886ad05f60c6c7888f150dca36ea0afc319063a0c8c17d93dd1e29057609780ef001a0bec080829d1d8d03be0ae8e5f0d5a1acc172865102be03bc13e8eeb1da650a4a21940127c119460af865101de1ac40ae86ad09a6135c13e802d0d8e1b1435982fd0ea209b43ab84ed1c4a03a444f811f01e6225a3abc6c50d823c0420285068ea3089c077815f0ca2516413e940128a1057e9c9815f0ba209f4a00941882bf09f477e939302ba09f435886ad09ae134c3288e5901de13641f3802d1d463bac7798ed327a23b749dc930527de382c0928ef11cae3aec9f0834f00f205640af87510eae21c442387710f26051407981e49cb31b1435686c10d5e4fc417e84050bee185c2834651a72609f40ae86b10d5a135c26980ef1cb2194477e838728a350949f046518c8e1944a148eeb04da111c20e4e5984fa396477e838727265062a11c7e307455066a1e93e181de057435886ad09ae0f9c13e802527633bac9dc84051cae3bd403c812d01763c3602e93b1014139660ae8e378d621ab426b86af27e20c9c2fd40ef82ba1ac435684d707ce134c13e80251cb238dc0778f0d1dfa4e4c1c88ed327a23b7410c81250192017439e874110e2218439287cf0062001c18e4f0d86321ac40ae86ad09a6135c13e86470d821b0c35786510bee17ec78685370c4e4fd427693ad083a5174769942d1df251d47784edd8d621ab476e53d19de613b477a52fd86324fc276ecef3260a3a1a72cc3190d62057435684d309ae09f401286470ca203bc71b82fd1cb23bf43a38f0d043e4eb402e92fd1de23b7478553ad824a4f841368e86a5fb0bec1f380250e822184a0c4f0d8d621ab426984d70c8e19447648ebb1dbb13b4136841c9cb31b1435686c10d5e17dc30b84470a0d38de13e946304fa00940ae86b10d5a135c1f384d309b2107c77e83830d5e1acc17d831d0f961f3c43888610fc61d041ce8363069a38dc02e80f5127538de10f8e36883f0e0c35686af0bee17ec2fe82238a6e107a077c31904fa057401293f11dfa0e4476e82231d4a1f3c430874100ba04940778e8b05fb1ac4356930527263bca077c27d06324fc477e83911dba088c012815d1d4a1f3c430874100ba03bc07a81250f9621c439886c70d8a1ac435686af0d6639641d0801300920d3417e8acb260a047a752c39106321ac435684d707ce009475282fb25f9088e10f82231d3d3a961c88ea49dbb09f418c93f11dfa3c34a11802502ba1ac435684d707ce134c26c827d06324fc477e8f0d27a20e44323864f0ace3b749d6542386324f729d6c391275a107e191841f07454f461c883190e8221843e792fda7ba0c8a786c27d06324fc477e83910c8e193c2b386b102ba1ab426984d909ae0f9c01282fb063a1f2c3e7887110c21f8c3a083a3073a0d347408edd81ea017411194649d0317f435686af0d6633642eb8e809d632e5c5cd85db17413a0635993ad199d1cce00982fb06c6012439a873310c221cc3e787e528a109f60ae827d1cbf019c02f806b0d621ab472193051c65396618c86b10c9e191c35686af0d664fc42b38e59260a3a2c74a8e810b1e397a72ccf0b1e3a163c17e4e418d621ab474293051db90e8635886ad1c864c1474142fd8632193c32386af0d6651cc757427d9d620a74097815d004a1ac435682fd09ae0f9c1d092fd1dfe4ee42028e591e1a01e405d80a10eaa21843b080f904fa50a478a83871e164c1474581071c8109f616a86530c8e09f297eceb105fa0a7435786b3069e24ea790c3ab0c4d0e8614e831907120e0c3a3946b1e150bf6758821d025e057401286b10d5a01743a088610eaa0bf41d094811dfe4ee472c84d700f20f9c20280a101763c321d0c2fd1d620874097802500ba1d0443087550e7a21c43f182d502ba) (q (ReplayFast.packedGroup 6 0x88e74f80ed03ba0574012943d00ba1d0443087850062067c18c93e91da10776076815d0062032401292fd03ba50b402e873d10e21c9411183f300333bac751819f06560064774422381da057401280c903ba50b402e874110c21e140188eaf033e4e120eecebb01da0574111803082bb04bc0928edd0dc500c69c980c901de0094769812f00623b9c112805d0e7e21cc3af878f0fb23b6c7038eb880f71b9430f86b10d5a1abc6e0864f0c8e37142e9855f1b7500c60648ed3025e03b403d803128b101ee0648ed3025e380407780250d621a8c35686af0d6651ec750805d0e7e1d0443988610ebe1e3c3ec875502ba3b5476d84c11d72503c03d8ee082bb0324769812f006300c475c40ed81921b04361839501da189c1c383811e2a1ab435785f681db4e4c1ca80c90d821b0c328862301da03bc01286b10d5a1acc0ae93f905fa04bc02e874110c21d540ee86030dbe32dc2c4829d1c06135a0eec65127f20094077839501921b04361862302ba0bf4097805d0e7e21cc3c7875f0e7a21c439281dc8e6700cc002873285fb1ac43578efd1d76180c17e41dd9da250540ee4733804a01743a088610f0a067c0c246df8d621ab430186e51b8905761ca80c90d821b0c328862301de0572260c6b10d5a135c20a83e7080a3b7a111c217098103b69c9839501921b0436186510c4603bc01286b10d5a057436f812f0dc63bf426b84d30c0603b41f384d904451b7e32880ef01920e5436086c30c46057435886df1dfa180c4c146df8ca24fe4012805d0e7e21cc3c7875f0e7a21c43f1872501de03241ca86c10d86188c0ae86df053a077236fc6b10d5a3b443018dc507461b9426c84d31d9903b630180ec8ca303241ca858d8d5a1b0436186af27d9161e29b85fa80630094064942d00ba1d0443087cf0e7e21cc3af873d10e21c94077940f020200340018079063a00c4a2f8e548983009402e874110c21e1439e88710e4a3a7c0cf8033000a061217ecef10b1e36f20eec0ef004a1ac43598101196e000c0058033045a07720aec6b10d5a1abc359940f1dce32d465d85d5196d03b635886ad0d5e37146de85db1b6d032607786b10d5a1abc11380c901da057417e945328b20fcc77e89870bc226021f9c0ef07dd0bf60ae831907123c2c0af874682bb0e0c1c383811e2a50a477f40ed819203b40ae812f275a4e4c17e86e282bb1ab435982e502ba03b4064822701de0094a2c942500ba1d04430875506a2382c1b083ef8d621acc32843618d621ab476887511d750bfe35886ad0d660a743728cba82bb4e4c07680ef004a0bfc9fc805d0e7e21cc3ec86df1c0a009407682ff27f2017407786b10d6619440ae42ff844e009435686af0bee17ec0af94570a6e3bcc9e0821d278d05763a18847101a1cfc43987d901de1ac435186ad0d5e1acc7688dff0dca1d5c65d8dc109820fcc1f78ec705360a542c6858705f60d4c24592fa81db03bc35886ad0d660574097812d27261b8c72b84d7082a24bc7758e3b1de203b4399415da7260324077802502ba509402e873d0e8221c443087e30eaa0bfc1b083511c1703bc35886ad0d66162426b86511c070f9c0128ebf082a10147298ecb00f202ec05045898d621abc3598ecd1e4a0a74a1b8f1086c350a42c48f0485ff0094064815d284a017439f88730fb203bc35886a30d5a1abc3598e0b06c2380c75d8efd05fe3bc2705c0c901de1ac435994291dd6194475f415d81de00940ae8e0b27f2017439f88730fb21b7c702c74110c21f3c39f88730fb21d7c07780250d621ab471284d707ce0c74702800d28a938960778f251d9a0c047884e0b883e382c77b441f804a1ac435684d709a60f9c26c841e9c173b34a348f1082bb03bc012815d27f2017439f88730fb20d8436fcebb1dfa0c04778436181de1ac435686b3125e261c372941482bb0e5407786c50d621b0c0ae8e3b06f63bc416ec363128d057635686af0bf614dc07780250d621acc497898702ba0b7402e430185f6512217fc58f1c4a32d46e0835705fe0c0414f82990dbe0d7c1b092fa9c0b1d0443087cf28051b8e09781311ded13b61ca86c50d8204e426f850309d91b86743821d1d0513b635886ad0d5e1acc6588da91b4a076c16e8eba82bb1d0443087cf0e7e21cc3af93bd28de057477840c98d5a4fcc064439da75e017213ec21b2709032613e80c91de603bc0af83519dfa3bc435886af286626020afc6ad0d5e4fea064c27d01de194c32380c902be382c78d874682bf057c9bf8f25071a3c420afc6ad0d5e17dc30b8f1907163c2a064c35104fa04bc01280ef1c1650f402e874110c21f3c3aa815f1d4a1cf443887710d621ab426984d909ae0f9c25586530c8e391472d930509da3c6c7448f03019205140838e3c82bf1ac435684d707ce00940af8e6086a304bc13e835101de1ac435686af0d660e74371829d196a1b8465d46e39d9a03bc35886ad0ea10e7607786b10d66194476843518d5a1abc2fb86171d5e3b2411081591c0901ee0ac8351196a32ec07e810103ba0d4c2c585910dc6124c03e807b288d09f613e839d070e0e0471b8f14873b0e74751827d01de009435886ad09ae134c71b83e709b250f477e93b10d62193c32386ad0d5e0c6472c85470ace1f2c6dd8db510e21754a114e5f90e61f621cec27d01de0e741c383811c16) (ReplayFast.packedGroup 6 0x3242c481dd0666032407781dd0bc2188c14e864f0c8e1abc35982230aba0d440ae8ee683bb03bc0ee8381071a3c720eec0c90bc20a7436286b10d861abc359837b03ba24b449c834d124907769ff80c90d82162417e81bf0c7e191c34d819301de178414e812f03ba063c327863f0d8614bc362837b0a8e0bfc2c78e8085fb0324360858901de0bf436286b10d5a00ec180850709a50c0635886ad18b90bf62f082fd0d3a3b82077c0c90d5a1abc07785f70446188a17fc2ff06023a140318e32860301b40308e3885ff017439e88710e620bfc7428e9b1c72041c00e81f1008d0bfe71a938284471ac435683ad09a503be2c680c9a7fe00643278647019203bc70b81c105fe03bc9ff80c90032088c70b40ef81924ffc00c864f0c8e03bc71081c105fe03bc00c8e2127fe032411140ef81924ffc327864701de070411182ff866615740c842dd864e1072111c6c10d861874080c1c1047903be00c86af0d6638ac709858f053a24ea064d3ff00321ab4357815f285217dc2fd85fd0a6e03bc70b8ef11d0e032477982231dd600ac17d831f0f9621c43f183a3073e13841ae8ef506763ba2077d3ff0d5a1abc17f85fb0a6e17dc2fe942902be1ac409780ef1d8e3c2c16e8eff043a00ac1c1805d0e7a1d0443888610fc61f3c1d19431064503be09793ff0d5a1abc2fd85370bee17f4a14815f01de070411b83a1053a0fcc08083011d1a0194719430182be01bc0308e4282030a7410e81e7060204bc2fe805d0e7a1cfc43888730fc61d7c3c781e1280e002c0028101069a0fbc1cf8e4287e71acc44843a186023a0c7648ebf00de00ac17d831f0f9621c43f183a3073e13841ae8ecb06763af2180c38907023c02077c0191c2603bc7118e19043a0e0401582fb278d0bfe9ff86b10d5e1b8c17f8ef11d763a1c77b838b08d60fcc77e93f90b1e25fc1d08eeb06021f64439873f00ba018471d43f39dee0e2c00c8e1703823a1c0af94291de6088c77584ed09be00ac02e8743108e203425f83f507d2395c77a80d900750bfe17f82ed1d150bfe1f9942b08d61b8417f82ed1d291b861768e828a073a5c0f243f38dc64ffc31f86b10c8e1b04359815f07e650a428187330dc2070411b823d03ce17f434d87510e8e01bc7418e91053a11ac65c828b16b91d461768e8c8e8f017439f88730f1e1d7c39e88710fc650ac2358747276a3a0a3a3c29d280e002c08046e1843a1b847668ec908d613b2399c389289d140e36086c50a061acc0158ebf1e0a3c04744829d09be24c21f9c0191c260a741f9470f815a052236fc46d08d24bea351d45b1db519463a1805c8c471b1c36286c3041e047c2f0829d0c461944235869d85de3a42328c6b10d662eec17781ed1c65188e35886b31d0a38e4770810708d62b0a2c4c0190b1238522f0d43b1d7116261778e0e8a8f1b04361861d1e3a39247938363265d1306014941c85fb11ac17f82fc883f117c28343f38d821b1428180190d621acc9848e271c46383c26f8cb087df4f2402543a18032385ca2683331dee3a1c36286b10d821abc2818ef309be369217ecf250d8a1b0417e4361875a141a17ec50305fa3c721a8c58f1d02335217ec6b10d660a7417f8cb109be3a5216fc447029d0b76785806f1d15088e779806f1d0d03be00c8e0f00de388a018c0d1007500669c98019006239b2064c38928523baa018c03101dd01ee76d8eb90b1e3b9a018c01904460324111803100f502ee1d6862680f751ec00c86b10d5a39ac7378e6700d2067c03d84d7082a10147268e79026602ec9cc407b803239a4735819f00d2009403d8e7b287e01743a088610f0a4e12111c03100321ac435686af1cd639d410b858d0bf614dc73e9475025201ec9828e6283bb50b4a218eb8806300c4077c0191cfd00c60af80191cee00c40af80190d8a1ac43618e2d06f60b7473a4031803239b40af80191cee00640778031019350a473740318d5e1ab40af80310bf614dc064821d00321a7401286c50d861acc7338e751cfa0dec1c0834d034e249c4aa82df288103be35786ad02be00c42fb85fd0bf614dc064821d003200941c1841f00f6017439e874110e221843f187cf28ce39ea076d3a10e49032600c8e6880f704dc73d4019a72603bc03d835101de0fbc077801900be01ac03d806707420d84766407b80f6057ca36801880f70064018c06b00be390a00cd3930032032407786b10d5a1abc359803104464dfc03d80ed05fa0a7465a8cbb0bc2077217ec0192802088e018801927fe50a41f98eeb07123bc2018c01901921ac4356803126fe01ec0768223071a3c44982943505de3bc2111c6b10d5a3bf40eecf25260a05761778e9481db00640768f1d071a3c2a03dd3b71dcd00c600c8ebb1d8e0e2ca3c8ecc80334e4c077801900620fbc1a8403180620bac75d401981da057401880c90032510c35686af00f60fcc2fd94290a6e3bac3878ef880f71ab435785fb285214dc75f870f1d9d006611180ed02ba00940ee943d00ba1cf44388725006201ec00c8ef280f7088c076815d004a0774a1e805d0e8221843aa80c901de1b0436182fd1d6a394403d8eb285fb03b40ae81dd287a00c40cf802500ba1cf443887250e65088e076815d004a0774a1e805d0e8221843c2803104460bf414e8ea31dfa067c2a393be85fb03bc35886b3125d)))) (q (q (ReplayFast.packedGroup 6 0xba60aa825503be05ac170c77d0f21088e90c83392441057e111802902be49ac8b592371dae3b64831821d053a04bc0ac81e50f221e4c9e6941b27ce4ea43de8739031a0b8433a897f234a041c03082e901fa13b42c39411097a000c0fa85e30dce012444384850f4d25fe93581591262436410e829d03ca1e449f381850326057449cc0db007524c6084827a91031f2c40c84e282bf22040af487b8206042486980cf10f524b63f087ca82bf057c920492589e6053a440c223042a05644409021112307b444881de9103056410a888111231e449f3819d030922169f3827c910307940ef829d03da41aa43fc1e702f121f627784f724b20e1492a487ba66621e6055868d04e909ee03a84ec84e709cc326827a90ef493417b8545031621d69e1831e90e71ca401942238446485a2c3c21d0b0d21c60149386873b00a41ce48698d4a4f62000c383000113b610e84ec90c30e149da485f80564faa42ec38b27751d2e03a874a90b71a949eb48578cca4c7a42ac21b279d212e35293789093199498a4033804a00ca017c025005d00d601280348b2f1a9c2cb45998d4e16622cac6a70b29164e353859288df1aa423745258cbe14920c2c02903090c860158320863f00ac18f431d80560c72192c02b06490c8e0158322831300a40c4418d805206320c3c029030d062e014818a814f009c05340a1804e0282051c0270145029601380a4813f009c04f484787324b6a12bc66304ad0f3633083cc879719841e543c98cc20f22373c6a50dcd0a8635582a088e71aa423944718d5211c2421c6a925d10a9e35582a6854b1aac15242a38d560a8a1e3c661078d1ba635286e88ddb1a94376483d857a4b62293c65f0a4d148632f85208a47197c29145e18cca178241bc86910b520b6434882c8fef21a43fb482190d220823d3c8790f4d1e6643c87988ed321e43b4471590c21c523fdc8610ff51df6430877c8e9b21843a6481b90e251123ebc87110851f1e43887d68f8b1f1c3e247bb8f8e1eea3d6c7c70f591e763e3879c8edf1f1c3b7481990362062403c81b100d1fc640d87f08fc3206c3f0476d90361db241ac855107920be42a882e8fbf21543ef482390aa208a3c4c8850f1120ce44288369053221441447bf8f7e212a408c7bf1069203e3df88108fd31efc3f4480d901e21223fec80f10651dfe407877e848b211c12247d9908e20323e7c8470ff91ebe42387ae8eef211c3bb471b90e61c6a388c8730e211dee439877a8d7f220435f47cb90fe1afa3d3c8770d7d1e9643a86be8f3721f435f479590f61afa31ec85f0c791e3e42e863c8f13215c31e42458f4e091238dc7a50489004638d80108e331c6400847158e2a0042388c711002109f6014827c8f0b01e401393a48d3b049434e47638d52392a375c6a50dd51d7e33e936c8ebb19fc9b747578d5a4dca3aac2c726991d4633293368e8f13bc99846a18cca1a823a1c665262d14be333852e84c319ac13042638cd6098a37fc6ad0dfd1bf635686fc8df31ab437c46f78d5a1bda37dc6ad0df50f7e33483de8b431abc2d044798d6211e223dc6b108f511de35884768a5b199c29645358cce14d2298c6670a6114ce333853287cb19a41f243e18cd20f821eec66907b90f8e33483e28b3f1abc2cf45a38d5e168a2cec6af0b39097e335825e84cb19ac132425d8cd6097234dc6650d350abe35982ae85571acc15542a98d660aa223ec6b108f91d0633e93588e7f19ac992473d80323882399c0191c311c4e00c8e288dc71c1436d46e1839a05e2351cf5102123cea34ec075020a03e234cc38f2871194e42a879a8c9f01a4012939d0f21047603493de8237047436c811a87430e141c783a08bc311342f04623882a49322f0c67f0d3116262c48107020a3ffa2c4d035021242ea2c3c29d03ca1e54407873909da000c023454783be1e544078739274e011a276c12f053a0bf617e80f887e71ddc3b9884710e61e4c3af947687434934199925486a317341ba4301825e00a4a0442fd85fa079217fc4d309aa0ef423d42fd8e261d8a111c2eb241d05760ce815c83bb04b49cc415f85d648da0aec1a31f7d04a625a8bea81df0ea41ba40c990e21d7203dc0111cba1e2202ec07b27fa01ec73a93ff1cfe50a473782fb071239b4734821d003238340af8e7700ba088c731405d80561ab4357812900de01743a088610f9e161c18f407ba7fe0064363863f0d62194c32386c10d86032403d8e171de23aec0ae8ed303ba06fc34d8e9d041609740f482fd08d63bdc9fa8efd0b1e03ba17ecbab05062ffa0eec07b019200640ee8e1682bb00641118e1680f7032409c93ff0c7e1ac432386ad0d821b0c17e82ff053a05741a881bf0d36512c18093050c4e4fd417586af0d663b9403d8ee71c8217fc66a43018ca61b1c31f825d053a0bac770846b0601057606486530c8e05741a8c2fd00320bac70a42ff85fa0bac75c42fd81924ffc17f82fd04460a7400c86af0d663884a3f8e2a85ff03249ff801905fe088c71042ffa7fe032417e8223053a0bfa180c6b10d6632e41418c2685ff00640af8e230d8a1b0c3598e0906f60d8c49342fda7fe032400c8e13044707040eec6530c8e05769fb827681df3bf475d8ed30032385c36386c10d861abc0df861f1df23a74105860103d23062064c0ef019237a2077c0c90d46) (q (ReplayFast.packedGroup 6 0x4934098869883171c94019406d815a06748b282150316467c0368125019602d492b910d0156505c2049259249a0e3c72b839c83171b84056819d22ca08547218059026204b492c910d24b621dc92a8605029e13641d187e727ce062c2a28623015521de19c833310ee4922721d057015a067410a8e43221a496c72c924d06660cd4197925524920a341b5931d029e1284350837712a539667638545073a0e0c1d0839124aa496492e84f30dea052c729ce532609390e10a8029017a495c19d924924b60cf419a9255249a0dac721415b823a056c179919e82b704740ad86e180c6415a0adc15f044604740ce9165042a056c7db81dd221a415c009802f0e4e4f6c9ca8e5900b204c492c8e5b019e434c03a81090112011c126825503ce1b848ed4e5b833a3edc009802f0e4a1e049d0821503ba44340c2800f01560f9c20a831d249939660ce8fb7002600bc393939527b61c94064821503ba443401482d51036396406b80cf24ae434c03a810901f603e4044808b0092011c1da8483056a09441e285b905421edc3dc87df100e0db41c2846e9cb306740e688989caf151492d4e5584e209a432d4e5389360bfa728c5170b41056e0af8223023a06748b2821502b60164098812d24b2443406a827101560f9c20a924d1122062c9e183229c9709542a1c04701121d3439a415b823a415c111916502be0b542a180d501b644340ad90d28a8704740af8223033a459410a8543067a0ccc92b924d24b61a542a28e4b221a09c434f8a6f14d6393628c85629c971e149cd818a8a8704740af8223033a459410a92550a8609c40558891073a0e0c45683272499224692d8545249a0cd492b869f0c7b1a544594543833a0854014910d0f0a1d64993938b0ca2062c1c1925b0a6e22bc926860506521a3413c88b10cae07ee2dd85a082b7006c0848075033a3b0476282150f0a1d4c3ac93db272a4e8c9c580470112022c07d80f9030a062c92d81fb04a20ed4150815b0a8618f208ec22302b20854448811d2041390e302838328c138b637a85f890e707c44394e138026017c7474e0984860a82111d15d0446481a504c4dd07d6051450480a097d7151442a472987ea029a31ec7bb0c790476179811c8c9f168428b8180823b088c0ce822302b2084c7098069023a40d40f6801303be1e443948e29005d151e9f38bea850f0564711411d9c2601a41118159042604742a380ad019e38640f68013050d151e03481590052084c2a3864f019a02e483e900b0156505c13e840920fe4e2c70490748c9f01a401b411d9c26088c0ac82131c5a02b432781ed1ffe047471cce230e49193e056864e9c5b384c11181590a8e3ffc13e938b0e5a38ac08e454780d2084c0f680130a8d38ae0618ffe9c5302b401480cd017246fc87f80ab282e10248e0827d237204c49c58e069c471e040c2403784fa4e2c39680368c9f0564109864f03bd384e11181590426057c7098e2d042638e40ac82131c5602b41098e4b1c520ce419e83331c4607b4840907320fa41d471282f7017a15143c5900b0faa390c0554e4b815a05641098e2303da42043028e250f061e2c9e687e910220794149828d029e160426c853f0746420c1c2907f1c931bd41724e2982b2084c714907a9c8b0bdc2a288752795390e1f383209c8300a409680bd04fa46fc9c583350e8a0e0c8dc4885910a1e4271ec0c527c63f7271dc1311fbd384e11182131c2638e602a807100c641ec79d90811c4a0ce43c5907306661f5483a854505ee0c7a71bc5e71fc538d670091289c671a1437b4e13844605641098e131c5b38a481a4e1382b2084c7098e2b9e7638a60f68e209c4f3cec351820d1ea1385e3e286be9c27084c70980db1c2e045c71381ed1c32420471280ab0f0e0f9c3e7814f09b2111c83e843d8d2a10f2713c89b18ba22ba70bc0db0291384e70b81491c4607b48408e13029e128409086d70d9a0b3c42480bb14e60a0c5054e2582b20612709ce13029d388e0ac82131c43077c3c893e70309385e06a8e1903da385a70cce012015385e0ac821303be506c39c8e012126402c70ac01b0212011a709cfff0c0a41ec19e833909ea41f41f29073078a228a106c01b008d082610686d70411383e1d486269c1b380487f46f18de20b92705c5bf0db538260988e07871e1d12702c5450645380e8498e0184fa4e6c3c24dff808e00140ef4de980f204946dbc7352766027a65bc7ff095e11ba143c1df1e2600ba111c223050d31762e0820e90e700740aa8e8e850f0bcc8cc4223a09607b4031822318ba064c49c90cf0212006c023873527664fdc01d910b015a1e12111d04b00c607b411190cf0212006c02387350e520a1c7d380c3005d0a1e82590cf0036018c08480470e6a4ecc14380ad01aa1c763c2910a850f05240a784a102421b3416782d1109223c448382871135088e825806304463e9c009871d015a033c5ae910a8e3b018c0f6871c8f3f004c05c8b5c8e3b004c0a48103008e21cc39a422380c607b410980db244e05240a7810304464e843c681df001e001402387390e3a08cc3029221067a13cc1999223244a486c1c783e90639088e03187310f3e011c119801f0c0a088a62ec1b51f4d2fae09883850e2d2eae098881a96bb00bc4bfd3970f091ef6380930e8bc71c1434284cb0ded12f636e85e72451) (ReplayFast.packedGroup 6 0x744245823b01f203f43d2861700fa1ffc91084df08dd0e46903806d22ba056c7d3904b12fe017c02b9199024a004c0128eab1d4e381439287270e561cb440d93db0eee1ff40238049028a079c0f981f509160e5c11b823b0f4e1e6c91081930bfa185c40987df0c32489c914836d0b3e233445783930236023c271896108620c242c1405780da481c0ad904b074a015c8ae8fa712fe017c0098ead1d52282408c8117285e1c9c39793db0fd2011c0f382370476064c2fe839124421d1e30d86190db50e4602f915d0f3e442c06782690156053c99684d905ca0e8c26583852449015e8ae8fa712fe017c00990cf00ea015c8ae8fa7219e01d4504897f00be004c75688731c0a1c94393872d0e5e1f5c9ed93950ffa1fa402380490116079c0f981f5046e08ec0c985fd244e381c910861724520e4402c81310bce489436e84f31ca50e4606490cf00ea3e9c012881b01f60e4c1c88467244a486c2798747029e4cac0734e07891e017c0128eab1d4e1e7c1b5910b1c0e01641d184d9029e035c91184310f2a160c2c088210a161492703c0c9103603e41c38385052648a472492249c0b017c009942e80af015ca1787250e4e03249ed80f903a2011a504c97f00be004ca17872727b6011c0f382370326489c0a6814900be1e7c88580d724461a84703497f80be004c0818107021246648678149019e442c4bf942e874b056c7d3904b00be004c903915d242e0e9425e8725285d0e968ae920702b63e9c825805f002601b4a1781072332040c90b812f053a087402f80250e4a1cbc3c6881b0fd207840f38045047617f41d292210c2e48a41c9876524490e961d284d902991d96279814c8ec3128c36d44bd853a0874064878d097a002c0f246e1839608da25ec29d025e03e20add20722ba01b40ad8193209612f48cc8125020e018417692170dc2473c99a876101a2037c885922300f228249128765043e48a437a8e05046d381e34a88d09c0b08146dbc2e510ff092c996476580c2049408386e1239e4cd4068910b00f2037c9118de90326507c0238dff003e1e4490c93b3065e02841f6921a8ec301b40ad904b22ba12f48cc810703260184867871d80ea006c38e87350e9a09fc04444bda096064c9038939219e01d400d81090eca485c11b823d03ce17f49fb910b025a21fc39a8761108a011c07c805300aa0194149922105ca185c25e487fa7661e123b2c109003601d410e829d025e24c407c81550ec21d948e7874d283602240f0824d10fd202616887378b8e0842370c1b1244d1a7610382050b42195c28b825f02fd056e8ae920702b64664825806d0dc21a748e781c3020e1cdc3b9c8b711d202340bc817f040e394239bd19920964574083811b116d1c76a0f80468d3b0184083801d03e221cc023869d0e6a433c9d980d10e391b868cc904b00c245740838125266a473c0aa801d03e2489c02387350e6e1df43bb816d028a147c90c833b06721b8234ec15500ea008412a811d0e921d3c064877f0d3a07440b546e1a442138491142e182aa077c170816c8d3317e42fb82158a3216820f1c44107724dc20adc06d240e45740ad904b03c6038406a80db2446442c867821500a601949108223239e070c11b823d244e081c30b861b0d2a0ba62cf9311134d088e00d82e8842b042400d80792446085410f92290446473c0e1823d0c2a489c988869511d9088e00d81f11c95085603c812d10e6473c0e1823703ce36dc02341e3a66a05240a791cf020613640aa801d03e2078c029806503be48843c883390efa48640b6851f244d078e0f8801d02aa21cc023805700b6087c39a873124524ecc3c6880903c60a4c17286dd0dea1e14912910b09860f9c055415f8e060b920add20722ba01b490b904b02b6473c0aec1c327ee09ca0adc12f053a08740aa801d03e207943c893cd0efa05b4913851f24320cbc19c921b244200ac0328383282101b6036920f22d648dc014821b02be02b40ad8fbf02ba033405c927d2226418ca0b80ab00be09f493f8409271604c4703927482b7483c370920f02b6015434c923682b748dc90780ad0ee6444c0ad821524ea02ac1f3827d0f161f54111832290ef1efc3c54215815a086c01480ab04fa10549c5927f02621d120adc21b02b649ec199928124ea15149e5878b01561f5410a415b82b602aa3b9c21b005204b405e927d04fa0cf419a938b24f6504c93a415f80da483c0af8fbf02ba48dc01b805f20c5188e3c0827c84471514940415f80da483c370806d04464694907923702be1dcc02a806f0c451dce907916b234a0494831810704360564940877324ea15149e588710f060e441c793cd250649fc0f286f505260b923b9c333066a0cbc93d927d24e613841b5801f028a01249ed8772844701b490782230dc30694940422380da48dc907822300aa1a6683180650c4749ec19c862324e50ba60f882e88c47086c19992811c8a49d2111c06d246e483c8b58e01222603541118059026249fc940827d0f161f5405583e7082a381493a4321821221ca111c0d5043600a413e878b27161f543a29281015608561f3815b24f60ce4199927324ea0bdc2a2832082b70e0c1c29275082a49fa08ec02104aa0222036c15f044600a410a811d22ca06740ad80ad00da3edc03480cd0172495c88690570156505c009840924b2))) (q (ReplayFast.packedGroup 6 0x5c01b80890116094c1289057008e01242dc848f03fa1e5c3d887ff054203e407f8131076a11ba00bc10920ad002e08e800322ca015c03692410442068c00b91db03ba44340978ec1044e415c009802f0e4a1c9c064878127b60614005816d008e03e407d8049052a4bd20b6c10710f6467a00bc1531c72005a08ec00300ae01b408e815d1f6e459482b816d046e08f42e3857d0e9e084499a8773266a459482b857d03ce434c34e801b1512011c08d873501aa4ecc3acc78522191d3e2e386cd05a20b345448a7b0506168454585818c921a6a2bec109020e434c49c919e82db070c8ed925b02a600740b6910d0e9e434c0688271112206243c1878b27b620443ac804703ce08ec2fe857d0b02147c34a92490676495a3acc103020e4c748cf474f803a054c12a8109006e1d3c3bf87fd02d605bc0f3851f047649242fe833b065e495c92686950a8a16020b6c1c323b600740a9925b0f0a1d4c3ac875b0ef64e2c3f481850312016c2a2924d0666495419792490a3e0dac0b6839f03ce17f411d443d848e097208ec00300ae04740aec1a524b50476001924100da3edc8b28057087a476c0ae811c887b04bc110802902a606143c3938b264e1f3c3a28301221a0bb48cf80d5029e136443e925701560f9c21e925a823b0bb48cf403780ea0472001c0570006068c01b471d870e420a327c6850e0a132c37d42e9a07e24c486441d1a01624c484940fd8b7e1682001c05700da000c07e8f7d02b6408410d815904fa07443c19155279a070c65b40fd81fa0fcc07e88771f1e04940ac821b0e3a3d8c79d81071c963f8470d828704761dc4327814501a63f7434a84e11fb6186430b861b05d1386e10d815903ce388243bc0fd07e603f47f080fd1cba04c47ef805904361c747b182870e62386c79d88731f3a387439e85e50bfa08ec0f38e531c4d179610d82870fc6398c0a687d70dba1bd47f1853f0bca21dc9e54e6389b213cc1d18fda9cbb086c07e871d1ec60a1c0ac8e1b1e7621cc7ce8e1d0e7a193c729c0cf029e052445787d70942045c38286db040e16ec11d464f8e921cc479d88731f3a3d4471380750036079c17e808904760a4c12682e5030209c42e187510c9e0a0c4d34e1b8206052406786a28e3b38041f9c1a51fc1083630b8fda81fb0fcc10680fd1c36394c0c980310236064c10d88730e3a08dc34e88cc8e3b064c38e90c89c37086c0ac8103020e162401880d10326070c04a9193049a00740f882870ef205aa07ec20d0436386c4398e5d1cc6064c10d815901fa1e12731c1a5225d387e11b823d05ca081c70f4e618a2e14b272ece591cb7070c99a88b70ee6046a72cce01220d386e08390ff1c0238560d291c2841b086c10680d5263a053c08187d710e61c1499a80ab1092111c8fc88b30d2a47d2106c21b02b208340c98939046e079c0ef879128364ecc39c8e151c071e14849420d84360a1c398897f10e607d488381c3127208dc84981e7041925fe08181090292036c70143f392fe188c1f98e1b1ca7392c068811b007222da725c21b02b2225c457827d0f064f340ef81e704761f5c724c5bb1c3f17b42cf4e1ba06a086c081858901a2025c05583c107ce11040a0907d050e1fe421d4cb7a83e077a4bfce190c47069484043f387e60354311814e8faf0b943c9c2cb10fd188e055844721021a8431e907c8b0f086c0ac8029271912f6143874883eb086c0ac81f51c010fce805821b02b238640fac785032603f63a98237279a079c0ef400380ae01b4001917101fa3df20e8c21b02b207c40ef879127ce09f40cd918681fb03f4176914481fb086c0ac902103a243e406a933522aa07c407e41d18436056409981d1214a24e40c981c304fa45543c181f1279a077a0e8c073013e1d649c5827d02b706948c340fd832e3882001c05704360564014806d03a225fc0ad8a090c46386c70f8fcd1f1e0a742768587097a0fcc0f2800300fa07cc0fa8731028a1e4c9e6804909164ea4a0887a5196e03f2311c21b10e61f5c8f781c3266a1e7c01880d902364a5c26f821b21ba01d400d887323de2a2434e8e490c461d22724c089011609341e2864f02f614ac94747d7843621cc0ac893109820e5c3eb80d1266a0bb48c94a098436056408181070b123e3c8d6829d03ca1e449d9877d060243fc0688031266a02540c99193049a00740f8816a92ff086c0ac8e4312fe3f3414e858703ca079c3c893e704fa064c11b497f843621cc4bf91ef03864fdc3cf497f8436056414e8931098207943c893e71412035499a897f2191390e10d8159020604247038fcd0d460a740f2879127660c047b180cf0291381e70390dd1272064c700931d2235381e10d8159053a07943c893b327ce0c0498e8a09a12625fe1c889388f3f1e7c88d47d785da42ea1cbc2ed21fd074679d81d100ae086c0ac906b053a13b426081e500ea402c3c88fff072e00c23cfce0109bf069494d41d180ae074426f872d9f9a0bb47c744df843605648358589053a07943c893b327ce0c04805839100610e963c88397a7ce0e460c9827c83a3040c79d805704360564835829d03ca1e449d98301263a402a0adc12f024a46b202bc06d22ba481c0ad8fa7209625fc02b91990722087c914812500be004c7558ea7285e1c94393872b01924f6c3bb8047009205140f381f303ea) (q (ReplayFast.packedGroup 6 0x484168823b0c2e056e34386f682ab031494b405780da004410d8003015a015c0aa873d1efa38747ed8149029e040c08c81171e7621cc7ce80890fae1c1436d8207046e08ec0c985fd0c223f847f183870b0e179471d408984360a2404441558022086c00180ad00da4cd449c819302aa45548c39021003a07c417088550a3e15148bc832f22f5055603689390326000c05693350022086c0a481030232045c07c809f0fae053c38284d902aa21cc8f9815b220e061e0558185888e05ae26584fc82b704b405e858723ea0e1427791f682ab086c14387e32726056483d8e3f0db638943c193cd03be079c11d85fd0c221c741d140f99272064c00bc21b002d027e10d906b23de4a6c00e81f105c2215428f8545251e0cbc948405780da004410d8003015a005402b8f7d1ea203147ee81490206053c79d84a109de21cc0908fdf1f3a08140988385046e064c2c3405780da000c008821b015a4cd402b90a5011745540cb82232041015e0368003015a4cd4008870f00a21f5c0a787050942048436b82d1059e08ec30e85ed05022472028c21b02da032401a906b064247ba01ac159032e0ba200ac21b015a3f6c874933523e6065c111907a8023000c0088fa7002a031c8cc4015800602b40088fa7019a488c05c910b05be02aa008c003002200548cc806f24420cf40659222802b0044029806d000602b499a91cf002a433c49c81932096489c032801d03e2488417083390a3e486200ac011000602b482580652442053c27b80c5244500460368003015a4cd48e7815522ba004400a9199024a032c05a922322160cd419e921b244200ac1c18035242e02ac13484410132013e04b8037859e097201ac21d053a140a00ac06d000602b401d8193266a473c0aa904b003a07c40a48103008e1cd43be828102d500460368003015a4cd48e790cf004245740aa904b03e2042402387350efa0954144816a80170bdc0b7877f0021000e001800b002a3edc02f9056802b002c0018015233e018482b40158016000c02a805300ae01b482b806524aa057400a80db266a0ce419991db2492493492d81530a8a0bdc43a8186802b015c001800b20ae05748b2805300da434c084801523b6070c11b869d11d100560a980371c461d22005c0030016017c81080030016017c035806700aa01440298057206a41ec00a804f20d6068c70c80cf015605240a783e704fa1f5c26c84f30f0e1b7483f87d90985005600a81a7210100567ff8015050e1c9401a404f8346005a005c00300a2014c02b806d00163df4810806500c246048a2815b009e429406d833d029e460c350863d230d013e111827d22aa1e1c0e1932727ee43e4039809e8017000c02b806d0016013c04583f3009e022c79d80611f1e01947ed81591c023d8c067814904fa1f5c9f386dd01fd022e045819312720612045c15900a603e409f808b01a209f43c193cd03be079c11d86190c2e167c457411d8132129408f40f981b64cd40a4814f0232045c3eb870503ea03e40558269088e132c12e84fd01320ce41dc83dc81f3014c70c8e59225e019400e81f11c6a0b8419c851f2241013e0ac805100a6013c7a886a31e7601d403282fd1fb60a4c17286dd01fe4f9c1f9827c809f014c0278589023a061472d81d100c203e481f41d1a06a088c8c941859c2a0184311413f827e0184037907a827f40d403291bc811738640308e0c809f056402a8053009e035498e9335029e1f5c25086dd02420b4411d82370bfa064c13e87830f164f343df81df0bce022c84181f123f5022e2f688ae809f05640298029027e064c11b81e703be1e44a0d874d27661ce47018075030a0194084801b03ea022c38a804f22520c1419c9120830b1e14805413f82b201440298e1912fe07d4849822300ea441c17e81c30526387c47440ff80aa014c3c8884503be079c11d85fd0c2e38da07cc4bd006d002e07c80ff0016015c001872d00aa014c09f91ad00de4a5426f833925360ccc9478e45252104fe0ac8053053a13040f2879127ce09f40c98031072d03e6005806d00ae000c029813f1f9a03e4044829d019e02ac3468275048e092c13f89fc827f014c06d8939266a064c09f906b23de4a6c032801d03e20b8494a851f06724a3a09fc9390326005a07fc00b00fe015c001806d01fe282409f903481ff040c7218e071e75002e02b81590006014c00580ff023a01d4276906b00c246b208ed0bb00c23ffa07fc05702b201b400180530016047407f80d5266a05b4064807509da065c8f7416d802e4374835822323dd005e0ac801681ff03fc3cf411d9f9a09ec7a840ff82b213040e8400b80161622064c1972191002e00581931c8603249fb8f3a8193056483580c9201503e60ac8fcd1ec6032614e83011be20792005c0c902b2005c00540c98112040c721931d1c3102260ac8fcd002f0a7444281e48017437408291ac8007015c036822700063b0c7638ec51d82459408e800b0346005c869808920ae004c01787250e4e1cac9d593db0eee1e140238049221a16e406481611ca6467c092814505e2122c97940c9800601b402b811d0016068c82b8013005e022439393db008e079c01686e08113005c86981a322ca040c82b8013020e00bc8cf872502924eac0678758802f068c16a9165044e01d400a802f0e4a1c9c06493db272a) (ReplayFast.packedGroup 6 0x9c601c834884d31a34129c0a90443113c20d41f59026138a0eec68d0152111420d41d18dae1b3430e418b8fde0f220c4c3030a41061e41987a4824710c41e483c700fe0c0c091837f02720e542744185877611da07fc48301fd05be043811282db114c27e415d86560f720aac7b10ecd054e7278696827f115c9ac413781260992099c50d0b3104ae04983de81ff0ed423940f9871a206a064c6d70db20dd204fc49908f5022e04f812d0115027e04f90f7026a45d204fc133025e04dc87d408b826204bc88e408985f60c7c076803280f7009c1fa885d2652029a036c10f008d01ae335866702fd007e0318365003e0fba033c6170be9015e2e6837c80a314642fb402188be005e28286cb09fd00561de8495098e11da008c5bd1ca1002e9ed93cd1bfd000e03680030022481c0058fb7015a068c06680b924ae4434055941707ce102492c924d071e415c009805f00661c949d08e570645002e056933523b6054c005919f019602d40cb9257221a505c92c925b06760cd41d09249249a151417b831f0fa64e2c0c4400b802a4954005806520ad0056056933523b6054c0ae833924920cf4199925724b6493434a851f0a8a15fc41887810311002e056933523b6054c014916524aa065c00590d320ae007492d8015002e4434055802124824c740a781190fae00d63828184804300a4110812f2719005e0148079017a495c19d8335249249342a282f700f6062200ac0ad07420e0c92c924d066a495c05e81dd2219002e056933523b601d4062802104aa495c19d9249266a476c92d83350a3e002c92640118006005c008806700d6017c81a907b015a03349f1907c8023005400b803500223e3c0308f3a8023005c0088003015a01b499a803b03260ccc19e812b00c2032c83e4035802a04fc00b4015802e005401a8f7d03a240840329180806b005400b801102b2000c056806d00ae4e4c0a4814f0232045c3eb86dd0e0a00d40e88e1d01fe1b6c9f38619072208f201ac06d0006004400a8057015a053c0a487d70e0a04640c3809e802b004410d8003015a01b400a8f7d214a4cd404540158022000c056806d002a03e402880350292053c3eb84a109e613ec0fa8120806b03e410d80ad01124cd40b6803502aa032207cc0ad27c5005600b8011000601b400a80651e7602b410d8159266a3ffc81f80c5004209540cb907d050e0cec3bc907302de147c840409f802e04fc07c809f0022086c0ac8003015a01b402b93930292053c08c81170fae13bc27c868704f21bdc32286db0c22094a07cc0170022000c036801500ca402c0578ffe813f005c001809f017a4b04032907c813f44a4032900a80af02b404493351272064c07c809e80a3014487580af2255014606280bd2125005e0018051002e015c063914480af005c02880110006086c0d180c71c51005e0288011000602b4036801700ae46040a784f7019a460a02bc0c3214a39cc00c821b02b202b402b91710292053c0818119022e1f5c8108705019a02e470986db230643e40f384ef047609c413d4057843600a4056814f0346033413e9183271613bc8c28385026e1d1200bc06d00a2004410d8159000602b402b80170292053c3eb84f709e613ec05c818b04e21bdc30b8253847608f40f381931c41005e001801100a2015c056814f09ee005c066929683170334895405780da000c00880510316006405682530292053c08c81170fae1c1405c8057015609a413884cb0dee13f421f829501310b7e28d865a852b19ac12e86db040e184411d40578346033489584ef00ae44b4098858684f7184437b4253843600a4056814f002e4a540d180cd252e13bc12940178346005a129d2990a8e09f20fac2d10476185c13886f68317086c0568149029e1284715812100260b4411b8193050e062a02bd129070a44b2028c011043605640148003015a01b402880571efa3e3c09281f5019602d47ee8f63282e02ac7ef84091faa0e3ca088745279a4e2c0ef827d10be079c0c98fe30c2e08e2111c4a50db507d6092821b005202b47ed80cb016a3f747b194171fbe0e143a2938b051209f20eec4150155015e008800300da015c0ee9145067a032c8c141dd815a4cd410d803b03260ccc19e812b019609ec083907c825740d48c991c3237207c45f540578022086c0ac8003015a00ec0c98057228a46048c380cb016a460c87c833522f6505c2a28383230a04ac438405780da000c056801100ae00ec0c993350436056412981dd03ea02ac134827104fa1e0c3eb93cd03be079c11d8703006e026425284410772047c1ee86d7044509ee83e887323e9094e05680570076064c99a81dd03ea025404b80ab0e7e091c138844107720b9412e86d70d9a1b6416683dd0476088e197861d0dea105a0fac21b03ea088c05a900b10e6441a111c1f5016a041c80541f5843646f472090fe83bb00ec0c993350436056404f829d074a079202bc057228a03048524057815a4cd410d858900ae21cc86480c12325015e7ff80c120690146008821b000602b4036805700a2074439e8e1d0292053c08181171e764c3443986191f3a081c11d41d1800602b40369335067a052408b80ad029e0eb4350823b0422170414689a680a302b40288e3d1ea1014602890a5067a03148c14051815a4cd40a480510fae053c38284f509e6))))) (q (q (q (ReplayFast.packedGroup 6 0x26404a84a507b91f263e487da9d2317442c78e91127624dc76ec5190b453b6e8d4819f23353b664e5828313693b5e03a810901f53b5634386f89da304b403c80a69d9f033c055418d84360632312c31707b20d1a310c6210d921892766c28905022d62150c2a1127a3b3c715c2e30c9d0a861598671133e3b3c2f182a10be22692150ce5b1c563b3c2f185d10cba0a844c1849f1d9a2542150c66d1d9e057432786310cba18ac16a8e2b0542396c2f185d109961c144c18ecd12a20e9c7684ed385a2047a768c62f0c5613f4211931b06ee16942e683030f9639cc5f24e2b9d9e19b423f815d1c563b420aec4cb0e0a10fc27e83b902ba105a768c9830906258a767c67312e53b36315862d069a16ac765c79b106a164a764c83510093b16432881f0a413afe2f78ebd8d061bda75dc6710d2d3ae61dc8eb58d1a196a759c329068924b628685208e9b169c258874d0c6e18bc2c993890dcd1d3625885a70e9a24b2757c66f0d2d0f0e31b83c30a491a8e24486a286e70b141b94ead8dae1b5408f4eab8a2a14b21b9c5b9008a1e6c3ef83729d531a3420b492d890212c42374847891624b44234ea78ba6143c2c94ea585a217341074ea390422142750c9a10ae223b274fc57b0ade239a74ec5cb02ee084274dc45b26893a5e35286a71282392449d4e958072073a748c5d70bb624f472c893a9d1f1fcc1fe4e75893e39d2746c3a726351d5e34187569d171694980897e9c3716ac70d4e898a16197c97d4e87893611e2742c46326893a0e741900d06ba4022741c36306ca448a740c399110139fe3bd84e49cfb140c38a4e7b8a06389273cc45d2689112622484fe9c73127c71c4e77a5ca1ba273ac5bf1ca11e3e3c78e738fe20f1a737c5c30db539b6253837a9cd715d4464497f8b7225fa734c4ab10b5399e2d085a30b7617e2732c45907bd398e2d0899511d224740ba852e9cbb03cc1514e5b892a38aa72cc5bb0b3d395e01c80e89ca70ec41da847b11f538e62e28e389ca30e9c1bd4e4f8b6a16ac47f80111205392e2498487128d1eae41187aa9c8b05cc104480d8d120b723a2c49d087e0bf22f4c38d0bd220343a24e43a15e041c7f84e419c8223942b588e69c8315cc2bc89929c7f41bc0f891f09c7b07c40f490609c7740f40f691e082c738ec0b1816911c938ee46b8165123138e61d5837a9c6f14342914e3583b237fa715c4c908f137fe6ff8e2b020e04248594e2b9bfe3fd4082902c9c5303cc0228e19203607a480c497f8b5a16dc4bf4e27869a11ba712c4331c470ed41e44e21892e385270fce1f1c42227404388a29c43020c04089109c3f225c45d8085118138768468feb020e423a70dc50d03b20d342cc411d823a046a70cd015229e07b48a84e15877611ea709c013005d3836255847090370b3440d4e078f361c8430347b78b8e083a153c5ad03b20a9c2ca88350f6d214e429879a9c07114427f4e018f36208c2904dffa03244f4087909e9be320d42ca4cb783b244f25f5d183228a13848c0408987120222544d3d50dd128262d385b10b5e25fe4a78011129524c61de84cd08f9224644889a50b66240a448c5a70b5a2412446c5790aea23aa444c6ab0541221644285af0b522692442c9950b4e265a40dc17104211ff63fe881a9107437c084906c8ffb1ff485b81092061206e40d914090fb1fc41e4487b8996140243bc4b108e121d61de847a90e72524218894290e32564218897890bf12840a3811e8e471c8c1e4485d81a6035c08d418b83161e5242ac503078d211632e869710ca20c640f87a70c66148a40dd0a1021e40723fec105020e3fe23f1c109206d1efe0de82368f4306f40c8479f8c5a18dc1fc47918d4a16b42ed87a7110e1e1a150c5ad03b21e943d882a08f1701e43b847878cea1ba23c1c7831f8a068c9094783836e06740da8fac8f0316bc38e477f9106218a095c4a1087e0ee409542338a1a14920f2c36306ba3fea07cc6090e4221aa07ac7ef107500767328470801f00741194009871a163c10f806506c60124398878d0f8e0d541ab8009001e03e407a81e48efb502c023477b90321f2a3bcc5bf0b391dce24d81208e231c443934771804e3c323b4c7050ded1d66345865a84670d8c0fc804b0f4208ca3a7c247059e097a11cc1c104711d36403888d100a20d42ea85930c5a1b9a3a4c1d90baa491239ec45f0a011ce623086a08e6b0afc55f472d8d7a10949ab471d8a16148a38ac3b3084a0f22387c54b10522072351c3b30d451b8640c888c8d47109437583c90fde222234ec08d04bd191624e83dc8c7b1a04311c7070d3518661de84768c23175437445e78ed2204a2f2c6550a59165e35f87bb0549161e1dd83dc852b0acc14a457f8b761b6a2bec8211075151e2e186268a0b1e6c390860c8a071fc43e544ff8cfe4d1227dc48109c913de24b83bb07bd13d625a86eb05da1392276c2492659137e3f6881f0a4218dc1e344c382ee098a260c24904bd12f62e886e6881316b43d288330b2d0fce0ba826087df091c17443a58d1a09da1d0c313072f0ee41f0439182ea073a1c3c31307c90dd60ba826486c31c2c36d43218e160d82182c03901d50c063cd88350b310bf61dc83de85ef091c13042f188a60f72174c68d015209da170c5170b390a5616d82a4850f0b54154427d893211da13dc76d0f95) (q (ReplayFast.packedGroup 6 0xc2442a4afd8906122457e4a0f851a283a9d7c5db0cea1b9a9d6c3b510a94ea618484dea20f063c883425184a24bea9d3c2bd0f954e9601c8346a73f120c2448c6499f3120c247848919f14e761458b5aa41f16d4184920ea6e7194c3ef883504060dbc9b98592a18b4314412539b82ce2d12638c43118e14e660a1877aa72f195c99653958d1609e242ac66110a94e361de93878d1a02a420d5385875218729bfc67b0ded4de63d48256a6e717441ca82270c41448e18485ab0cc21f2c3ca91230fc220841b881f1213d186636c8618a6df1a0434d536d884e10c46bc533b8b524cea9b2c50f0bb6164a5d3c5ad0b562e9a9acc70726914d5e1d6861ca6ab208484f51078d16441a9a6d34d0b6e16d45e8534d981616e4689533b8b5a16ac5e75337a5e2080256bcad7266e2b4c2458ae6a66f12342498ce495af123c244849115ad4cce578849319dd4cc61ca836ea61315ac75d4b5196a20a0c9844c7f850631fa995c23502e6082a992c5ab0b52345a98fc161042143163f883cca00f42b48628107200d4c5e2ed86e896930a2c5a451fb8b5647ea98ac2350c4d4c461d684fc8a07140c1e6530f896a39fa984c27f17154c0633b8868a5fb1a9c28685a925e74c842914ecb8d4e14342d48ecaa5d31ab4342865aa5cf050409d8a52a5b7208411952d98cee12e44344a61851a29824e3c141138d4a6e2729299a6761a5a55ac2bb156935ce25a8d72a36312d416d91b098f3197432f8c7883eb20040fa4b4b85162d2a5d1c27f174536ae2ed8daaa52f0a0453b41338b5204ca87dc0a921f54a560c785608dff0b8c37f4123894e219443687ed1032048a948c7051d793b6e15d8eda8dff1a1c37f528f832e152a93fc7f1104949ee3458274a4eb0afc55952238576488a939c6890ab949ae32a8649082d496e1888eaaa4af05cc29752278bae15bc42552258aea1822911c2bf1571488613d8114a433142c2b485af1c01485e0b98534a41f140c1e551fb8a1e0c028fac6750bae1b9a6b2d1f51ac947e60438141218147de33e855ca3eb175c6ae51f38baa176c6af51f1896212d469551e18baa176c63d4d7b897235ea5a8cb51051631d28e7c27f05062e7263fc28b14f52d565aa8c7ea3830aec70bce1705e90d461d48350a373174c6b14cad85b632b28d2c2db1991466e75786970ce6318a8ccc283199146563f8886d1d5d3f76212808702823f7438a51938baa212a8c3c83511161ba255dc2bf1575460e32e866118a545ee1458b56a2f3175c3c35175856a0b0c56243018d4e0c028b5c1410ef5455635287a710ca3aba2bec57d0a4545464328696a25b0aec15f8aaa956b0afc55a50b7a16a0bac85b4a29885628a2895c1410221448e35385a90a1a0c02775c329067d30be35586a7185d3b6e15f82b3154d2d561458b5499031a943538c809da71284769437389260dca387c5690e1d38f67758eda9c7738f471d511d877a09a2153c2b7054d01ee09a807aa13f16a484f501d85724072712c4831c491d362ea874c9d9b0a347664eb989320df2707c6691d7121ee382887a80db006c03640bb8e1602ea430c5c51c1d1d2e0378860817f02fc3a5511b80265032178c49d05e1061624b8184a22706fc0bc4351894e0d42119c5a904650576342815c9d4f169c753469d859e1a723c0c5690f011c562448714a21b126c30c48498e122122170c5bd05c13a761668e9c88931c242244e4f8b72393a74bc6ab1d2d3afe3818ebea20f092c13a50ff88820f7287dc44f083143e62b681650b6e1c7287bc5af0a4143ae28b85bd0a5d437e32c8278a1bb092416382a8831b1bd4269415982b2063286dc4cd0c31433e38286fa8e6b0acc39a4ad589062b52850c5750ade330a84fc30904653eb65f185b31ac92b56248848f15a92ece16182c517653d4e1418aba9107220c8b947e39f5a1f8c8a340af81863d9c0578f52a12712741ef508f8cf219cc33b8df4a11b28ac24389baa10716bc3c085230a1a346a83ac68b0a2a1572839c1c3047941b6346841504f141ae6b083091a3d1df6009877ca097103426b50379d461822819c4e10745408e0688096a03b121c9b2500d8cde4b9c373477d80be1df4017415b82b60b92804c2370b8e08f27fdc149029e08dc11e8f2789420b443858f268e1f142c3c085d70e1d3fe603c812d273d3fae214842d085e353a7f1c5b50a413f8624183b5078d3f763f6881309d11dee3bd84e89f8b0efc32d4fad821e04148114f9d8e061b6a7c5c45502913e2624c837a9eb34f6c0234f51894a0bf27a6c4bf1e87203c3ad4f2f85b61d22794c36506a53c9e2e386da9c47120c7114f258a1a16a42914f238a2a14ba78ec6550c92107277acef51f593bce3358ef28acb142c29045618aca19242b04f1b89460bf278cc01327013c5678a9143021240ca78ac10f020a407a789c66f0dcd3c4616d93629e1b0bec1a9478b825a1e2a785cf071e8e3ca40838f449e0f3c1c79781091edd3c1e08781051e593c1624484e49e0701fc09c80e29e03170c2964eff87660f1a0cac19503323f0a028c56300a2159277ec0bd1eb13be605a8f429def3d640578f468187031c06180b9211d3bd60ca8fc49de70b3c9804ef19f1206847c54eeb834e06e48ca4ee9a1b63d340d390cc9dcf4d541e347518cf61d42772c4a7012d3b8628a85629dbf) (ReplayFast.packedGroup 6 0x12c46e854bf815209caa1dc08d04c94a5e32c8274941f4a5c1418a0ea34f0bac17691a69a7734b425c8d3a9d9b52fc766943a93a33b3414589d0a9af2dcc13f8c528f071e0c0dd81b7034a3e92a6ac6cb0d35534e090809929a3047c06e8120a73b4e7464354cf85da0bac8d4511b9fce446c84554cd829e046aa65c2db22f1532624292d89a5716c40a94c838ce236525accc8304622d6251dcd2b084e10d451d54c7862e0d1260cc2c1183128ce5198427086a290aa62c42f146934ae515842f1a5534ce6b58a730852366a5eccbd9084e10d44f84bd997b210bc4f74a339a6610bc51954c3876a120ca594bf597ce2fd421489f8a84f0aeca1354c18cea364aa5fcecd14194a5e94b8c86a97b0c9c2238344a9771a943538d6881f3175407c8eaea973117c19054b789963afaa5ac447064105ae382816aa967515c3d254b1807252be22f83488e3319f473c446188c24d12122c2450e3139e63848e78a95b52b4241848519dd52b66a1848f1a0152ae1d3841ea95315a42e981f6a5d7294c2178d789d933b2497554a7885610dc51f54a5885634ba732c08f1cc94e0e3029382a82b1a9c242941481df171418780eea947109c6c154a1851a292aa00c3032801527e2178a5c8c7718ec238549980fe5262a4ec42b08622f62a4dc03903953a3e7478862a9330c0c1f2539b8b524e6aa4bc44105f952561d48342a9270a0c63753858b8a4e12a48c68d26cd0dfe2e2837ea91f0c24862909ea91b16dc2d48c1a82673b24099547585c6437297ec57528ea20f271bc5c5291907de2db865f03ee1e9c3d292fd109e20cc30481e928f507de0fb884f103e20e471b81ef28f552362f79384a6ab197c353935497c716dc2d48be2a7371a5c97b8e36947b10d42138a3c9cef05a49cd43fd87fa11c2426ce771099448e3539122a917110c34f5489864e158200ec677076e12e400e934ea90f20843c05485884639faa41c4ab10d14e6e9cd8bb4a71351ec9c486eca8530aeca145123869a448a94ac327252952061cc877a8afb1fbc71241f78a1a18240f581f70afa51ea605cc0b0b4e16b42d48c0ca84b0aeca12547f8d0251f6231869e825312c4094528b8baa08bc9455187a30e51ee2868594a8eb51d471b5479893611eaa3bc6a7264224b2a3ac79d104d51ce2448481189151c6380875c9be31e6c2868df0a6ff0c3ca0543fda6fe0ff2a37c0ff28db3b242c95453a8a6210a9aad3550f2951ae0b0873ea69b1fcc3d2533ba6764d32a34c65f25f9519e269841aa8cb118c3de53a78d4e16b49d35463886a0f229ccc66108664e62a2fc22f0c16213c15e87a6a8bb05d4298545b8fde51541e45459845e214aa2bc7ff08e1515603f825ea8a7200c3f78fe0a3eb12d48fa5451845e1822a27c30310a9513624584891869512e3d388870dcd512628a8cf8a88f021471254458a2a14c267cc32724e530fe3458c3e99cb170c7914c3f864e158a5d7ccf919c92e9e5d38c3f175d210e1da8842a8870ed49754ce599ca122c2408ce299cb33942428d3aa88318bc42a47598cce14543ac4dc18d4e370243bc3b510ed4436266910c9f5b3eb42d385ad17c950fe24484831b4d50f66d383b51a9d50ee13f89e6a86f08bc2825433862250caa1ac4811a8550ce25393fea86302ac139542f811e04820fac763095a07d2a10c08f284150b628785d30b2931a635486a718d150aea158c6f095a318aa15c4b50962315aa14c2bd1769509e15e8bae96630af45985425857a2ec2965c4b10bb60d349654c3f8b7230faa11c9f9085a2fd2a10c14f0239507e0a7811ea83b122c2408a20a8331724296541785960aa2a0ac7a50ffe4baaa09c6590c960b8c13b4f9d8cce170c7ce4e8189163a02a07c5d51e251d361a6874ca1ff0ee487f4bd197a216ac2d685a717a50a1e2ed82870f0d348669085ad0b4e307aa06d40d0b5616b45ea540d983616e4691540b894a023c22c83e4a68319bc2eb856f26815026345818f0a2a157aa02c68b2809501e340940388ae1a7aa00c3b107b94ffe2e4837ca7fb0c4c9e84315862a0df292dc5c924b54fee22d87429b831a943548dc0a7f311443a142a984960b8c15453f588c61d0a9d6c6a927594fce117860a9a4337dc2d98c1a983305a49914bd197a234842dc8c18a7e312342458adc97a316c42d98bd0a7df0bb4434537f8fee200a6f2c70126fd302e6f285b30b5e302a6f2cde50b6e3062580c48d09022c029f6c5c30a6944ae246912a962f2c5c2db8a9e9ae712c46b946398f5218e412b53eb82820bd29f4c4b9096236029f3d3e71b4e121c58853e7890212345824a07851a281a5a6c28b16994f9615e8baca7330af49cc53e1a7c22ac42438c64a7c312042468aae9a074f84240848b1a054f8e0b38b3ca7c3343c2428da8a7bf0b2443f53dd80720d0a9ecd2f70d2d054e32e8152a7af12e46bc53d18b863aaa9e7c6890cb54f2e2d485ad15354f269e18ae109162c429e1c493091a34329e0d3c11a1e124c58953c18916123457153bfa77e30ec2498ab0a77f122c2468aa8a77b34fc2428ce8a777176c9b293890f0d199633286b304961a0432d4ae7a77612042438ae6a77734ec2468ae4a773092c15753b78b6e1e9a739ce7310494ed61da83b31aed4ece15f82bd15192bf62488afca39f120c2478cfa96ab473c5aa53b18b6a))) (q (ReplayFast.packedGroup 6 0x484e2e581771e4548360b991d38b9614ba824c5c30c393bd634185f10abd06660cc8ef51f410666824819f033247a2824d1d30356484a002d21d243e48340029048a417114c18b51b5802650e2881c12d024a04c48814651843e086c109921480d3009403482130ca1465e1dc868d0152107285cc4b11e251f2633984ad26790c3636a86d9041d0be617c83550f920c320eec3b903b9389e1db8e2681cf02a407350b78a3217aa854c5c90a69031699a8edf0189405e0878105202d24966c98a6b08523582062c333067202ac9ad88790cae4fa449290a9072e469c85c8695216e03145358a37078a46d42a29196a15304e48d382f305da486c854920a9dbf03440188339037e0cf443c91b304b23b7a90dc2f305da49c28d9c64b252d42e68d482eb236542c61769292a1531a540658a6b05e6151493450a383e20d9447a403380be00ca0cbc197036e06c40d291cc832f428c0cb81a92425428e8f4819d23a542760c781c69ffb128c1f24d9d8cc212443d34cad995a36727f9cff3243614f49144ff38a8a14fc9594b9197223ff25c6cb8d1fe5400e46888d3119e4d044654e4d8bee39342fc4b99a00642a408390be972342e408390a2971b427408390b08ae32e342b84b8f821e04248a545718ae22e445cf856917312e36ab29567171e15bc5c655678ad615d45cb55658ae615e42bd8dde8ae355946f585711bc155962b685771be5558e4cc890702d22482ab0c8c911fe07c46ff504d833e4132aafc0b5018e032c7b340a180f20282aaecfd708d63f5277cc0c10272030c77c555b82fe05e42e5852caab32c2c0a189c4939b2734589813b14b927360a181411399555e36b8626aaab12542648476aaa701fc0755551892e436aaa7c0a901d113ee25684fa8b0305d4aa7825d0dae1b342c0852eaa9f193432b869b0d9214ba0b6c49d075a1c2c0b6554d82ea145412e86d70a5d552e1d98427232a0f22a73c24729cd55262ba85af2a8f197c422862d0c564bcaa57c3ad295d5516048845907c1550e049874e97eb1964326841a93df2fd44f9843113dd55065f38c07086627e25fac437086a2f72445cbd917e90d7e443888b10721e9c3908ea706be182aa0dc35d0c0d48962eb87811d46489293bd27720ee07b492853478db20f7a6f8c2d5030609d23eec17508791f1e19384188f1b45e49e987808e630ae43d343579026221c27185ff0dcd077e9a384708097197c6f840098d5604f415c877a800f379c2da8d22800b163c10c838d06c600240f68007000a0d540ef941b0fb900261b181ed0b1e0864038838d0012012c398878d0f8e07840798356a8730094a1c553f84122352394c38905f60c7209ac1350e51495e2e0851724ad54f622d87bc839306040e455318a3254c2a9dc05f00262d723b1c0f30ec539962528e64aa73090c15a82a2aa6f116427b5535a6423f8aa99c09b01cd4bde38e92f71d751c4638880328e471c8c34b55318b821672a97c3131d5554b62ac8190a8f705fca1dc17d27670b349af4abb85762aea895c2bf22551c3e33a870e8bd716ec2f55217859e50ea7cec5a928f503be25180ee95fb1ab47ce4ae795fa2b9a75cc2bb276533662e59216925b16a44964cbb8b7e3ae2036c06100d9130616384c098f31a9465d47a38d4a33622c3c4970b0d1c7e3318c7882bb12740ae46df8d521b7a013c0270f451026353840886f3009c38f437786f21b541bb53b78cbe4eda370c4e30dc24d3aa95c6ab091219841598502aa530c9c22783469063197c4185527890a1e52a92c13b2695548e19385f4aa430b340b8825caa3f112c43d44618e0a118233dc2cd0db5118633d8460aa3b1154849551b857a08bc17a4d2b8ade34aa9a5c487076a020c1e4934b203954660a0848d09c9545e2fd861caa2b00e4054844f01cd1ea612182b50f2a1ea412b807f02351dfe3bf8eaeaa270a0c491551181524e1c32c83a4aa1f0b2c3eb82aaa4db22cc1408920a35f0a34141889ca34f469c93682f3235d5436241848f128d542e3e182f4a75b120c9d65393a7260172a84c2e504e9541e13981bd0a5e541632b864904ed540e24d8874a98319bca6055018aae196aa7fc3b5079550862558500a7d31a2c2b1508f894a50840904d77a7d235dc6d3400b80165042766c24b2921320e8478c8293a33b3414189d0a9fb023ca7dc147023553e6167811e852b076414a54f783b207f2a11d423180d4eee1a693ba99b31aac3538cd899771aa43558cba8bd717ac2ce54f58c624d3a9ced39d1a9e122c677539d8912123c68651e3a07e478c0f691daa3bb170c2974e3b9c7648c482981f923ad343e9ce8d51091e343a832c6cd0c3d4106820923b20ca07c48f25041a08207a40fc9058a08341040f691dca9e70b6c15154f190ea135423c54ef891213a275ac3bd1d692f261598bc8a9db01cc0504e09856a3822a75c0ab04f153a632a847aa307198c8c154c1a11e5302a73c19129215376a6e8c20a9cb4d841238878a9c7076410049e985160a344f4487990f209caa70c8330b292d2e1418b4aa9bf0b6c65254dd9bf6076466f54db8a5e195c12e440b8816100c32d52a3a5aa4a8c37292d0a3e34994951829d23192d361418b4c9aef12d46bb4d3ba3e234ea5a3c28305162d1a9cec489091633c25d1d39d05062e8a1b0c4a106c1536637687871b72) (q (ReplayFast.packedGroup 6 0x18fc36c84750d12056432b956e82b3158c133865a827f125423d864b0caa15742b1818f2416032e34c86c90d36266447685771355015612485370cfe04fc02a8f2b1ec601642338e210196135424a847b0c9619542ae81591ebe0c5c9058e750bed056617d838906ca0d4a065ce2108ce3d8c17d83891e560f9c1de8325013e1f3418b8e5f1e523d7a02cc0550492134c26b868900b2111c1ac94c680b30ee421f841c80ab06c412485370cfe05641f3840f080e06942698f9709b226141068359298e0f041ee82fd0c4a4c1402a8f3d1f223dfc08387d711a1015621c87f90ff64e843ba83230e52016402a8f7d1e763e3c0658145820e05121acc3a7068d083636a849f093a08546db89a6834b388404f94c682b3135426b826d092a53a49f4413f8362092409f8f751f6e3d6c7dd846b06b104fe0d88249027e0d640ac8f3b1e5a11ac79f4159849206c433f81591efa3f7c1c781310a6e1a2c13685611c9a3e9c0d2821b073a018c032820d1f7d056612481b106b205641a6868b04da15849f48e4d0a32188c4d343598d1609b42b093e91c9a195423e86231309056633f82fb071206c429b8359063e1f4c9c5826d02b23dcc2358faa86b30bec1c48352827f14dc33f8f571ed23d8c235838f05f60d6410f82131eda3d7409f83538d460d4a09fcf691ec63d5c2358f2b06c63d9430b813f0e6626121accf6305f63d5c098838f08d63cac29b90dd1eca1f6c1ac835306b60d9409f958f1ebd1f6e1c786a39f361f6a09fc67d1ec63cac1ad83651ebe0c5c38c813f075d06c612486a3036143760158065278d3e6e9e2831e9f2f134c22484d680f701e403d46e5839e084411d46a38cfa01749dc869b290a1b2436586cd0e121c1c10a869905fe08f48fb820f0cae05f412e8fd51f663eec7de86e502fe266c4a088ef1246059c7cb41b1849226bcac1892121ba24fc4cc868b048e521447685771356482c4c882db03620a247cd88b328f60ba403f809112ea1a8c4b255839332093434593b9290a24fc476817f02ce3e6c7cbcf71053a3e5aaaec6c9041d092634182490eae1d444cc89ab0aee23b4a42c18f0ac6195c13a521b85920aaa378c9ab0476241c0c09563045e3e62124c751049224843a88fdb127e3ce44d386a7133216a432f82b30de217bc75f85610956063c13688ed051222cc9b0920b11a226440a6848d0282521407446f1848e26ac2bb88ed0c83063ca90823b0399092679c8751134e1a9c4cc85a90cbe0b5434186ad05c624fc90d86f1056a1bd42f7827f11da063c0e681cb0ac608ec1028641040e1b6c23f82490f4a1ec4a9c521b8ac2063c13f88ec9fb70b1c2764fd780f201ec7dd4fd584123f447e98577132a23fc0ec89349fa723a4a9f81d911b13f4648289a503b224f2399c73308f13f2e79a8f9703f23ec279cc6830a32486a124cebf13561b5410a89a70e662614124849d094626441d7895307320d347ed42498db236dc24f84a713222344079893f265a053412481411e0e026c7a34db792ca26644a9831706120d347e94733892a388424c83af062e0d0a33fc67f0e663ce436a86d71f9636dc7bd86831fa23f544c286f52ab93f2e7bd8fb51f960aac14e893e9fab3ed47ea8fd90aba163c28c89a69fa31a0c23c847b1fa2195437a855c9e7319fc39989991f6a3f5410a89a70b1e3f6479c8fd7130a38844b28fd10dea11e424c89532b1e56227e8cf7b1fa23ed27ebcf7b1f6a557437a8fd19f960a749dc893e9ec3396c4c2834d1d1a254a79ccfb51faa163c7ec8fd724161a62399cf7b1f6a3f54399867d0ea21a6c36486cb0e121c1c10a869905fe3f64aae84791ec119fe33f8f8d1e723ed47ea89990ada15a447689ab2b06482c7eb8e49134e07cc7e8834306ca0ea44a941f3933216a4181958f2aee0c3c1d485c5120e25941a38f8903e6108c9d68984ab1f254c18b958d869a562e7108984a4170eb471c834724160d0a7ebc9af13321ccc4c88fd705fe134c24c8e2112a60c5c4b2958986123f427ebcf7b1fae557425a89852b0f25d4ac2c3bd08f9560e7bd87330d961c0c38582ff08f255744c24f8d9ef63ed47ea87330ea21a0434d86c90d961c24383869905fe11e47ec859f2aba3d862c789808cff26847b087bd13461a7c350867f131613544b784b51fad3d86231844d08ba22b40558f61029e02d47c653158d9a1b5c98a558182e2485a9ecc6a70b56124c3d34ac5a7b22b142448abea7b312342488c9a925b4f64496557f95e21224588557d891a12245744ac39586121c2418abe95872b0c2488c988dc71ab4371557baaf632c42468ac2aaf7121c2408ac49b532c1c2468da89b4b0b241084b0196022c342438da484170b340b8820a9c6713347195579858a12343d34305889e0c12368c309125918fe368863f05fd028e03980a2aaef08d44305391a7221482abac5af1c03142c700557385b6216aa3bc5a928ed55c61418912aadf4cb4172556d9a9210dc518556b886210d452a556995e2021455c5567886210d452c55658ad23582a7bcd570ad6357aa0dc12111a14f4e36886670cd21b3c1bd8316a67b10d451f52b38c224f4c79243518606024c516830906a2288a753c5d328363a9a111c66905a2088a94bc2791c1e02aa934c2e3220d48a615b94f6a43b137c8a845a38be2168a90dc5f10ab9) (ReplayFast.packedGroup 6 0x1a2c5c885c319ca06dc74e820f0d9a1a6c06241b7802205e431e8fdb134e23b449f890703b206dc7d84b91841a063c00885f701962e4470889a711da26ac49f8907045a07647d84e1180221d442fb4b91831e3a743a880c5818a23b2106c18f002210e492d89a711da254c708820d0bee26ac065893f04922e444834249845a0764828923706ca0d8c91983392471083621c868b0b864f4467285ef0672151c366820f02f20924123820d04bd38460c784391b6f23b411b8b919d3a03123fdcfb50a8a3e8a3edcea113551f4e78a8b90898b172c26247759f961dd479881e91e6d1dd60f681f11f311bc6246916a8dc30df425184a70132387c7a58f45053a3d3a33fc22f0cfd1a8e16d822f0e9249bc4c684b1130119fe0ec92308c7f48542a29278898b0b24107446d8dae04820f2c11b2192438c28f95611ffd01660f2805888433fd47f881e91fed01661bb8058834b125423d4059a196435480090a321c9015602a8059034a10e431e842088731a04a3e803a88431a049b786c90d821b2c384869f0d320bfc2cf8479071e0cf41a98421129615a44a84421884226b44c789a52596260a210c569133626244ca874d12f50d4e4cf898b133a268c4be874d12990cf619e837a834b015402c8999034a0d4c4d5856913421a2c1c7c18f00a10d4e02a8059034a26641a985bb216e167c2d089a10ba2195432b8039071e49b21f8c43312c90e3e7ed893f2a42241c15b89af0d4a0b6c172878707e2221c0e081bf276e02ec01b93c9013e4f9a1a9c05500b206944d789a706a64ee449f82db071e091ca90890703b20fc40c789a10bf60fde2ed924487e3091c13994e510f2234498e80d10ff90e3e9dc893f071e06fc0c081c304e6171c10786cd05a2189c468931d1dbe1ff21c7c38f046a08221c7c9072ac607648eb435393320b943eb8fdb04962344911932d055a1b5c36c89072ac606041a9895306b30ea41bd43538b520114249903f064b4d541a6829bab1625920d2c99911da15b42bb89a113561a2c85b81a5049323b41728fdb018906964d388ed13324ee449f8249034a0824483822b02ca07648ea41a591da40240d28236849305fca3d8247041b00c413b41a584220b34062c27f124101663a8899900b20314476856d0aee26843ab89aa818b1d4402c820d13561d5c4d08e49134e1c0c065893f0d560acc06281c1046a0922062c751041a26ac381805900721a1c37d81a5120e171c1048627037e0cf40628272834b1d4410689ab0e0601643ab89a110c2254c065893f1c92269c01c851b0d0e1ab40ec81a5037e49b4335824705ee00dc13b865b012e0ee4055424983e60764483420d80b21d444cc86870ad252144d0405981961d4449f89990d0e016415989a11e72269c2d4820d031e15849f486f50caa195c23e8985007209e40558ea90882108c19e833b12ca4eb41bb830912a508363a88f39134e16a4065893f05661aac32f868711da15dc4d585ef0e063afc2b0855d095609b432a820b072a0cf41d483ad1e3a254c4c884cf09164d4c23d814109362342105c6212012187202cc0cb133224fc2b685690d560acc47689ab00721c0c72489a700b207cc0ec89070b8e08d4105926c83e726642d48569135606944a98e390b8a0ea407789910c3a259424485d1009506960d8958d034906c69268545240d06961ad899912ca0c5c18492470a8a480a02cc0390382099c0df88610412254c483926d05ee00dc04b88d11c4238a44c2405580b20154065c2e32771015602c80550cfe032c2a085450a7a14e43a88999127e197c2b6856911da26ac90587031c92146c4d385a903e606940d881351f4506c64c886ab053e076414c89070b8e08d4abb82090416083c4a9816112420b44245814d11a21e547839378826b1b747db8fb31f7a0e2413686f51eb63eec03c812d07ea11ac2628f43026906960d881a483e73dd47968f7d03b207cc4838f792aee0d944a941b18d56197c34386ad053a0a6c7088fb71f3a20ec41b83b108da196c4c2826b12623d6c1f88974834b3e8c14e8f7280b301540d281b11342268c49b82e505b63f3431e85f900b226749b786c90b3d06c60d280550cfe150429e8539036215a410689af0d4a24fc32f82e505b63ecc7e68f771f9e1e1c14f85fb110e399c42c865508da2614710809f12ca0c5c4a983091f910836340862305ca17e44d6893d05b63f3a0d8c999133624d417282db1f9e18f42fc41a5a7723f6c12587d7265a0ab4366818126de234437895631ee23cc49058107029a3e1a09fc06506c60e7a065c751134101ee7d1858f1f5d01667d9858f1f9d0156345813f00b2015404e82490a6e19fc0d280510196157432a85190842063c0d8807b1fbe0fd44b988df0aee25b203dc20d0b1e3fa403d8f84841b3f5c7ba41b191d226542bb89a4819709240d28051031e032a0d2c13f00b2015404e81b105aa092433f81a50caa108431185190a6e26bc4c289a712ea0fb41fb83f51fbe3cfc7c08fbb07120bec2c7834d025a11a47f489530aa638e47d589910436437437041a58362158c133855d0ba217ac3118249027e370402c81b105aa26644d78985134e197c2d4920b132212c424093890dda3e0444387a705620a640acd32d127d04fe0d88249027e11e423e86d90cb255ba09fc249036204fc35882ff09aa)))) (q (q (ReplayFast.packedGroup 6 0x558c0c085b70a16482c4c8853d134e39242dd89af0b3e1a942e8807d127e4ee4a8782d511a21e1cabc888680fb19d43528663004a0a4c12182db05ca1e1c8eb903d23da454c8f7888703aa017c00982fb10b201f4388453d800a01544c8850b120e16dc49086630d4e160c49f824303b2453c8ed91d90a8214f436f804b130a122471089648b07264448380cb27721e4c4d782d511a212343c84539871e1176009858300662044397438f8a1e16b40ff90550f2e14f4a70420d800a006402a89a10022269c28785ad0392170c4908193041a24fc0ec87fb0ba2165442087bb1c120b6416b82eb246e48d422e90508393001400c8055004a00b44d5838f120e08ec11781c9134215a44cc8011134e17d42e9928324f248fc8b790690c7e0e2417d81d903a6075c02f80131ff224fc88c826d27710726345818f1dc207221c7c005003201544d586a1133215a44d0818f27d219541c7847f08f626142408483090a26444b2895308a64dc21c7c005003201544d586a1133215a44d0868b071e0b54a42438f800a006402a89ab0d4226642b489a1031e1584345838f0b0200b429c89850e661bd4a4246a18b9605cc7228f231c2116062d785a7133200444d34539800a01549ef893f0d56248415d86630d7e1eeca9c80f311a20b44936885f0a72089c8e081391d5a4c7c3d445398412058400c8005005a391410785c10b9a266444289a712a60ebc9aa896508b20d1a08ec2cb023911761c4805f23690156a3f805487eb04d49dc405580aa0fd408e86cd26dd0fd60a786a108ba053a02ac14900aa501c70f4055a6b6025421180550fa614e4226845708ba02ac45288a3115238741fa87150fda204c0a08f048a73113405580c280ab22ec14088968033001400c8054816737fc85990910166225a262c1b7041d10e63408623047a557434d433da16a40bc084913e853f390c84d4225a05244e408490ae842f04ec04090ae803304d400c41b78b9605fc10441358d021d4434d82e50d9a21fa00cc6810d361d4400c86c90d961b3438487070d320aac17f823d0b3e11e410781bb047a23bc46c88d50d4623aa028c7510cfa188c02840d5834e06e40d991cc80f73f6c10484c502fd015600281bb11d9003e00889990ada15dc4d090b71355001602a8011036e01ec0078191000a170c106863d134e268449f81350076031474e82470d3a241c46881d9042e035413982790de617ea10bc03127ee37fa09ac1b700f6003c002863d11da06443c14005836e003c03d80550fb61a0473c84390d0200442fa800529aa00a62e486e0800b06441d7800511ce267c4c5894d04620e647e04005800a3a847d7400f80f606dc02a8011026a1a049b7937d0c7a1b2436586cd0e121c0434f82ff08f221fc37083530022391423c86e103620ebc17280290bea16040c98539053e225410b853d044a3ed4927923520aa49340df85ff00ca003c8ec4217a47e45a482f925324ba498410b812f00c600ac1c4860506c6518214fc2e508f200444488fd1067a1d3433a85d7053d14e628485390a5e444c7c6474d928207644d446e186220df219ec01111e606c4231833d06221b8214fc651053e409c0f6916e8ca324bc0ec8980853f0b9414f893b128224cc258928a853f0adc14e829f1df61b7c94e454583b224bc1a689268363240c482890911fa23ec3a688f4805311e42fa8193039a0cf41d783531fe6035432880050c7e00a401585450712457c827922f2456018c0f68131270500a690f917f20f24af495b802900c607b4098838b2705001606a8ff30a7e14f4002915a81ab035429f853d240904d602a807b1c8a06dc00889a71342241c28785ad026a2e4449f81d90362170c3fd85d10b2a21043ce87bb1b6e248470481c705d605849144db782ea071a5c8c1b71342015400889a700f6092c06585fb265a26bc36b85db041a18fc11789aa826b015403d8e45120e06dc4d08011134e04d42fa89ab0ba608bc91f90691f8e07c40df91ea826b015403d8e45120e00444d381b71342170c106893f03b21fec2fd87030c4e04d40df83390a6922567d981bf1c751fee49f861f0e0626bc17285db05b64912106c24b019617ec832932c826b3dd47da8fb10a7a0bac7de81350bf506c60db89a100aa00444d385f51356174c06ad2530a8a482203dcb91036e01540088db7112a269c4d08e110bfa170c11a890700f614bc72686570c9210f4996893f03b206c43fd81c104f249b406a80d104191fee3fd8f751e6a3ed429e83891f7a019c2fd8fb9026a01941b182d905ae518203dc055172236dc0db8e11046a241c4d08011134e06f40e187fb03b224fc06585fb135e3fcc2ed807b1d4315147ec4e4d8db201545c88db7036e384411a89070022269c2e189a10a5e14d432a847b130a0c444a9834d0362076449f8fdb0f2638a20d8cfb7038206c2714c9210cc6241c15e82d311a24ee4065848705aa1e444d74e119b6e268400889a70bea08ec4d58e9d0b9648349ef81730ba6248449f82110a6a1b64168831329d2234404d8965130a021c07990ac9b6f4dbc31e86c90d9a08ec0b98210972308f431e8db700a91856084902a841b37fc08d88d0836f015428a907527d2063c0db823d00aa41d428a93e9036e063c11b805520ea14549f481b7031e3a7406290750c2a4d220dbc20d031e) (q (ReplayFast.packedGroup 6 0x25d433b8049130a135c1a683b709723c3c97f40499c42125423c896509561984a254033800638e44a9800f216e269c2d586a70e1600142e3802d135e00cc2e880490d62388424a801508f611e44b289750c8612ac330848f0cee1b6c37382b127a901264c28485069a01249ef893e8067000c2e3870b26ad00b638585ef26ad00662e08214800726ac2c0800f000a000c4d386a7005a0b5400c89af0bee0b943eb85d51fb64f7c4688921120e08ec331822f20d245bc083810d23810066002800f0006269c4d580cb127e006402882b31cb62614382800f000a00cc4a98485064e25d41db80491d7a12ac97f865f0cc6266474e892080930acc2e885510092266402ac65f1d9501269068e9d018900ce002849f0b9a015c195931a8033396c4c280cb127e00b416a8005001e000c4d3834d12a6127c00c82b30d4e26ac2c08907047608bc0ec8eb722c203cc23488d10d7e22243e282432a36248409c94f8805b00140078003134e1a2c4d5853700ba4ee449f802d0e0a396c32790cf0df226144ba84ab0ab20edc01982d905ae012400c834d069e241c11d8953045e07641d3925b24724144900899900ca15dc1ce4049856626ac2c0804900a3241c11d822f03b248da024c6a7009239c4a61941512ca254c24e830f00ad012614e80f31d863b0446892ff05a2128498989528067193c4ba8e5b130a0edc38282b300ba00cc00c91711dda3bbc07992ff11a2254c2e69302806726ac483823b0cfd00b615989a70d4e26ac2c089af0bee175416d8efb253a41c43a49177120e00b444387a708fe11a40868367130a23444a9847905a2047c2e684f3263500b62ea86110dda19dc2358975002a2612001c9ab0b02161400882151dba266436b85c10b7e17442ac85f10cbe21fc483823b12a6000c4d782e5127e08bc35282db20c20d8c1b3945e80333d841a685cd12a5003e0028329002a26144d0801911da1f6c007856d0e1638e41d689a71332254c28785ab069a170ca8b861d019600d40ae85d1127e12844b2946f01e6234200cc0191242198c0028329002a261435489a1063200b471c83ad12a612140178907058200cc72785850022392473385bb0b3e2664ab189af0a1202ec2e88675044e4edc35f879b10561e74411854f040614940c18365000500ce49083ad005e241c1608015130a38e44a984850cc626844d3834d0a7a24fc0ec91fa805f08d498a87b6805b00640028329002a26144d089ab0b0215a44cc8011134e17d42e985e3135e19d401686a1120d00b6287892103ce00b429e893e805b0b04331824303b20a9c36f925c8033268400283291fb6091c49f80192a42241c01689ab047608bc2b489990022269c2fa81d90ba648fa016c2472a42241c7ed893f056600544c286a9134238e41d6895312fe121401689990cbe00bc72485bb0b3e26bc2e8867505b62a22017c953134e146c1a681d91d8e415c92a8e0f06d60c5c924402d875a1c2c00881750b8610f4a8b86d9006900664d088ed0fb615b438583ad1332151c74e8236800b006402a82472a4201447ed8005005a04d449f89a1120e1aac159802f05aa0b9401989910092266432f85690b6e26ac7248703134e07640f980ed02c206f4430895309160c948fd40ed9fb624fc15986ab2a42241c0e78037044e23440a095792a150126002801900aa014409a8fdb127e0acc1239521120e26840c9802d0a3a00440ba89a7039e07641138e11071e17f422e403380aa3f6c002801900a204d449f82b3048e548448389a1005a01240088175134e073c01b81d9044e3844468838f1c7201144a9402f80320154123952100a204d448389a11fb624fc0178033135e0b6c0248011134e17ec0ec83f6809301444d08005005a26642b4920b135500ce017801900aa091ca90800500a204d448389a11fb624fc01686870e0a396c3278277219e3b544c28975013a02ac25585d1076e19e49b088d101e6121c23883fd100a108c3908347072a0eb41d389ab14124fca017c01900aa091ca90800500a204d448389a11fb624fc1268193132200cc056936105d223440a68975028201240e4805f002600bc39587af05210126012919d2356450481881d5063603c402f80130e2100ce02a813513223f6c49f82471166053c0a1803312ea02ac13b8687135e13548d8403380aa3f6c0028019026a24fc0c983e701da0b6416d82d7135e24c44c281c90a72004c02f803328721c9c9ed834b0712012407991428a73467c14e91448393404c14e902c81db46b48d590310e52004c0768032826b091c340936f26b604d413b86cd26be034c9ae80aa80a300640e4818f00a1072602a8019000a00b47ed893f048e063ca90954d0ac24fa40e681cb120e26642e885090a32089c0b085b7134e01f691481d929c21e5a02ac005003201544908663005a0aec0e4807d27be08d42e387b7127e3a5c72282090d9a0b44121899902c2189c468839524160ea44c8814d12a64f0c0a085b50d7e1dec3d6926d0846554c12b420d831e073203ec005003200b403e868b031e3b840c081ca80fb001400c8055120e07242fe89210576064c4d0807d0a3a004410689a7044e14f449f81d90a7114f648389210576198c065887f2772543c4d782d511a238a43c88491053501f6002801900aa241c0e489210576198c0c9802d1332) (ReplayFast.packedGroup 6 0x1b64212932d127e0ae442a830306123aac4cc41eb92a626440f58ebf1d7a26ac1d786cb073211e44c28241869a4b0c19384ad12e907ae4a989910652268434289310dee2614381834d13560ebc2e98399258d04d6007813303e6269c35386ad000626444b284890cc202b400284ab03d60ca44d08413081a24c420a850f130a0ed4153813512a60d342d5829b08de14ec29f85d30bba177c4018805135620dc3ef870304820b6436785c305bd0b6619483e70c3a187c1ca833306560db41b78309133214d43d0915d1f4e442c02f878a826b000c007899112ca122409981eb000a0ca44988985076a0a9c4d082ad0fb626ac2b4899906221724983813505af026ca8a42ad8e064e12153c00f000a0ca4498898503e6269c4d0850f081a12ac2e885f50dea1bbc14d895307520ddc2e2837b042e4f4c36c84a71332146c15588d10ada4ba449f88ed048203ccabb82a7120d0a6e1a685ab28da11ba10bc31106ed07ae255800f026607cc4d38965000626440028217053617442f789ab0b021a9c244866106320c9c92d897512a610941cc84e31026205440b87ed10721e9c3fb87211dfe1e7c30583030b2a07ac75585cb120d0a6e25586a713221224330829713561604193925b12ea254c212839909c6204c3f687a71dfe0c0c0658eab127e172c15b8906852f1c0c9e885c30656187210bc00f026607cc4d386a712ca000c4c88005133216a410b829713560c9c14d80cb127d0a6e381848912ea10941d982b310aa0c249c28952852f085c007813303e6269c2d48683000626444b28489000a15dc47683270072133c065893f031e072c2af82b302c219549aa809f12a5085e0998683001e07cc4d380031322259424480050ab217bc37a89ab0aee23b41938039099e085c49f8291855e0aac32c82538db211ea10bc5a904ea196412381cb013e24840b08953056a4d520f9c00f002239244cc89ab0ad226840f2c5f11db904ce001800f132225942448661000a26bc35281330d5e00444cc81e509560bfc26986d50db2126c24c82150b42167c46889531342195c2e885b50cea4cb4373893f0e62221a0f2c1b103ca07cc324851904a60ca20f9c991135e06c44c284b1002226644b28e670bd603f44d583af12a60c5c1cc83092555079632a83bf064e399a0d8d4f108fa1b540acc6550b4104ce00789af00062644002813302b212ac25a958682b3003c4d38005000604cca78849912a616ac24d88d1132226bc3528965091219840ac83b312ea0c9c4d093af110e0afc3d341598d6226444d786a512ca1224330831912a616ac0d882ff09aa1b6419389a10cea143c2ed93af110e20e442c87a70b2a090414b815883631a94244866108fa3a1c23c8659077a234436c932d12ea24fc212867705724d341fc4133934e26444d789650cc2261426984b1076a04cc2fb81b112a64bfc1a6918520fe07cc085893f2a1e23420d8c96509621a9433085c5036204d446881e510fe24fc07982b9230a162ca6141e591a2459c82d80f3021224fc86b8fdb013504ce4b28985076a26444d784b109a61a942448661026624fc0f280f311a207cc4a981350b4a17142e685c91356241c4cc85d503b20adc02541f3a5fe0d3414c9258826b129c09a41e5a2ce463c2c7918483ab12241bd837d072a0c0c77341b1876a198415886d925fe254c09ac37b06560df2099c965132226bc269898509623f6c490887f059623440a6809b23f1003e002800f26ba0ca2086c6cb0d9a507a078c6c90d9a0842059c1710475016610e80268093069c0dc90cc801f19f4a6a8003001e1d0c231814f08ae19f4a7c80970d361b349af400f8cfa500c33e947d0006053c04c811b1c3e003a019c90b122e24444878919061254aa007c005064e02ac001814f001e19f43a8869b0e860b9436486cd0e0e0cd419682151d5600cc024823d0dca06f41394049841e06043728fd48067046c0598f4a801f0014193803308ce003c02c8048801f00cc2338005064e003c02cc55101e2115c1df8664801f001419380030066119c2678edd1bca21fc36b86cd0db20b2442b800f06620dec0d84033800600cc02c8edd27be3f6c47888fb11fa1e4c4818e21029a026c45c88f70282021c6ff90bb0b1e401a02cc0331fb60014193800301e20cc422b8463065a053c04c837702364d6402c88f111fa23e447b88f51172241424583991fb901667ed801924360ab42fb86f50cb211f448a8281114d00ce7ed80050006079c024855101e20cc422b8463065a053c04c83770236387c0198f010302079402c894b114222fc4878169042d00ce7ed80f108ae118c04c811b03ce00ca078c67d0f7a4d143a086c90d3101260f38fdb000600143c9814d001e00ce11d887f03ce0c9c36b86cd10ae1d7c2318335065a026c0558e1f1d5606043ba8421016607c40f690c6801f1d0419881d110fd000e002800308921c641944003801e000c0198907009203c443f83ad03a103c615e8e3912a6014485b89a70b5624fc0ec80f1130a0d340868ebf005a178c25585c312ea389c0998998821b24fc4d782e505b64902078ce211cb6125400a847912ca26bc4ba84ab0cc20b6c9804049800638e44a98051009103b60438ffe80a3123c242829a8093000c00785ef0066241c15e85d11c72254c85b89a7000a0c9c4d785ab0d4e))) (q (ReplayFast.packedGroup 6 0x53c0a482cf09420dbc0098afd0b860b9402e83608027004c0a482cf029e1284090809306de38e41a583350d56000c32e82b307b615e42b583f912b2250c4af88dd0b6a42dc1d6879b12c200bc41a8e1b11ed0fe6009814f02920b3c250812100fe024c19a82b306de38e41a586ab0006197414688a711420ed4907436f80060dbc1fbc3db0aea0fc614688b087b70a34455436f80260524167814f09420484049866b1fb60f6c1a5836e87b71724371931b05ca0174986436f8026053c0a482cf0942048403f8093066a004474e823b00060e3c1b7839d8b923a321c7c28d11450dbe35582b3112219743ca87ef06de0a3445888af114e228411781d9069a48da1b7c89b1ca6518a19acfdb066a000a1b3c003126a15d449e434baa1a25642428942866b0a3444f43318ad615d44cf4325800626b42ba899a8637000c465856b11910aae00189050aea23fa153c0110006197415388e111d223ac46c88d503b23a7c15b925b11b60d3497a84850c021022153c0030af60a3c45841f3821623942bd89968217223400140138292126c0a78e5b2a1e0b9423d86590c96003e43a8005815609da001c0050006003c009810b130a07cc0fa42419c4209020fac8b3132238844b28433029e050c0fa8241812e07ac04c41f5823642fc04188d083e738842328401080a11f20f5c49b29f1042e00780130006042c468926d026b3f6c49f82cf1322120435488b3029e507c159811b094a129c03f896512a6198471287f10f96393c2da8e9d1331042e233800f002622cc0018991020604f40a58135134e07cc4d784d3096240e48a4810901e6042c8604135801e004c4598003132204f4081814b026a00141a6895303d644f42c7914d03ea3f6c49f81d9120e0b342e6820f04224cd40b88f6f11da54b40d3913a83eb040c4598921012a020484c41eb9166264409e8103029604d4233846b01e624fc7ed8921012a020486084cf080a3c6c1f890be826b040c8a280f30b12042e49f8fdb0129004e001800f1322004c71089850d52120409a895303d612944688241134e16ac1a681f512ea133c25692dd1e1e41fc8c2880702161f2a0fac005001e09044d381f50656000c09a83af002638844c28953069a16ac0f584a511a21b6436586d51322120435483b92a8a248415384d3055624fc07988d11322053416cc14122890aae33182ab05aa1bd430f822702824702153c1dd00250a6611a81808483004c0f586d51c42000c00281f3042a134c0ee832883eb004c22c800f03d6129446886d90d961b5409a895300062644710898509021aa42d5834d03ea090418183131332197c28682990b26174430e89ab0732211c8c0810b20f50a662d5883b107e20843f0823306e205840228211120d0906710898513220e5c4ba84cf095a4a9c961836b20fd07d60098459001e07ac25288d10db238844c2800313220f6c1a480db17d603cc43f893e83d7000c00780131c4226144c881eb095612b40ee897483d7003c0098241000a000c09a81eb12a638844c286a9132207d44d58581054e0a641a689af03e6269a0fac241132238844c2848105b2269c72481f5135d0b6618d89911c422614240829905b21c0c4d7431b88b2197c3318999124202441c342d99c4226141a685ab08b2090435487a50f964bfc41987e1076218dc73283dd0b26234418185d106e2187402285c7120d0a9e710839925863c24267884705370c0c87f429984822644710898509021aa436e84d303ea26ac2c08399210a462478b93530272041c468808f023507d6710898503ea266418993d121fe0ca2120c2b1057624847ed8091127e048415c88d083eb16d432f86a90f4e1e9444387ff03ea269c85b85bb1342167c33a84bc83eb389c9d78975064e26820f5c9531c4226144c883af06560cc419990ff28160f941ee8eb312ea234404883b1216e4f4425689210e3e269c16192fe826b000c0098e21026a078c2674135802604cc001800f000a04d44c88e21130a26bc25884a306560ea419883e506fa015c4d58029012216fc0c09563134e17dc2ea91fe826b004c09983950946000c00789911c42261424086a9000a0cac198824126fe0f941be8057005225d446880910b4a12b40c0956317661c7c9a99043020e455a099c30f06ed004e056800f000600144b2813303e604d40f58013130a126423c4013801e000c4c88965091207d40098685001e07cc4d386a7000626440028217064e26644d0856d0ad223b44d5802f0e06171448388610df60dec15e93b7044e0b5425387c327d62342009c1f506ee0c0c1da8003001e26442448005063225d4194832d042e0cbc21284ad1dfe3afc4cc8fe528a642243f589ab0aee004c02f87f316ba0fea0fac00f03e6269c3538003132212243308005072a0ea41988241135625d42c08425095a07d427192631026032c3d38299127d090634281f3001e001419383a9134226ac2fa85690dee2664365802883d7269c4c8848912a616ac0f585d104820ca44d085f5089e24c42878985076a0d3414d8593107620fc3f787e105b20db415383030612183c4cc852d0caa4e1a16cc48909b641f41b583c6854f12241b692c1060613741e28349237a43a401c89388483254c2d586a71322122475f89ab075e0e641208985126211f4743847912ea0ec432c88d10daa) (q (ReplayFast.packedGroup 6 0x221c3f880f712c2389445740f78006392485b859f0c1e174433785df0dd1010e0008013080253e425384a10d8a1b2c7ed8e970236024c167866b048201fc1fd83fd0006010c07b81871d160adc32e93a70f361fc441a81ef037607641a68e1b233e22ac0a1898883df251c45089431c4a25220c3c0430002004c20094f9094e0fec1fe8003030e101439388f4830f046c120818703770a3445341878b56046c03f82411fb6024ca7c84a701ee0acca7c84a11fb63a5c08d80930cba1f2c3f8838f012601fc1da83c90796154421a89ef08620d4207bc3171d2e24a444f892f124e24d421a83b5061216d4a47834d249221540b081ef101223ca021c00100261004a7c84a10236024c7ed824100fe0fec1fe80030cba3a740218929113e24bc49988f31c4a1fc49d340438002004c20094f9094e3a741b784a11fb63a5c08d8093048201fc1fd83fd0006197402188fb113623f447b8e250fe20acc3e540438002004c20094f9094e3a741b784a11fb63a5c08d8093048201fc75683fb07fa000c32e82b701ee010c45089431cf6252207bc65d114e25644388503051e0c0c98388e08087076415b800100261004a7c84a71d3a0dbc7ed8e9707f60ff4001865d069a415c8b2804301ee061c009834d233e415c0308001080253e42538e9d06de1b2c75692f90b32174428485130a22187c29793351f6e00940dd87108737085c48e8e1b01de243a10bc39b000500061fd80030002085a1cdc011216e24642b5891a842f0a3444e4001802600041208217066a0e6c9af86d70db20b3423d889b0caa07642d088ae87370a3400142178006004c00082411bfe0a3444b40c1848e3f6c74b80030af215cc46488cb0b863a743ac8eab24b60ec4181836f10a9000600983fb07fa0004060839b0dce3f6c74b80030cba17ac393836f0e5e0afc3cd8835042e23d448186e111f5085e2a282170e3d15164a38927114217942a24217808a085c30588af127604ec0799012842f085c453460b808a386c1a6860b113d1cbe46288bd119222fc46688b9056614341a681d906011c9e2e3881a8bd7000c20285eb119215e445b45eb8026000c38f857911c223a446c85eb11311c7e4bd8935115617ac4ca4709800619741b7879b106a1bb44bd89351296265447f86f383b212ca376c0030ad625f44ce894d126e386c48046e79fb63a5c001865d1c9216ec85b859f0636183c1ed85d1057e19bc2ef86e9110e1e9c40d836e8bbf000c2ef856b05b624d22efc2db126d0e6e060800107f6004c0018095123202242b590b71235030600083fb0026004406080950111030606080110002004c7ed8e9d0736177c44b88bd117e233445c81d9069a467c3738143118d1b9e2e182f08bbf3f6c00985df11ea240c370c89b11e617ae1a680f3027645122efcfdb0026177c2f280450bd6227c49d834d0c1704ec81a45eb802603cc0ec9013027622ba2f2c92703b2253a2efcfdb0966249c450854581e604ec89e44b3808a415c80c834d01e624ea1cdcfdb06ab229c462894711f6011410bc651027640b2060c01100020fec009809701123f6c74e80c103b7231447d86511bfd030600983fb0002025c0448fdb03b6225c45e88bf119a22e41a681d921a603048cf41db9fb6004c6ff85890bbe076c4b0894f1276240c041804501e63fb20edcfdb0a8a0d3447a4089922a22ec487891d069a1622000c001080100261d482168003171400183a906f60ddc36c84a30606025c18880010aa217ac001856b0cca42dc2f285a91fb63a5c00983fb07fa197415f879b104608cc0b0826480030ea41bb8e390b8a0dec2518311012e0d6c2fe801300061a3c00488a7118a25e44ac897b027a020c36f85890af215ac85e8fef065a0cec23280650fa63d1c1f38001011100261bb83110b8a0dec25180970d9618741818fdb1d2e38e41ad801307f60ff42fe80030d1e1b8436f8dff0b120cb423287d307ce0e2417d87290f9a4f1472f87e706aa162c15f80091152256c1cd80830c15002600980030cba1e9c9d68813114624a44ae9369027a002407981db0ad612cc86e90128dc3174400188c711820c6c7f085ef0fd6234c97290b88dbf1f8c5cc43fd88fe1b7c35083fd29f21b821fec91507fa120471c89168dcb1a84370c8c50d46121407788be8dbf3884120811b0d471a8c2488493091a250c367ce3912b51a8e460848f091222fc71c88c68d4312342438e4b1c7225e233fc8e90022239231fc003131a004485b89890ad6262a2efc003114e22841a688af002218fa2c4c5890bbe451408790208ccb22b421a895e8c7f22ac85b856b1159183e00189a30ad6266a305d0bd214e041c80045eb912e10d446045e592c210d445745df8b124292178c3130bca0bc22c1c5a5042a22122b6c69500051546455843512b9153e36a854186260c541d78eab1dd50c5625183148a7f1284371453d8006247c2ba856f1232496c48d453b8006260c2ba897a897b000c4a88575129511c618990fe88df1274229838688bb1aa4355892e884310844a48481128d1086242848b12f1104e187837c881b000c46a85790ae623fc672890088130ad416088f2880b000c4a5857911b5004e0098401a35e000a1fec915090a243a14cc29902fd0fee141800287f31a3c4e843db9c82000a1b7c97f1c9e23d2009c66b1fb6) (ReplayFast.packedGroup 6 0x189c36d9517046a0814672840509cb16d42d58994852311ec1d88e210d460a4416982831176244448c8913121e0c2421382bf10a90b4e35286a713510a4623d86550c8611e42558e210d461ac42e1852f0a8e1b6c10282b105a60a4416a885b2a2507ce00181f306af0a0c48f41f3880207cc0088e21141213942c4887512620ef4a81847f0bee11f42559449000615bc48d895f133a262c4d188cb0d4e10c43378357058636722c4c0031c4213942a28401141207cc00881390cba16242cc896112b6250c35385eb891652022ccc65d0b32177e14189168b33004409c8489029a3a1c3b984ab059639fc2c8c6ab0d4e24ea2c4c2b10ee605322a2c545084e10c44b5454592ae10ac4ad44e5880207cc00880011cb6005424a85f708f213cc27784e500720d1ca04832889cb000c2bd84b38506235a0f9ce210002000c18b84b3092a117c23c84f3069200e40f944b3897a38840f7848f0086160c18b8139000619741d784b308f611f436a849b095608542a28575123e263c46789a50862139416193d910251516247865d1232265c4c488c9132a0e6421882c30d4e1dea259c003008600042a289970af612cc47245458002042c259c0390692035c97644019c42000c04f849907620ef423c84ab071e10047c4837d074e0c440f784b303aa144e4c78575131112ce971857526d910061c7809f0cb2126436b85c90b9a048499682ab03020d9c0a68e5b04760c9417282db1c750e3e2e2837587523e221a8c5c51c720ea41bd84a702990c161cc84e8823b0ebc1a440138026044e1fd89148027046c001865d1c42004c35181130022170c1fd88bb122224746ff85890b16163c08e892312620c1419ac42712250476353865d057e4f5408e43058b161a9c71089111cb624c448b891307660afc3788855072a0d747c4890e854f08d472241879c42230421384311186005446341138236000c0898013000637fc2c482831c42000c4888919042e15ac48e891b0d4e162c2c782bf1b3a204c4438e21122204744918e5b1d7e245c25584312a31047633786e905aa0b6c148890a817f0ecc21383c88027388408d80030cba004c021818703de160c05f8575123223244ca82c3010e37fc2c484910d4e163c3e590070fe217dc72d893113121c544b640bf8236197448f89a5119e0b0c04386a71bfe162424880be8027388408d80030cba0044009891f134a233c4b182c30d4e37fc2c480870922162c05fc58f200e17dc72d8931131e39f44b940138022388408d80030ade004c2fa88cb133a257c48d8dff0b12163c043900680f70a0c48e40138006046c2bd85150026044c000807b04760fec29e88d711e2243c01c822f008a40bc79b901b017e3fda03dd20d11b208f403d40138006046c0098113850622ea009c6ab0a2a000c2bd851d1c42197415c8dff0026044c33f88dd0a22169c04384910b963aac34a83030a05044e1218dff05721aac00180111c42000432e920d1122044c0ec8961010e12443e586950fe20c141e483b312e1044e44885891bfe3884001865d120623dc2c78591010e124480385f70d2224c497d83b311f1004e008891d066a235a000c00300260fec00083510022044c08e82a7122a247c48e82410af615bc08d88d7123622ec28a8dff066b48340ec88f0854f0474149811306a200040098003066a090415389830ade25f479194451d5a0d561898096866b0d4474e811d0526044c008851d00020fec009800302360a3c2bd856f0a220e3c0ba84b30daa1b5c2e482630cb211ec1aa411d866a1002089c3fb0026119c08983751216144c08e809486eb044c1a880110002004c0018fdb127a24ec2bd856f11b224dc0ba925b1e4651144938ead06260d3445e80970b11044e233811306ea144e009811b06a2004400083fb0a7a02221bac01302260a4c1a880110a3a00041fd80031d3a0a3c2bd856f071e12cc36b83750a23046c45b88d51c6a19fa259c5151d3a046c28e8f231cc605d445b8e3511a90e3e08d88cb133a38d448041138526119c1a8800107f6004c089838f123e233c1538ead059e536a1c7c1130526119c1a8801100020fec00980030af615bc1c7809701323ab4a7c8e9d094222441538f230a6a257c480956b06060adc9d642a786a23a74000816102ea0a9a1c7c38f1176246c756952e871f024c45b88cb02ea0c4ca22411380fe1aa41a880110002000c32e8103090e0ae40798095012e3a7444883150f961db4089838f1142011444d438f890e1aa41c7800287ef24147e884b312a10c562e48314871f197409d87cb0eda04421a8c00107ee000a198c3b501060f22147c11b119e3f446ff41ef8006258c2ba895c830f388402185830006197410a80191dba1b5436b85bf055617442f8847908f612f419284ab0cb21a94789932d110e0d9c15b87a70926123c46040438006010c4cb856f1325010e19880028003004c00180010236090402181871302004485b897b0ad625f20c3c0030002004c20094f90942010c31f84a71fb63a5c08d809300fe0fec1fe865d030e004474e893b12c222bc1b78903056e39ea0c3c0430802000c0c381ef0e4e0f6c85b89950af223a20f7c00303770a3444d418780060004009840129f21284021863f0d8a1b2c7ed8e970236024c167866b00fe3ab41fd83fd0cba3a2c15e87a70f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231402287a70f36221c32980f70ca207fa060c02f06de004c7ed803300061a8c06082910402231445e8e5b092a098c469429191f623cc72d84951212098e23c82db1cd1080601980c10e161a8c017836f00263f6c74b80030cba1e9c3cd87cb110e194c3ef876d01ee0a4472d849505ca11e423d84ab0cb2098c02282010e9a216c78982db0ba23a4499886208403414c82882ef0401098e493957312a908061008115205a058403f87652aae098a148c0030cba00cc35180131fb63a5c3e5876d0f36194c0178947008a0a4408a807f0ca208040b082f681ef00442dd80f68523004c7ed80330d4600bc148865105e64142060c0330d4600bc0098fdb029a0a4406086cb0e0653c44a388fb118a19444bc8045028240b2060c01300661a8c0018001064a05841a888c5030e230445c86b12082030417b88b701be073a1a8c32502c200cc01780131fb605341c78351129218fc499804503b24144179902c86a3004c01780330d463f6c1b78003064a05841c7829102823a5c1a883950a8e189c31086d50ba20d9c4c08651009625ea1c7c0011d2a1032192c013005e00cc35182911fb63a5c1b780030cba1e9c4098325120623dc47a88b911fa10c49aa814109d223fc1ca8546864b004c01780330d460a447ed8e9706de000c32e879b0ca607bc192814106a20e542a386270daa0d9c4ac894712f64d544c043678cba11e443a84ab0a8a39fa1a8c65d0f4e204c273877b09561514ac28870864b004c7ed802f00660dbc74b86a3000619743cd8653029a0a4445f88c1117a23349aa81d92452232411588b705e605d48c8429180221b9a0f7c9490c7e24cc463804529c500ce01780130002000c019853b13063a742bd88e102ea076e01c823b039d00ce070803283ab3f6c46c80390721038674e823b00223f6c000800326c2070c4a888cf1fa2241402290510d2a0a2c179905911d640b40ba80e1039d070e12380030af615bc0e181d5045e076c0ec923703de414434a836506c648ec9198337247107be46d954d1299076e7ed89372a9a23620eace9d1202553446a41c3802223a4aa6899c823719741d984270316124424788be82273f6c06ec2bf117a0adc45c403383de12f42478fdb06ce1aac02185830006197408987950f4e204c01980dd0862046c36c849b038612ac23e83b10cb2516a0e1d51909c60e64467411b891e11e423d84ab0762138c42a83990612265a019c0430b06000c32e8e5b092a0c9423c866f05b6520a017c0131fb600040018291006601fc01782ab013e12640e183b10caa196423c80fd0956164408d81ef110a0d9c0ea80dd1cb60e9c22f82e5064a17dc7c482db0dae220c94f92a5024217fc46741d58cba12240ea87950dae516a08dc499005100be0098fdb00060e3c004897b0af215ac1a888e112fa046c1d4802f216e076a148c0030522100424c88750a8a13c40f7842712e615d44b644f1893211e42e48f8909e613c42cc440185220aae001853b130615bc92d897c8523000c1c78e3910e100ce0098fdb00061974019838f1d2e38e44ac892f12f20acc244800912f615e42b588e112fa0ea401790b706ee23ec4c083030b5a140a019c013000600cc36a8499052214ec4c18175080100ce0098033005214ea019c09f0caa03f40e18033110a3a7444841c39fb600a4089c2b306cd00ce7ed809f0caa03f42c883b10006000432e80330dae17240f7818b0922122406e885f1cd6233a06ec513000500ce04f86550c9611e4358866b00061a3c7c4837d00661b6c985870d0dde00a4021832b0ab900ce1be83031f123f6c04f865501fa16441d884790956000c32e86cd059e1d942cc802903de07542818491118d004e001801300fe03740e1809b1d5a044c24d811f10ea11ec15886cd05960b4432a85a1006608ec44885891f120df42cc854500520604155833720811666a5580008b13000c34a8588866b0cd448845898b421644001865d07f6247c2c48575060614b448c40338136126c23d86550c96047c16882cb0d9a21d474386b11d5a01fc0008003071e0dbc2cc803329720bfc2f7861f0abe063c11b46438006182e14188f08b33026c24d811f05963a5c158887500fe0c0c2cc8423064215122ccc2830cba1626488890f091e140a019c38f0002000c29683db007252bc2a28283006510062bd88e08523000c29d89831e4615bc4be41f38b860c4c29a40dd8026000400180dd019e07cc148809b1c4214ec4c1857b0ade23844be83130a2a4bb499c429183e60004009813900fe000c0a38119011e045c1488e8710ea11ec2558659265a0fec00185451222247c29e8913121e245c4858a0907321cb4355859883e7004c000807f000607cc0a38119011e045c2008291071e21d4a78836f0a8a2bf4a0b83fb0065100640487b705322bf4a788291850624520f9c0130136070e71081128027004c0898291029a10040f982910b120dbc71081390006126c3b9887505620b2c2a28e9703860e5414185999c42197448b944d0ef5070e148849b29e211ec32c864b1c4221d43b986cd0dae0004743840103e616240e886270bde1bd411b81c301ae09da0e1c3290caa166429781c3068d1666000831704e116260a682d10ee50a460f984010d62000400181470e16396c00a849508f211ec27986430caa07ec14885a506de) (ReplayFast.packedGroup 6 0x74025856b021603dc354865d094a023c09082b105961e94419860b03fe000c009802f003a0a0c1cd404b88ce120c24086e5009603bc04794fb0841012e367834a806700bc00984670002012c372848309020234a7d803312b5012e00080391fb6000c017801d0ad6042c07b80130d521974025893711e642dc15e879b0ca6091c9b0818f0d1622f413a81cb039a0b940b082270bde07f410182ad008a179207bc5a90b6e240c85b890080973f6c017800300261aa4159865d0f4e221c07b87a50ffe000400e856b048e4d8402588cd133a03cc0c7868b04ea4d9c17289711d7e0edc706404b848e0acc7ed8003021600742b5802f00261aa40e185d100960764480818f0d1617bca8441c380024d841238fdb005e000c00986a9056619743d3888701ee1e9441987b10072042c00e856b08ce070c480831b0dda03cc15682950c1d070e00986a900060acc32e879b0ca61e9c3fa802f0002063c345827504f24d9c2b081cb039a0b9404e831902c2089c75f92290d2a1a4425583ff11f1042e1fd802f0b8e000c00e85790026119c000810b041e084411382350532070c14895430dc9070e00e80030af200bc1ed90b711d216a47ed88d90566058400986a9000219743d387c326c251ec45b80910392080471c8404821700bc2e380130d9a0b3416882c9042e235c45d890b123a08d4abb80f30176243c48b814d069a0b6200ec00301da000c00e80e18516239200ec02f0002004c001865d01c23f6c49a872711fe0adc354824726c2232424380f3003a3924343899504ea16b40ec82d50b2d0386017872700023f6c001818f048e4d8434a8013126a0c6c07988ff056e00bc354846700021b9400e8e490e12265407783a90b5a25741bb804386064eb200ec93505ca266c17482db003a25b2017c02f000603842ba80ed005e000c07085750af62394021818f000202ce01c81cd0166072a076c2831231038601780430002265c085803907f6247c060c2470c8100be00980010022030419281c306b600bc4d2834d01c20fdc467936107f6247a070c90512c63f6c3c9891f0136233c02280ec805f070c192802f0476004c008835b1fb61e4c1fd88f1045e0aaa017c00300260c940e1848503aa00bc07081ff00222244354865d0f4a20cc11d835703b2190a1abc013069a4be4300923683ff0a0c48540e183860d6c070402f864a07fc1a8823b056600ba1a8c40912160adc47841ff9fb61e4c75c41d5864a004448181d505820adc48e8fdb127507560088367002603044b08351064a224400181d506061a549d641d580221454a2e807a838700440e1894f24b60d9a0e1c1c312a2172418881d506fa506449e86d9272d075619281c3120a0af400189510b92004c0608963076a120c00888910d52197492d831103fe267c98386710a1e0e3c12192fa8387004c060800308020c941ab857b0022224435480010cba08ec11782bd07221e6c0ea8653245205840e1840d862242a2200c46708fe00a41a54357800615bc1ab890087230fec1c7c53d121d0d5e92d88f4864b0304008801308ce000c74e85cb064a05cc90682111e4614d428482b106060c441a5836706ae25442b7894c86cf000c4d2856f13390d5e00180130d5219741a685ab0f4a1e6c41987df0b260db42ff8356864b000c2e58e9d0182004400986a908ce197411e81ff041e496c75582b105a20d2c181832506a20d342d5879b0fbe0db41ab809b000615ec30288dd116e235c04390d886a3000c4d2857b11d10c9600189510af6236a0ffc0031d3e23ac2b9899e8183030418a80010b960bc422c8313075e150413890ff047a0c32060c00103fe023c00180c104760d5c00180130c160c54008822f05060aae48e890f11760d34022906283ff000422c83a108de153c1c340c1862a0382019c2cf094a0482017cfdb0002000c49e857b03a9004e009802f1c4200cc15580e10a7500ce0098fdb005e388449780010566000c22e865d01de251c019836f11f60304470832512f615ac4be8039216e19449b0818f118a1b940e680450f36089c0ff4325805e388406088e1002605d40f940c1805e388400185790ae625ec9fe897c806700bc710801300063a74393897b0af22382017c0131fb60004017803301823a742e382cd0e4e084420283db02c242dc14884e504020afc159892f117a126c131429188fe1a8c131c08d024108061ed90b700063a5c32e879510420a2c47288dd213e23a20e4c00302360bd40a0828b11c5046e1ed800305aa0b6c3ab88ef0af2266a060c0131fb600cc74b802f0002000c32e836f26c21a8c08980c1044e046c47b88f511e622e414887a7029a23f43e1843102821bc417a81c906c614e208dc001002600bc019836f26c2044c0608227023608020ffc65303fd046e3518fdb1d2e000c32e87a70f36221c32980f7064a046c022826282373f6c46088bd119a48a40b0843d05ee1b6403f88750236230a192cfdb1286253c493922902c210f417b86d900fe21d408d894484c73f6c0018e970d4619743cd86530002080c0b082631cb61254172847b0c961964130827705df033ca5c42638cba1e6c329820302c21f2c3b687950fde10f417b86d900fe21d423d81150a8a0ec40a083c912b508060018001002600bc7ed80331d2e0dbc9b081130182089c351865d128e)) (q (ReplayFast.packedGroup 6 0x158a273c67312d111a6248846889cb091ca9044e38ce225f225ec447083111a6041818a810b02145728081189102160418085155d102660f8c0707322f52200cfeb080210d421b8d2c83e355acab641e983e2419c82281e920b910160df803a88033fac6c08feb086634da1ffcd75096a368a1fdc3fb14b628dc2128a4687f70fec51e8a2c87f710c451443f78c96196413b43e19c5e38c491043db8b5e15a428586071d4614820cdd55f03350e7e181892c85fb111417e439b8d6212641c84397858a16e40228493266d0e46335867a871f169ca16438d861e3ff21bcc31307c219547804371884e0db61d98309091e0f1a1b3c2bd276d0d5eabf8491091a353a192d43f286a353a18fc6cb0d920df218ec6a90cc2530a18dc5cd1cd90c0632b864904e901f62d985d30a1e01f20fcc5cb02e63c8a0f8c1f9247a07c48f441f983f207b48ef42fb8c2e08ea178c68b04ed00361c18127016e0fb400642d98a2e14ca155c32907ce3b42152c5550ab6196a053c0a726521ca214bc5532a010a5617d831e852700048024217837e0642100c1bf02f907fe2fe907281ef1a9c07b41ef9376270421889ca83af025c9af41d3857a0afc55241b9851a297a025c04b05020a3462141b38dd219bca6c41ad8b6e16d45eb41a7886a10dc6a341a1889e395a0cdc19b1f2202e4880419b819a3bf20ccc9ef2a81046e346841a81ef1aa43558cb48097289c14189fe8017087c2c7838d1126002a023c06506c60e04025804681cf41ac6f040a5824e0fb405240d5870640ca061c2990421012e39d839e80930afc378400d8ee20de4006831c8087010c0248f3703423cca024c1a70372411a021d067209a3d02017ce3d1de23e4a016c02f005900fe244848d150100be0a1813b150900b64ee81411361008677480211eaa067c8684021809206847a4401d8332008406a801d0332008406a8f98804306640d681b303363e9200ec1a11f29004e0618ef91ded000e248849319d1000600180210002004c14588e6802700b4017801d0042079c009800319ca05e47ed828b11b1004e010802d000600bc00e800100260a2c15b82930a3a19fc47385ad03b2075447782e505b649048b1846908d6216a016c003003a008401f802d11a900fe1458002806716aca0a4001800615cc010801d00020af415d88d51d3a235a000c0030ae6008400e851d0cfe004c017800911b60d342d5850f0002012c2e186a90cba1e94419859326ca174447787030c3e08dc016ce9d09650086073802f007e0eb40008033003a00b422f8039068e0ca426580210272193c16a85c30176089c153800906de004c02580030cba010a073c001005e00fc00e8033005a117c01c83ad068e0ca407b82a702263ae2021c6a91c2d00fe017801d054e00241b780010026012c01c803300221aa4001865d03aa00fc480899d131625349d3834d057a07bc403895f25ba0ed4218896f0316113c03f80e6807f0004017801d00060a9c004836f0026170c01f88fd023623dc218828311e205d490b93070226010a08dc2a70b860c4c983860a807f000c017801d054e00241b780010026012c01980110d52197415e87a5106607bc01f898d12b62524287834d076a0c042c992ff03b2174425586ff126500fe354804b0cba0af43cd87df0f4a20cc00487030b86004401f8fdb02ea485c983830303a64eb44b0894312521bcc460403f8d52197415e879b0fbe1e9441980090e0600fc181811b03a70044439843112c2143c1a6859306da17441ca9048807f00242e180111e0214d428481610506197435482bd0f961fc43d288330ffe1e6c338891d111e243c488834d23f60ed421894430b264dcc0ec81d703a64bfc1e4878900ea04c42ee803f0e3650420f7c02f003a0a9c004836f00261aa400180010096197415e87cb0eda1e6c329803303aa00e42e1831308b23c0429a930728163acc32b816121fe0e5c36c807f265a0a0c0f788bb121607f60a0901c805b170c01641d58a2a17bc34182970ab907361dc93ce81130a0c4874033800600bc00e85c30022004c2338001001200e401981d5039a1acc3c9887f0496026c3669515077e1d64a8b83ad029a02220eac01d005e0024153836f0002004c23380390066012c00185c300221aa432e8175242e4c1ca6d811305ee339418186cd0f9601fca8b87f1072a53fc47b894306e623020e6c01d005e0024153836f039a170c158932b06a1073617280010026119c017801d007200cc0048003002215b408d83031e024f4432b864905d209dc759885d01a6035c044c283011100ce189845900664f440548eb28387108c26995110a89046e9d6810b8506244207bc147094252d2019c5c3062611641788f0127a20d142699319065100760008013005e000c00e804b0ad6042c07b85790d52197401983db11aa05f411b90b7057a1e943d883fb11ae3f6c46c8fd302360a949b080f3116d00ce001810b0066070c30541c98942051ca5c41c38386000401c80330006004c017801d009615ac08580f70d52197415e87cb0fe20a0c10b891b123a2444891890f07520ddca948303066a3bfc48941c3821600cc001860b0006004c354802f003a15ac08580f70002012c32e803303863ae43cd87df01de06041418217121e247445d8045069a0dc428f903e838700bc00080030026) (q (ReplayFast.packedGroup 6 0xd3e172951083bf350c0438c6c810b077c040406980d2020404284cb03bf1b3470182cd2a2626ba07dc5a70b563102034c1e105b60214265806900020b2417290e0810b0b2404080a900ce108c36b841917ea4c6404280a185ca0ba2042c5e30b42548a040c06708460b4416686d90d9a1124040890f0996283a040c2cd05a2215c0f084490e8a0ac416d80fb0102248c2558895010a0284079808481f7078416682d110ae019c224874508461b6436682b101f612ac48740fb85b6077c1a7838b140226d4502849101f50e2e21a838b15550d3e6368ab9141a04ec1a741df85060a0451b89cb14a2124407983b503be21c21c5c13b11e20d3e16d80f3203a1d9c97287b111cd07860338423059a0b2436684ff011503ee079863a81b703cc050c4870c75019e05088fb0db2112c033816b0592112c172800123e1028647d86cd1c060b34164808b92160a0c49f406985a20b3404d406785920b4447d82cd0db224a4033844b00d2112ca8f914705ca0bb48b9406981521d9420c83332a65019e47d80a900ce23ec49d892905a20b34045844b015a13641f3800101364b448799135259211ac1c5877a80cf01a447d844b127602b426c83e705921b5c0549319270e168405082e50bc6019c30b92ed04790286943927d127a4452034c8fb0d9a112c36c893b0a0224a426c80a900d200049644069815a0f9c4a280a1226604c4235838b097e202c3ec93a300d23d9c06d90951dae403a050c3e7015a10644a282130dae4c642d0885705a20b340f3812d01421d4c3ad9327279a203c25f80fb03c201a41998fe483c30d3c0f080f3119903ee0508753274604b403c80fb12b2245404d808721e12516931910f127b04c4235838b1e9a028225fc46b071612fa49dc4f3125223ec22582d1059a24ce054809b01c924a647d80a9089624bc0ee84f3067203a202fc05f1c25002e083812500c2002a3a2c0950e8902160428a2b010e2812493c1490a0d23ee47d844705a20b344938928925f0ee43224929812a1b7a493c2d10291248e22382d10db21b3448748fb888e0b4416686cd11f5243e0a4850091f713fc44a48f1851a31b2477c28d1401020647795690106020462948ef946e272c0438a0c91cf53d43d748e18916124c58748c395e612346a848a589122ac244ec5af1881225676c8895051a2ae244ac2811db1224e44989e505022d5a449c27f0512282a447c2831691223636c90da813f0ef404f47738ee62c3409d8a56911337640a08b2a910709fc5af4877866e0cac78e4873851a282a2f0c6cd0bc10556895815510e30b6ca9c4857877a094a426d1991855211e8ba8ab122ea0ae461448419aee371a0a2c12502891c262d994508ddb16d438446c585861bb2198c48306610b7633a86c4816f1a2416e400d80de0032052c0b70149035603780d4839b19a40e6483f8b5a48a241dd543211d05be248816e906f0e2478644e389b2138a1cdc5cd0735158e3818562902f15642fa48158dea17da408c5191de920162229196874311041d048038dba53023d4c68f0f511fee2de8e608fef19c4695478f8cc21e3a3fac5a9230d1fce2d493888fd716cc97e41f78d4e07da3f1c5b526a91f8632e91548fbf1a9ca5447db891e523a3e9c24d1ced05be161816e8f5f0acca7947ad8d623ad23d5d1af24d91ea63378c828f3f127ca554797890621da3bdcf4d29d905160308144814304b405047758c96437a3b9c143138d1dc624583090862487217ec09105f91d7e24494410afd1766252808f070f11641c3422984521764304430589160c123aec3950c191d3628586410ad249fc27842238b8e088a3a4c6671cdd1cee338856b0b6e054a399c1530d2e18cc762473186520d1a2b9c5b10ae51cbe330818a8e5b023c075471f9d1e1a5a38dc49f0dc51c4624380f329651c360b9840c8e13123c9d444698cc211a220bc3270d120ee420b46ff88961062378c70b0ddf0eb4a8b40f98b4e03e2376c0870922044212bc5230f56095a375cdc501e62cb2373c6e71be6176c6fb46e78baa175c6f746e19bea37f42e98dfa8d9f009402f8f188d8b143c2ed854a84070b14022849325e2080a2bdc22d0af51ace34394ea8d2b0eb423246919a7210d45244683909a181a1edc5d707b5095e12182b504ad19fe0c882788bcf40742f384fa8cf713349c642d98b7a0b62336c4cd2239194e26683bd04f919460be843c8c8703f432a809e8c8310941b6463f85b61baa31dd363110e1ecc400863b0545183e16282b9178d140e33085028c0b3a0c89045ff8d561cc22f6c6830df517960ec838e8bbb1e5431985208b931c1c3ae427b857209ec80e45c1a0760d948db4599845e08ac5d045978e16153a16ec44f05b916266bb8dda8aff10c40a9457b8aee16cc2eb903721f115e62e08da48ae70e64303456f8b8a1c2c977456d9b6636ac6d645638bda1be22a7c6af0afd13c61848fe289cf138c3388da30ce635c41458b83031e0a0c1468c650a3e22a2271c4f109c6178c27345418c5e18ac248818a8a7b091c174873f05c914ee29785398dae10f228fc2472921138e27184f08a270c9c77044f18cde261a261c2cd0985138e27184f10a2606343398d7105063194123828d05d222a2289c67309c613c46b8832721f65282278c4e70996193c3368327088e1064754826d0caa) (ReplayFast.packedGroup 6 0x425c808912f003643f4084804680e7430c81d91c300362e3c023406d801a4cd43df81e70f42016c29b832f0676014c02c838300de41cc2fe85ef00da03541d1874b226a4b4426c80a909a901b63f387e5278a4f6c14a90ed00da420202cc1bf224e4fdc13690b12375014e006833b065e0ce402c90ef259e4ad405883ed00a6028a02cc1bf03220cec29b805900e61d6c3ea807880e7003419d8073080a02b485580a307da4632039c785015a101202cc05b0aa614dc006833b065e06fc95c90e7016251ec295917d025a1e143ad87e90faa4ac41c085a100e64ae405880a507d60162052c073257202c42d092b1014a016695d812700b2019483b4127902a41dc2fe813e814b02c423584db0ef5016603c925125264ac41c0805880f30e0c0db405b8d16003419d832f037e41d43cb855d02fa1b542e6865507be0c5a029c75b0faa1ca4962400d828a1ecc19d832f037e0ce401d80ad042e14dc03c800d256a4b14026c3890149003602981bf007602b40a287b306760cbc0378127001a079c0264053842e14dc0df803b015a05143d9833b065e0ce402d80a5256a014c0f38126814b06dc3e89327014a1e148c641b786460a541f692c880a7014c026d077256245f41b181071bd20132093c1bf046d029e08388be80f306fc10b803b015a1ecc0a2812706760cbc19c81b704b6023404884c50402496c01384e100de00343bb821325124a048b683ed00f2029a3bbc2f32479138693b907725620d8c47a402780ea421c9c7918a801b049c1c1800d004e01e48c644c582ee083c2e68316836f05e40bf84c5036e54bc168809a828b1ecc19d832f0f7206fc19c87b52262449c27091170706064499a8537015a4044897829521fa1f443bb81448f730bcc3d947b5837e00c23d9c33b037e24e48e4832f23761014068910507da0ce48e28383032214dc19187d1264e3b448a547978f2e1ebe0df947a8f2f41d428a832f0a591dae8898201037e064483a85150ed6472c49c832f0edb4d7c36b852c8ed706fc11b82f325190bc60df87a100620bc23b3c3d5077d1d961d6833e8ec31aa424295748ea7123c21387f68e8b0aec15f8aa88e8316d4991472b850621ca386c6a50d56337a37dd2e31bb2366c2128d6a84cb0b340b882648dcf109ca6246e191c22b7c2468d0a8da7082447c46c598ee12e462c4593a7ae37321b4c36906ba164a326c6690ec118ee957924b0b1e4aa2270d13509c244c215ac2b5151d17863e98b5b02ca059c5da4543877a106a25fd3330922123c570443b98c6109c62a43c1981e307c610878d182d0d961628bb880eb497c84381ed2509018e00d806303da01d40848542853b1b9c37041df891e0c2486284f082df193432b855e82ab055468b85b9181d05562db85b517a903fea468c0f0b5a379a06dc4590719019e2f082d1053a2344033829d05a2215c2f093e701b60b2436c86cd02aa33046d380f30502296c34681df1a9e50f404383c10f6a1ee43f7876d100e0f2c0b780ff06060d9402b8d0c878303cca9c887105aa0bb46ed86fb203a12aca2b876682ab215c2f0829d130a055406d8067053a0b4442b85e127ce198c15886a901e612fc1e087f10f96178414e82cd059210ec64985b50b56213492b8cd68877178414e82c90d9a55dc3868cdb0b5e33221e0c5e1053a0b240aa80f30876036c1e0806705a20b34a238a1b09bb05340d044bf82aa03cc06d829d0bc20b24441415581b60a0416482cd10ae0a7406d85e1028210ec04386c50ed61fbc3b387ff0f6212fc16a84dd02aa388c4218797084612aca888a7682ab32e40aa8dc689bb1b3416482cd10ae0a7406d85e1028210ec36287670ffe1ec425f82d50d0a1bec2558843130912fea9c808a887710ec14e85e112c910ee36c82cd05a2019c0ef8095292d10762d78e88827b04f4219934a87171aa43558c268557197ca3b418b876a03cc355831d0316137413d416b815205aa14ec28301b507861cc860c83bf110487f8805029a0cbcaa741a1889e24ca0b5d2ed016d036e0b5806710ae0b3416882c90002245c0a6890b122a050406d416b859a0b4445d411b8152068206dc0f322950206366955680d317c4a98406780d20eb4033842300d2020416682c90db205ac17287410f5602a4a5f80db0ab20742040c2d1010202a436c806901cb0524a5a40db8d1a1074042c2e507ed0206034806708460214265808101b6019c21186d90d9a141c03482c90da61b1c36b8627262a0b94a5f8ffa81b70eb4034408180ce108c034808509960b2436c86cd05ca0eb40408506810b1b6436693108103019c211806905a20fdc08d8765262a0642034c1e100ce108c26c83e70592020405680a900d20f040ae892f100a0214197843b05ca1fe43e7800127561cac06d90251c0a3e0a06dc2ab223e0a748884085810201a4193880480d30204054806708461b5c03484cb0bc64e1c20c93190b42205c3ba406980d201fc04080a90d9a380c0f080670846215c16882cd0562021416d838b0956039409c80db05ea1f0c3e087b325ca3c449a786310f5e077c46840db85620b34168885703c202043668e0300d202141c584ab0c7612fc06d8b59010e535a06dc2db05060a2c06d8b4e897f31fc25f463b810201a427fc07f2a2912fe54582311655077e07981de87170b2404080670846)))) (q (q (ReplayFast.packedGroup 6 0x138635584e08b27164c6d04691891e351a1f1c3df066e0f8a326c2bf158100ce0798032854b0efc15240d781ae09e231dd4a51a8d18965b5842b16d9187e31283428c371b5c8324617857a2ef2302c03b068d13ae38586d509d618722c6c2bf0b19180e9ec81b715c9180636a86cb0c3d17f632a841127d117ae2f58a01085e311a2f5c427086a280a02cc23500b117a63488427085e28e22e0c5c11b0610dc52445c18856527a2cec4911149163604185408aeb051c39644698d5611a22b1c5631afe10bc52c4563886e10ac522455d888e00e40a3954e88330c9c223864f099649ac20c826d27d1080e2dc82028ab710bc2138a2e8aaf12442418afe8aa70a3453145438916122467345378b6217aa280c4110cb513863538cc489b7063c61f44d9aafa124458444c9857e3672263c6d507b913162e28f20895f10fc4974477898e150a234c2b7276d119e2119420880b1714779440183b21fd21b4c49f06d10fee0a083e1808a0f8209bc2cf026d0fb607983b71d92386a1f5c5f50df10e8e04882f6872308bc058415b82b61bf21c4cf8b029902e67f380b922690e0e11e8208870312043e442f185a20bc21bcc2c726590da62e6839085c7092c17182e886c715d435e8309067218b43178e7321ed0cf617983048677123c18481ab0c5a18bc7398fe286731bb48a8433382c20c8e03f82f6804f009c79241f78ba207da17cc4af05f10c3641185af0a4614242ce42f18b9a0842176c247059a0972151c1d910790a7e0b08260852b063c4084027804e209a13ec5d10bc509be16a82a284d70acc0934267892a132432a847684b313243b442498a3217c42ce86c91d7908e615f84872965031e7b580c7220902d605c80b51f25089631586350e45087e1d9872e843b121c99142178b8a1932109c2b90e21082e1da8468821f19a424e86e280871964849402f805e043c02142018ba61c220ffc489273106fe0ba90ea836f1aa4a9341ab8b6a1dc20c5c5b50a1654d20afc5c70721051624e84fc827f169c2e98606825f1de432a827c825b06ac7d441278cbe4862092c6d50b41042615b82b9154504163408e9a820312941f240e186d2181a06fc45906f102961718562814752745f6842717b901b614f8225021e041480a4053a8561b14632404d8fc22e8a013c79d107d007e3b6947a801b1b649af400b837e06440df801f1272009c0be840500a6171c006806d04b609640488537014651fc056807f0016027400080191fb61edc17882e50d1617bc15687030c3a0ccc1d6855d0a123c7406f80a5257e4b3402691ca81bf00044d38961132a253c2a281de814b000431d80a50a8a26644a9830912c9029600092650b1e4b22030c8cd119e1754469405382021014005809d037e00340368061004e05f400f808d012251fc0b080a505c6079402980a700ae037c4a989a712ca234425f82bf0fc5037e000828b11b223a446d88b7056603562499468814f03844cc40a580c201e67ed82e4804f00349e881bf00da05dc11c801f080a24e4755808d24b616f4051800b013a0184052952d066600047ed876b014e02c401388eb04562412013c0010c06009c03c40b1a352419c083916c814f22e446688cf116e22f412488be814b3aac36a86c90b7a4f4492d833f20ea0ebc40a873c814706fc00f80df007501e630086032389007e0df801f032101ce2e091c280d7197c3308d5880b3171c05d4053801a1b541868eab040100ae20083fa803f00340df801e801700340df84050016034410b801f80f201b2005c1bf032200340df806d00c2007c0df800d00da1014133805326c224e4005833300020ddc0359011220a029c87e400ba0ea05f40008edd03ce44dc8089105225e444400590fc803f028c0df800d00da01642ac8557067e091c03980531272007c755925b0ff61b2436a83af102a140200fc55700e615640be823d03ce000400c90fd224a445c8089127225e444440a910300560e24109801e814706fc006806d080a037c03cc24700a50166202800d037e016406f821727a251ea02cc405001a06fc03c833300b23c74aad8f0102fa0b34a7392730c2e1eda02cc00d080a01e41998059075a0ea40df821700da4f440be82cd0b8e028c137826709aa4d7c34e80910f6e185c30d93930aba0e4432a847d0951028e0df800d042e01b4030c68b00e501660df81910dba17f429b93d10eae17bc13380590002444487e913720224414893912f043e0494030802b0bd101e600681bf067e54b431087a100da4f442ad817d00e64f7c0af820a80e7091c13b40718572062a037c7fd05d61ff4176833c80db05fc28a955a80d73a0c302900b06d644a2029c05304be1b5c755400d8002003202dc42708622dda02cc1bf1272014e0be817f059a097a023c28b1361006e5cf822f1685003619c8053001a44c40df833927ee471413682ed2541003600687af062606fc02d81910a6e011c197800d00a601641c183390b1a01ac84b912f222e444487e9011052a01c400d81ed02123d643e6406b837e00ec0c8853700d64fdc13680a904d60a5c1df846700f201cc8d4928124e201bc10e806c80f3468c176924280e701c4109806d05e6470a036c38300560a543e693c51cbe1c5c41b836320de04bc812405b837e016c0c84047837e014c036800d0f7e079c0ff807327ee) (q (ReplayFast.packedGroup 6 0x2c22276c48718710d9627682b906c913b655f82b71525044e08982c5056e2b2a089cbc305722a7a059c0b302261394276464d85661932276cfdb26c20372089c0b30d1e105c2728a7f0226108c27680dd104a0af40cc482581263d42276c0b3056213b2089c4e501661af4158800102261e4c50a954314ee1f7421e935f1086058403f8f2527362094317887c94ff139420b80b314fe044c0958fdb13db29dc21a82bd056627b2089c4e5022602ca53fc4e5082e02cc35e82b100023f6c06e8a15025629dc53f816102ea210c792939b104a18bc3f883c900fe4d7a53fc0b3056210f253bc2bd05662ee2533c2bf056626da52fcaed017e2be250ac2bd05662f0a4d9c2bd057e26cc2178a949427284c21384351429284e509842f192d296615f82b31595295615f82b31579294e0b8826505e2025a40dc5cd1035158623f847b06950ab632c95548167139405981751e461b5c3ee40b3848e1a2c0c780b3000219742b09361292218642f792690abe19542848039055a3a5c0e5933b02c2295452986a30a8a1e6c0a988230ce6148c4b64a55812254744944561848e1a2c0c7827500f21a2c0c782790bde3afc2b0906d0155294e01c94af1c720c5a527c49d0e16114c1d68e210183135c27e40b3818202cc1f84a49949e120452c48159aae132458c46198d16063c12385fd80f209d22becb1d090e36ca20ccd4b091a2bb20e3cda90902121c58940b3831e071c20c80b3082d10662fb9294838f063c05981c7082f091c345818f29d5071e123868b031e09d413c8417181602a494a8815038e0a3445741c7831e091c34582790bfa0c9c7548423083202a4000865d0d4e071c167874f006e01fca0f893102c211fcaa48795131225ec4ae857d1155071e35392950ba21064123868b031e09e4054861915ce1e9c3ca884f1042182411381c702c23c9411788fe948b0b6c8c94a3d9ad2367459448f1a7e223c42498d08882f105c060c039018104ce1d38132901f1aac353880f1c8e2b2c0228c8e882f1a2c123818f082e09e422080aa882f1a2c123818f04ea09e40559295102a105a517c587084128ae251841290af215c53e82c5166528a615d8b30944b1e4c1a84a1f857a2f622b5cccf0ad6331a507ca0f158e0b145df4a0f856e0ae454d4a0d85660afc5634a0b8f26210a503ca07159a0adc5504a0785720b145e24a03a94e4baa500ca2f0922270a4ffca1f085e33824f2c45f074e279225cc3b709721c42469c441082d233e4698493119d1b9e3738d35086a291247ac8f5151a0adc55349e5862209c24e3c45904e125662438ce28f0b1e14244849116151e166a4848d15d5000e4ac80030f0927164e28aab091e2aa24e2c491092630d24bcc97915da123c56e49798922124c67548b7916e25e24ddc431084e31624d6ca8709262d9a4d4c1410609267e4cf8aef091a35324cfc48909222c3a4c7c5f50bc5261e6ab84271b11260e2ea8de293030aec93a497999da124c57745939ae6164a3e6c7cd0862528a4b8c317069124be15e82b3178118565c690170c2a44ea34ed1cf19ce121469e4691925e1a7231dc3a906ed12c69b6863a87ff0ffc2588d7a8a87150c3488d0492d7356c21a8a6692d3358c21a8a6c8d3b1a74574495980062baa4aac955153a0ae45e04955858a0adc564494d8d4e52ec2188dd69297358c2188dd292930afc15e8a78928f2c946ce8d628e9731c462741a7834e1d2a4a2d44d1896123c61d493d9a32123c6ad493b857a2f22499c93315e6123c57149338922124c678492f8922123c56c49298072024422c814d01d50dce184837292470244a9b48fb812e097a47cd3cb162d23d616282b9174923c69f88b0c910711642c347f997c62f7c2d68d548fd31fe424887e88a271a2428944d9aafa13646a3403f910600fc5b648ef8d561a9c66648eb890a122c6d148e789560612470c8e115be121458148e18926121c67f46eb8dd63372469caff090a2b62467c48719f522f615982bd1789021e2488086916f12442478ade914b18d41e348838922122454248718922122458942c1858a0b04553485785720adc53c484d858a4eb2262c70b0989210e15982bd177d20de12f86d9070d205e14193be901f1aac3538bc281f70a0c07d891c8b3b1674555848d18951bfe05486fe90170c4c01c84591d65201612582868ffb559c6a6843714690d36620891d069a31aa3fdc6111d621ba23fccb6309262a023f4c48f14fd131e29885350caa131a324c6490cae19fe055867e8c4b2d042d68b9a80b7016c31247e78a2a14ea3f2c28311dd0d8616783608fb310c42138cf28fab00b427489dc8fa70a0c5d347d1992e10ac64d47cf865e002c77047cd9aa210ac69c47c9aab204ec0a08a548f8312d4a8c4595a67634445e78d130bb6143c143859503b232322adc55b267a34ba3dfc9c3144a01144fa47b98f7234c42178a308f7310d42138a408f6b0ecc9d847b3875a1ebe22f879786524e923c2c48f15b51dee18485028ef3002c1a2477790aa34c23b8c2bb27c91db624084891a7d021e16180870e5d1dae21b842b14811da62db85a918251d6e97293168e97294c2188a2e8c3318640eb473d851a2952396c283140d1ca61468a6c8e470a345184717851a271237ec28318b51be61418c7c8dc7125436d46c581a6469a34ec49319cd) (ReplayFast.packedGroup 6 0xaf4a2c4c8f874e0c5a1b1c36325c12c1e2418b06990733dc2478d3698ff1b9c6994c6394ca35646d88cc92a4a2c6a1b1c73506c6283258ccb19183e16bc60746e389461b8a602c2bd18c52b4e71f924293ef114c56949778b6e16bc60246158c2a27dc4bb4aa197ba0f7253bc6d70bf127d636b82148dc31b842d789f4946f33240ec8c0e943716bc2db8aa08b37166c2cf47e394de289c5328a3714361f8a3c8cd6714ee35bc6b0879117cd31266248c6d1ad6087c6cd4a1b8566286a638c317297931b66b584831b85318e1598bc696b32d648f98d6498a7354c6ad85d71aad31261598cda953f129c131c263283d0f0e3cd850310aa208c1e14a15894e507a2cdc5f30b3617e209ac1351309282e50587db94ee28543ed8a9e96b335b48dc8d6896932d645a44c439ada55246ad4be397c6054a53fc22f14fd30fe6a78d6b073233ba108c5cb042130e601c845f075a25c23dac79525b61ed2615c50b1ab92c165828d43090e2bc2614ccc91bd637b4a658de0950f2a1c7334c27a9ee35aa021c4550122010a543ca870bf11ed66b38d230f6a3662606c00114a22662603c90703b224fa092c25f0cae196409283de97c71a944228be297ef1f0ca8d4bf58cae16825f5c00110952f8e1128d5a97bb19547334bd9a48649c40f6906e97af16dc5e9c50b14a12f3e0a08a5a86c70d8c52a46e38d5e382a358c6b10dc5010e021825e94a3197c9794a479e4a1e046f743ed94de272c5238a511436299451383ed13f12f2e9da872e94c7149c38e83091a39290e0898a5706d6290a2f3d3e70212298c6e58cc91636362c2f38db094c72f2432f8a630f36208c38e8d931ba212b46dc4bc98d521aac65c4a638f3639fc53188230f02372a4fbc5b30b5e27d45df8bdf17f2300409e8a9a8c2b1854370497793ee2a845e28be5180a04f45fe49678d521aac659477b92ce109c4bb46fb95ae1bec6b58deb1a4a1dec60f82c516552f066fb94691bd52536352894c96db1264a7840bd96da02f25ded46912c12ecea34932321061c741848d5c974f15144b28991084a25d25d2cd6b14e62cac6e1934b19b5281e0008b5b140e2384991899697431a4445b80030f1a24ca4dfd08d0922120c4df4b9f9bf634a46b787db1bd92e6e21b84311145268e75d8eaf1345250600091f1254625022fcc5f90b3d2e6614e92d29307174c4c14b918f0229925c7ca6b1ac210cc6e84b8d9aae388c6d7420b964629ac6b08db9058a082a426cd25109a37ac5c1c3091ad52db626c939b08312dae9cd871d14d12d763558cca96b72d6c2d985b10b5e2f3a5adcb5b181a16e468a4b5b8b6a16dc5e94b5987fe36ec2568d9496930ffc6e94b338dc227da598cb2b1ad6370c66d8a73027a3762426cb2b1ad621346e14b198b6616dc6f54841a5ae16266bb8589108212b46cf4a639ba2334460b82b71cfd283e217843719e51b862d985b714c518562d985b7163237246638d57027a36ba307c8f10dc24f2407c93c08807100c13c458f91b6239447487db11b906d632f827a83470c540be41098212183c56740bd817a054a0cfc6e1140e054a0cacf0b03461852017d2c90b1e4992010c02f0041041e2dd8626819b1abc28c81cc817b044c9cd8a0e817302e406680bd1ed501860838060825b04b40ca8f9f033e4792096d211025a4742063c0c7033a068c7e140c79f5206d490840b5816a031a596c2b90971163e2c792d486cb0d943ca405f9fce017c84546838baa1a0a582c49109062c12041c08315df15a428581de88ef1a3422580a908ed2b4e0a4832092b335042438aee925724ac217889e91d723ac67e84811a0d180e35e860312b22b4a3b2caf3090e35122a4c50f0bb64ebc1f485488c8b19140b6904b0ec92b065608487195128d667a842719cd13b651a849309d92c5e58b8493090a2a5a58bca91090e2f2a12cc68704b12c4e6d984831ab52ba665984831939155e2ab8d3d090e2ba254ac30f15292c3e71088c9090e25ea586ca85090e2e0a4a5c6710cde252a1b5c6730856054a1aec35d06d641f2585c2eb0c112c26048846e95ff2a5412e4af9875a09c2576c3a729612b9636c837c88331064244849116192a9e553848f09123422571c09101b52b864328867103e177256fc23d041d2b7621894ee95b7109c19c41238766048a56cc2cf02412b3624894689597128c17e46038b56180a061c5c70186083a30bca7708620acc30b4745a25a0ce43a24ab997d2109c5fb4aaf9ab6109c6c64a8d9c42108251acaa9090a2aba4ddc9bb188e10ac6254a2182ea00e40e78e9d04750ab6156865a9383170c11b80ba8f131a9c286852128021e224dcc6a7151906de0db93d9090e28820dbc9bf036e26e24dec9c1085626f24e4c5150399132651a84c913912ac624e847084fb09f43844aa799d6122c6a545ad8b5a15fa54fc2b3057a2eda202c7030d5a10120afc6ad0e06057a54ec17508190d863358360952b0e9c0644a8d8b5a55e2111c6ad0e06088a512ca251d7115d622a8574867710c419d438188560e02160c2b705812a1e36a94e895031a9c48e406b8cba01aa1afc5d306bd048e24481228e231aac388475f88621d7a2eec65f0bb909ee355827a8c5300949c045418c5215022bfc4890afd24963dc892494ff16bc91247e3891e1f8a43ec7730b52209697389c30286))) (q (ReplayFast.packedGroup 6 0x4fe07e8001002e096415186970a02219440f871d02c210f436b86970a02219440f856506061ad41e4813f09930a34264413f90c64b94435872110ca11fc35a80dd027e2c0c51e84912996107a07ec001002e096415186970a02219440f824709c6000c04b826102c2148c28480fc8a030a3450044e380021a5c432881f002e1c740b08473812e0bda1e4c3c9116d0a8e06e800106b61f84338872884b3005c123866b0d5a1a1c12c818f272a02cc2f885190ace14040554259802e51d412c827d851a1b8212cc01704b2037413e829f851a26fa13ec0010cba0ccc4328ebb0d2e06e4316862b0c5e29440b082f700fe0a343978a3084b3005c12c888d03ad096600b865d04b219cc3388a4115ee1634698425984fa11fc35a801700021a5c432886b103e20bc39082591cb602f420c878515ae13640b0892d087a0c0c36b899f027f4ddc09f425984b21364648869084b31a1c123829f04b232442e894eb0006060c285854a853f1e1438e8097053d09f649882a31cb6150200bcfdb002d04be338939a81932f8c621862b0c5e1cba00bc2470192005c011c18f00f249ea00bc0c9002e16942fc8c0a802f03240978c7901ba000432e802315ce2b0c54989590eca08bc7578a4505b621ac43792270efe1c843e2800309564b7c17a83950272005c2258e751b6a2c7c25c8d8e804703240978c7901ba000432e86bf0fc2054c3dd80230c621ea433884e307de334c59282d51cb904be06480dd0002091c56087a90d2e2194431881f25ca23fc13e835b0d6a0f2445b881508e635b46af8ca305b63c443c384ab0ba204bc5ac447389222c8438e856502c20c0c57f43c98f521a5c43192e510d61c841e484730922314c3848bde88e72c743198ac687931ea434b886325ca21ac390886508e612441e487d129960b6c7888b030b0a000a3e8c6b5103e03744a3893317d2159458192df06060e549a143c9951e329c1e48c9e88e71ea434b886325ca21ac390886501ba107c2398633948a532c16d8f1100062c7c2c2ccb3109511ce35a8839103e251c4998aa50aca4b7c2f28303072a4d0c594441f951e2b4456483c98bae1c221adc0010d2e219432e87e10f4e0c8c3558ccb194e326419c8c9484fb00043d4869710c64b94432827d05f3267c3c28ac5299621c4461427d81ba150419140c98192063c40880b281930004064802304fa2d6c24f835b10ca0be21adcb5b0b4a1fb41e4841f0b66355c1ad8dae883f2f7c1ad8bf887931fb42d285af0b6e2f945fe835b9fc20a86181837c84fb0d6c064802301ba000432e8ebb0d2e18b4315862f054219cc271827d090e120c575427d86661e5442788210fde0f240b08523181209f46c243c985ee01fc1e4895e86b7032401180dd00021974432833310de1f1443587210e0a11fc54989590e124b7c2e883951daa0b54a8d8139083d008e06e80010c661f4401182f99d760be46ef85b318110be62d785b71829008e5ad835b181616142d28ae710ca21b43f68801103225dc60080231aae36bc5c68fe100fe0c0c572935e804716cc5ef8bf915360ed47f08e2301e65464239802305f125de436881910ca1fb457389770b5e16dc50d8be517fa13a47f0839506060dda319cae70002091c32e833310ca3aec34b862d0c5618bc33987950d7e20843f7876f0c6601fc13081610a4654546c2463395ce0f245758d3f193e07f46a44333903e1fb43d386330d56259c2918333152d032672d80c911ff26a447f85b3132d26a62d785b71209032600089a905462b5c26c899f0f0a10649848671273624b4435816106061c8421e813f072a0322151c0dd0002197419188651d761a5c477862d0c5e19cc3ca86bf10421fbc3ce84e102c2148c6618ddf18120a8c6ee44e185ee10f403f888d079234c2191c0010cba207c3d386330d561a9c270852319420584191822493530004498854115ae13643c2930910ca207c64585648a830374000865d13523aec34b862d0c5619cc3ca8d8515ee34c44108523066615024d4c0dd00021974432886b10da1e9c39088190d5618ac4d48c99197e331c5df84ab193a1c224d4c65d10ca1e9c4d4862b0d562ccc66349a98cba21943d386ab10da20640008247157e089403f826102c220c46468cbd13522b1a55fcc9b157e26a464447658eca12445834b0396b21c245dc8be129962fa2547ca8f09222ee2560c2e507dd25664ac849109062c0a549ca930922121c5ed49b7958210bc50b8487136d33a602180910dae0564a8e4a9f859e2a7a658cb5b15ae1e9a64cc69715c2322e1818cba978b16bc4bb85b708622f923e8c7d10b5e16dc5e247d1977e16cc663456b8fa2109c2188caa83571aa4355862b12ce32642b58c8b035632c2600cdc90b663002673c091088a0bf4092c6d9024915ae850856a997f32f4a8c8ac699531aa43558a17085e32a254bc6a90c6a0f2464c4a939526120c54b4c9184ce03f2599cc91197e328c2b581aa8e3716fc38d4a1b943605044bb4a9982762a62370c6e116652f362da85b71799338e09d8143162133866f38d171bc237b46d893252775304668c85b91821337e35286a91b8d337671183cd06123402666c70b075a114c24e89268253164c09485b5179933160ba82cd042132d699f8708996712ac64ec5d1025d325e3548a5084172e3c1058c16857b) (q (ReplayFast.packedGroup 6 0xd2c13a8a51030622f4387893a8a830c7401184210376399c28485410b7e166a2a0c0dd18f20584000801716b610fc282ca510aa1013e123804f05ed124663c865d15ce1ff44f781f10c2a252c15e828d0bae28e42bf8a5c890b1a3c2f48a1311161b9c49294cb0bae32d2210c023084211a603c83ee884306ec0b0831d26c2008c00b842300020d9c73a85f90d921b5421f8421072a030221fcac30eca0b6c5d0442181ba31e45ad865d0f4e221c427843f130e2abc2738420887f19743ca88210e3a10845318d5e884319743d3884f0a0a4b7c1758ab917f64b645f843678f52037432e8ae70f9a15ac25892e3014611a416d8bc5110e45e41ff8868863b008c54341bb804629dc21e4023802e0004347802303760584138831d06ce0cc45ad834b0cca11742a8850b13da29421b3c68f002e09c421180dd03ae052436686d910f607ba18ec68f002e008c0dd827102c200046548a1f1476156c44589250a1616dc528828d090612144df833113fd09c672d8931005506ee01180170846091c347843d006e0ac436b86cd0db206ec13881ef04fb132c48741ef8d0e0004347865d15ce1ff44f781a70c2a08bc14681ef04fa1f0c42787090ba23b5437b82d509560bd40a08a2d14962864079831c84fb17fc1b386a9142d09c634384230d1e00ac48780ab04ee38b42cf41bb9cb622340154023802e108c000868f0cba4d8406e80230376058413e851f0152002c074814d08ba39d42f18b5b06960c5c2e8879504e220841ca8e07132e298c4b1427d802e1a3c01181bb02c24d8406e86870d5e0004123866b08ba15140e283bf1cea196c5ad834b0a1229444c38a3512ba1d4c4b6425988461de20ddd3610846091c17b843d0dae06ec1f780a90b3e1bd498c85a083771a1c2a281bb1cea0d2a0ddc0dd0002197422e85450b3e168411d8e750ba214240dd8183038a19c42a5836f10521e920e2c95f084e25ba0ddc27920460712011ce5b12622e9a00bc247002e008c07ec68b031e02cc3578519252e02444fa935e80473f6c00b81bb0046124413e80011816058407e83c92a8609642b340fd802e008c0dd849104fa302c0b0954301ba0004048935f0db20bf43d480fd0d2e219440f857d161d09f60b095430002091c357854104fa154c707859b0b7e01e42108149047610fc8d345538f521a5c43192e510d61c84432881f0aa61ae42bec71d0ad909f6000827c8aa7071c2be427d84fa0f222a0c09114ee4d7a0e3c1b909ce154a0ddc0172a8603740118001048e0bdc21e807f01221b3436386d90a821e8c60584910376165430781c7160255ec522828d1491183e54a843c8b471b6436386d70a36196c1ea837c8b2b19740a987e10ce22c946698dbb14da04ec13d41bb800206ec2c2c51b1c1d06ee605868f0f521a5c0dd886b11c22c5c390822f25be183c1ca8453124d150621e86d7004617e20a1c143153106ee34b886501ba19743d387e10d560a3450e40239fb61ab400b9543048e008c0dd81610a8238842c2458d83b21faa2c2cc0b0002146c1e48e0f161e15b428581fc8a830584605954301ba0004048935f0db20bf4710858501f906ee34382470046005c356866b05ee024428d823b0cb60f4c82081ba8047005c01185a514562d6a011c5410922008c0b080172a8600041e48585961e4bdc2b6c8cb090e25f22b3c28d149a121c4e141fd83fa148a2a0c0172a861326674892881fb03f44b381530ce619c46c244919c42005a0fec82310d60b1c34b40c9858e054a011c0172a86000417b843d00fe024436b86d91c42167c2d080230ba2142458780c91d760a3445640c990ca21ac40f87210a420c0c1be8b170e122382011ce2101ba000432e80231d761a5c31582c70d7e05743b7898b126e232c0fe897c8047197443287a70d521aac1468a16802f091c00b868b031e02cc13a85190b4601e200bcfdb002e008c605850116b5008e0118247002e00dc0b0874f00fe4d8400080c909220be4280841f16262ba475782db09922fac241856c8a0339d454f44e7a996175c3848bbe89c7165449e44c990c64b9443587211606355a248c0170936008c9b0800f0c9611ea007c24700f2003a12cc2590ce219bc39442598d2e219440f828d16d5032607e88430191008e00b802318160cc45ad40238046091c00b803702c21d3c03f936100020be4198800104b2107c574849109923aec0dc44c990ca1e643f68b8d045e20fc530449197be120c5fc441f883e19c43b684e709061c8a20fc6972736219440f871d1b6a120c6ae42f987920be497b869c879303f4421896702a619c40dc40fd81fa18b43158671125e294207ec697108a219440f80fc86630b3c335871b153d0be69de8483091e33f2011c01726c2008a163c6710ce60a3452042a38d2e219440f939b0e3a267212cc00104b2219475d8697037224bc477862d14a1096640f832301fb22f44218781125d008e24d82cf1cb6507a00bc24704b2008c00b827d002e03f416381d681931f8406440fd84b2005c00080dd01fa31e414f813f8cba1f843ca81530fde19c46dd8a6d1ac60cc459240fd84b2005c15180fd0ce219bc6b18491164903f600b82590546000434b886325ca0be400a825900021a5c432801705461ad406e80fd027e251c43286b50992218c972886b0e422c0c2488633083d) (ReplayFast.packedGroup 6 0x7ec0d8c079060106b62dd8145a6be1b641ac412788d24d840de84c5024e07ec03c8ba7029a1b14a824127a6be1b3443040fd804611a407e809117ba116417e40fd818203f412d93610046005c3358317065216ec2cf87b327ba184c2a784a909aa06c207ed35f002e130407e85d10db24d8406e802300021ecc05c8545024d03f672c80168183030421e801707521b642dd837a8183030421e86d905620bdc03f8247006e1cfc01180170d5e000432e824d028a03f41dc8e0f1c42142463c836f02920ff42ca879b0846208c1ee83030a4227dc0e241458182008c1a941298cba04a470082db136d04a65e685b5086e0512093cc790f521a3c34b886325ca049cabd8d0305b606ca093c7a902a6049c80683ff0b261cec094414585b62842093c1ad182103f617b8247006e025c060c43d0db2008c00b85bb08d20d640118017048e0bdc01b80910b76167c0fd8079062e0ca4a8293dd20460bec0e740b9a9d207ea011ce49002f091c01180fd048e008c05c80170a364e4c70740178d1e005c21180230182051405c812702c20ee4aa18001048e19743578e211c1e14242cd85a50d921b542df8fdb08ba0f7406e830303de281c487892709560e548018e4b2646381c4cd85d71325049e123843d0dae1b1c707859b0a3502e60a280c1002e108c0008247024e06ec03c80ab065221e40058731068a02e41ca8303115a22ac1ed88b486a701e473380ab2a090bf69a3935e824f005c06080232a8626cc0a28423087a1cfc36686d905fa1e8c70a81bb00f202ac26b83f7121e0f749b88a0306a60c0c546812685fb10f436b81450bf108763b5873c828b03040119543002e091c35681451c1e142410e816102ba000449880cb08ba03740f18b5b151a0a7e52881c4843b008c12386ad028a383c28483b902ba030400b8423000210f439f82b10db222341ee830303dd084e07b881d104620cc3cd957b11d62c0447085e5162d07be32e845d03c62d6c5468795104214840e2c8ab086e26220a2c2470d0e1ab406080232a86005c000866b1366051460581c50a364a5c32d800b065202ac12c8149016a0c0c18788971156504c0b08e211952392c99141c5828a302c00b80c10046550c4d982470d0e108c000865d0cd60bdc21e873f1c421b3436c8ca90b4624ac2fa86f7099e249c1ca81bb030e213c41c87a71c962c5c45f88cd118a386c46741bb92e610bc4584187a5be181c48185d31201051600b80c10046550c4d986870002091c0a2816129d60ca40a480ab0016096405a83030dc222ac06588971c4232a410e88a6828b005c06080232a8626cc34384230002091c32e843d0e7e1b5c36686d91c4211742cf85a101561954284827726e20f747168b5b0606243c2b18a03151a4c8487b40c18046550c00b84230002091c32e8755012203749af826109ee1b5c36686d902c20bf41f283df0606192c32a845d0b42302c0c3807909ae09d400580eb029a05141ca80c1161e26544cb89831c0d0306605842309ee1174060418788460f7c32a85a10bea302c27b845d0c960ec432e86f70956061c49a88c9042625ea0c3c42307be19542d08c0b09ee11741f28303018303742939323103e15b442780db08ba392c5038b1704022332011c0230166063c345824704ea0a5403c40239fb6005c060855101820fc400080170046302c0f780c1048e06ec01b8161038a061c3468665038f1e346f8870e838b25a438e828d103e29c44fd8a75109e08020ddc02303de1e8c00080170182061c60582470cba19ac06e81bb02c2071414f855712d61e9c4278887038d0a7e06e87a3053e0c76a348a5104e3142c1468a68838b146c3d641bb81ba000400b81ef0182061c34680230846091c335843d0d9a1b1c36c851b0cb61eb4248890f081e0b941d24187890a51ac0dd40c19fb607bc234818703de135c00b936106ce108c060849f074e0dec36484fc8183000400b802303de07141b380dd181609c40b082f7087a01fc06042718f4610fc138946914a24c8c1e28c2a84e31e8c32e8271087e4c845d941c581ba1e8c605865d130e155c55787a7109e221c2738b03084e3612060c0dd084609c40e283950181071606e87a30cba0714286850b182625e4a1b40c18db21b3406042718f521e8c32e89590f4e1e543d2882b110e1fbc3ff8271063a0dcc2ed8549195a1ba21b9c65d12b21e543f78dbd14be365c25c8cd4863b37e46e28d6d0dd6510c69341c58f5203743d1865d038a0c74561897905b61a0a18ec7951c0e20845ac85d50bae13c468d41c58cba2ae44999436830f07bc00b84231582061c03c8545065206948d9800b068a323c9d2418783de2b0401187a326c2302c00b84230cba0bdc21e86cd0db201e43bd818708f615140e2847907ee12ac0678507072a0e9c9a0898712a2258c1b9890484e334746c883711abd07bea3a831d0046005c12381ef006e05842108b9b131e0a3445441ef863a008c00b82470d1e0374138809726be0984366816103de263c210c68f142628cc2ad888b0b1a1b9a18ec01708461a1c9b082470d5a008c335831d0a36196c1df898f029a00e4aa7431d802e108c3478e5b0cf62e9a011cfdb004506ee34785e90ab6222c3738a7f1249008e00b8001048e008c21084850d1a06ec0b08e670a120c7463c85410a022d6c03c86650aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c17b807f0fba0ac4123803700020c0c011809114421a8c1b7846903dd07f632e81530d2e25e456a886510ce180a0c6c0030fba1b5c983800302ea0bdc03f87dd0db20ac412380370e7e00041818023012228848ee8e970d460dbc32a94e903de0fbc054826910ee00d40c681d083df19743ca88670f6615140a985031d7619cc6984023848e000c0ba82f7006e0d5200bc1bf0007005c00190b70165000e1238379002e000c0778017000638e40018a9f002e000c01181d703131b64094c5c506b1008e0e28017000603bc01140e58cd6168a011c01700061a3c0118e390103108c01583a90f2d008e00b80031c72000c00b83a90102008c000868f08ca3c7c16380fd02a2039443e91c881fb0b3c50a40e581ba03940644081802e1ecc9b080dd0006008c00080170cba0ea404087a30f521a5c43288630fda4b94072815311f21fe407e863b06063bfc6bc8d8713722fba07ec5a90b6e300c60e8bf30c7e2f0a072c47f083213641cf837e8103000400b80390e26000c1d4936101ba008c123866b0d0e0ca49ee83030a36196c1d886a301021fe41e387f110da1a5c75d86730ed23612040c0010646219434b8ebb0c5619cc3bb40038006550c040801700464cec06e80fd036e039409487a300020704546865d0f36208c0c441c182a2209481d828d0f7d06263468001048e19ac09f843d02c251a438e8a69086e373a09fc3b90d8e1b6432d90ff025f14240c440e5893a0392094c1b72a8600040a884412392273441287730cde1f84496847f0535020600b800301fa293c00b8003025e020401180fd0f46550c06e933b0002280c10e850b025205845468a508253005c001812f08460204aa180fd0b82087450187a900461e8c06e933b0002197421e86d9027e192c1ee83031c02159471088f1103a04a43ad413f887a1b1c0018017025e0204123813f29d50206aa1808081fb000c07e8023048e06e63568584836f0ee4222809105f903f601182470d0e1ab4001954301ba4cec000801701fa1acc097813f02c23884407832904b2333437283032646280a09fc42300460004123866b05ee146c32d83d51d6607040f4889b085e1b4a097c02301fa000caa180dd000204bc0b08e21101e4cec06488cf03fa1434138412f81fa005c0019543087a1b644fb8023000603f4aa18e2101ee037499d80010cba032447888eb1d762194433828d036d03f60019543002e02063d989288007008c09f8161010203f400193610e9e01fc09789ed004604fc0b0808101fa000c9b0874f00fe04bc3d1933b037200542a8936100020d2c18e41b98002540c1ad412f8f464cec000812f03721f6c421412f80024cec0978015083e1a72097d33b0a86343c33782a2800703f401180810f4604fc0b0933b0002005c06e84690006039436c81d68007000c56b831d034d000e0dc89790d2204bc00140fd810204fc0b080230002091c00b80fd26c21d3c167807f03de1c2c25082fb075a0dca17dc7a90f464cec1b682fb10850dce3478423111624945098a330bd2156c27e82db0bb6076425587f286db1ea499d869702a62194431883925ca0bec271848f12b90bee34b88650fda207c9cd871d1b1e346c1b68d5c83df1ea43d1868f00560bec2a1939b154d03f60f780170002008c99d813f02c202043d180dd01fa075c1b3c70b0dae1bba0f7c00100464cec09f816101021e8c06e80fd1872005a07ec7a90cba2b5c07e879b0962208ca34871d1b1e0dac6e74081827e05840118001002e02040f793610e9e443403f835b094200d21adc0f726762ebc17d861706650bee99d8a0b037306e40a941ef8046000409f880f0102005c06e816126761a8c0f781d70db200d417d833383e22f4c0d34035875a00d217dc80f02c24cec05ec0dd017a06e6316867114a206e2040c13f048e005c347808126c21acc18b829f8652002c0ddc1bb068502060118001027e203c0b080170102151414f4081848e0eb461c80970d664d7c0de8080853f037499d8ad7017a18b4339867114a2361209fc24705ee00dc09f829f05e711a404b429f804604fc3d1843d0d9a1b5c1588247006e4cec0008017053e1bbc3d4865d15ae03f43d2879b096215ac3e692e510463c445a48d3b0a1613c43ec429f827e1ea41238037087a1b3436b82b100464cec00080170dde0a7c2b587cd01460b6c03c8ad2853f2b5c1ad413f85ee091c01b8017027e025c0f7cc39038b053408d413f848e0bdc01b8097048e00dc0118001002e203c99d824706520c5c01b87b300720d1456b8687087a1b1c15882470002197433584230a361f2c0a9865b0fe218bc339867109c20efa07ecad702a5030628d8fc48047008c00b80ef004603f406080170d5e091c33581ad04b615bc54f88fa8047008c09f81c501fa0d4a0e7c2f323910716123868d0bf904fe7ed80c1004604fc5ee81bd01fa058400b83531cce1424aa180dd0b76000422080bb05fa388403f8c7906de1b9414f8594827f3f6c00b80c1037a071416786d90562008c733850901fa05842dd800101762b5c74b836f017229440d3813e838b03040118e670a1219540de80fd02c2005c2dd80010176075c74b941f06de158424d81c50c2e14120e2c0010cba268c432881f0666148c42141bb8d2a0d1207ec0fd15c603f401180c1002e1a3c093c1270367) (q (ReplayFast.packedGroup 6 0xd63a8800f00460b3c0018c05006a091c3ee93612a8610f418b939d02c20e3c0418003126204d2092c465011b000c0fa8134806b003c01182cf0cd6128429f82470fba4d84aa1843d062e173c01a8083853e1aca007c023059e000c041800f011a11a4346941f021a126c34d8134811b1d440118125011a020c88680230006003c09a412580460b3c12f8ad90daa2fd2007c08300460b3c001866b025612842248597024a11a427287dd0e9e10f43468155180a01fc0b0800f01c5020e01181b31c9206fc119808300061d441f2939d07e108ce011812503674d841a940e398f252b4071412580461284167866b0b2e020c0018e5b0a7e16f43a88bc9017352b41354083aa86008e7ed80230106049405c8ac103661b6424b81d68367020c092887501710496340936f26b651f4366845703ad02e6041802309ca0374001870d024a01fc05c86d908fe125c24a87dd087a055403581610f961e6c3f8882307ba0f7c0acc0010e3902e6092807f0046000c386808309ca037405c940d1c4212fc0ac816102ea038c04b87b329e1056600180830172008c71084bf0e1a10f436b815929e20d9c1354159a9d214ba05cc12500fe008c001870d0106139406e81bf1c42055425f815902c202e40714159810610f436b815908f50496041802309ca0374001935f05ee1b640b0817502aa388425f812501660d9ca7840b380d61c3405941258046020c5ee825326bd020e041935d004606cc09282f3010506ce00184e50722000c01184e505ee05d40aa8161024a12fc63c80dd1cce142460641258106139400183b9036e11049ad82fd00fe04940aa836c824b05d4083c313098d020e08380830d020494a3e8096824b501c0414107a6be1b349b7808281cf31e4024865f063901260248ce081671e9c3cd8887104608cc6144083800613941c88247010602cc9b7935b0d9a118c47d40b38106008c27281bf01ba000c05940e380d61e9c3cd8887104630a413280e70f020ed2059c06b02aa26bc49f895312ea261416d94c88107008c041809106a5020e011935f05ee1b5c36686d917ba0f8c2fc8107037a06ca024d1a51bd9008e272802312620124724835480931d44041804900064f240f780b304d602cc001808303de01249e48bd101ba008c3428175144205443ee82f70dae1b34446807f260e0fac59882a306060b5467180e30cc2140c3d38bf70331038e6778af107c22f9a059c0030106008caa883908107012401181c5037e1d4402480032792038c092807f16b6037401182a3126201ac9e48b5b17922cc4138820b19621f2c3cd80830ad2142c42787f110464b7c0598c3f086613c468641258046000c9af888d078502ce66e80b3187e4b7a071c0230006339caa8801116b651c41bf8441024a525a024c023131e008c0ae8003089212fc0df8e5b0785008e3a884e506b2038c048800307b607bca06802307f600e419483fd00d60c5c1a2834308460e54468804913210ff600181750fba477436c94e90721008e00183db281a03741ac80e3012212fc0f7807f07f6288403586fb0f961fc41ee83df0ad2008c2e98d671a4636643a68dd487f70f6c0018e5b07210f6e3a8835901c6024400184bf07b6396c72481bf0122000c1f283f18d5609aa1f2ccd1195e324c6648cdb19821d3465243df9b26358468f86411ba10f766c58d590e2a372a1edc35901c6024400184bf179206fc724826a876b2e0c692439781ce4cbc2b48b8284cb1f2c3cd87f11046149431b850b07963582071c35900060994071824705ee0fcc1da89230ea2396c56b933b02c203740f7806b072e2e9c3da80e70a160004528439783de345c58d8c0f078a0e5a1c7c06b03de4cec3d2879b1066208c1c782338466039c3c08df71a4a427c6b5438f9bce37ac6f083c5071d0d560018354878b28dc6f343b58006099407183558ea20e42071ce490ea20d641aa80391cb64d7c36c86d705ee000c1da81bd029a038c136806f11a10ed6343824704ea167c716847886ab0d6413284c905ee05841e287511c9206fc06e8003174e2f240358ad716b60d541da8dcb1b6212b46c543c59c920d640df84c900061ce425f83c3979209ae4b289a1127e254c4cc826b13550ed668b8cc91bd6372c3558e8086e7008c38486ab178d0d560aa806b0f36208c1aa83730f02039a1aac15506a90dce035879b1046149c1e19565184d0d661ac8e5b000638843a883728547054415143598ea20d64272800307210e7e34380048723269c468893f120e254c379898486ff01fc1b64359848e0d621bcce5b06e711940fa436d91a222cc49f895313322614249813b03690d6e6c58a6518c610a46ac43598ea25484724800311a2241c4d5823b029200041c8426b861209aa138ca651b6233246ac821d076a09c21aac84d183d0c8e5398b9114d50c7699082338a4a08cc2858dee85f72a8c5938b230fbe2c6a163cb230ad22c6a151d3c913f2289c4e583fb14b50a6e0a8865f104a3a4a138c2b30e5d03d65328d591b16379c2148d591b62378471180f5071d08766ac84331b9507be35586a719ad063615f82b3159d02ce5ea8c1717ce2bbc607408393f22f545518be70332020c60740239c0e0af420440178b7216cc692400389ca000c00b81bf0165005e0018a9d00061f7436b9307002e000c0ba873f031a) (ReplayFast.packedGroup 6 0x147c272800300f22344483893f116626140f28149027603cc65b89a6804f003c01393490cfa1d0c3668247031e4e549af80d329d5009e0078619001e000c2728247031e553403e803900020a5410681cb044e0584483893f1332009c4d34081899e3afa03ec417001d00d63b985d30f91003e01a800f00fa0b3c253884904c501f601a82470d0201f4a3e936f0d9a23ea03ed407006901c62eb806b8b660af201acfdb001e00d416784a700d6098c00785c506c20eac38593750c3901ae01a82cf001e129c131800300e202cc01a82cf010210f40b084e50fba02340358c050e1a027c00a800100fa31b424180da80fb03fc3ca8bc11042291c03e40b3806a14040074081801e00d42028081013e129c167898f04c5027e0078035094e0b3c00180b309ca4d843ee843d02c20d4c06082630b8a0b3c21e9361048e0d8404f864729d5030614e80c11bfa336c60f8deb1bee200c16d840081830a7403e80c101ca03d46fa8def10060b6c3fa40f58f02207441392e50f3a532c41e8c2081cb0a7403e80c129ba0b6c1e0878d03b237ba060ccd1178e06cc2b48ea30e1102ce0388035001e02ccac08a52816702040078035080a01c4167800326c21d3c3ee843d00fe05840598035059e003c2538e5b04c501f66648de1181e01f46f340b3811a01ac6908c0503de030405981ef01b6120c3ca8bcb10421e0449240db9b7232e45ff8dbf00fb08bc03e40c19bd60f1407a40b39a663122046cca5036a3582040c0350662003a038d543006b003c01a8071016602040c4846903ad02060598071006a139406e80030e1a003c06080db00fe02340ba806b01fe38e4040408d81b601fc06080b300e200d427280dd00061c34007843d011a01ac07f836701030d5c04087950f4a1fbc3ff813702e22db45e5815a81b7003c03885c5028903060598071006a003c06080db024e025a06dc071087a1b6406d40c1801e06b403840b3816601c204fc1bd098901c601a80710be613940018079120e26bc49f89ab1e5e269a038c035001e16fc2fc4035813e1c9c007809f0b8a1c0c001866b025201fc06080351c92039404680ff00d638e403840e5801e091c72486ad1c1e0c5428d40c1801e027c2e283750d5a027c38186870252392407282470cd6023406040e5848e003c10b831501c904a69af86d9013e036e094800e806b1ab401a40b381de003a04fc00f1036003c001809f01662b2c336951500fe023458c806b025601c658288d112ca24fc4c28071132102ce04f80dd000602cc72d80db00fe02441ab8a21163224fc355815992ea25945d3821e81b702cc72d800f0932091c06e800326be0fcc36b8b191c420d5c23d8965127e2e9c1be83b10d56513a059c09f01ba000c5e480db01222c145108b1900d61e6c41180b302c20562059c0031792027c06d8091144201ac06e8b0516321f2c40387950fde01fc49f80b302e2056c5d38bca8167000c0488b0500fe091c0dd8303016625920ddcaff001d036e0018bc9048e037417b83f302c22c6406d806b160a1e6c4118159933205644d040db813e036c00741b597ce35646b58d67045e15a401341b399a233243c08cda82e32bc457d87151621056e69b8d430ec6353a09bcca5195e1c5466040e3874e1eba05cc6d71ca102ce9da83ca813f003c059809f01720234059800f0006038c0b0811f025739d44c740e3800602e45828bc9011a01ac58c80b301ba003c21e86d70d9a1b640718b310416039c150921881c7132c223890e8173038c059c0dd000604ac0b08175163202cc1bc806b17920d6c582813701724c84191871d19a22c8c6b08db9124a5492059ce21001e000c0958175163202cc9f3830f02b601fc18f81711656336c6f58889036a370a0b8c12b048e1a1c007800302ea02cc187815b29d619ac194825b00fe4f9c0a88b190dc60bec05580010016058412c80b5179e179a0adc4a302ab4d7c36b837c82570bdc046812b012d04de5958d3314e604ec5d2412b80062c6417b807f1c422344459893f1332261409d865f024b121c13d411f80d62c6406e8bc9160a2cc4073820b290e1e52073ca65043a318a071c1e3001d02e61ad82c70ad233446b08db9124a549453540b38266003a046ca9d001d020e2e982bc80932c9c66b8dbf1ace549453740358932223436d40238bea056a007cfdb001e1a0434f8023059e00d4123874f001e1134340936f0d960b9413b8ecf023d003e007803509ca008c167843d02c21d3c03f87dd2676550c9b082470f46000c602806b0166020c9ce87cb0fe202340358423173e039ca818cdd0091020e60281612676128400a844701c6020c38583ad060613f419f8349001641b2059c0232a864d840928003001e00d42728023059e1f749b095430e9e10f425080b901660eb41908ecf0e62002c03c8272816701ac0b087e3180a4cec2f9829d0166320c18b812b24ce4ab41e2839725a904ae3d1888b1a662494214822f194a33bc6b38d6f06be532a05cc023006a091c16787dd26c2550c21e80b9062e04ac00582e510f104ae19481ba81cf537c3c840b9806a008c3a7807f0006550c167843d02c2003c3ee866b09ca301499d80e30b9e1ac427c81ea8107301499d94ad01cd00d63a88023006a54840b881370e4e003c00181ef198a020c9ce826a810707bc32c95550171))) (q (ReplayFast.packedGroup 6 0x10f205ec011000615c411f81e90076062a024c15b0d96436a010c00d012e1104007400da76603540078687048e1ab4001866b001a0bdc0b0811f031a008407a8e4905be02f407f80e7000203dc57380dd00922f4c5c7404995ce037402440bd81ee2b9c06e800104f2103c05e8199034e2f5c0f840bd800203dc57380bd02a221f48df9147238e4684145858b170903d607a800e8043003c006811f031a037406a80031d2e08dc0a4803b01760084459893f12ca23444c2813d1321008600881270dbe2e6c01088e2824f000446088cb119a231c45c86710b59047e006800f0d0e091c356866b023e392420182de823f108c007800d01aa047c0c685c30e0603740018ae71d2e004411b80090722189c1b7865d0f4e0e54146828b10261f5208fc447001d003606e80d5001e000c11f82f702c2049c0068571031a05540d58615023e2b9c0c48199034e1ff40f8822f0a163b8c52841ab8e0a132c24f890e82ab003c0c680030ae203d40aa418d911a4d7a0aacad716b6037408f818903560cca07ac0f526bd0036007893102aa0034014415581ba03540078001069600442c8836f0292263c1c8828f0cba1e6c3d3872110ca05540cc81f1173608044c641558292000409386df1d761c5a093c2f702c2035400780030846049c2b88155088e194c0c4c615023e2b9c1e4415580060bdc093816101aa003c4988b5b0ae2108c17c8447023d049e007935f0d0e091c356866b0d9a09e4203840b0dee145c2fa40f58db21b3413e40e58cba0af43fe40d5a766035206dc23d18b9035600182f702fa0e84007d475001d004e2f782370c35003e00780970025003e0078e21035a3afc66684ce801f004c007809681570d8c0c6400f8006003c16680ab0193173456f40ab848e06b40078e9d01b603240b086b30016000400c80ab0292066c53388a1115622bc06a889681b706b4009800f1d3a1a1c12386ad000619ac1e9865b0a12146400085830b2200ec0558389047a08240b080b514ce2284455889709262942064c2ed001f000c0c4817d0026003c072937107aa128c29c837c801f004c06481890366039406d83bb07aa079406e8003145e003a06dc0c9031206cc06e8687048e1ab4001866b0cb614647108a8d001f0e44093800f01ea036a064c18903660394001823f002615c40aa80b926e203220aac3d5037503260aa80c8831306cc0a880e50d0e091c3568315035a1d641dd8011031253ac00580ab0336228444d88af112e229c379889e8313004c3568247035a1d641ea8515031106ce0d980ab000600ec11f80b9000205240f480b5113506ce3568247002606b424e8e5b0eb21d9c9ff86ad048e06b40728e5b0eb200441d880030e0a127401d890f095602ac06e80010722052432e80b5114222bc97f88a68317062ca9f41898a7214ca072c003047e004c34382470d5a19ac21183d907a6196c22980e50a321d640be80011c4200ec2678127063e1bdc14b801d83d20074a9f41278b2238840008c0b01ba2a341c88153051619cc46f40c980fe2d6c06e8e21151a1174064836c81cb19ac35682470d0e004c1e9865b00061922057c1e92a7e0a2c4834013a8ea4ecc0094049a8d20122009c0af00261c0c71b81ac802702bc0098003049a08fc072838d00560544000806281cb396c0d983bf00260e34057d3b3015e02e417b40af8312039401581510026000c36f803b015602ba072c189035a06cc1dd808103660eec0c48151035a07940098003047e00041c8803b015607b406d80e5024e08ac05841ed8dbe02be0578896831306cc72d846f077d050e1d68340801f4cec07b80011406003c21b94691485018e94490f324ca46348e4908b00c607b40a1415583d2039607294228177170c05d40238e0a008a009d3b3036619540d6820b08ca0eec0c4801307a20f3c0aa41898e0617bc0c440138366082c23283bb035a079407b81f501ba054417b81610d0e091c5ad94eb00160e7c136801311520fb4a0e800114860daca348a3e83eb082c23281ad03ea54ba105c1b308a6396c1df41f78be20b820fac6d726bd07be12380030cfd07ae1d4834083b34cd410741bf800619ac0df41b385ee06cc001943a837f0a5c0c841bb9d66000c01d41b582a200b400091c883671ab41238759035b000c0c882470d65036e06d89e716fe10b45c5418b847e00720c4cebd19f2133a0a3c1470f3d05d67f3877d2115001e992800682e3273c4f189d51c36276a0adc5f51c650516354812a82770acc15f8a7c826f1974429401b847e2d0c5ce8b5f1516006c5c381d901e64582093c9bd086e049a095c309031504a61db841c824f10bc57a40f594060594072c0e5086e10ac4f840e593e610bc5f640db81b610dc21589d881b72ddc21789dc8183120454140b9800605f2059c6d90171027e02d8b8b16fe10945b9408d8d521aac5dd40278626551200bc373002e2f542d88c1e801f003c792881d1066009c50c89f31446386c5254027941e10bc5f68cab1c3635c2007cd7d085e295a001cfdb001e009c00193490e324fe43a186cd088601f6123810d11f5000e00780270d12091c0c78275000624c403c4003801e091c0138689031e09d428f954d09ca000c03e80012a86259403c8907026a26144cc848303ca52dc2f189a703ee26aa03ec247001e063c013868904ea) (q (ReplayFast.packedGroup 6 0x4405c400f8e9e001a006c007048e00da003cfdb001a003c3818007036e005c75f94b70bde1334009804902bd004e0188012802f0034003800329cd001e0078703048e003434386ad000619ac00b8ebf03aa00849d982cd0002057c03f809104ba11fc0b090b7006a018c1cd84750cb63a5c5d3809f0a1201a4145800702b101a652a8a0d03be1cd2031c00d001e005c01093b3012200d40af85ef0e0601269c284a8806b057c2f784eb1d7d00860078017004200c60ea80b88043003c0098017801e1c0c123800d0d0e000c00b93b3059a057c048825d02ee064413c832901a60344724802100620e6ca634031801a1a1c1238003032209e406880d301221ab433584a903d61d9c16f40218e061ab41b483170285005e010800302fa005a010c00d01ba003c3818687048e1ab4001866b0b86005c0c882790002008401a804900d21a8c11b8e97174e018c018825b018e1b6c47188ed11aa237c24c897f06d5018e0068003046e003c034824d00c50126343824704f2000c0698237009100d6010800f002e1ab40068003032219ac2e18703006a01a403a825b0db6002425440758006093411b806280d3024406f40358d0e000c123800d04f2034c06b80d9046e00d2010c00f0006270200fc6730e3d005e0068003002e064417b80910d0e091c13c80d301a2000c11b8ba7003b04b4010401780060644006843d0db2091c17b800f0d0e0bbc13c400f801e003400b80a907de02dc193865521f61bd49394017801e00340018017003a396c00f93b3059a05dc03f809100d2000456f85910b062e9c36a85cd08f602ac56b83b100e5007e00b800302fa005c057800b001e003400e8e21000608fc06e8e5b048e1ab43ac851503ee0ec400088910b22053400f807f00e611fc0148ad6803f2e9c2c888910002000c075801f051e0c0c188833715ae21544a188f712b60e6403a40af815e02e400b40af848e1a1c007881104ea007471080dd1cb61ab43ac85150762157c00088910b22496c37a8ad708f201cc36c9454803b0034001800f002e007405782470d0e4ecc04880bd059a08f410786c90035025e0bb82cd0006025a05ec66b0d5a091c0078017003a00349d98091015e0a9400581770e0a0da4a63845f001902be9d982cd048e000c9ca881101a203249d9809100fe05dc0b08003013e08f43c1409f91da237c46e84270b1d007600b800f001a1ab400e8091077e091c3ac80b8803b1a1c00b800f048e1ab4335825f0dae027c05c8515003a14b204fc00d048e097c36c801700060e1ca3d4073974e056439781530ce6255a00dc6ad077e133c0df86f6802f10f41668003047e0004057400f801a000ca738017001a1a1c123800304f2003c04880d301a201cc00d825b01720ca41a2809781920c5a00dc0030d0e091c13c80d1087a0b3411f801a80e71a1c123800d04f2003c06780d101a602440018e9d047e01cc72d8783013e00040e7928880e70034343824704f2003c06880d301221ab43358073003a3aca039c003001a3a7411f8687048e09e400780d10035003e9d982f70172003c0068003276608fc12680731cb60124031c001029a2e9c03140498d0e091c02440738cd6091c34382f700221ab4194800f04f20074039809681630a2c04f409781ee091c12f86d90dae4ecc06e800111220df41c8834b0cba1e6c3908345067e4c741ca8187051d01ce1238687001a4ecc001823f009309e406b80d9006b14749d980030f06008e28888d8803b14a47e2400f8006003ca3d82f6801f00341238836801b51d4007800d003a008c3ab826d006a01240af809707720f5c4064049801e003401a8049000605f400680230027000c009843c806b003401182470006097c9d9801280470074007800d006a01cc011800b012e0b3402482470d5a000c707815d0aaa2b7c2e683af0c3d01ce17680358046025c001823f001a003c0ae803502a200040f4953f1172241411880b08093091c35689c9012d008e9d982f7000605f4011801d001a003c12386ad00061d6426183bd01ba07dc07b800111220524147804915ce512492d85d10722197409b82bd04622352024c5e30c9e132c2ac826d0979008e006800f05ee4ecc01a401d801e0034011801d059a091c47d8003001e003400e82cd02ba08f410785cd075e11041938604803b007405c800f0a26003201ac2470d5a272405c40238bde522200ec47300060074166873707050076007800d048e0334001893100390086820953e803b078c1c8828b051a226200dc0010039005e0018190801b000c0c8800f048e1ab400680170e06006c12d88fb1c1e057410b8e49004205dc28d402182a2000c0be8001046e14a401d8783005a01cc46d401b8036025c006401b8042006c12381b9001d00860f980168037392400bc00f048e1ab40018017059a006c0bb88fb1c1e036c28d401b85da005e006800f048e1ab40018021002e096c47d8e0f02ba068c05c85290076047200bc00d012e003c0f18003017a003c01180490036091c34385710536302c07b823f01ba19ac10981e9162e1e9c427801704ba04fc0e04017983e306c60b85d3002d006e05e80d5001e00840118003047e0374343824715ce03dc2068bd104ea065c16a81b500360664000865d0ffa03943d3822f006a542a011c4cb0045035600784710db2) (ReplayFast.packedGroup 6 0x1e6c41a8283123a27ac43985e513f9031e02982d9006a1a3c07289d10fca012c9f680fb19b200d439686710002123c16c85350a621b5c32b80c7017a0d440a940c78d2e0aa406780c681cb014c01a80df19b202da06fc05327da037a029c04d00a60b44108405380a600d434787ab01bf00d40ed80b680a700d487587d306060134347865d23ba1e4c32a80bd06a251e406f8baf01ca1e9c44387ab23ba195c32a85c3006a014c381854504d20ba405486f510ee1872029c0a10ad61f3414180531e2103960008035013a01a4338895e81bf013401a868f03921eaa04ec1530506251200fc09d003d033ea14886325ca509c1438770809b00d4347804d0f5502f61418c2e809b02f402640b981720bac30840c782a60a0c64040b7851612ca041c28309d90206339867112dd018e5048950809b00d4000808321d60394040804d00c60a0c19a406381f6035c0678edb019a0342026c03521d6020407d80e501ae033404180010cba013406491d30a1202dc15882c90f461e9c415888700c600e474a81cb044e060c063842716b204dc2a58d5e818f01ec141843b0172317a05bc2110105013634b886325ca02dc026815301be52ea040c03501ca035c87580cd0106000434782a716aa03243538081019e3b6c0a985ab111d020601a8083054e03940008081018d039604180670421037e03480db86063362034c65d00d2219434b862b288101a63f68068818f032406340cf85920aa205bc2b1156a2aec76d88051301028e14185ea8107020c01a91ae810743ac01a8eb90002197407280cf17a202dc56b80d701a24b8c0518283123a2a04041874a81a3054c353807a816f033c072803501b600d487580b71cb6000407280cf01a2035c5e880de819f039405b90eb006a3ae400080e715ae035c06780f50a8a054a07ac0cb101d039e05d87b3046d039605b90eb006a3ae4000868f0cba113c33d80e517a2263c56b80d103421f2c09c81db10322d445a5875f15ba10c41ae888e81cb02a422791dd2632132c26e40df9d7207f206bc6730ce21bf2068c28318d1033e01a87d2816f43ac01a8eb90002197405b8ad7019e2f4406b8423129625343cd87a5105e4b9406880a30f9a4b8c141822f01722472068c0350002076c06840d7800200d487580b7019e2f4456b8eb903b60132067c0b715ae43ac01a800127da0c0c26e87a90a8a3ae434b88650fda1f4c0a98635078e52ea05bd0eb006a033c05b80d701b7076c06440d7816e000401a8eb921d6033c5e8869308be197400a8dc103b6004c3cd87a5105e4b94068c68f17462d5406882d50ff61ba414291e081a302a41d294bf2a22092c0c184ab05ba503c9b182db199d02de87580cf17a2117c01a8eb90002197406880150f521a5c43280b71e3e1e9a05bc001002602dc06ac2271d2903466e081fd0cde19c437c40cf8b861bc2066c28313890136347804c818f2d2c063848f111d016e145805a81932d2c2138b4c818f1a3c5a58b4d1746465477f40bd88b2041a05cc5d5026d02de4bc88b701f224ca05ac8f505820b0c15a40af8772111434680a928cd02ae32e866f1511024e2e58f2281030c0c9f64075955617fc6124069914a1e9a031c68f14261ee463f94cb0bd100d63f3868f000e00d429d40498d1e001c0018b75084e2e0201ac003032206c2018c68f000e000c4f440218b6a16dc59a401d967616e45b3401b93ae02fc4ec401385161fa2007cb7502ca2fa2006c22b2461001e7ed8013000e4d841678a150026001c9b082cf00060034007849b02be0072007c00d0026003c0039361059e006c90980210eae3afc2f785c70002088c40481d9026a053c0158031033609b4a444031880e02d2015c8a91146228419d88aa80430034009800726c20b3c001801d8062507a00dc013001e02040068013000e4d8400195431d3a00ec1d7846512e1005e14589de801b001c16793610026003424d941e801b004c007800726c20b3c0018237283e00342f78600801b001caa180170006003c006817d28921174003801326c204d41b780012a862ebc2e8801b01ca066200dc00f000600340be85150d5a001c9b08013299a0ebc1239543002e01fc167941f0daa00ec0a7836f000219ac00d85590a5a0d1c181840b016a22a4451952b113d006e289800e802f000c00393610076004c0868237001e1a1c12386ad08ca00ac1df801b0eb202e400e40139cb6005c00382cf0cd61c1435684a106d2004c0079361048e000c7699543024224e418b94bd0d0e1ab41df86b30cb60a5c2aa929109de0d1200bc0170027003c00382cf0cd614fc9b082470006550c006852b1cb6004c01d94bc80271ab41df8758801f001c16782a9000e4d8400980fd001d004e0068013001e1ab4001870506d205f2009c0072866003e009800d000e4d841678687048e1ab4001866b00420644007809304f253ac01a83170092171c0ec851b05be102c20883448093005c01ac00d000600840c8800f000e024c01a870326c205dc11b8e9706de00ec2a38783072a226446a88e303fe237201ac0030e060b3c356866b09423c9c3a4817c80631b5456f40218026001c9b08687048e000c010810d007606442fa83af04f253ac37b8415080e0d1a010c0070d0e004c9b0898f03dd004e7248012802f02e40064013800e0b3c00180db001a)))) (q (q (ReplayFast.packedGroup 6 0xa3400b403d80021a3c0038003001e00d4146828b002e1cfc5b78b930276047401e866f0afe2e22022c2371c7500760198003006a0a2c21e82cd003900f63528b5c8067003c01a80ec801f003c158843d001e0aec15f88ba805b19cc56d400f801e00b400180310746004c016800f000600c41d182f700fe1a3c003800100660a2c5b48b632a962d92019c02d001e000c0198031851a0a2c4ea402d801e022200dc24f14a1003e00d800f102e122c249800305162a12007c01b00021a3c01680310006001c21e83a3059a00cc05885b5025a1f84007954680671cfc3478007158100c600d8283006200cc2ef842b122500ce000801b050600c401685b5025a00cc01e8459000216d41418f1f00020dac489403d98b219cc0a987330d520c0c09f40338b6a00043f0812d0506037c6238c4b15561a1c3398141026e1a5c0688093014a01d2018c02d016e006c0e2402d803616d40a891af000610f417b8047059a01fc146828b005a0f844e7401b8d1e006c0198493091e00c401e800707462bca01ec0831cb63d4a018c68f00622252019c045007a0e8c05b801b008a00f41d1804900aa1ab4343814305160a0c05685b50cba00e40658913121622ec48a80f3076e03ec01984ab123a09240b680010cba032c48d890b1176245448f832908ba17fc07983b70fee213c07d822907d212ec25b901f0d9e3dea02ac28307460004347865d174604d41d184550b6a31f43d98c851c4231bc35480f70f4e1e94181884f1066056407c891c80930574a894045803616d4000868f007a011414580b7000e04745ba80490259011601e801b0506011409a80010006015448880030b6a0004184812d084e1ecc72d8c5718b603dc62f40558b6a315421d812c808b000c09a844b015211dc2da80010cba011434980551c56178c265838b0ba24e1c37f87a70eea0c6441581830a9a246a02acc5518de051463e40458b6a00040968910807b006c34780310f55006e01e800300360e8c0228493008f0a340234045807a006c1d182f700fe10f416686d90d9a1cfc00186a50b6a000432e86bf0ede0a3414589cf1362274c02282db022a04e40904041895e04bc707401b807a000c009803d05ee01fc00186a50b6a000432e87950f4a20843f788330082006c08e828b018e1b4446e401b85ee01fc21e82cd0e7e000c146828b13a6006c00a8170808300f421e86d7042a00f4020811d0d4a0004001828b11ba16d432e87950fde04ac1b88b7a80831a942da865d0f2a1fbc01e82f700fe10f43638247000619ac020868b0a32196c1d8828d0516275c18483ca8083000432e828d0516278409589d6807b01040af8041093a00f433786dd0d4a16d4000868f0cba1f843d387950f4a108c4278821106601545aa850d055651a43c4804b0606093c2c3864522f501560008041007a38840388135000200f402085b51c4201c4352865d0f4e221c33780a10f660a0c48e91e101720d3402a40a18d4a000432e8283024d01c635285b50cba1e9441987a7109e1f8421186dd00f614341558303009619143954041807a19bc35285b50002197406687e10f4e1e54415888710420104038813505ae0a0c48e8155188e152462740718d1e2d2c3688b5480831f94368807a807b00f40af80b70d4a16d432e80010fc2108c01e86dd235e04d414180c902b100f605b8001019a00d405085790292092c352865d051a0a0c0518135007a05543d98ba9189e01c4628403d8072064c352865d0b6a1afc3b787a70f860f9c054811b2a2a0ba409c807f062e0b5417a8115022202ac42d8219008200f4022813107261e2c3148ba906123d7a050c0a102b6057e710808282b70a2c14180a10d4a16d4347865d0f4e221c0ad89d1168e29ec78884ab03ba2d345968185169d056e8d7813501421a9432e85b50f4e221c00087e108460a0c36e812702b20c0c7008c5b156630b45968f1111ce319a0acc49d1541049e25780c98606380448d40a18d4a16d4000868f0cba03343f087a70846221c141828b01920284051c6a50b6a19743ca882100021f8405187e5025613c4093872c819327445a380c916963c44054812b09561f1c5a940a18142195c09a86dd1ccd028600086dd026a028414186a50cba16d43d388870f6605546278c51299630920aac6a50b6a19743ca87ef02560dc462d41498d4a16d432e87950fde2084000828305162aac53d8309025613c41b89323162a142426d8aac828719a41dd8267055904fe625888318c904f62858821105a4a3c38e41378cba14dc182862b253104d60c7949a825b0c2403440df98ee315419d8c4480eb2b5c32e886501be01d2093c50909b504863f0846710b5047e2eb8b52823b03f429e410788be2be207fc6b50449039600180e481fb118400340fb8d5208e207cc5b11d4d03de32f876081eb197c9c840e785721c42072c2cd0871037e32e93bf10ca037c19d93bf108e30ec1848ae081c3024c62040df955217fc61140cf8b6a2272063cb7d2a962dc2049cc7306763142025c5d501c100860b38bb0803b008400e40358096024c01a405392120b6c4794035809600d405b804d99ca08ec84e404b806a1a3c3d5804b0bb20132025c0350d1e014c02580e519b22742025c0c700a60b6402680350d1e19743e980df0fca012c39693ed086a123c3c980bd06a2) (q (ReplayFast.packedGroup 6 0x42c2188003000200f400a80431d72026ca8a85df02160cec044848900d20c0c1bb83952ae219cc1c080fb01a232ec48a4043800600042ef803d02160cec0448489002a129c02180492ae2016c171835108ba15fc31784ff0e5d016e054868d27261f5c17f83f70441012625386730d2e21943f684df017e0c0c03f846d06f9010e25385df10ea190cab88a250f2602f41b5403d8bbe147400a818100023884021800f007a219402d842b0091016e00086970ce601260f19570807b005475c80010cbe02c406582830079010e710883b26a2023c165957108ba0124211842b02024dfc47e891706062a340214049a6a255c43398e2110760b2c22e82b102a64dfc546404782d2010ca4c865f0145010e2db8c188083000c328403f8ba20c32018c02b26c21a3c0038003002a000402d869710da206401885b705162d1459b8b390f8229e2018c001002a0a2c34780070006252401f81532a8e1f8435581610e7e2d82016c107002f00e411d820c802b005c01682cd00060124347802d000e010c001824700f221e40c8868b000a00ec00b851d18e2010c0168003006216d400b868f000e0b3421e824700f221e40c8868b000a005400c800100761c4c4f486a51fb60584aa18ccd039a010402388d30a12207472584ab14a24b94970940f14b1010e00b802d059a000c02180498b9a38e456f4043805a1a3c003807907de005c1668043087a05849d9807f000614740248019013d012601682cd0a3a005c02183170d1e001c03c83ef26c24ecc001819104e6034c8118eb280571a3c0038003024d005e00b802d059a091c3478007000600ac36186d500f2507c17f887903ae01240c8402b802e00b416693b30d1e001c001866b00f2083c56f805d005601dc2518ee480ef1d1c1bd402b8d1e00b400380172766053c12084d30006091c03c88790322000428e8049051a00aa024c68f000e1a2c4698004802f00b49d9809126c20b3421e81610d1e001c00080170b4a1b542e385cd15ae3f6c03c94f10386048a00bc68f005a001c9d9809126c20b3421e816100fe000c00080491fb601e456f86a307de005ca348059051623a202cc01903f61e841804049805a0b34107402da35e02dc024818f005a08d49b5402d809205ac02c809300b201240008039026a08340b08205040e4f7c00c95711db601dc72d810f01f20224016834b177901de0c7869905ca05bca02405980b20b440818049032602b40f38001007204d4063816101920064ab881750ce6534434b939b094e21944b086ed129d016602480010a3a04d40b093df003255c44428edb0ce6016406080c901da034202cc81728d201ea024c0b700ee016403b808d0aba0234a8a804903c6026a024c077011a545423b80b901064f7c04d8edb01420122046c0b700ee016403b808d01270b4442f408d816e01dc071800f02c202e403b80010cbe147422f803927be3acc76d8303062e149c7108823010611743cd4077816e01dc04681e726a2040c0568001089e00e488d82830139023605b81c500ef000428e80d7011a0b4441d80c3019201dc34b85cd06363a944358093072a089c39085af0c19023605b93df01ae000428e8edb011a030c74b86cd019a032407681530b6a55dc04440cd81ae0004066869710ca20041418114819b388405b808d046a08240b093df1d2e3b6c0008423007203043728eb301120c0c3a0408da7be3b6c05b80d70002023406480ed019a1a5c067886510da551c3f6881901ed023619480b701ae000406a869710ca207c060808c81ab108c9d280c1075d0236007816101c101de06b8001011a02e41418076819f058406480010d2e21943f6886d103203dc07680d5019d033605c80cc816302c43d3828327c1038640b80b901c1001612380790009027e145809e824f19bc339828b1701005e39a864d2a96005a091c51d06c6551a090c18f0d1a112c05494bf1d9a4bb420d84cb05c9023635e86b90d6a023208ec283233504569ef81119c42244c45d891712161d8c48a40e1aa8e1c744c040df8496071a04ec91708622442049c28318e6317c0918c50811b032404e407781ae0004064869710da206443192e510d61c8443287ed103e197c070808d01260ce426f8c37187a24341858307017e0ecc285871d00ee47d408880de80ef219c432879510b20acc0ab80770489044635594171845024e0708c35067a024a07dc1532a8e095407f40f9874e173498d40f781da03242d485af0506317c6398ab7123a314477f8141060613a427d8395268631aa076c2830b39033e76d80c90d2e21ac3908865103e219c0a985dd01a21aac1818283071630c43ae9342819b0334007816101ae03243a2954681930a0c4dd40c7894a0b44a1740c18b9a28aa05cc283019d02d601c857481631a943549492815728a41189424814b4e7ca398c4a81471e5431c8a50812703840f08c34811b31646258371187500f605a803c80eb0b543c6401b80363a22038c19d0e1d01562d78054807b4f8401e40558b6e2ec201ec65f0f4e20c41c58169011900ce586848d0181007600e8bb7058a2af200ec2b705722a4200bc2bf05662b42007c035001e00cc0018017051626b200bc0010d1e00cc0038003003a003c01a828d05160bdc00b8b79172601fc1d1954b16dd00760198003001e00d400e803d0746) (ReplayFast.packedGroup 6 0x1c2688003007600ac0a9828b0035011e0158152808b17d46f240418a1e017201dc58900e9007e1d9803b096a007a01fcf1f02a500ee33784b52a963c0c94d40378cc61e9c02480771add00ce2c48cdf110100866b68b5919e215cc6a8401b8c4a16cc2d38b3e803319843318c4c801f1474007801b004200cc00088ed1fb624fc01b816102fa4ecc166803b0032269c14482b3116651a49b0809108fe0a4404b8057097d00ee019801b001e008401b81611fb624fc00389af11da00044d081910076264403c82b329ca0c048d9803f11a2399c0d289ab134e1a84a34403b80360644010800f134200cc28e803702fa0b340b08fdb127e001c4d788ed000200fc4d587b700f20acc02c94e5134e23442469468806f3f6c49f8007135e10f403c82cd05b6011448340338042006c00780c48043006c28e86810076008412380330e0e4d649a2819104f2034ca3d82608067008401d86810036147474286c90d9a2b7c02040218d02188c023803b0066147400d817f0e720004340838300a64d143de86c90d9653c403593f5006e0082029c4630075011e01d804f0036011c46f404f8e72114470187bd0d821b2c36682ff10fe0d3a023c01b00761ce4471803311ba1a0421286230a3a006c0bf803b047a54fc23190408067147400d817f00761ce432f8e2108b60414a9e86cb0d9a1c1c07880af10fe20ec11e805306a2117401980670f96201c13f81108067388428e817f0002235ca9f8033008d00ee00d851d0076015402780e502f90156340948b0d021d44002403b8d0239e4038851d003605fc01d80550132053ca66808700da06bc785405580e2006c28e8e2100aa0234a3885c909a601ea046c01b1c420154038851d0d02133c311807b82fe0e0c449823d011a058c70c822d23c611ac8f340718036235c140889880cf09fc9f0405580ce0152035c27f0149019e13f8289140901564ed8281169d00fe2d785770cea175c09e88510c1206a40384037847e14740bd806b011e00dc35285991d3100de2db8831109e51a432f879b14a2142c01b827f123a00fc63d4037972a00fc5cb40218036008401b8351284a50a406f8770806f00840298831109e221c01b827f17622eb40338bb4806f2d145a0803716790086029865f0bc2008402a86a50bae019c3d380ab05ce01ea047ca29284a50a42bd877080d7197c2f08165004205a4352811f00d501569f18bac80a70154029403f807e1c2202ac27f00a9008604780211681023e0b2816916ad0236144827f13d5021e144827f1369014e2d785b71681006e001801b0f5621243a8805327be006c172936f26ba1b2436680f1286206f410740538036021c3a883f50036000c04a851d030218f411d800105ca501c0f48e1f00a64382043c10d26dd01ee35d856926f61e1a03ac5f31731019e4278887006d017633c805c8037006c001800f28fe010e15d892080370004001800f0a3a010c39c807b1342142c00d8e3912a616d402887b308ee019c4c29563192d006e0218739001e01ec4d080031242197c4d585af00ea24fc3558243003611dc4c2811b0aba545409c88d100fe049200dc9ab0b5e26842858003124200044ba8679010e25941d9801b01ea01441818aed12a5021e33c80031242000471080b5130a23441db8487003501ee28e808d0e7204844ba80031242000432f851d1356160c043893f048601ec01c820d026a259411d820502c2006442f89a7159a2342043c001000614749ef824b265a032c88395630dae26bc16a82150cee4acc4d3407b8d563884a7e898511a20edc24380e7165a03cc3d284ab135e1ec4382826f0bd9010ea3f800f010e000405680030326147403d89ab008602a40339563030200e48848fa122b254ec822406780ce030a021c00f1322268400080030a3a0ca44ba803900864f7c0659563030213544d784b523f9010e4ba850b1322000c49080010cbe3a5c49f8243011e25945d38489008604ac181949512a5023e33c80011c4203bc4c28a8d12a60edc2da801a80f7003c04389a10a16000c49080010cbe14742d78075127e1aac047811b2a2a053408c807f26a2016c12b896500f60584ab1812b05e2254a03ac51d27be092c06582af2ac601d44d7408f92ea19e42d7850b1322197c3558243011e26147108965174e024e244805c811f19e42408128810f51fc28e8087011b000c01c820d053204d2043c9910a3a160c0018921000200e41068135047608140b093df003224fc4d3850d28d2095c23f848d00fe506a041c3b3010d01ee336832480ef204c44384f48037142c00d405d8766094410f404987661f2c3d2808710324b9427a8b2e80870ecc33c878e806f175c01b403d8cee12d435293ef261d00de5859178806313444204015990e31d4630863f1865003e28e868f002a00c401e817d001e013c4e8400f8a3a005401e817d0086091c21e80370dae1b64209800e808700f401883f8807b00c434780030f5500c600a851d007a05f401880b726c210f4059800e8063147400a803d02fa1a3c05b80071fb60e8c17283ef006100f600180150c1616dc28e801500060604000803d0086042c02484272ae2157416b40498c1614740c08049001e38e411d845f20810126085885f05620124044848f0259012642f86cd028d010ea7e8133001d00f600185df007a))) (q (ReplayFast.packedGroup 5 0x241c10188d0802f0014004873900321ecc00ac00500121ce400c800f00aa005434581f9009a08ec01687cf04190056007800500121ce402a80110cce006419485f5002a005c3438e5b0e0a0efc1f586f70072117c3cb834509e603a472a826d0a52072a00bc739002a460c0078055002217d400c800113ca00e422f80490e620e5400b80d72ae2042c0448035084e123c0b9802f284e00fa00bc04905a600044d58043053a254c0288e06802b1ce4007805510160062004c005002e002431e8018801302b4000800f032618f402a80090d16063c9e881d51dc20cac197832d09aa0c4c5d392cf24ca46348458fe700be48b4968838500ca0094392821b17550026007863d00aa00441538a250002007c00a80cb0b2200241b780310bbe035c2bf810a80632e9c8c18921134e26844ba8965273a0102010cc07134d005631e801f174e460c007805500220a9c512800105a617ec004836f002a092c996950f0db2074435194f1072a1e9c432811d0066264200ac00f0c7a0154153800906de135400882d3174e28942e182e51282005442e95070c02186ca694015974e460c00086a30f4e2194443811d002a25d401b8990803f003c31e880b00a9005e002801728fe006605b80c4802f014c00f801903f2005a00cc00f123225b44c4858300aa257400c82bb26de12242128701007a266a00fc0530002012c008947f23062e9c01c801f0196164401085df01ae55c40858697091221943f6804501b63bfa010cba7230624844d389a112ea264401089650086143c33c8092803f2e9c00080310bbe55c40858489003e544a018c4d505a617d4000803b053a3a1c0184053801e014c9fd8055062a0ebc18989c680ab2464141899880a7202c025c00f12320a0ca3f8998808b16441a888910f4d00ee5d3892112ea2344010808312c900862c089aa800b00040108667002200ec00182471fb63a7411b80450d1614543ac804b000e01e400280851392102c0299449017617da029c14f234e0664a678bd88097011434580550d362124366807c808b091c00180210022064443c8079000e1a1c3de86b30c7a09e420380448077008400887ab0d0218f401d869b0ea21b2436685f71e46502456f81788077008400887ab0c7a17d49b788490e02043404a94070075012650480630b56269201dc0010296387c861829321ea01848554021801e22ac14082891232000c472401d97a2008435b869710d61c8443288390fda219c32e803b033e074c4aa801d02260f34287804a80431a5c43587210fc2054c07f8020803731e457387a90cba1a5c433828b003500ee7d683648037215c00d87948057) (q (ReplayFast.packedGroup 4 0x4d847ed80030002003c00580fd0e7201e405380111d3a164406e800d002a0e741b78b090026011c213828b11b9005614588de801b08dc47689af127e241c01082db0019002e002800900165194003400b800a00249b0814d1fb6091c0018001001e01e400a868b04ea005c05380111d3a14543ac8591046e03741d8925b06de14ec0058019174e2b5c023807311a201fc0374019812211640754017802a4fd4002401589aa002403c800526c23f6c1238003001e064413a91b304e60c04340847d1cce17ec0538e9d046e009c5d380151e02188419b8940802b2b9c5d38fdb0006029c74e80dd08ba06440a68001002a2244015807f008e0364011819511a100562c88ba70002224400a8081003653c45b6847f003900565d3897512ca0d5c084821e801300140078009009e015400c80152a2a1574558809a802b005c0278019001e015400a95150236026c08c811715fa016a00bc04f001e01540088019000200548c1844f0072545408d807f0136046408b802910ea21fc02483af175e1644045834905660c0c3e587f1002e177c3af810a802f2594a7f8984802b4d440e24009800a000400780090e72015400c8011002a38e4153836f002e4f440ea8ce506060b4c0e48161062602ec3518eb92306089c00f95710216109c034401f92a6) (ReplayFast.packedGroup 0 0x9c980050012000402783ef000e01e2000c0050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40896 : (runProg 6 (evenMask 217) (s40896,get4 s40896 0) p40896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h91 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s40896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z6896 u70 70),(R u1 Z3 1)⟩,⟨Z1101,Z4789,(R Z7567 u85 85),Z1101⟩,⟨Z2217,Z5292,Z2217,Z2217⟩,⟨Z2885,Z5910,Z2885,Z2885⟩⟩,⟨⟨Z452,Z3879,(R (R (R Z7025 u70 70) u101 101) u116 116),Z452⟩,⟨(R u32 (R u28 Z1406 28) 32),Z4911,(R (R Z7721 u101 101) u116 116),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u62 Z2351 62),Z5414,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6300,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z625 u5 5),(R u69 Z4236 69),Z7198,(R Z625 u5 5)⟩,⟨(R u1 Z1678 1),Z5032,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2503,Z5730,Z2503,Z2503⟩,⟨(R u126 Z3291 126),Z6636,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R u69 Z4636 69),(R (R Z7383 u77 77) u101 101),(R (R Z915 u66 66) u81 81)⟩,⟨(R u7 Z1981 7),Z5164,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2691 u36 36),Z5800,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3498,(R Z6776 u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R (R (R Z6926 u70 70) u77 77) u101 101),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z4851,(R Z7618 u101 101),(R u7 Z1146 7)⟩,⟨Z2241,Z5312,Z2241,Z2241⟩,⟨(R Z2927 u116 116),(R Z6008 u101 101),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z515,(R u69 Z4008 69),(R Z7059 u77 77),Z515⟩,⟨Z1469,Z4934,(R Z7789 u116 116),Z1469⟩,⟨(R u126 Z2390 126),Z5547,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6408,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R u69 Z4308 69),(R Z7266 u101 101),(R (R Z703 u70 70) u77 77)⟩,⟨(R Z1789 u36 36),Z5048,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2581,Z5747,Z2581,Z2581⟩,⟨Z3335,Z6700,Z3335,Z3335⟩⟩,⟨⟨Z977,(R u69 Z4704 69),(R Z7430 u85 85),Z977⟩,⟨Z2054,Z5191,Z2054,Z2054⟩,⟨(R (R Z2770 u85 85) u101 101),Z5817,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3546,(R Z6804 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z265,Z3809,(R Z6955 u70 70),Z265⟩,⟨Z1235,Z4871,(R (R Z7654 u85 85) u101 101),Z1235⟩,⟨(R u100 Z2270 100),Z5370,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2951 121),(R (R Z6080 u70 70) u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z558 28),(R u69 Z4084 69),Z7079,(R u28 Z558 28)⟩,⟨(R u62 Z1518 62),Z4970,(R Z7833 u101 101),(R u62 Z1518 62)⟩,⟨Z2425,Z5570,Z2425,Z2425⟩,⟨(R u126 Z3195 126),(R (R Z6469 u85 85) u101 101),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u32 Z774 32),(R u69 Z4420 69),(R Z7298 u77 77),(R u32 Z774 32)⟩,⟨(R u100 Z1866 100),Z5070,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2621,Z5765,Z2621,Z2621⟩,⟨Z3385,(R (R Z6729 u70 70) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z1002,Z4744,(R Z7476 u101 101),Z1002⟩,⟨Z2136,Z5230,Z2136,Z2136⟩,⟨(R u126 Z2807 126),Z5834,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3614,Z6834,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3854,(R Z6983 u70 70),(R u7 Z336 7)⟩,⟨(R Z1338 u92 92),Z4890,(R Z7681 u85 85),(R Z1338 u92 92)⟩,⟨Z2287,Z5388,Z2287,Z2287⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6232,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z590,(R u69 Z4160 69),(R Z7143 u116 116),Z590⟩,⟨(R Z1579 u27 27),Z5010,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2472,Z5708,Z2472,Z2472⟩,⟨Z3229,Z6524,Z3229,Z3229⟩⟩,⟨⟨Z864,(R u69 Z4576 69),(R (R Z7332 u77 77) u85 85),Z864⟩,⟨Z1927,Z5114,Z1927,Z1927⟩,⟨(R Z2662 u116 116),Z5781,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3445,Z6757,Z3445,Z3445⟩⟩,⟨⟨(R Z1047 u5 5),Z4763,Z7513,(R Z1047 u5 5)⟩,⟨Z2186,Z5272,Z2186,Z2186⟩,⟨Z2839,Z5855,Z2839,Z2839⟩,⟨Z3677,(R (R Z6872 u101 101) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R Z6909 u70 70),(R u1 Z11 1)⟩,⟨(R (R Z1123 u70 70) u85 85),Z4795,(R Z7577 u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2224,Z5298,Z2224,Z2224⟩,⟨(R Z2900 u64 64),(R Z5956 u70 70),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z461,Z3883,(R Z7031 u70 70),Z461⟩,⟨(R u32 (R u28 Z1411 28) 32),Z4917,(R Z7728 u116 116),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u62 Z2360 62),Z5532,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 Z3058 121),Z6324,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,(R u69 Z4252 69),(R Z7213 u116 116),Z657⟩,⟨Z1729,Z5036,Z1729,Z1729⟩,⟨Z2507,Z5734,Z2507,Z2507⟩,⟨(R u126 Z3302 126),(R Z6653 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z941 u27 27),(R u69 Z4652 69),(R Z7389 u77 77),(R Z941 u27 27)⟩,⟨(R u7 Z1990 7),Z5172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2723,Z5804,Z2723,Z2723⟩,⟨Z3505,Z6780,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R Z6932 u70 70),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1191 32),Z4859,(R Z7622 u101 101),(R u32 Z1191 32)⟩,⟨Z2246,Z5333,Z2246,Z2246⟩,⟨(R u57 Z2933 57),(R Z6024 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u91 Z529 91),(R u69 Z4024 69),(R Z7064 u77 77),(R u91 Z529 91)⟩,⟨(R Z1495 u85 85),Z4941,(R (R Z7806 u101 101) u116 116),(R Z1495 u85 85)⟩,⟨Z2396,Z5551,Z2396,Z2396⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6426 u101 101),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R u69 Z4384 69),(R Z7278 u101 101),(R u7 Z713 7)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5053,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2596,Z5752,Z2596,Z2596⟩,⟨Z3353,(R Z6713 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z981 28),(R u69 Z4720 69),(R Z7442 u116 116),(R u28 Z981 28)⟩,⟨(R u100 Z2068 100),Z5198,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u62 Z2777 62),Z5822,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3566,Z6814,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3824,(R Z6964 u70 70),(R Z269 u5 5)⟩,⟨(R u121 Z1268 121),Z4875,(R (R Z7661 u85 85) u101 101),(R u121 Z1268 121)⟩,⟨Z2274,Z5374,Z2274,Z2274⟩,⟨(R u121 Z2955 121),(R Z6100 u70 70),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z564,(R u69 Z4100 69),(R Z7089 u101 101),Z564⟩,⟨(R u126 Z1535 126),Z4974,(R (R Z7838 u101 101) u116 116),(R u126 Z1535 126)⟩,⟨Z2430,Z5575,Z2430,Z2430⟩,⟨(R u126 Z3201 126),(R Z6476 u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R u69 Z4528 69),(R Z7304 u77 77),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5077,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2634,Z5769,Z2634,Z2634⟩,⟨Z3412,Z6735,Z3412,Z3412⟩⟩,⟨⟨(R Z1019 u116 116),Z4748,(R Z7484 u116 116),(R Z1019 u116 116)⟩,⟨Z2159,Z5234,Z2159,Z2159⟩,⟨(R u126 Z2815 126),Z5840,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3635,Z6848,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3861,(R Z6991 u70 70),(R u7 Z340 7)⟩,⟨(R u91 Z1379 91),Z4894,Z7698,(R u91 Z1379 91)⟩,⟨Z2304,Z5393,Z2304,Z2304⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6248 u77 77) u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R u69 Z4176 69),(R Z7158 u101 101),(R Z597 u92 92)⟩,⟨(R u32 Z1609 32),Z5015,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2480 u64 64),Z5712,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3233 u64 64),Z6572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z882,(R u69 Z4592 69),(R (R Z7342 u77 77) u85 85),Z882⟩,⟨Z1936,Z5147,Z1936,Z1936⟩,⟨Z2667,Z5785,Z2667,Z2667⟩,⟨Z3452,Z6761,Z3452,Z3452⟩⟩,⟨⟨Z1077,Z4767,(R Z7520 u116 116),Z1077⟩,⟨Z2194,Z5276,Z2194,Z2194⟩,⟨Z2850,Z5859,Z2850,Z2850⟩,⟨Z3696,Z6882,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R Z6915 u70 70) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1127 u70 70) u85 85),Z4815,Z7584,(R (R Z1127 u70 70) u85 85)⟩,⟨Z2230,Z5302,Z2230,Z2230⟩,⟨Z2908,(R Z5982 u85 85),Z2908,Z2908⟩⟩,⟨⟨Z482,(R u69 Z3918 69),(R Z7041 u85 85),Z482⟩,⟨(R u28 (R Z1418 u27 27) 28),Z4926,(R Z7776 u101 101),(R u28 (R Z1418 u27 27) 28)⟩,⟨(R u62 Z2367 62),Z5539,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u28 Z3080 28),Z6340,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z675,(R u69 Z4276 69),(R (R Z7236 u85 85) u116 116),Z675⟩,⟨(R u100 Z1750 100),Z5040,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2524 57),Z5738,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3319,(R Z6664 u101 101),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u69 Z4668 69),(R Z7399 u85 85),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u7 Z1996 7),Z5181,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2738,Z5808,Z2738,Z2738⟩,⟨Z3521,Z6789,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3793,(R Z6937 u70 70),(R Z163 u36 36)⟩,⟨(R u32 Z1200 32),Z4863,(R Z7634 u85 85),(R u32 Z1200 32)⟩,⟨Z2254,Z5337,Z2254,Z2254⟩,⟨(R u57 Z2941 57),(R Z6043 u70 70),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,(R u69 Z4040 69),Z7069,Z550⟩,⟨Z1500,Z4945,(R (R Z7821 u101 101) u116 116),Z1500⟩,⟨Z2404,Z5559,Z2404,Z2404⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6436,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4393,(R Z7285 u116 116),(R u7 Z720 7)⟩,⟨(R u100 Z1849 100),Z5057,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2610 u116 116),Z5756,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3372,(R Z6717 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z985 28),Z4733,Z7458,(R u28 Z985 28)⟩,⟨Z2083,Z5205,Z2083,Z2083⟩,⟨(R u62 Z2786 62),Z5826,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3589,(R Z6818 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3828,(R (R Z6971 u70 70) u85 85),(R u7 Z304 7)⟩,⟨(R u28 Z1291 28),Z4881,(R (R Z7671 u85 85) u116 116),(R u28 Z1291 28)⟩,⟨Z2278,Z5379,Z2278,Z2278⟩,⟨(R u121 Z2959 121),Z6184,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z574,(R u69 Z4116 69),(R Z7105 u116 116),Z574⟩,⟨(R u126 Z1546 126),Z4978,(R Z7849 u116 116),(R u126 Z1546 126)⟩,⟨(R Z2450 u79 79),Z5579,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u126 Z3205 126),(R Z6492 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R u69 Z4544 69),(R Z7309 u77 77),(R (R Z810 u72 72) u96 96)⟩,⟨Z1888,Z5081,Z1888,Z1888⟩,⟨Z2651,Z5773,Z2651,Z2651⟩,⟨Z3422,(R Z6742 u101 101),Z3422,Z3422⟩⟩,⟨⟨Z1025,Z4752,Z7497,Z1025⟩,⟨Z2164,Z5264,Z2164,Z2164⟩,⟨Z2825,Z5845,Z2825,Z2825⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3866,(R Z7008 u70 70),(R u7 Z344 7)⟩,⟨(R u91 Z1386 91),Z4900,(R Z7703 u116 116),(R u91 Z1386 91)⟩,⟨Z2318,Z5398,Z2318,Z2318⟩,⟨(R u57 Z3020 57),(R (R Z6269 u77 77) u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,(R u69 Z4192 69),Z7167,Z605⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5019,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2488,Z5716,Z2488,Z2488⟩,⟨Z3246,(R Z6580 u101 101),Z3246,Z3246⟩⟩,⟨⟨Z901,(R u69 Z4608 69),(R (R Z7364 u77 77) u101 101),Z901⟩,⟨Z1949,Z5153,Z1949,Z1949⟩,⟨Z2673,Z5789,Z2673,Z2673⟩,⟨Z3469,(R Z6765 u77 77),Z3469,Z3469⟩⟩,⟨⟨Z1082,Z4775,(R Z7537 u116 116),Z1082⟩,⟨Z2204,Z5280,Z2204,Z2204⟩,⟨Z2862,Z5865,Z2862,Z2862⟩,⟨Z3713,(R Z6887 u70 70),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3762,(R (R (R Z6920 u70 70) u77 77) u85 85),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z4819,(R Z7606 u101 101),(R u7 Z1139 7)⟩,⟨Z2237,Z5307,Z2237,Z2237⟩,⟨Z2920,Z6004,Z2920,Z2920⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z3980 69),(R Z7053 u77 77),(R (R Z490 u66 66) u73 73)⟩,⟨Z1455,Z4930,(R Z7784 u101 101),Z1455⟩,⟨(R u126 Z2382 126),Z5543,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3118 u116 116),Z6359,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z691,(R u69 Z4292 69),Z7247,Z691⟩,⟨Z1765,Z5044,Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z5742,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩,⟨⟨Z973,(R u69 Z4688 69),(R Z7417 u101 101),Z973⟩,⟨Z2044,Z5185,Z2044,Z2044⟩,⟨Z2744,Z5812,Z2744,Z2744⟩,⟨Z3528,Z6795,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3803,(R Z6943 u70 70),(R u100 Z187 100)⟩,⟨(R (R Z1231 u72 72) u87 87),Z4867,(R Z7638 u85 85),(R (R Z1231 u72 72) u87 87)⟩,⟨(R Z2263 u36 36),Z5365,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u57 Z2946 57),(R Z6060 u70 70),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z554 28),(R u69 Z4056 69),Z7075,(R u28 Z554 28)⟩,⟨(R u62 Z1510 62),Z4950,(R Z7828 u116 116),(R u62 Z1510 62)⟩,⟨Z2413,Z5564,Z2413,Z2413⟩,⟨(R u62 Z3191 62),(R Z6452 u85 85),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,Z4405,(R Z7293 u77 77),Z758⟩,⟨(R u100 Z1857 100),Z5066,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2616,Z5760,Z2616,Z2616⟩,⟨Z3378,(R Z6724 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z989,Z4740,(R Z7468 u101 101),Z989⟩,⟨(R u121 Z2112 121),Z5225,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2792 62),Z5830,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3595,(R Z6824 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3835,(R (R Z6978 u70 70) u85 85),(R u7 Z315 7)⟩,⟨Z1322,Z4886,(R (R Z7675 u85 85) u101 101),Z1322⟩,⟨(R u100 Z2283 100),Z5383,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u121 Z2963 121),(R Z6212 u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z581,(R u69 Z4136 69),(R Z7122 u101 101),Z581⟩,⟨(R u32 Z1556 32),Z5006,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2454,Z5583,Z2454,Z2454⟩,⟨(R u126 Z3209 126),(R Z6511 u101 101),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z823 1),(R u69 Z4560 69),(R (R Z7318 u77 77) u116 116),(R u1 Z823 1)⟩,⟨(R Z1897 u5 5),Z5086,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2658,Z5777,Z2658,Z2658⟩,⟨Z3428,Z6749,Z3428,Z3428⟩⟩,⟨⟨Z1032,Z4759,(R Z7505 u85 85),Z1032⟩,⟨Z2177,Z5268,Z2177,Z2177⟩,⟨Z2832,Z5850,Z2832,Z2832⟩,⟨Z3663,Z6868,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3875,(R Z7021 u70 70),(R u1 Z398 1)⟩,⟨(R (R u91 Z1391 91) u92 92),Z4904,Z7717,(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5406,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u57 Z3032 57),(R Z6280 u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z620 u5 5),(R u69 Z4220 69),(R (R Z7182 u77 77) u101 101),(R Z620 u5 5)⟩,⟨(R u1 Z1666 1),Z5025,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2499,Z5725,Z2499,Z2499⟩,⟨Z3259,(R Z6596 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R u69 Z4624 69),(R (R Z7371 u77 77) u101 101),(R (R Z911 u66 66) u81 81)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5159,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2681,Z5796,Z2681,Z2681⟩,⟨Z3488,(R Z6771 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z1088,Z4782,(R (R Z7555 u101 101) u116 116),Z1088⟩,⟨Z2210,Z5286,Z2210,Z2210⟩,⟨(R (R Z2876 u87 87) u103 103),Z5870,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3725,(R Z6892 u70 70),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z6897 u70 70),(R u1 Z5 1)⟩,⟨Z1102,Z4790,(R Z7570 u85 85),Z1102⟩,⟨Z2219,Z5294,Z2219,Z2219⟩,⟨Z2888,Z5918,Z2888,Z2888⟩⟩,⟨⟨Z453,Z3880,(R (R Z7026 u70 70) u101 101),Z453⟩,⟨(R u32 (R u28 Z1407 28) 32),Z4913,(R Z7722 u101 101),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 Z2354 62),Z5415,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u121 Z3055 121),(R Z6304 u85 85),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,(R u69 Z4240 69),Z7199,Z652⟩,⟨Z1712,Z5033,Z1712,Z1712⟩,⟨Z2504,Z5731,Z2504,Z2504⟩,⟨(R u126 Z3292 126),Z6640,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z917,(R u69 Z4640 69),(R (R Z7384 u77 77) u101 101),Z917⟩,⟨(R u7 Z1984 7),Z5165,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2692 u36 36),Z5801,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3500,(R (R Z6777 u77 77) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R (R Z6928 u70 70) u77 77),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z4852,(R Z7619 u101 101),(R u7 Z1148 7)⟩,⟨Z2242,Z5329,Z2242,Z2242⟩,⟨Z2928,Z6012,Z2928,Z2928⟩⟩,⟨⟨(R Z517 u27 27),(R u69 Z4012 69),(R Z7061 u77 77),(R Z517 u27 27)⟩,⟨Z1470,Z4935,(R Z7792 u116 116),Z1470⟩,⟨(R u126 Z2391 126),Z5548,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3124,Z6416,Z3124,Z3124⟩⟩,⟨⟨(R Z704 u70 70),(R u69 Z4312 69),Z7267,(R Z704 u70 70)⟩,⟨(R Z1790 u36 36),Z5049,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2582,Z5748,Z2582,Z2582⟩,⟨Z3337,(R Z6704 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u28 Z978 28),(R u69 Z4708 69),(R (R Z7432 u85 85) u116 116),(R u28 Z978 28)⟩,⟨(R Z2055 u36 36),Z5192,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2771 u85 85) u101 101),Z5818,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3550,(R Z6806 u85 85),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z266,Z3818,(R Z6956 u70 70),Z266⟩,⟨(R u57 Z1242 57),Z4872,(R (R Z7658 u85 85) u116 116),(R u57 Z1242 57)⟩,⟨Z2271,Z5371,Z2271,Z2271⟩,⟨(R u121 Z2952 121),(R Z6084 u70 70),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z560 28),(R u69 Z4088 69),(R Z7080 u116 116),(R u28 Z560 28)⟩,⟨(R u62 Z1519 62),Z4971,(R Z7834 u101 101),(R u62 Z1519 62)⟩,⟨Z2426,Z5572,Z2426,Z2426⟩,⟨(R u126 Z3197 126),(R (R Z6470 u85 85) u101 101),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u32 Z777 32),(R u69 Z4516 69),(R Z7300 u77 77),(R u32 Z777 32)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5071,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2622,Z5766,Z2622,Z2622⟩,⟨Z3386,Z6731,Z3386,Z3386⟩⟩,⟨⟨Z1008,Z4745,(R (R Z7477 u101 101) u116 116),Z1008⟩,⟨Z2145,Z5231,Z2145,Z2145⟩,⟨(R u126 Z2809 126),Z5835,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3615,Z6835,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3858,(R (R Z6986 u70 70) u101 101),(R u7 Z337 7)⟩,⟨Z1339,Z4891,(R Z7682 u85 85),Z1339⟩,⟨(R u100 Z2288 100),Z5389,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6236 u77 77),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),(R u69 Z4164 69),(R Z7146 u101 101),(R Z593 u92 92)⟩,⟨(R u91 Z1592 91),Z5011,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2475 u64 64),Z5709,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3230,(R Z6527 u116 116),Z3230,Z3230⟩⟩,⟨⟨Z875,(R u69 Z4580 69),(R (R Z7334 u77 77) u85 85),Z875⟩,⟨Z1928,Z5138,Z1928,Z1928⟩,⟨(R Z2663 u116 116),Z5782,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3446,(R Z6758 u101 101),Z3446,Z3446⟩⟩,⟨⟨(R Z1048 u5 5),Z4764,(R Z7516 u101 101),(R Z1048 u5 5)⟩,⟨Z2187,Z5273,Z2187,Z2187⟩,⟨Z2842,Z5856,Z2842,Z2842⟩,⟨Z3689,(R Z6873 u101 101),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R (R Z6911 u70 70) u101 101),(R u1 Z15 1)⟩,⟨(R Z1124 u85 85),Z4796,Z7579,(R Z1124 u85 85)⟩,⟨Z2225,Z5299,Z2225,Z2225⟩,⟨(R Z2902 u64 64),Z5964,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z462,Z3884,(R (R Z7032 u70 70) u116 116),Z462⟩,⟨(R u32 (R u28 Z1412 28) 32),Z4919,Z7731,(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 Z2362 62),Z5534,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6328 u101 101),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z660,(R u69 Z4260 69),(R Z7221 u101 101),Z660⟩,⟨Z1732,Z5037,Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z5735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R u126 Z3304 126),(R Z6656 u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z942 u27 27),(R u69 Z4656 69),(R (R Z7390 u77 77) u116 116),(R Z942 u27 27)⟩,⟨(R u7 Z1992 7),Z5176,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2729,Z5805,Z2729,Z2729⟩,⟨Z3506,Z6782,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R Z6933 u70 70),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z1193 32),Z4860,Z7626,(R u32 Z1193 32)⟩,⟨Z2248,Z5334,Z2248,Z2248⟩,⟨(R u57 Z2938 57),Z6028,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u69 Z4028 69),(R (R Z7066 u77 77) u116 116),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1497 u77 77) u85 85),Z4942,Z7809,(R (R Z1497 u77 77) u85 85)⟩,⟨Z2401,Z5552,Z2401,Z2401⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6427 u101 101),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R u69 Z4388 69),(R Z7279 u101 101),(R u7 Z714 7)⟩,⟨(R u100 Z1845 100),Z5054,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2605,Z5753,Z2605,Z2605⟩,⟨Z3355,(R Z6714 u70 70),Z3355,Z3355⟩⟩,⟨⟨Z982,(R u69 Z4724 69),Z7454,Z982⟩,⟨Z2070,Z5200,Z2070,Z2070⟩,⟨(R u62 Z2780 62),Z5823,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3568,Z6815,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3825,(R (R Z6965 u70 70) u101 101),(R Z270 u5 5)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4876,(R (R Z7665 u85 85) u116 116),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2275,Z5375,Z2275,Z2275⟩,⟨(R u121 Z2956 121),(R Z6108 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z565 28),(R u69 Z4104 69),Z7090,(R u28 Z565 28)⟩,⟨(R u126 Z1536 126),Z4975,(R Z7841 u101 101),(R u126 Z1536 126)⟩,⟨Z2433,Z5576,Z2433,Z2433⟩,⟨(R u126 Z3202 126),(R Z6480 u85 85),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R u69 Z4532 69),(R (R Z7305 u77 77) u116 116),(R (R Z806 u72 72) u79 79)⟩,⟨Z1873,Z5078,Z1873,Z1873⟩,⟨Z2635,Z5770,Z2635,Z2635⟩,⟨Z3413,(R Z6736 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z4749,(R Z7488 u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2161,Z5260,Z2161,Z2161⟩,⟨(R u126 Z2816 126),Z5841,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3642,Z6849,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3862,(R (R Z7003 u70 70) u101 101),(R u7 Z341 7)⟩,⟨(R u91 Z1381 91),Z4896,(R Z7699 u101 101),(R u91 Z1381 91)⟩,⟨Z2310,Z5394,Z2310,Z2310⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6252 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),(R u69 Z4180 69),(R Z7159 u101 101),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5016,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2482,Z5713,Z2482,Z2482⟩,⟨(R Z3234 u64 64),Z6576,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z885,(R u69 Z4596 69),(R (R Z7347 u77 77) u101 101),Z885⟩,⟨Z1937,Z5148,Z1937,Z1937⟩,⟨Z2668,Z5786,Z2668,Z2668⟩,⟨Z3454,(R Z6762 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z1078,Z4768,Z7521,Z1078⟩,⟨Z2196,Z5277,Z2196,Z2196⟩,⟨Z2852,Z5860,Z2852,Z2852⟩,⟨Z3707,(R Z6884 u70 70),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R (R Z6917 u70 70) u77 77),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z4816,(R Z7586 u116 116),(R u7 Z1132 7)⟩,⟨Z2232,Z5303,Z2232,Z2232⟩,⟨Z2912,(R Z5984 u85 85),Z2912,Z2912⟩⟩,⟨⟨Z485,(R u69 Z3958 69),(R Z7047 u101 101),Z485⟩,⟨Z1447,Z4927,(R Z7780 u116 116),Z1447⟩,⟨(R u62 Z2368 62),Z5540,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u28 Z3081 28),(R Z6341 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z677,(R u69 Z4280 69),(R Z7242 u101 101),Z677⟩,⟨(R u100 Z1752 100),Z5041,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2525 57),Z5739,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3320,(R (R Z6668 u101 101) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z970,(R u69 Z4676 69),(R Z7405 u101 101),Z970⟩,⟨(R u7 Z1997 7),Z5182,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,Z5809,Z2740,Z2740⟩,⟨Z3522,(R Z6791 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z6939 u70 70),(R Z164 u36 36)⟩,⟨Z1205,Z4864,(R Z7635 u85 85),Z1205⟩,⟨Z2255,Z5338,Z2255,Z2255⟩,⟨(R u57 Z2942 57),(R Z6044 u70 70),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z551,(R u69 Z4044 69),(R Z7070 u85 85),Z551⟩,⟨(R u62 (R u32 Z1504 32) 62),Z4947,(R Z7822 u101 101),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2405,Z5560,Z2405,Z2405⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6440,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R u69 Z4396 69),Z7287,(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),Z5059,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2611,Z5757,Z2611,Z2611⟩,⟨Z3373,(R Z6718 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z986,Z4734,(R Z7459 u116 116),Z986⟩,⟨(R u57 Z2086 57),Z5206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2787 62),Z5827,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3591,(R Z6820 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3829,(R (R Z6973 u70 70) u85 85),(R u7 Z305 7)⟩,⟨(R u28 Z1300 28),Z4883,(R Z7672 u85 85),(R u28 Z1300 28)⟩,⟨(R u100 Z2279 100),Z5380,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z2960 121),(R Z6188 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z576,(R u69 Z4120 69),(R (R Z7112 u85 85) u101 101),Z576⟩,⟨(R Z1547 u96 96),Z5002,Z7850,(R Z1547 u96 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5580,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u126 Z3206 126),Z6500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z814 1),(R u69 Z4548 69),(R Z7311 u77 77),(R u1 Z814 1)⟩,⟨(R Z1893 u5 5),Z5083,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2652,Z5774,Z2652,Z2652⟩,⟨Z3424,Z6744,Z3424,Z3424⟩⟩,⟨⟨Z1027,Z4754,(R Z7499 u116 116),Z1027⟩,⟨Z2166,Z5265,Z2166,Z2166⟩,⟨Z2826,Z5846,Z2826,Z2826⟩,⟨Z3649,(R Z6857 u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3868,(R (R Z7010 u70 70) u101 101),(R u1 Z389 1)⟩,⟨(R (R u91 Z1388 91) u92 92),Z4901,(R Z7706 u101 101),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2320,Z5400,Z2320,Z2320⟩,⟨(R u57 Z3021 57),(R (R Z6270 u77 77) u101 101),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R u69 Z4200 69),(R Z7168 u116 116),Z609⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5020,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2489,Z5718,Z2489,Z2489⟩,⟨Z3255,Z6584,Z3255,Z3255⟩⟩,⟨⟨Z903,(R u69 Z4612 69),(R Z7366 u77 77),Z903⟩,⟨Z1950,Z5155,Z1950,Z1950⟩,⟨Z2675,Z5790,Z2675,Z2675⟩,⟨Z3470,(R Z6766 u77 77),Z3470,Z3470⟩⟩,⟨⟨Z1084,Z4777,(R Z7552 u101 101),Z1084⟩,⟨Z2206,Z5281,Z2206,Z2206⟩,⟨(R Z2872 u103 103),Z5866,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3716,(R Z6888 u70 70),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z6921 u70 70) u77 77),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z4824,(R Z7612 u101 101),(R u7 Z1141 7)⟩,⟨Z2238,Z5308,Z2238,Z2238⟩,⟨Z2924,(R Z6005 u101 101),Z2924,Z2924⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z3984 69),(R Z7054 u77 77),(R (R Z491 u66 66) u73 73)⟩,⟨Z1459,Z4931,(R (R Z7785 u101 101) u116 116),Z1459⟩,⟨(R u126 Z2384 126),Z5544,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6360,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R u69 Z4296 69),(R Z7259 u101 101),(R (R Z699 u70 70) u77 77)⟩,⟨Z1779,Z5045,Z1779,Z1779⟩,⟨(R (R Z2556 u81 81) u97 97),Z5743,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3325,(R Z6684 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z974,(R u69 Z4692 69),(R Z7421 u116 116),Z974⟩,⟨(R Z2051 u36 36),Z5187,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2746,Z5814,Z2746,Z2746⟩,⟨Z3531,Z6797,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3805,(R (R Z6944 u70 70) u116 116),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z4868,(R Z7639 u85 85),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2264 u36 36),Z5366,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z2947 57),(R Z6068 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,(R u69 Z4060 69),(R Z7076 u101 101),Z555⟩,⟨(R u62 (R u32 Z1513 32) 62),Z4951,(R Z7830 u116 116),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2414,Z5565,Z2414,Z2414⟩,⟨(R u62 Z3192 62),(R Z6460 u85 85),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u32 Z770 32),(R u69 Z4408 69),(R Z7294 u77 77),(R u32 Z770 32)⟩,⟨(R u100 Z1859 100),Z5067,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2618,Z5761,Z2618,Z2618⟩,⟨Z3380,(R (R Z6725 u70 70) u101 101),Z3380,Z3380⟩⟩,⟨⟨(R u28 Z990 28),Z4741,(R Z7472 u116 116),(R u28 Z990 28)⟩,⟨(R u121 Z2115 121),Z5227,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2800 126),Z5831,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3596,(R Z6826 u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3837,(R (R Z6979 u70 70) u85 85),(R u7 Z316 7)⟩,⟨Z1331,Z4887,(R (R (R Z7676 u85 85) u101 101) u116 116),Z1331⟩,⟨Z2284,Z5385,Z2284,Z2284⟩,⟨(R u121 Z2964 121),Z6216,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z583,(R u69 Z4148 69),(R Z7126 u116 116),Z583⟩,⟨(R u32 Z1557 32),Z5007,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2459,Z5584,Z2459,Z2459⟩,⟨(R u126 Z3210 126),(R Z6512 u101 101),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z827 1),(R u69 Z4564 69),(R Z7325 u77 77),(R u1 Z827 1)⟩,⟨Z1924,Z5087,Z1924,Z1924⟩,⟨Z2659,Z5778,Z2659,Z2659⟩,⟨Z3430,(R Z6752 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z1038,Z4760,(R (R Z7506 u85 85) u101 101),Z1038⟩,⟨Z2180,Z5269,Z2180,Z2180⟩,⟨Z2836,Z5852,Z2836,Z2836⟩,⟨Z3665,(R Z6869 u101 101),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),Z3876,(R (R Z7022 u70 70) u101 101),(R u1 Z404 1)⟩,⟨(R (R u91 Z1392 91) u92 92),Z4905,(R Z7718 u101 101),(R (R u91 Z1392 91) u92 92)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5409,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u121 Z3045 121),(R Z6284 u77 77),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z621 u5 5),(R u69 Z4224 69),(R Z7185 u77 77),(R Z621 u5 5)⟩,⟨(R u1 Z1672 1),Z5027,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,Z5726,Z2500,Z2500⟩,⟨Z3260,Z6597,Z3260,Z3260⟩⟩,⟨⟨(R Z912 u81 81),(R u69 Z4628 69),(R (R Z7377 u77 77) u101 101),(R Z912 u81 81)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5160,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2684,Z5797,Z2684,Z2684⟩,⟨Z3489,(R Z6772 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z1090,Z4783,(R Z7556 u101 101),Z1090⟩,⟨Z2211,Z5287,Z2211,Z2211⟩,⟨(R (R Z2877 u87 87) u103 103),Z5871,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3727,(R Z6893 u70 70),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R (R Z6899 u70 70) u116 116),(R u1 Z6 1)⟩,⟨Z1113,Z4791,(R Z7571 u85 85),Z1113⟩,⟨Z2220,Z5295,Z2220,Z2220⟩,⟨Z2897,(R Z5930 u101 101),Z2897,Z2897⟩⟩,⟨⟨Z456,Z3881,(R Z7028 u70 70),Z456⟩,⟨(R u28 Z1409 28),Z4914,(R Z7725 u116 116),(R u28 Z1409 28)⟩,⟨(R u62 Z2356 62),Z5416,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u121 Z3056 121),Z6308,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z653,(R u69 Z4244 69),(R Z7200 u116 116),Z653⟩,⟨Z1717,Z5034,Z1717,Z1717⟩,⟨Z2505,Z5732,Z2505,Z2505⟩,⟨(R u126 Z3293 126),Z6644,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z938 u27 27),(R u69 Z4644 69),(R (R Z7385 u77 77) u101 101),(R Z938 u27 27)⟩,⟨(R u7 Z1986 7),Z5168,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z5802,Z2719,Z2719⟩,⟨Z3501,(R Z6778 u77 77),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R (R (R Z6930 u70 70) u77 77) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z4853,(R Z7620 u101 101),(R u7 Z1149 7)⟩,⟨Z2243,Z5330,Z2243,Z2243⟩,⟨(R Z2929 u116 116),Z6016,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z518 u27 27),(R u69 Z4016 69),(R (R Z7062 u77 77) u101 101),(R Z518 u27 27)⟩,⟨Z1471,Z4936,Z7793,Z1471⟩,⟨(R u126 Z2393 126),Z5549,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6424,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4377,(R Z7270 u116 116),(R u7 Z707 7)⟩,⟨Z1791,Z5050,Z1791,Z1791⟩,⟨Z2585,Z5750,Z2585,Z2585⟩,⟨Z3351,Z6708,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z979 28),(R u69 Z4712 69),(R Z7438 u101 101),(R u28 Z979 28)⟩,⟨(R Z2056 u36 36),Z5194,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2772,Z5819,Z2772,Z2772⟩,⟨Z3555,Z6807,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3821,(R (R Z6957 u70 70) u116 116),Z267⟩,⟨(R Z1256 u27 27),Z4873,(R Z7659 u85 85),(R Z1256 u27 27)⟩,⟨Z2272,Z5372,Z2272,Z2272⟩,⟨(R u121 Z2953 121),(R Z6092 u70 70),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z562 28),(R u69 Z4092 69),Z7081,(R u28 Z562 28)⟩,⟨(R u62 Z1520 62),Z4972,(R (R Z7835 u101 101) u116 116),(R u62 Z1520 62)⟩,⟨Z2427,Z5573,Z2427,Z2427⟩,⟨(R u126 Z3198 126),(R (R Z6471 u85 85) u101 101),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z780,(R u69 Z4520 69),(R (R Z7301 u77 77) u101 101),Z780⟩,⟨(R (R u100 Z1868 100) u116 116),Z5072,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2623,Z5767,Z2623,Z2623⟩,⟨Z3388,(R Z6732 u77 77),Z3388,Z3388⟩⟩,⟨⟨(R Z1017 u92 92),Z4746,(R Z7481 u116 116),(R Z1017 u92 92)⟩,⟨Z2151,Z5232,Z2151,Z2151⟩,⟨(R u126 Z2812 126),Z5836,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3619,(R Z6837 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3859,(R Z6988 u70 70),(R u7 Z338 7)⟩,⟨(R Z1340 u92 92),Z4892,(R (R Z7683 u85 85) u116 116),(R Z1340 u92 92)⟩,⟨Z2291,Z5390,Z2291,Z2291⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6240 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R u69 Z4168 69),Z7147,(R Z595 u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5013,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2477 u64 64),Z5710,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3231,(R Z6528 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z877,(R u69 Z4584 69),(R (R (R Z7337 u77 77) u85 85) u101 101),Z877⟩,⟨Z1931,Z5139,Z1931,Z1931⟩,⟨(R Z2664 u116 116),Z5783,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3447,Z6759,Z3447,Z3447⟩⟩,⟨⟨(R Z1049 u5 5),Z4765,Z7518,(R Z1049 u5 5)⟩,⟨Z2188,Z5274,Z2188,Z2188⟩,⟨Z2847,Z5857,Z2847,Z2847⟩,⟨Z3690,Z6878,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z6912 u70 70),(R u1 Z16 1)⟩,⟨(R (R Z1125 u70 70) u85 85),Z4797,Z7581,(R (R Z1125 u70 70) u85 85)⟩,⟨Z2226,Z5300,Z2226,Z2226⟩,⟨(R Z2904 u64 64),(R Z5968 u77 77),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z478,Z3885,(R Z7037 u77 77),Z478⟩,⟨(R u32 (R u28 Z1413 28) 32),Z4921,(R Z7732 u116 116),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u62 Z2364 62),Z5536,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6332,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z661,Z4269,(R (R Z7232 u85 85) u101 101),Z661⟩,⟨(R Z1735 u36 36),Z5038,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2512 57),Z5736,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3315 u96 96),(R Z6660 u101 101),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R Z943 u27 27),(R u69 Z4660 69),(R (R Z7393 u77 77) u116 116),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),Z5178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2731,Z5806,Z2731,Z2731⟩,⟨Z3517,Z6786,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3787,(R (R Z6934 u70 70) u85 85),Z141⟩,⟨Z1195,Z4861,(R Z7628 u116 116),Z1195⟩,⟨Z2249,Z5335,Z2249,Z2249⟩,⟨(R u57 Z2939 57),(R (R Z6040 u70 70) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,(R u69 Z4032 69),(R Z7067 u77 77),Z546⟩,⟨(R (R Z1498 u77 77) u85 85),Z4943,Z7814,(R (R Z1498 u77 77) u85 85)⟩,⟨Z2402,Z5556,Z2402,Z2402⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6428 u101 101),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4389,(R Z7280 u101 101),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),Z5055,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2607 u116 116),Z5754,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3357,(R (R Z6715 u70 70) u77 77),Z3357,Z3357⟩⟩,⟨⟨Z983,(R u69 Z4728 69),(R Z7455 u101 101),Z983⟩,⟨(R u100 Z2073 100),Z5203,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 Z2781 62),Z5824,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3570,(R Z6816 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3826,(R (R Z6969 u70 70) u116 116),(R Z271 u5 5)⟩,⟨Z1288,Z4877,(R (R Z7667 u85 85) u101 101),Z1288⟩,⟨(R u100 Z2276 100),Z5376,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2957 121),(R Z6172 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z566 28),(R u69 Z4108 69),Z7096,(R u28 Z566 28)⟩,⟨(R u126 Z1544 126),Z4976,(R (R Z7842 u101 101) u116 116),(R u126 Z1544 126)⟩,⟨Z2439,Z5577,Z2439,Z2439⟩,⟨(R u126 Z3203 126),(R Z6484 u85 85),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R u69 Z4536 69),(R Z7306 u77 77),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1879,Z5079,Z1879,Z1879⟩,⟨Z2638,Z5771,Z2638,Z2638⟩,⟨Z3415,Z6737,Z3415,Z3415⟩⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z4750,Z7490,(R (R Z1021 u92 92) u116 116)⟩,⟨Z2162,Z5261,Z2162,Z2162⟩,⟨(R u126 Z2818 126),Z5842,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3644,(R Z6850 u101 101),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3863,(R Z7005 u70 70),(R u7 Z342 7)⟩,⟨(R u91 Z1384 91),Z4897,Z7701,(R u91 Z1384 91)⟩,⟨Z2313,Z5395,Z2313,Z2313⟩,⟨Z3018,(R Z6260 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z602,(R u69 Z4184 69),(R (R Z7161 u101 101) u116 116),Z602⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5017,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2485,Z5714,Z2485,Z2485⟩,⟨(R Z3235 u64 64),(R Z6577 u101 101),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z887,(R u69 Z4600 69),(R (R Z7351 u77 77) u116 116),Z887⟩,⟨Z1945,Z5150,Z1945,Z1945⟩,⟨Z2670,Z5787,Z2670,Z2670⟩,⟨Z3456,Z6763,Z3456,Z3456⟩⟩,⟨⟨Z1079,Z4770,Z7532,Z1079⟩,⟨Z2198,Z5278,Z2198,Z2198⟩,⟨Z2853,Z5862,Z2853,Z2853⟩,⟨Z3708,(R (R Z6885 u70 70) u77 77),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R (R Z6918 u70 70) u77 77),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z4817,Z7587,(R u7 Z1135 7)⟩,⟨Z2233,Z5304,Z2233,Z2233⟩,⟨Z2913,Z5988,Z2913,Z2913⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z3966 69),Z7049,(R (R Z487 u66 66) u73 73)⟩,⟨Z1450,Z4928,(R Z7782 u101 101),Z1450⟩,⟨(R u126 Z2377 126),Z5541,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u28 Z3091 28),Z6348,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z678,(R u69 Z4284 69),Z7244,Z678⟩,⟨Z1755,Z5042,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z5740,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3321,(R Z6672 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z971,(R u69 Z4680 69),Z7412,Z971⟩,⟨Z2030,Z5183,Z2030,Z2030⟩,⟨Z2741,Z5810,Z2741,Z2741⟩,⟨Z3524,Z6793,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,(R (R Z6940 u70 70) u101 101),(R Z165 u36 36)⟩,⟨Z1221,Z4865,(R Z7636 u85 85),Z1221⟩,⟨Z2258,Z5363,Z2258,Z2258⟩,⟨(R u57 Z2943 57),(R Z6048 u70 70),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 Z552 28),(R u69 Z4048 69),Z7071,(R u28 Z552 28)⟩,⟨(R u62 Z1507 62),Z4948,(R Z7825 u116 116),(R u62 Z1507 62)⟩,⟨Z2407,Z5562,Z2407,Z2407⟩,⟨(R u62 Z3182 62),Z6448,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z723 7),(R u69 Z4400 69),(R Z7288 u116 116),(R u7 Z723 7)⟩,⟨(R u100 Z1853 100),Z5062,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2612 u116 116),Z5758,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3375,(R (R Z6719 u70 70) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z987 28),Z4735,Z7461,(R u28 Z987 28)⟩,⟨(R u57 Z2089 57),Z5207,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2789 62),Z5828,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3593,(R Z6822 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3830,(R (R Z6975 u70 70) u85 85),(R u7 Z306 7)⟩,⟨(R u28 Z1302 28),Z4884,(R (R Z7673 u85 85) u101 101),(R u28 Z1302 28)⟩,⟨Z2281,Z5381,Z2281,Z2281⟩,⟨(R u121 Z2961 121),Z6192,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z577,(R u69 Z4124 69),(R Z7113 u85 85),Z577⟩,⟨Z1553,Z5004,(R Z7851 u116 116),Z1553⟩,⟨(R (R Z2452 u79 79) u103 103),Z5581,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u126 Z3207 126),Z6508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z817 1),(R u69 Z4552 69),(R (R Z7314 u77 77) u101 101),(R u1 Z817 1)⟩,⟨(R Z1894 u5 5),Z5084,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2655,Z5775,Z2655,Z2655⟩,⟨Z3425,(R Z6746 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z1028,Z4757,(R Z7501 u85 85),Z1028⟩,⟨Z2171,Z5266,Z2171,Z2171⟩,⟨Z2827,Z5848,Z2827,Z2827⟩,⟨Z3651,(R Z6863 u101 101),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),Z3873,(R (R Z7016 u70 70) u101 101),(R u1 Z392 1)⟩,⟨(R (R u91 Z1389 91) u92 92),Z4902,(R Z7712 u101 101),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2322,Z5401,Z2322,Z2322⟩,⟨(R u57 Z3029 57),(R (R Z6272 u77 77) u101 101),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,(R u69 Z4212 69),(R Z7172 u116 116),Z615⟩,⟨(R (R u32 Z1630 32) u64 64),Z5022,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2495,Z5719,Z2495,Z2495⟩,⟨Z3257,Z6588,Z3257,Z3257⟩⟩,⟨⟨Z905,(R u69 Z4616 69),(R Z7367 u77 77),Z905⟩,⟨(R Z1971 u101 101),Z5156,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2677,Z5791,Z2677,Z2677⟩,⟨Z3471,(R (R Z6767 u77 77) u85 85),Z3471,Z3471⟩⟩,⟨⟨Z1086,Z4778,(R Z7553 u101 101),Z1086⟩,⟨Z2207,Z5283,Z2207,Z2207⟩,⟨(R (R Z2874 u87 87) u103 103),Z5868,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3718,(R (R Z6889 u70 70) u85 85),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3775,(R (R Z6923 u70 70) u77 77),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z4825,Z7613,(R u7 Z1143 7)⟩,⟨Z2239,Z5309,Z2239,Z2239⟩,⟨(R Z2925 u116 116),(R Z6006 u101 101),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z493,(R u69 Z3988 69),(R Z7055 u77 77),Z493⟩,⟨Z1461,Z4932,(R Z7786 u101 101),Z1461⟩,⟨(R u126 Z2386 126),Z5545,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3120 u92 92),Z6368,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R u69 Z4300 69),Z7262,(R (R Z700 u70 70) u77 77)⟩,⟨(R Z1787 u36 36),Z5046,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,Z5744,Z2560,Z2560⟩,⟨Z3326,Z6688,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z975 28),(R u69 Z4696 69),(R Z7425 u85 85),(R u28 Z975 28)⟩,⟨(R Z2052 u36 36),Z5188,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2766 u101 101),Z5815,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3534,(R Z6800 u101 101),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z262,Z3806,(R Z6950 u70 70),Z262⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z4869,(R (R Z7641 u85 85) u116 116),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R Z2267 u36 36),Z5368,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u57 Z2948 57),(R Z6076 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z556 28),(R u69 Z4068 69),Z7077,(R u28 Z556 28)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z4968,Z7831,(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2415,Z5566,Z2415,Z2415⟩,⟨(R u62 Z3193 62),(R Z6464 u85 85),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z771,(R u69 Z4412 69),(R (R Z7295 u77 77) u85 85),Z771⟩,⟨(R u100 Z1862 100),Z5068,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2619,Z5762,Z2619,Z2619⟩,⟨Z3382,(R Z6727 u70 70),Z3382,Z3382⟩⟩,⟨⟨Z997,Z4742,(R Z7474 u101 101),Z997⟩,⟨(R u121 Z2121 121),Z5228,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2803 126),Z5832,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3610,(R Z6828 u85 85),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3840,(R (R (R Z6980 u70 70) u85 85) u116 116),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1336 u92 92),Z4888,(R (R Z7677 u85 85) u101 101),(R Z1336 u92 92)⟩,⟨(R u100 Z2285 100),Z5386,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6220,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z585,(R u69 Z4152 69),(R Z7139 u101 101),Z585⟩,⟨Z1568,Z5008,Z1568,Z1568⟩,⟨Z2461,Z5585,Z2461,Z2461⟩,⟨Z3211,Z6516,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z828 1),(R u69 Z4568 69),(R (R Z7326 u77 77) u101 101),(R u1 Z828 1)⟩,⟨Z1925,Z5107,Z1925,Z1925⟩,⟨(R Z2660 u116 116),Z5779,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3441,Z6753,Z3441,Z3441⟩⟩,⟨⟨(R Z1044 u5 5),Z4761,(R Z7508 u85 85),(R Z1044 u5 5)⟩,⟨Z2183,Z5270,Z2183,Z2183⟩,⟨Z2837,Z5853,Z2837,Z2837⟩,⟨Z3668,(R Z6870 u101 101),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3877,(R (R Z7023 u70 70) u101 101),(R u1 Z405 1)⟩,⟨(R u91 Z1393 91),Z4907,(R Z7719 u101 101),(R u91 Z1393 91)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5411,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u121 Z3046 121),(R (R Z6288 u77 77) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z623 u5 5),(R u69 Z4228 69),(R (R Z7186 u77 77) u116 116),(R Z623 u5 5)⟩,⟨(R u1 Z1674 1),Z5029,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2501,Z5727,Z2501,Z2501⟩,⟨Z3261,Z6600,Z3261,Z3261⟩⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R u69 Z4632 69),(R (R Z7381 u77 77) u116 116),(R (R Z913 u66 66) u81 81)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5161,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2689 u36 36),Z5798,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3491,(R (R Z6773 u77 77) u101 101),Z3491,Z3491⟩⟩,⟨⟨Z1098,Z4785,(R Z7564 u116 116),Z1098⟩,⟨Z2212,Z5289,Z2212,Z2212⟩,⟨Z2878,Z5872,Z2878,Z2878⟩,⟨Z3729,(R Z6894 u70 70),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z6900 u70 70),(R u1 Z7 1)⟩,⟨Z1115,Z4794,(R (R Z7572 u85 85) u101 101),Z1115⟩,⟨Z2222,Z5296,Z2222,Z2222⟩,⟨(R Z2899 u64 64),Z5942,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z459,Z3882,(R (R Z7029 u70 70) u116 116),Z459⟩,⟨(R u28 Z1410 28),Z4915,Z7727,(R u28 Z1410 28)⟩,⟨(R u62 Z2358 62),Z5417,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6316,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z654,(R u69 Z4248 69),(R Z7209 u101 101),Z654⟩,⟨Z1720,Z5035,Z1720,Z1720⟩,⟨Z2506,Z5733,Z2506,Z2506⟩,⟨(R u126 Z3301 126),Z6652,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z940,(R u69 Z4648 69),(R (R (R Z7386 u77 77) u101 101) u116 116),Z940⟩,⟨(R u7 Z1987 7),Z5170,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2722,Z5803,Z2722,Z2722⟩,⟨Z3503,Z6779,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R (R Z6931 u70 70) u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z4857,(R (R Z7621 u101 101) u116 116),Z1182⟩,⟨Z2245,Z5332,Z2245,Z2245⟩,⟨(R Z2930 u116 116),Z6020,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z519 u27 27),(R u69 Z4020 69),(R Z7063 u77 77),(R Z519 u27 27)⟩,⟨Z1472,Z4938,(R Z7805 u101 101),Z1472⟩,⟨(R u126 Z2394 126),Z5550,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6425 u101 101),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R u69 Z4380 69),(R Z7276 u116 116),(R u7 Z710 7)⟩,⟨(R u100 Z1799 100),Z5052,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2586,Z5751,Z2586,Z2586⟩,⟨Z3352,(R Z6712 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z980,(R u69 Z4716 69),Z7440,Z980⟩,⟨(R u100 Z2067 100),Z5197,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z2774 62),Z5821,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3559,(R Z6812 u101 101),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3823,(R Z6960 u70 70),(R Z268 u5 5)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4874,(R Z7660 u85 85),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u100 Z2273 100),Z5373,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2954 121),(R (R Z6095 u70 70) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z563 28),(R u69 Z4096 69),Z7084,(R u28 Z563 28)⟩,⟨(R u126 Z1533 126),Z4973,(R Z7836 u101 101),(R u126 Z1533 126)⟩,⟨Z2428,Z5574,Z2428,Z2428⟩,⟨(R u126 Z3199 126),(R (R Z6472 u85 85) u101 101),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z797,(R u69 Z4524 69),(R Z7303 u77 77),Z797⟩,⟨(R (R u100 Z1869 100) u116 116),Z5074,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2632,Z5768,Z2632,Z2632⟩,⟨Z3390,Z6733,Z3390,Z3390⟩⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z4747,Z7483,(R (R Z1018 u92 92) u116 116)⟩,⟨Z2157,Z5233,Z2157,Z2157⟩,⟨(R u126 Z2813 126),Z5837,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3620,Z6838,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3860,(R (R Z6990 u70 70) u116 116),(R u7 Z339 7)⟩,⟨(R u91 Z1378 91),Z4893,(R Z7684 u85 85),(R u91 Z1378 91)⟩,⟨Z2295,Z5392,Z2295,Z2295⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6244 u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R u69 Z4172 69),(R Z7156 u116 116),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5014,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2478 u64 64),Z5711,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3232 u64 64),Z6532,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z879,(R u69 Z4588 69),(R (R Z7340 u77 77) u85 85),Z879⟩,⟨Z1933,Z5142,Z1933,Z1933⟩,⟨Z2665,Z5784,Z2665,Z2665⟩,⟨Z3451,Z6760,Z3451,Z3451⟩⟩,⟨⟨Z1076,Z4766,Z7519,Z1076⟩,⟨Z2189,Z5275,Z2189,Z2189⟩,⟨Z2849,Z5858,Z2849,Z2849⟩,⟨Z3691,(R Z6879 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z6913 u70 70),(R u1 Z17 1)⟩,⟨(R (R Z1126 u70 70) u85 85),Z4798,(R Z7582 u101 101),(R (R Z1126 u70 70) u85 85)⟩,⟨Z2228,Z5301,Z2228,Z2228⟩,⟨Z2907,Z5972,Z2907,Z2907⟩⟩,⟨⟨Z479,(R u69 Z3910 69),Z7038,Z479⟩,⟨(R u28 Z1414 28),Z4923,(R Z7770 u101 101),(R u28 Z1414 28)⟩,⟨(R u62 Z2365 62),Z5538,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3071,Z6336,Z3071,Z3071⟩⟩,⟨⟨Z663,(R u69 Z4272 69),(R Z7234 u85 85),Z663⟩,⟨(R u100 Z1749 100),Z5039,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z5737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3318,(R Z6661 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u91 Z952 91),(R u69 Z4664 69),(R Z7396 u77 77),(R u91 Z952 91)⟩,⟨(R u7 Z1995 7),Z5180,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z5807,Z2735,Z2735⟩,⟨Z3519,(R Z6787 u101 101),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3789,(R Z6935 u70 70),Z162⟩,⟨(R u32 Z1197 32),Z4862,Z7631,(R u32 Z1197 32)⟩,⟨Z2252,Z5336,Z2252,Z2252⟩,⟨(R u57 Z2940 57),(R Z6041 u70 70),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z549 28),(R u69 Z4036 69),Z7068,(R u28 Z549 28)⟩,⟨(R (R Z1499 u77 77) u85 85),Z4944,(R Z7817 u116 116),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2403,Z5557,Z2403,Z2403⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6432,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R u69 Z4392 69),(R (R Z7281 u101 101) u116 116),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),Z5056,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2608 u116 116),Z5755,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3359,(R Z6716 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z984 28),(R u69 Z4732 69),Z7457,(R u28 Z984 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5204,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 Z2783 62),Z5825,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3585,Z6817,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3827,(R Z6970 u70 70),(R Z272 u5 5)⟩,⟨(R u28 Z1290 28),Z4880,(R Z7668 u85 85),(R u28 Z1290 28)⟩,⟨(R u100 Z2277 100),Z5377,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z2958 121),Z6176,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z573,(R u69 Z4112 69),(R Z7101 u101 101),Z573⟩,⟨(R u126 Z1545 126),Z4977,(R Z7844 u116 116),(R u126 Z1545 126)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5578,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u126 Z3204 126),(R (R Z6488 u85 85) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R u69 Z4540 69),(R (R Z7308 u77 77) u85 85),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1885,Z5080,Z1885,Z1885⟩,⟨Z2639,Z5772,Z2639,Z2639⟩,⟨Z3418,Z6739,Z3418,Z3418⟩⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z4751,(R Z7495 u101 101),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2163,Z5262,Z2163,Z2163⟩,⟨Z2821,Z5843,Z2821,Z2821⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3864,(R (R Z7007 u70 70) u116 116),(R u7 Z343 7)⟩,⟨(R u91 Z1385 91),Z4899,Z7702,(R u91 Z1385 91)⟩,⟨Z2316,Z5396,Z2316,Z2316⟩,⟨(R u57 Z3019 57),(R Z6268 u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z603,(R u69 Z4188 69),(R Z7165 u116 116),Z603⟩,⟨(R u32 Z1614 32),Z5018,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2487,Z5715,Z2487,Z2487⟩,⟨Z3245,(R Z6578 u101 101),Z3245,Z3245⟩⟩,⟨⟨Z888,(R u69 Z4604 69),(R Z7352 u77 77),Z888⟩,⟨Z1948,Z5151,Z1948,Z1948⟩,⟨Z2671,Z5788,Z2671,Z2671⟩,⟨Z3458,(R Z6764 u77 77),Z3458,Z3458⟩⟩,⟨⟨Z1081,Z4774,(R Z7533 u101 101),Z1081⟩,⟨Z2200,Z5279,Z2200,Z2200⟩,⟨Z2856,Z5864,Z2856,Z2856⟩,⟨Z3710,(R Z6886 u70 70),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3761,(R (R Z6919 u70 70) u77 77),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z4818,(R Z7599 u101 101),(R u7 Z1137 7)⟩,⟨Z2236,Z5305,Z2236,Z2236⟩,⟨Z2914,Z5996,Z2914,Z2914⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z3976 69),(R Z7051 u116 116),(R (R Z488 u66 66) u73 73)⟩,⟨Z1452,Z4929,(R Z7783 u101 101),Z1452⟩,⟨(R u126 Z2380 126),Z5542,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3092 u64 64),(R Z6356 u85 85),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z690,(R u69 Z4288 69),(R Z7246 u116 116),Z690⟩,⟨(R (R Z1763 u66 66) u97 97),Z5043,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u121 Z2538 121),Z5741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3322,Z6677,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z972 28),(R u69 Z4684 69),Z7415,(R u28 Z972 28)⟩,⟨Z2032,Z5184,Z2032,Z2032⟩,⟨Z2743,Z5811,Z2743,Z2743⟩,⟨Z3527,(R Z6794 u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3801,(R Z6942 u70 70),(R Z166 u36 36)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z4866,(R (R Z7637 u85 85) u101 101),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2261,Z5364,Z2261,Z2261⟩,⟨(R u57 Z2945 57),(R (R Z6056 u70 70) u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R u69 Z4052 69),Z7073,Z553⟩,⟨(R u62 Z1509 62),Z4949,Z7826,(R u62 Z1509 62)⟩,⟨Z2412,Z5563,Z2412,Z2412⟩,⟨(R u62 Z3183 62),(R Z6449 u85 85),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z725 7),(R u69 Z4404 69),(R Z7292 u116 116),(R u7 Z725 7)⟩,⟨(R u100 Z1855 100),Z5064,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2613,Z5759,Z2613,Z2613⟩,⟨Z3376,(R Z6720 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u28 Z988 28),Z4737,(R Z7466 u116 116),(R u28 Z988 28)⟩,⟨(R u57 Z2095 57),Z5224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2790 62),Z5829,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3594,(R (R Z6823 u85 85) u101 101),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3833,(R (R (R Z6976 u70 70) u85 85) u101 101),(R u7 Z314 7)⟩,⟨Z1313,Z4885,(R (R Z7674 u85 85) u101 101),Z1313⟩,⟨(R u100 Z2282 100),Z5382,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z579,(R u69 Z4128 69),(R Z7115 u85 85),Z579⟩,⟨(R u32 Z1555 32),Z5005,(R Z7852 u116 116),(R u32 Z1555 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5582,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u126 Z3208 126),(R Z6509 u101 101),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z819 1),(R u69 Z4556 69),(R Z7317 u77 77),(R u1 Z819 1)⟩,⟨(R Z1895 u5 5),Z5085,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2657,Z5776,Z2657,Z2657⟩,⟨Z3427,(R Z6748 u77 77),Z3427,Z3427⟩⟩,⟨⟨Z1030,Z4758,(R Z7503 u85 85),Z1030⟩,⟨Z2175,Z5267,Z2175,Z2175⟩,⟨Z2830,Z5849,Z2830,Z2830⟩,⟨Z3661,Z6866,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z395 1),Z3874,(R (R Z7020 u70 70) u116 116),(R u1 Z395 1)⟩,⟨(R (R u91 Z1390 91) u92 92),Z4903,(R Z7716 u116 116),(R (R u91 Z1390 91) u92 92)⟩,⟨(R Z2342 u101 101),Z5402,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u57 Z3030 57),(R Z6276 u77 77),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z618,(R u69 Z4216 69),(R Z7179 u77 77),Z618⟩,⟨(R u1 Z1663 1),Z5024,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z5723,Z2498,Z2498⟩,⟨Z3258,Z6592,Z3258,Z3258⟩⟩,⟨⟨Z908,(R u69 Z4620 69),(R Z7369 u77 77),Z908⟩,⟨(R (R Z1972 u70 70) u101 101),Z5158,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2679,Z5794,Z2679,Z2679⟩,⟨Z3472,(R Z6770 u77 77),Z3472,Z3472⟩⟩,⟨⟨Z1087,Z4781,(R Z7554 u101 101),Z1087⟩,⟨Z2209,Z5284,Z2209,Z2209⟩,⟨(R (R Z2875 u87 87) u103 103),Z5869,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3719,(R Z6890 u70 70),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3776,(R (R Z6925 u70 70) u77 77),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z4849,Z7617,(R u7 Z1145 7)⟩,⟨Z2240,Z5310,Z2240,Z2240⟩,⟨(R Z2926 u116 116),(R Z6007 u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z514 u27 27),(R u69 Z3996 69),(R (R Z7056 u77 77) u85 85),(R Z514 u27 27)⟩,⟨Z1464,Z4933,Z7787,Z1464⟩,⟨(R u126 Z2388 126),Z5546,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6404 u85 85),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R u69 Z4304 69),(R Z7263 u116 116),(R (R Z702 u70 70) u77 77)⟩,⟨(R Z1788 u36 36),Z5047,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2576,Z5745,Z2576,Z2576⟩,⟨Z3328,(R Z6695 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z976,(R u69 Z4700 69),(R (R Z7428 u85 85) u101 101),Z976⟩,⟨(R Z2053 u36 36),Z5190,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2769 u85 85) u101 101),Z5816,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3545,Z6802,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z263,Z3808,(R (R Z6953 u70 70) u101 101),Z263⟩,⟨(R (R Z1234 u72 72) u96 96),Z4870,(R Z7642 u85 85),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2269,Z5369,Z2269,Z2269⟩,⟨(R u121 Z2950 121),(R (R Z6078 u70 70) u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z557,(R u69 Z4080 69),Z7078,Z557⟩,⟨(R u62 (R u32 Z1516 32) 62),Z4969,(R Z7832 u116 116),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2423,Z5569,Z2423,Z2423⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6468 u85 85),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u32 Z772 32),(R u69 Z4416 69),(R Z7296 u77 77),(R u32 Z772 32)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5069,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2620,Z5763,Z2620,Z2620⟩,⟨Z3384,(R Z6728 u70 70),Z3384,Z3384⟩⟩,⟨⟨Z999,Z4743,(R Z7475 u101 101),Z999⟩,⟨(R (R Z2131 u73 73) u97 97),Z5229,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u126 Z2806 126),Z5833,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3613,(R Z6833 u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3841,(R (R Z6981 u70 70) u85 85),(R u7 Z335 7)⟩,⟨(R Z1337 u92 92),Z4889,(R (R Z7680 u85 85) u116 116),(R Z1337 u92 92)⟩,⟨(R u100 Z2286 100),Z5387,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6224,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z587,(R u69 Z4156 69),Z7141,Z587⟩,⟨Z1569,Z5009,Z1569,Z1569⟩,⟨Z2463,Z5586,Z2463,Z2463⟩,⟨Z3228,Z6520,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z830 1),(R u69 Z4572 69),(R Z7331 u77 77),(R u1 Z830 1)⟩,⟨Z1926,Z5113,Z1926,Z1926⟩,⟨(R Z2661 u116 116),Z5780,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3443,Z6756,Z3443,Z3443⟩⟩,⟨⟨(R Z1046 u5 5),Z4762,(R (R Z7510 u85 85) u116 116),(R Z1046 u5 5)⟩,⟨Z2185,Z5271,Z2185,Z2185⟩,⟨Z2838,Z5854,Z2838,Z2838⟩,⟨Z3675,(R Z6871 u101 101),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z440,Z3878,(R (R Z7024 u70 70) u101 101),Z440⟩,⟨(R u32 (R u28 Z1405 28) 32),Z4910,(R Z7720 u101 101),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2348,Z5413,Z2348,Z2348⟩,⟨(R u121 Z3047 121),(R Z6292 u77 77),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z624 u5 5),(R u69 Z4232 69),(R Z7196 u101 101),(R Z624 u5 5)⟩,⟨(R u1 Z1677 1),Z5030,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2502,Z5729,Z2502,Z2502⟩,⟨Z3263,(R Z6632 u101 101),Z3263,Z3263⟩⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z4633,(R Z7382 u77 77),(R (R Z914 u66 66) u81 81)⟩,⟨(R Z1976 u70 70),Z5163,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2690 u36 36),Z5799,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3495,(R Z6775 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z1100,Z4788,Z7565,Z1100⟩,⟨Z2214,Z5290,Z2214,Z2214⟩,⟨Z2884,(R Z5906 u85 85),Z2884,Z2884⟩,⟨Z3733,(R (R Z6895 u70 70) u101 101),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40896 ok40896)
