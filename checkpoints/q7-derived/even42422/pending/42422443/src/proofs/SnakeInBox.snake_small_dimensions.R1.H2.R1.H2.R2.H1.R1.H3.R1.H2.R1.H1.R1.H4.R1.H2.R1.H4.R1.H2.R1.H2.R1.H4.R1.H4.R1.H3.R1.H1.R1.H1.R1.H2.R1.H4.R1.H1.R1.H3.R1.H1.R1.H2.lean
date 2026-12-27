import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 8781641045777941495816) (lf 57349)) (node (lf 55528894341157) (lf 1134993976845107230) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1144013271063314484) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 7822284277342989189172) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1122313) (lf 3506485) (lf 9445399576558056931342) (lf 1122313)) (node (lf 499757) (lf 1144021519413788718) (lf 499757) (lf 499757)) (node (lf 13490495625) (lf 7379454319987958022172) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 1135043453861691504) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3178861) (lf 122056126218266) (lf 10134659219)) (node (lf 33538930286613) (lf 963880280748900424) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 6346436652957855711262) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 846758097833058324) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008792731) (lf 878307490654584856) (lf 8781532987974186729532) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 126453166243942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 1116985074618597416) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 1071965574978715718) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204359) (lf 3227913) (lf 9445399575458545303564) (lf 1204359)) (node (lf 99517413499013) (lf 963877533915988008) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 1008923973939626070) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407143526599) (lf 9371954901322555981888) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 92919001391241) (lf 3408193) (lf 7305757407988951777294) (lf 92919001391241)) (node (lf 59927477723149) (lf 98965375549492) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 774704905331245084) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 806234502379896840) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657363) (lf 3539315) (lf 108862657576996) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1008922874092453972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 6420241649148895789096) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 16577232932) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 8707863110767084290118) (lf 33537050976269)) (node (lf 35738221912093) (lf 1144050657881211000) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 8412553061706957799468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872510601273245884) (lf 5460875831733246869512) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 6936714439023520940044) (lf 2483134469)) (node (lf 11342766215) (lf 810742500255236140) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910645915652) (lf 702645112269930520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121016393) (lf 1026930673720262728) (lf 8121016393) (lf 8121016393))) (node (node (lf 147337511141389) (lf 3162443) (lf 107762072190996) (lf 147337511141389)) (node (lf 131403384938639) (lf 1026922978950807610) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 864776897878818844) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1112470481216372748) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080579607) (lf 3408255) (lf 129755526299716) (lf 2080579607)) (node (lf 2023575) (lf 1026938372113596502) (lf 2023575) (lf 2023575)) (node (lf 6376104027) (lf 7084360464600666636328) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 15839158380) (lf 17249018041) (lf 17249018041))) (node (node (lf 990895282651873428) (lf 954848892238331932) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103916399665325) (lf 1116978479159509020) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585337444088922204) (lf 8265096202707324796972) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023841401) (lf 9445426594857286320136) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3309861) (lf 9445624755439914237964) (lf 1105927)) (node (lf 828755251310133384) (lf 1135014320024813612) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035937878814244998) (lf 954846691403137048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196226605524254760) (lf 1026943867859796064) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 9961593105864873598982) (lf 3277149) (lf 8707745989688981749780) (lf 9961593105864873598982)) (node (lf 7583834153) (lf 963877535526600768) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785989) (lf 8412724189696705167388) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 1153019920293822476) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 125353990381668) (lf 140753327095916) (lf 10268893333)) (node (lf 16711622837) (lf 1117015862219309152) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 9150485872852442087464) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 1112519962461585468) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 810734803673841694) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401697964) (lf 1134999474738790440) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 1135001672419770412) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 7231970428395444469768) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 78074720927756) (lf 286727)) (node (lf 88255274414894044026257412) (lf 774711504212951080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1135009370343440442) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 1144013269855240244) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9740205143286557491204) (lf 3424567) (lf 90169483231246) (lf 9740205143286557491204)) (node (lf 3020201997) (lf 878307492533633076) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 8412471988117571960860) (lf 745551) (lf 745551)) (node (lf 13429788193594314407980) (lf 2023475) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3309933) (lf 6936714446720102334490) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1035937874786959432) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430036119) (lf 7822194193255813709854) (lf 14430036119) (lf 14430036119)) (node (lf 8389566549) (lf 1112497969544347668) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 954870333587488792) (lf 8707755023276515573828) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 1135033559263707238) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 9372062974519473537064) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 1112518865097424988) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3195149) (lf 8117261023746805940236) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1026927928699289640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 125353990160484) (lf 581699) (lf 581699)) (node (lf 1108016365720846534) (lf 1135012667536048192) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 8191246159524894654478) (lf 6198790635083801870468)) (node (lf 130304812884109) (lf 1135006071473012788) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 7379481341585722294300) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 882803942382665736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657349) (lf 3449251) (lf 130852890460196) (lf 86321931657349)) (node (lf 1564857) (lf 1035944471856726100) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 8264916056523206393896) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 13154312260) (lf 991351) (lf 991351))) (node (node (lf 86322065875085) (lf 756690508633669660) (lf 8781713149551467921500) (lf 86322065875085)) (node (lf 68723570810925) (lf 864774701003046936) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 8265006130714777223212) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634616894) (lf 81372987424776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 8707601870102859120652) (lf 4630814725)) (node (lf 11745419399) (lf 878307491996762156) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 9150341748868272947224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584129097) (lf 9150620998433449492552) (lf 7584129097) (lf 7584129097))) (node (node (lf 6346382602072256233604) (lf 3293515) (lf 129752305074196) (lf 6346382602072256233604)) (node (lf 130853629116558) (lf 107214866874426) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995625029) (lf 8486403079600620503068) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657969263) (lf 9396215820) (lf 8657969263) (lf 8657969263))) (node (node (lf 10671562903) (lf 83572548526104) (lf 122059079008326) (lf 10671562903)) (node (lf 3825639465) (lf 117657073221718) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 9297996775047603634216) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 17180917811) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 1026906486276390940) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 900806796556959774) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 9371900847131911159852) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808625) (lf 108860778528776) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 9445723834631716569100) (lf 4764803079)) (node (lf 101166412513416) (lf 878307492130979886) (lf 101166412513416) (lf 101166412513416)) (node (lf 4899528773) (lf 6198817663272125448220) (lf 4899528773) (lf 4899528773)) (node (lf 909419) (lf 1135030259722092640) (lf 909419) (lf 909419))) (node (node (lf 96217938911367) (lf 3211615) (lf 8781541973183208931348) (lf 96217938911367)) (node (lf 1369155863667130408) (lf 1026927930309902400) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14832803989) (lf 9371954881531346681884) (lf 14832803989) (lf 14832803989)) (node (lf 2056439) (lf 12013649934) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 136352529252472) (lf 8117414159328276348964) (lf 12416393365)) (node (lf 12416524441) (lf 1144037459983581280) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 9298113868637915480104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 990899682174271556) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1335331) (lf 954849991749959710) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 900814493138354220) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 810743597954924590) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 8117450172732132589576) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 6051198665889813790732) (lf 548899)) (node (lf 99517413499043) (lf 878304193193394216) (lf 99517413499043) (lf 99517413499043)) (node (lf 8657575997) (lf 1116998270368809024) (lf 8657575997) (lf 8657575997)) (node (lf 1062975421309026468) (lf 9298185936127558189114) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9740205152083657170948) (lf 3440955) (lf 120955809267726) (lf 9740205152083657170948)) (node (lf 7315234829) (lf 954870335466537012) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 9297915703657241051164) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 666607515064238088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46730922074131) (lf 3244399) (lf 7305793443383040573466) (lf 46730922074131)) (node (lf 101716973625493) (lf 1117002668079775816) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 9150359766565317345310) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 10335182874) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 1026927927625547800) (lf 8707854102468317904964) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 136352529055856) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 783720900679024684) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 76974940848136) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597603) (lf 3326221) (lf 103363488743436) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1116985075893731368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 138548129792112) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 9372081002112122585152) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 9445804900524521013262) (lf 7379454317793767399558)) (node (lf 129754989961356) (lf 864793392365174842) (lf 129754989961356) (lf 129754989961356)) (node (lf 15034024080) (lf 7084360458003596869660) (lf 15034024080) (lf 15034024080)) (node (lf 110621361578709332567638062) (lf 990890333439754248) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136348821) (lf 3375485) (lf 120958896275516) (lf 117110136348821)) (node (lf 1564851) (lf 1117009265149542484) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 9297933724652820332584) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 13288529990) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 810733704162213916) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919687724) (lf 774704907478728732) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699579551) (lf 9371810775139363586092) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 8117233999950018412552) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13221568645) (lf 3277083) (lf 7305793435686459179020) (lf 13221568645)) (node (lf 1384489) (lf 1026915282369413164) (lf 1384489) (lf 1384489)) (node (lf 47833655336967) (lf 9371729699350954491928) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778593321) (lf 1144024264971518024) (lf 6778593321) (lf 6778593321))) (node (node (lf 774704907278172292) (lf 3424597) (lf 7305649324896429572116) (lf 774704907278172292)) (node (lf 4362461229) (lf 1135014320964337722) (lf 4362461229) (lf 4362461229)) (node (lf 64327672045589) (lf 9371846795140289593372) (lf 64327672045589) (lf 64327672045589)) (node (lf 925805) (lf 882803942651101196) (lf 925805) (lf 925805))) (node (node (lf 14429708439) (lf 107213659177000) (lf 122060555403356) (lf 14429708439)) (node (lf 4362543129) (lf 1135024766928781398) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 864783494948585512) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 891811143516471332) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421577519247) (lf 1116978478823964700) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 1116979578671136798) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821471) (lf 8412724198492798189612) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743041) (lf 130851011411976) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 9445804899425009385484) (lf 11208302727)) (node (lf 7181131821) (lf 1026916381881040942) (lf 7181131821) (lf 7181131821)) (node (lf 1477220814650114056) (lf 8264852999531353325596) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16846266603) (lf 9372081019704308629600) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3375457) (lf 8781641052375011262484) (lf 783713206178758790)) (node (lf 483379) (lf 1116998270033264704) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 1035913683719208988) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 990890333842407438) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 878287699444989976) (lf 8781532974780047196196) (lf 32437673631771)) (node (lf 4094124059) (lf 125353654616164) (lf 4094124059) (lf 4094124059)) (node (lf 123709890978005) (lf 9150593959243499175976) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419772) (lf 1062957276212330564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11208532131) (lf 1008893187278503966) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1026915282704957484) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520101) (lf 900815590502498350) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358969537) (lf 9445615746041636225032) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8117234002149041668108) (lf 1204357)) (node (lf 95119098552453) (lf 900827139132686376) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 1144024266179592264) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 9371846814931498893376) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3277117) (lf 140747018862606) (lf 110511187370119)) (node (lf 4094009357) (lf 1026919680415924276) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 7084324429206577840156) (lf 1925339) (lf 1925339)) (node (lf 138554371817644) (lf 806229004821676040) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46732801187861) (lf 3482023) (lf 8191345245313766752282) (lf 46732801187861)) (node (lf 134702322458773) (lf 1144024265844047944) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 864777997390446622) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 882803943590625306) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069845) (lf 107212585173016) (lf 9445795923012080205892) (lf 51129237069845)) (node (lf 68723570860061) (lf 139651063988336) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 7896017206044386557996) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131196) (lf 8117197971152999383048) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 122055186694156) (lf 1409359877)) (node (lf 6912548903) (lf 1144006673658003496) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 1144052853481914492) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6913040425) (lf 9371900862525073948744) (lf 6913040425) (lf 6913040425))) (node (node (lf 1269899) (lf 3227975) (lf 7231817312605183361044) (lf 1269899)) (node (lf 909359) (lf 954870335869190202) (lf 909359) (lf 909359)) (node (lf 5839167571) (lf 7896044218846057807900) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 1071955126732570632) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 140750105870396) (lf 7822230218758660702340)) (node (lf 1564823) (lf 1144030862913814612) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 8412499016312405999656) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 16577691740) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 864776899690758172) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 954848892573876252) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144037465621446814) (lf 9150485875051465343020) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099733975230) (lf 84671522357256) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 8781532961585907662860) (lf 11074183301)) (node (lf 2751766537) (lf 107213927350316) (lf 2751766537) (lf 2751766537)) (node (lf 127008023060679) (lf 864774698855563288) (lf 127008023060679) (lf 127008023060679)) (node (lf 8120770601) (lf 8412724220483030745172) (lf 8120770601) (lf 8120770601))) (node (node (lf 1215997190170861574) (lf 3408215) (lf 7231970434992514236436) (lf 1215997190170861574)) (node (lf 7583834159) (lf 900827140743299136) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509764628) (lf 8265105201110486532124) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958547) (lf 1112510063635562508) (lf 958547) (lf 958547))) (node (node (lf 1261038683667218452) (lf 107215269789760) (lf 129757271130206) (lf 1261038683667218452)) (node (lf 8120639513) (lf 1026943873429831776) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 7822320299542938452008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 1112496872717058108) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218043535) (lf 1144000076588236828) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 864783497096069160) (lf 139100905971885) (lf 139100905971885)) (node (lf 2105569) (lf 9371954890327439704108) (lf 2105569) (lf 2105569)) (node (lf 70926889590849) (lf 8117306057544056471560) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 7305577264003856629774) (lf 13355835527)) (node (lf 1342130966965370924) (lf 1116988374428614702) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646791) (lf 6346436651858344083484) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 1135032458745348196) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 3309923) (lf 103364428267546) (lf 9731940489)) (node (lf 1532083) (lf 1144019867797536832) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1144000075715706908) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 9932529684) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426501156891) (lf 774702708119928856) (lf 8781650068370359042084) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 1135032459752079460) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 1026913081534218280) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792886373586534460) (lf 990900781685899334) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 86870747643934) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 1144008873016803372) (lf 12953575611) (lf 12953575611)) (node (lf 7852564549) (lf 9371954891426951331886) (lf 7852564549) (lf 7852564549)) (node (lf 141304224555201) (lf 8781541966586139164680) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 9445732839631948070920) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1135014319085289502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 864793392700719162) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 9298023803242437673012) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 22541666164743) (lf 3522869) (lf 84671925010446) (lf 22541666164743)) (node (lf 368653) (lf 837768491234181172) (lf 368653) (lf 368653)) (node (lf 13490495625) (lf 7822176177757792567324) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 1144050653250650224) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 3195245) (lf 129752707727386) (lf 10403094675)) (node (lf 33538661720085) (lf 1008916277022687304) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134423) (lf 6420223629252828135454) (lf 14430134423) (lf 14430134423)) (node (lf 8121131093) (lf 882803943187972116) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194837147) (lf 900803497686532120) (lf 9445615774628938547260) (lf 120407194837147)) (node (lf 1126004372998078618) (lf 126456924340326) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 1134999473396514856) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 1153030368271532102) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335431) (lf 3293449) (lf 84671790792716) (lf 1335431)) (node (lf 125906229502117) (lf 1008898684836642856) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 1144031962760986710) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407143526567) (lf 1026926275673751616) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 110511187435657) (lf 3440961) (lf 8117450176030667472910) (lf 110511187435657)) (node (lf 103915460010125) (lf 107214464221236) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9150359765465805717532) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 846751500763291656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190675) (lf 3252619) (lf 120957285662756) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1008922877850550356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 6862963506918730334248) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 12616958003) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 1143997877564981272) (lf 9445804931310846591046) (lf 51129237020685)) (node (lf 68723839311917) (lf 1144052853146370172) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195735) (lf 837764096207568940) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 78074452492296) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 7231862344203410636812) (lf 4630618117)) (node (lf 15503532199) (lf 878300894926897196) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404162) (lf 7084306412609045069848) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121016361) (lf 9150611991234194735176) (lf 8121016361) (lf 8121016361))) (node (node (lf 1206988891270258692) (lf 3195211) (lf 108861583835156) (lf 1206988891270258692)) (node (lf 131404458745999) (lf 1026927929907249210) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 7822320292945868685340) (lf 14698569875) (lf 14698569875)) (node (lf 7584211053) (lf 1112473779751305228) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838675991) (lf 3441023) (lf 130855037943876) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 1026938375871692886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 810740299420041256) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 16577822828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651873420) (lf 954870333855924252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021045) (lf 1134992877669023772) (lf 139100906021045) (lf 139100906021045)) (node (lf 193522637217886) (lf 8412670155297269645356) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023841393) (lf 90169080578056) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 8191345237617185357836) (lf 1006706695)) (node (lf 101166412513444) (lf 1144008872681259052) (lf 101166412513444) (lf 101166412513444)) (node (lf 8486466154191170060422) (lf 1116976278525575192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 9298185957018279116896) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 3293533) (lf 8781532965983954173972) (lf 87420906365063)) (node (lf 1369129474180087848) (lf 1008911878976176192) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121510330785941) (lf 1008892085954936860) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007267) (lf 1153057303689166860) (lf 2007267) (lf 2007267))) (node (node (lf 10268893321) (lf 125357412974692) (lf 140753461313646) (lf 10268893321)) (node (lf 12953526441) (lf 1117015865977405536) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 9371846801737359360040) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889607277) (lf 891820490371940420) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 999903581552459918) (lf 878300893987373086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401697948) (lf 1144006673993547816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 1144008871808729132) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 7305757404690416893960) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 9445372553860781031436) (lf 548871)) (node (lf 88255274414894044227608580) (lf 878296496611885096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 900825488254632000) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 864793390553235514) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9740205152082650513412) (lf 3522871) (lf 103363622961166) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 900818890849321012) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 8486258964412544385052) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 135802302988339) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7305649328194964455450) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1035937878545055816) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 7895981169550786134046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 990890334245060628) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 963853892469833752) (lf 8781541999571487998020) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 9372080988917983051816) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 1062971569863491678) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8191048000041778364428) (lf 1597579)) (node (lf 8412526040113757855906) (lf 1035935127954047016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 811075) (lf 1117018061578109028) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 1144019866925006912) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 9445624756539425865742) (lf 7379382255801213173892)) (node (lf 103365704188044) (lf 1135014320561684532) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731087) (lf 783712104586002460) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 1112496869227397128) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 99516339658901) (lf 3506553) (lf 140748495257636) (lf 99516339658901)) (node (lf 1515687) (lf 1035944475614822484) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 8412490009113151242280) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 16577495108) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186389) (lf 878294296783290396) (lf 8781713150650979549278) (lf 103914386186389)) (node (lf 68723570810909) (lf 1134990678645768216) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 864785693971841068) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 6051198663690790535176) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 7231970430594467725324) (lf 9463472261)) (node (lf 15503581351) (lf 900827139401121836) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 9297915701458217795608) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584129065) (lf 9371981927318366765128) (lf 7584129065) (lf 7584129065))) (node (node (lf 702640716170477700) (lf 3342667) (lf 130851816718356) (lf 702640716170477700)) (node (lf 130854635823246) (lf 1116994971498381370) (lf 130854635823246) (lf 130854635823246)) (node (lf 51132995624981) (lf 900805694897848348) (lf 51132995624981) (lf 51132995624981)) (node (lf 925807) (lf 16577036300) (lf 925807) (lf 925807))) (node (node (lf 10671546515) (lf 107212585435160) (lf 129755660517446) (lf 10671546515)) (node (lf 3825639449) (lf 117660831318102) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 7379562412976084877352) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 17181335680) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882915343) (lf 1026927927893983260) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 963857191340261406) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 8265105209906579554348) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 120955406614536) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3260715) (lf 8707863078881247084556) (lf 4764852231)) (node (lf 101166412497032) (lf 954858787842981934) (lf 101166412497032) (lf 101166412497032)) (node (lf 40136939708425) (lf 6862900449926877265948) (lf 40136939708425) (lf 40136939708425)) (node (lf 876643) (lf 1144037459111051360) (lf 876643) (lf 876643))) (node (node (lf 711647915559436422) (lf 3277151) (lf 9445624759837960749076) (lf 711647915559436422)) (node (lf 1369155863667114024) (lf 1035935129564659776) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16443416773) (lf 1026906484464451612) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 16577052686) (lf 2023651) (lf 2023651))) (node (node (lf 12416393353) (lf 138551552508028) (lf 8117450188125295378468) (lf 12416393353)) (node (lf 16711622825) (lf 1144037463741677664) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 963862686750916648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492541) (lf 1112510067393658948) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 303139) (lf 954870333990141982) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 954857688666898476) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 7379562416274619760686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 8191237149027105013768) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 6936642381429482881036) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 864783496760524840) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806492703664705601592) (lf 1135012668878323776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099004218327990436) (lf 900825486107148352) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 84122371432583) (lf 3522875) (lf 122055320911886) (lf 84122371432583)) (node (lf 4094009381) (lf 963869285632622644) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188972610) (lf 9371702679952213475356) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 806225706286743560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 3285391) (lf 8781532969282489057306) (lf 29139004497941)) (node (lf 103915996881045) (lf 1117002671837872200) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150809) (lf 9371720695450234617886) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 12013748250) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 1035911486507892760) (lf 8781641078763290329156) (lf 1286173)) (node (lf 68723570860085) (lf 138547794247792) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 9297942734051098345516) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 6051162634893771505672) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 107761535320076) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 1116999921246863400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 139647641436272) (lf 1859779) (lf 1859779)) (node (lf 7584145509) (lf 8486457146985404858440) (lf 7584145509) (lf 7584145509))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 84672327663636) (lf 7379454317793767399556)) (node (lf 1062952877763625100) (lf 878307492936286266) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1638544) (lf 7379508363183486566428) (lf 1638544) (lf 1638544)) (node (lf 110621361578709332299202606) (lf 1112510063367127048) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 122058407919676) (lf 6641530511650192507012)) (node (lf 1466535) (lf 1117009268907638868) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 9371720700947792756776) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 16577511494) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 878300893853155356) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 783712106733486108) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1144037465621479638) (lf 7896107278036934131756) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 8191020976244990836744) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000375941) (lf 3293467) (lf 8117450174931155845132) (lf 10000375941)) (node (lf 2751782921) (lf 1026927928967725100) (lf 2751782921) (lf 2751782921)) (node (lf 98530627489893313900199942) (lf 7084360455804573614104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 9298276015816687157320) (lf 8121098313) (lf 8121098313))) (node (node (lf 1171471) (lf 3490133) (lf 8117306064141126238228) (lf 1171471)) (node (lf 7583686701) (lf 1144016569262653498) (lf 7583686701) (lf 7583686701)) (node (lf 12544308438262509879364) (lf 8412670146501176623132) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657969261) (lf 1112496869495832588) (lf 8657969261) (lf 8657969261))) (node (node (lf 7895918115861830975622) (lf 107213927612460) (lf 129757136912476) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 1144031962425442390) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 9150449844055423057960) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 999897534573559844) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 1134993977180651550) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843421) (lf 1008900882047959084) (lf 1843421) (lf 1843421)) (node (lf 70927023611969) (lf 140746616209416) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 5682263785514463297550) (lf 13355786375)) (node (lf 7181033507) (lf 1035935128356700206) (lf 7181033507) (lf 7181033507)) (node (lf 13490512069) (lf 8412426952121298173980) (lf 13490512069) (lf 13490512069)) (node (lf 16040943843) (lf 1035953266137808996) (lf 16040943843) (lf 16040943843))) (node (node (lf 79724190736521) (lf 3490145) (lf 9445723839029763080212) (lf 79724190736521)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 9150620974244193681436) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 999897533097164814) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 711652313336627224) (lf 8117459195324550135844) (lf 50029859676187)) (node (lf 4228341787) (lf 125357412712548) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218715) (lf 9298167911833444024360) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 1071964475467087940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235063971) (lf 1008913529518686238) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 94567664582700) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 9371846805035894243374) (lf 7852630117) (lf 7852630117)) (node (lf 141304358772929) (lf 8117459179931387346952) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 8191020978444014092300) (lf 1335429)) (node (lf 125905692598437) (lf 954855489308098600) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 1008922874427998292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913024071) (lf 1008911877164236864) (lf 6913024071) (lf 6913024071))) (node (node (lf 84122371432581) (lf 3309885) (lf 7305649321597894688782) (lf 84122371432581)) (node (lf 7315365933) (lf 1026927929504596020) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 7379472334386467536924) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598572) (lf 9127223304) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 8707854079378573721626) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 1144024264971190339) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868617) (lf 900806794409476126) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 1062947928685772826) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 1116976279800709144) (lf 8191345269503022563398) (lf 33537051025421)) (node (lf 35738221977645) (lf 1135043454868357240) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 9297969755648862617644) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8707493781512778776584) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 129751768203276) (lf 2483101701)) (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 6346382606463792283672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121098343) (lf 9371909869724328706120) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155085) (lf 3293511) (lf 8117261028144852451348) (lf 1155085)) (node (lf 4228243471) (lf 963872584167505978) (lf 4228243471) (lf 4228243471)) (node (lf 14698586323) (lf 837755300114546716) (lf 14698586323) (lf 14698586323)) (node (lf 131407344877742) (lf 1153019920025387016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 108864805060676) (lf 7822230220957683957892)) (node (lf 2023615) (lf 1144030866671910996) (lf 2023615) (lf 2023615)) (node (lf 1117015867253129368) (lf 8486285992607378423848) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 14899634270) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 1008892088102420508) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915530088606) (lf 9298059827641410191404) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881518900173848766) (lf 7231817306008113594376) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 9445615748240659480588) (lf 13221666949)) (node (lf 335881) (lf 1116987274916986924) (lf 335881) (lf 335881)) (node (lf 127007083520135) (lf 9298023787849274884120) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605658701864) (lf 1026937270790029396) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1216014782356905990) (lf 3539287) (lf 8117414150532183326740) (lf 1216014782356905990)) (node (lf 4362444841) (lf 954868683447631936) (lf 4362444841) (lf 4362444841)) (node (lf 14832804051) (lf 8412679153700431380508) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 999897532962947084) (lf 1007699) (lf 1007699))) (node (node (lf 10330428896601853558792) (lf 116561319952468) (lf 130856782774366) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 1035951072684589152) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 8412616109902717845544) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 891816085010481203) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592719) (lf 1144021518205829148) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 1026913083681701928) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 9150611975841031946284) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525345) (lf 8191093033839028895752) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 8117234003248553295886) (lf 13355901063)) (node (lf 1342130966965354530) (lf 1135002772938129454) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490512009) (lf 6420223628153316507676) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 1117019159479058534) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 79724123619464) (lf 3359079) (lf 107762474844186) (lf 79724123619464)) (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 9298275991627431346204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 12013699092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426366930962) (lf 810731505138958360) (lf 9445795905419894161444) (lf 10404369013426366930962)) (node (lf 855787295844221082) (lf 1135032463510175844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766813) (lf 9150611973642008690728) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768237) (lf 1112510067527876678) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528357437477) (lf 107212987826206) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 837768496401563700) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 9150620984139798331438) (lf 6778560549) (lf 6778560549)) (node (lf 141303956119745) (lf 9445624753240890982408) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 286725) (lf 1157563659344150720) (lf 8781713103371979554824) (lf 286725)) (node (lf 88255274414894044227608610) (lf 1144001176099864606) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 1008908580776837178) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 9371846808334429126708) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 40134926082057) (lf 3359031) (lf 7305604285601620901902) (lf 40134926082057)) (node (lf 892973) (lf 878304193998700596) (lf 892973) (lf 892973)) (node (lf 1646729) (lf 7895963154052764991516) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314408036) (lf 1144052852273938544) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3244397) (lf 130852219371546) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1026930675532202056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 7084306415907579953182) (lf 14967038151) (lf 14967038151)) (node (lf 8121131061) (lf 1112496870032703508) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194820755) (lf 900827138058944536) (lf 8117459212916736180292) (lf 120407194820755)) (node (lf 1548349) (lf 1117019160754192486) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 1144006672785473576) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719085) (lf 1112511168515915868) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3326217) (lf 6936669403027247153164) (lf 1597575)) (node (lf 125905692565637) (lf 1008913530189774888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 1135030261064368224) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1035933474928508992) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 110512261177481) (lf 3522881) (lf 8781532962685419290638) (lf 110512261177481)) (node (lf 130304812884133) (lf 1116991672963498036) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 9297933718055750565916) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574767) (lf 846775145363636232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 3408249) (lf 122056797306916) (lf 99516339626131)) (node (lf 93696104730989123072213014) (lf 1026937272601968724) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 7084324435803647606824) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 13153894451) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569877) (lf 1144021517937393688) (lf 8707863122861712195676) (lf 51131384569877)) (node (lf 68723839311901) (lf 1144052856904466556) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862875) (lf 9150422824656682041388) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726687) (lf 8781289765007005958152) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 7305649320498383061004) (lf 2483200005)) (node (lf 11745419427) (lf 878304193461829676) (lf 11745419427) (lf 11745419427)) (node (lf 954873085387358340) (lf 8264898033328603856920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912811049) (lf 9371972920119112007752) (lf 6912811049) (lf 6912811049))) (node (node (lf 95117487743109) (lf 3244363) (lf 120956211920916) (lf 95117487743109)) (node (lf 104465350049934) (lf 1035935129162006586) (lf 104465350049934) (lf 104465350049934)) (node (lf 8043744303020015894674) (lf 8265042150715703230492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202605) (lf 9395658764) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838725143) (lf 94567328669740) (lf 140750642741316) (lf 5838725143)) (node (lf 1515577) (lf 1035945571368353878) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 7084387486198430908456) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 15973376110) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414155484147122316) (lf 1008892087766876188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399599773) (lf 1144000076923781148) (lf 103916399599773) (lf 103916399599773)) (node (lf 193522637217884) (lf 9150539918246993887276) (lf 193522637217884) (lf 193522637217884)) (node (lf 70927023841377) (lf 103363220307976) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 8707854071681992327180) (lf 1543577607)) (node (lf 92919873962120) (lf 1144021519279570988) (lf 92919873962120) (lf 92919873962120)) (node (lf 1035945575395639430) (lf 1134990677303492632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1035951067114553440) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 3342685) (lf 8117459186528457113620) (lf 96216999387271)) (node (lf 1369155862459154472) (lf 1008913531800387648) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14832804037) (lf 9150593952646429409308) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 806225706689396750) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 126456924602470) (lf 7231970443788607258660) (lf 101715094446217)) (node (lf 12953526425) (lf 1135030260728823904) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 8265096200508301541416) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607261) (lf 1112497972765573188) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 999903581552427150) (lf 864777999202385950) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298010295745849426076) (lf 837764098355052588) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772475619) (lf 9298276000423524368428) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 8117414143935113560072) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 5682263784414951669772) (lf 286739)) (node (lf 95119098552483) (lf 810740301231980584) (lf 95119098552483) (lf 95119098552483)) (node (lf 9371810785588751483038) (lf 1008911879311720512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260036) (lf 9298023806540972556346) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 107761669537806) (lf 79791760605869319544422404)) (node (lf 4094009357) (lf 900827139937992756) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 756690506821730332) (lf 745539) (lf 745539)) (node (lf 13429788193594314358828) (lf 806221308240166920) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1220629) (lf 3162479) (lf 7231970438291049119770) (lf 1220629)) (node (lf 103916265447589) (lf 109960491827272) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 8264916051025648255006) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 1112510064172433428) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 1008889888743620632) (lf 9445624786226239815748) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 1144040762276560998) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 7084333445201925619756) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 5460866824533992112136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3260685) (lf 8781343810401557757964) (lf 1335443)) (node (lf 8412490009117514285188) (lf 92368305782824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1135032460087623780) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 9298276011418640646208) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 8781641049076476379150) (lf 7379454313395251101828)) (node (lf 129754989961380) (lf 1144013270727770164) (lf 129754989961380) (lf 129754989961380)) (node (lf 15101141137) (lf 9150368772665060474908) (lf 15101141137) (lf 15101141137)) (node (lf 110621361578709332567834670) (lf 891811141637423112) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516071190661) (lf 3187075) (lf 107764756545596) (lf 99516071190661)) (node (lf 1515671) (lf 116557561593940) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 774711502401011752) (lf 16711950537) (lf 16711950537)) (node (lf 974951) (lf 13288128563) (lf 974951) (lf 974951))) (node (node (lf 121506572230805) (lf 774704907143184412) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 1143997877900525592) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 9150449846254446313516) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 7231790284410349322248) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 7305757406889440149516) (lf 10000343173)) (node (lf 15503515783) (lf 954870334929666092) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 9150368770466037219352) (lf 1630279) (lf 1630279)) (node (lf 8121000009) (lf 1117002666804641864) (lf 8121000009) (lf 8121000009))) (node (node (lf 774698310208405636) (lf 3375445) (lf 140747421515796) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 1116999922454822970) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 9150485866255372320796) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657969263) (lf 846775145632071692) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429642899) (lf 85771571781660) (lf 130855172161606) (lf 14429642899)) (node (lf 8120639541) (lf 1117010364661170262) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 7896071247040891846696) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 17181892736) (lf 17114833147) (lf 17114833147))) (node (node (lf 52231030431759) (lf 85771236016156) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 1008893187614048286) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843423) (lf 8412679162496524402732) (lf 1843423) (lf 1843423)) (node (lf 70927023808577) (lf 122054918258696) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 8781650055176219508748) (lf 9597689991)) (node (lf 3959808045) (lf 954870335063883822) (lf 3959808045) (lf 3959808045)) (node (lf 4899528713) (lf 7084261378811794538524) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 9298276029010826690656) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 3318163) (lf 8191345242015231868948) (lf 783705509597364358)) (node (lf 1466419) (lf 105562445316160) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 9150611967044938924060) (lf 14295802005) (lf 14295802005)) (node (lf 2023603) (lf 882803942785318926) (lf 2023603) (lf 2023603))) (node (node (lf 828746454143238280) (lf 139651064135806) (lf 8191237164420267802660) (lf 828746454143238280)) (node (lf 16711622809) (lf 1035953267949748324) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 8486511172588747358248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889361469) (lf 999906881429028932) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6644080675) (lf 963857191004717086) (lf 6644080675) (lf 6644080675)) (node (lf 8523358271) (lf 963864887921655852) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8265006131814288850990) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 8707745983091911983112) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7231790286609372577804) (lf 1106053)) (node (lf 125906229436579) (lf 878307491728326696) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744829) (lf 1144019868133081152) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074083391570215076) (lf 9150485886046581620800) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 92918464454791) (lf 3178813) (lf 129751902421006) (lf 92918464454791)) (node (lf 3020201997) (lf 1008905281906409524) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 6641602571436743295004) (lf 1794243) (lf 1794243)) (node (lf 138554371817700) (lf 666607519627640840) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46731190542357) (lf 3309935) (lf 8707755000186771390490) (lf 46731190542357)) (node (lf 134702859460773) (lf 1135017066589290568) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255881) (lf 7084333437505344225310) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 16577151002) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 1035935126880305176) (lf 8781650085962545086532) (lf 15944730714125)) (node (lf 33539064438813) (lf 138551552344176) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 6862999537914772619308) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 7231754255613330292744) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3211535) (lf 108861046964236) (lf 1089541)) (node (lf 1368103) (lf 1134999474403246120) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1135043455203901560) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 954873079682203720) (lf 8121016421) (lf 8121016421))) (node (node (lf 1155211) (lf 3162439) (lf 6051225691885624573972) (lf 1155211)) (node (lf 1433647) (lf 900822189384204346) (lf 1433647) (lf 1433647)) (node (lf 1835152) (lf 7084387479601361141788) (lf 1835152) (lf 1835152)) (node (lf 140203773485231) (lf 999897532694511624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 129754989428796) (lf 7822122132367603810436)) (node (lf 1466519) (lf 1135023663659057236) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 7379481348182792060968) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 14764703795) (lf 2023655) (lf 2023655))) (node (node (lf 103914386137229) (lf 837755301926486044) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714816837451367415836) (lf 864776900026302492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1008928926708973726) (lf 8412616112101741101100) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106334) (lf 8707529810309797806088) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3326235) (lf 8191237151226128269324) (lf 11074117765)) (node (lf 2751766537) (lf 1035935128222482476) (lf 2751766537) (lf 2751766537)) (node (lf 98531217785703672605851654) (lf 7379508360984463310872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098281) (lf 9372062992111659581512) (lf 8121098281) (lf 8121098281))) (node (node (lf 25840603750407) (lf 3539285) (lf 8707601874500905631764) (lf 25840603750407)) (node (lf 4362461225) (lf 1144021520219095098) (lf 4362461225) (lf 4362461225)) (node (lf 12544308438262509879316) (lf 954848890426392604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1056881) (lf 891811141905858572) (lf 1056881) (lf 1056881))) (node (node (lf 1253401) (lf 107214464483380) (lf 130856648556636) (lf 1253401)) (node (lf 3825541145) (lf 1144031966183538774) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 9298023796645367906344) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 1153019921904435236) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218076303) (lf 1134992877333479452) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 1144001176435408926) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 9150593961442522431532) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590897) (lf 6936714436824497684488) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 81373390077966) (lf 10134610055)) (node (lf 1342104577880981538) (lf 95666840666158) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490512069) (lf 9150296715071022415900) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 9150621013826612281444) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956877) (lf 3514795) (lf 9445804903823055896596) (lf 9731956877)) (node (lf 417811) (lf 1135012668542779456) (lf 417811) (lf 417811)) (node (lf 134705007206549) (lf 1116978477548830748) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 1062947927880466446) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845128286226) (lf 756688309610414104) (lf 8781541981979301953572) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 1117018061242564708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 9371954888128416448552) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 1112519962998456388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1017911383462019235) (lf 1026907585788018718) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 1116987275252531244) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8486511175887282241582) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 8191246156226359771144) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 8707529812508821061644) (lf 1597573)) (node (lf 125906229469349) (lf 954870334661230632) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1135023663994601556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 9150593972437638709312) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325701) (lf 3350935) (lf 8117306060842591354894) (lf 92919001325701)) (node (lf 7315234829) (lf 1035926879670681652) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 7822194192156302082076) (lf 1925259) (lf 1925259)) (node (lf 138554371768492) (lf 12013600776) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 103365099356196) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 1144024269602144328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 9371846796239801221150) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 11006271524) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 1116999920173121560) (lf 8707854103567829532742) (lf 51129237069837)) (node (lf 35738221977629) (lf 1135043458626453624) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 7084387488397454164012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 8781280757807751200776) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 130851279847436) (lf 4630585349)) (node (lf 11342766243) (lf 783720897659125804) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 7084252369413516525592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 9371954905720602493000) (lf 7584145481) (lf 7584145481))) (node (node (lf 147336437276676) (lf 3342663) (lf 90169885884436) (lf 147336437276676)) (node (lf 7449468943) (lf 1008908580441292858) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 9150422815860589019164) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663150) (lf 1153057303420731400) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 120959433146436) (lf 7822230220957885309060)) (node (lf 1368215) (lf 1008923973604081750) (lf 1368215) (lf 1368215)) (node (lf 1117015867118911640) (lf 783718701655769128) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018101) (lf 16577708126) (lf 17249018101) (lf 17249018101))) (node (node (lf 846763051944411276) (lf 900805696709787676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557187741) (lf 1026906486611935260) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 9371846803936382615596) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8117261021547782684680) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 8707754992490189996044) (lf 13221798021)) (node (lf 92919941079177) (lf 1116999921515298860) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 9371810764144247308312) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282160192310947151912) (lf 9298185950421209350228) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1216014783430647814) (lf 3178845) (lf 7305793440084505690132) (lf 1216014783430647814)) (node (lf 7583670313) (lf 954870336271843392) (lf 7583670313) (lf 7583670313)) (node (lf 14295916741) (lf 9150548916650155622428) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 1062947927746248716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261038683667218440) (lf 123154967126112) (lf 140752387571806) (lf 1261038683667218440)) (node (lf 12416622761) (lf 123154631360608) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 8486403086197690269736) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 1112510066856788028) (lf 16846119099) (lf 16846119099))) (node (node (lf 855771350710796430) (lf 756691608145297438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905906333) (lf 92368641327144) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181475939) (lf 9298185928430976794668) (lf 7181475939) (lf 7181475939)) (node (lf 70926889525313) (lf 8707601867903835865096) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 8191020979543525720078) (lf 13356032135)) (node (lf 1417261) (lf 1135014320159031342) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 6862945485923151052828) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 1135033558256975974) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3228009) (lf 108861986488346) (lf 1204243)) (node (lf 1466515) (lf 954873081494143048) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 9372062967922403770396) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 9933086740) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501148690) (lf 878300893584719896) (lf 8117450201319434911804) (lf 10404369013426501148690)) (node (lf 1126004373065261234) (lf 1144039659006836836) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 1035920280788975656) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768189) (lf 999907980940656710) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 29139809902597) (lf 1116979578335592478) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575583) (lf 864790094165835828) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 7084387492795500675124) (lf 59930162274341) (lf 59930162274341)) (node (lf 1157564759124410592) (lf 8191345235418162102280) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 9445795890026731372552) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1144021518340046878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 1116994971833925690) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 954862084565925940) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9740061028098481635332) (lf 3408183) (lf 8117261024846317568014) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 864790093830291508) (lf 4094009381) (lf 4094009381)) (node (lf 647235) (lf 8264898035527627112476) (lf 647235) (lf 647235)) (node (lf 13429734148749317144620) (lf 9372081032898448162936) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161207443) (lf 3260781) (lf 140747824168986) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1026930679290298440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038103) (lf 756691606333358110) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 891811142442729492) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073901723) (lf 954846693215076376) (lf 8191246189211708604484) (lf 120409073901723)) (node (lf 35738222026805) (lf 1117019164512288870) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 9298275998224501112872) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 1062970470351863900) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3178765) (lf 7231817308207136849932) (lf 1204363)) (node (lf 125906229436549) (lf 1026913083346157608) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 1144037460319125600) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 1116998268758130752) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110512261243017) (lf 3547567) (lf 9445615749340171108366) (lf 110512261243017)) (node (lf 130303739076749) (lf 1116999922052169780) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 7084333436405832597532) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 1112492471180820488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283283) (lf 3424633) (lf 129753378816036) (lf 117110136283283)) (node (lf 1515699) (lf 1026937276360065108) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 7822194198753371848744) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 13154803780) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569869) (lf 711654512359882780) (lf 8781650099156684619868) (lf 51131384569869)) (node (lf 33538661785629) (lf 756688309945958424) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195679) (lf 9297996777246626889772) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747966) (lf 5682263782215928414216) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 8117306059743079727116) (lf 4630683653)) (node (lf 15503515811) (lf 864785695783780396) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 756688307798474776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098341) (lf 1035937872975020104) (lf 8121098341) (lf 8121098341))) (node (node (lf 95118293082253) (lf 3260747) (lf 122055723565076) (lf 95118293082253)) (node (lf 130854635823270) (lf 102263910432826) (lf 130854635823270) (lf 130854635823270)) (node (lf 1744981) (lf 8412616103305648078876) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 12013633548) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893331) (lf 136348770959427) (lf 120959567364166) (lf 10268893331)) (node (lf 4362543157) (lf 1035945575126450262) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 837761897184313384) (lf 14967087323) (lf 14967087323)) (node (lf 8389615723) (lf 16577839214) (lf 8389615723) (lf 8389615723))) (node (node (lf 990895282651824268) (lf 1008913529384468508) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100906021037) (lf 783713206245113886) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 9298113870836938735660) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841345) (lf 107761266884616) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 8781641047976964751372) (lf 2617319431)) (node (lf 828755251310133384) (lf 878304193596047406) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 1143997876692451352) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 1117015860944175200) (lf 893035) (lf 893035))) (node (node (lf 96217938927759) (lf 3162463) (lf 8707754996888236507156) (lf 96217938927759)) (node (lf 1369155863667130412) (lf 1026926277485690944) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16443482325) (lf 9298167905236374257692) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 9529876494) (lf 2007219) (lf 2007219))) (node (node (lf 10268876937) (lf 13087408240) (lf 7305757420083579682852) (lf 10268876937)) (node (lf 16711688377) (lf 1135030264486920288) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 954855487496159272) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 990899676335603763) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140077751713934) (lf 900806796221415454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 864785696119324716) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 9372062976718496792620) (lf 15504007331) (lf 15504007331)) (node (lf 70926084087873) (lf 7305793433487435923464) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 81373255860236) (lf 548883)) (node (lf 99517145063587) (lf 878300894658461736) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 105562780860480) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 9371846811632964010042) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9740205152083657170950) (lf 3391803) (lf 108861181181966) (lf 9740205152083657170950)) (node (lf 7315365933) (lf 954862086377865268) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 9150341751067296202780) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 806222407751811080) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 29138736029715) (lf 3211631) (lf 8117414153830718210074) (lf 29138736029715)) (node (lf 103916265447573) (lf 109964249923656) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150857) (lf 774706004842872862) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 1112519959777230868) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 1026904287253135384) (lf 8191345268403510935620) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 136348770959472) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 8264925065921484406828) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 5682227753418909384712) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3293453) (lf 90169349013516) (lf 1597587)) (node (lf 8412526037914533249156) (lf 107213658914856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 136349106503792) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 9372062987713613070400) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 8781650056275731136526) (lf 7379454317793297612932)) (node (lf 129753983254668) (lf 1144021519816441908) (lf 129753983254668) (lf 129753983254668)) (node (lf 1835208) (lf 6862999529118679597084) (lf 1835208) (lf 1835208)) (node (lf 110620845065368920025317422) (lf 990866690986631176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 3219847) (lf 108864268189756) (lf 117110136316053)) (node (lf 2023609) (lf 116561319690324) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 9150359772062875484200) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 13289021510) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 783712106397941788) (lf 103914386186381) (lf 103914386186381)) (node (lf 95507501207548606221221916) (lf 756690508969213980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612319) (lf 9298023798844391161900) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 7305577260705321746440) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3244315) (lf 8117414146134136815628) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1008900883859898412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9297942723055982067736) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120999977) (lf 1135017065582559304) (lf 8120999977) (lf 8120999977))) (node (node (lf 774704907479523466) (lf 3391829) (lf 7231862348601457147924) (lf 774704907479523466)) (node (lf 3154485289) (lf 1135009370007896122) (lf 3154485289) (lf 3154485289)) (node (lf 51132995510293) (lf 9298059818845317169180) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969261) (lf 1112492471449255948) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671546503) (lf 107212853870620) (lf 140750776959046) (lf 10671546503)) (node (lf 4362543145) (lf 1135024763170685014) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8265006128515753967656) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 882803944261713956) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399830) (lf 107212853608476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472885) (lf 86871083188254) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 9371909854331165917228) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743073) (lf 129751499767816) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 9445795892225754628108) (lf 10134560903)) (node (lf 3959791651) (lf 963865987097739310) (lf 3959791651) (lf 3959791651)) (node (lf 4899512329) (lf 7895918118056491204636) (lf 4899512329) (lf 4899512329)) (node (lf 15906726115) (lf 9372063005305799114848) (lf 15906726115) (lf 15906726115))) (node (node (lf 783713206245908618) (lf 3342687) (lf 8707854076080038838292) (lf 783713206245908618)) (node (lf 434227) (lf 107215269527616) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 9298185919634883772444) (lf 16443416725) (lf 16443416725)) (node (lf 2056419) (lf 891811142040076302) (lf 2056419) (lf 2056419))) (node (node (lf 17044376608787) (lf 702645114081869848) (lf 8707745998485074772004) (lf 17044376608787)) (node (lf 1531963) (lf 1035953271707844708) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1008898683024703528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 1112511166905303108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 811043) (lf 963877533244899358) (lf 811043) (lf 811043)) (node (lf 4228341807) (lf 1008900884195442732) (lf 4228341807) (lf 4228341807)) (node (lf 6778806341) (lf 9298023799943902789678) (lf 6778806341) (lf 6778806341)) (node (lf 141304358969569) (lf 8781532959386884407304) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7305577262904345001996) (lf 1138821)) (node (lf 99517413531813) (lf 900812293779554344) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 1135017066924834888) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820014244) (lf 9298059838636526469184) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 92919001325703) (lf 3195197) (lf 130851414065166) (lf 92919001325703)) (node (lf 7315234853) (lf 1008913530995081268) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 6862963500321660567580) (lf 1925315) (lf 1925315)) (node (lf 130307833233580) (lf 1112470480947937288) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 3342703) (lf 8781541976481743814682) (lf 46732801155093)) (node (lf 134702859460757) (lf 1135017070347386952) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950551) (lf 783713204097630238) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 846761396367941658) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 83572212760600) (lf 8781713136357328388164) (lf 33537051025429)) (node (lf 68723570860077) (lf 139647305891952) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938719) (lf 7084360466799689891884) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513900345131228) (lf 7305541231908302716936) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3244303) (lf 120955675049996) (lf 872488965)) (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 1144050654458658936) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 9298113886230101524552) (lf 6913040457) (lf 6913040457))) (node (node (lf 1171595) (lf 3211591) (lf 6936669407425293664276) (lf 1171595)) (node (lf 385039) (lf 954865384912748602) (lf 385039) (lf 385039)) (node (lf 15034024080) (lf 7379535384781250838556) (lf 15034024080) (lf 15034024080)) (node (lf 140203773452463) (lf 1062947927477813256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309074) (lf 3441021) (lf 130854501072956) (lf 7822230220957885309074)) (node (lf 1564839) (lf 1135023667417153620) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 8264925063722461151272) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 14765416540) (lf 2023639) (lf 2023639))) (node (node (lf 121506572181645) (lf 878304192388087836) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 900805697045331996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1144037465621479582) (lf 900814490990870572) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099734106302) (lf 9445399573259522048008) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 8707745985290935238668) (lf 13221601413)) (node (lf 335909) (lf 94567329038380) (lf 335909) (lf 335909)) (node (lf 98531217821735768159698950) (lf 7822284261949826400280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7583899689) (lf 9372081006510169096264) (lf 7583899689) (lf 7583899689))) (node (node (lf 43433863667727) (lf 3359063) (lf 8781388850795878055956) (lf 43433863667727)) (node (lf 7583686697) (lf 900825487919087680) (lf 7583686697) (lf 7583686697)) (node (lf 12544308434414017740820) (lf 9150539909450900865052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007733) (lf 990890333708189708) (lf 1007733) (lf 1007733))) (node (node (lf 13745439023113) (lf 102264246198330) (lf 140752253354076) (lf 13745439023113)) (node (lf 8120639529) (lf 1026943869671735392) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 9371810772940340330536) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 882808893070671932) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592731) (lf 1135014318951071772) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 774711504548495400) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821469) (lf 9298167914032467279916) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 7231862342004387381256) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 6051198666989325418510) (lf 11208351879)) (node (lf 1342130966160048162) (lf 107214061568046) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 110514274869385) (lf 9371657643955939688476) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764565946594) (lf 1117018059967430756) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9731956873) (lf 3539297) (lf 90170288537626) (lf 9731956873)) (node (lf 1482931) (lf 1135014321366990912) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 1134992876326748188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 1071955127135223822) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033204142098) (lf 878294296514854936) (lf 8707854084876131860516) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 1117018065000661092) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766869) (lf 8486529186987256873000) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852565098911132447113276) (lf 1153029268759904324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1035914785042776094) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1135001673762045996) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1008901981559586862) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751809) (lf 8707754990291166740488) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 8781316788803793485836) (lf 1138823)) (node (lf 125905424130181) (lf 963862688562855976) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441922748) (lf 1144030863249358932) (lf 140750441922748) (lf 140750441922748)) (node (lf 108203214782563297027211302) (lf 9298167925027583557696) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 110511187370117) (lf 3375425) (lf 7231970431693979353102) (lf 110511187370117)) (node (lf 59926403915789) (lf 1035935128759353396) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491771530) (lf 8264916049926136627228) (lf 128657491771530) (lf 128657491771530)) (node (lf 1957999) (lf 16577003528) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 3473779) (lf 107763145932836) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 963886877818667092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 9298185920734395400222) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 12013830180) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 1134990678310223896) (lf 8781641079862801956934) (lf 51131384569883)) (node (lf 68723839311925) (lf 1144050654123114616) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 7822257251347178405932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 9445363544462503018504) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 140746884644876) (lf 1409392645)) (node (lf 11745435815) (lf 878297596391964716) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115941660810297348) (lf 7379400274593406222360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584145449) (lf 8486529204579442917448) (lf 7584145449) (lf 7584145449))) (node (node (lf 147337511018500) (lf 3457353) (lf 103364025614356) (lf 147337511018500)) (node (lf 7449468943) (lf 1008913531397734458) (lf 7449468943) (lf 7449468943)) (node (lf 14698602707) (lf 7822284264148849655836) (lf 14698602707) (lf 14698602707)) (node (lf 139654017630382) (lf 806225706555179020) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 3383707) (lf 122058944790596) (lf 1237015)) (node (lf 2023591) (lf 1008923977362178134) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 9297942731852075089960) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 15838576691) (lf 16712114361) (lf 16712114361))) (node (node (lf 990878240020267148) (lf 900827138327379996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139101174472891) (lf 85771571560476) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 7896161321232462676012) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 8191047997842755108872) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 8781541968785162420236) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1135001673426501676) (lf 101716168319113) (lf 101716168319113)) (node (lf 963880284776317062) (lf 9371846792941266337816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196226605658472488) (lf 1117009263874408532) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1216014783430770703) (lf 3244381) (lf 8117450179329202356244) (lf 1216014783430770703)) (node (lf 7583834157) (lf 963875882702389312) (lf 7583834157) (lf 7583834157)) (node (lf 14295916693) (lf 9371909845535072895004) (lf 14295916693) (lf 14295916693)) (node (lf 2023669) (lf 1071955127001006092) (lf 2023669) (lf 2023669))) (node (node (lf 1261038683667202056) (lf 123158389719136) (lf 130857722298476) (lf 1261038683667202056)) (node (lf 12416622745) (lf 123158389456992) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 900812291967615016) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 1071960072789655603) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999886538786652302) (lf 878294296917508126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7084401006900703232156) (lf 1116985076229275688) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 106993846205060452603936802) (lf 1116987273641852972) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926889394241) (lf 9445471630853560107016) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 8707529813608332689422) (lf 7305658333200028598407)) (node (lf 368677) (lf 1144009972192886830) (lf 368677) (lf 368677)) (node (lf 1646789) (lf 7084306414808068325404) (lf 1646789) (lf 1646789)) (node (lf 62129722662957) (lf 1144040757645934694) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1812111379) (lf 3309929) (lf 120956614574106) (lf 1812111379)) (node (lf 1482805) (lf 954873085252239432) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 9372080982320913285148) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 16577101844) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769747) (lf 864774700667502616) (lf 8707746011679214305340) (lf 87421711769747)) (node (lf 9224227824150620029082) (lf 1144039662764933220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 9150620980841263448104) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 1062958375723958342) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894308389) (lf 1116999920575774750) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 1135006071808557108) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 9297996781644673400884) (lf 130307497681093) (lf 130307497681093)) (node (lf 1157564759124410560) (lf 8707854069482969071624) (lf 1157564759124410560) (lf 1157564759124410560)))))))
set_option maxRecDepth 524288 in
private def p38182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2147d5c1e71f5a3a562829270968b1d343dc85b113f12b7e01380170272126c05c80b7249216140a08adf167a045c5a28af514021f4c0f385b117452d163ef855f168a2b5a59ecb350fbe2b6a56fcaa90fbe2a1a165ca310e2a1c641658a931532146c3288a8a859700a438c80170e2a08bc38b87131462126c013801f15be146c28b851f015e161409c82cb167a2d4e592865115f92cf659e81ff131e2de458281170abe2d160428fb0967b2cf44c7865113052cf608b90d31f56157c0428b1495bf1c4c5188b4f15be2cf43ed8b4895bf1c545a081ff0e2e2c7c0148719002e08bc013801f0a6214b409c898b015e2c0408b80851f550d161b383450a22148c4fbcadf167a1f9c5a4434593ee0d9c1a28b1f15b6145c59087e7165927de1b08367150e2a4c28b8a950c2f1f9c5504345804e005c1b0836d02720d9c518801f0e22185c5848117068a146c28b80af1d2a0214424cad716061f9c586434585de0d1456f884913ed29be183899390fa204c42281588c2f0d9c1958329146202dc4c98b4515be27dc30b823714de0b3435b8b490fa22d4a5a2ca3106ce146c5a28ad70cae2bb25a2c017003e0db428d80af0a2e28c44c98b09022e1c44013836102720d14196832b06521cc405c80b700562d14377862d245a079c93687e70fbe2ad43a68b92a4db2c0c93a89f0956b1f7c3e98ad30ea62e8a4c9cab5004e005c1b0836d02720cb419480b9016e49bc0f38992968b0ca419380b90706145c58481170e220d145a28ad316d21f445ae4ad385de1f4c569884982b20e1c4248307102e22025a2c329064e02e41c18017003e0db428d80af0a2e0d8439f8731146200a43db87b90d6e13fc37d85e1045e0b2c3f38ac714ea08dc30b4b0986da0d9c4bf898b0a2e2aee4c687e7132d2ad611c926d0c2e2ad44fbc329064e02e455d83830eb21d4c5a987c7169d264e00f801713262d144fb81170a3602bc5849275810a498a937c027002e0d841b681390056007c9378993168a045c28d8505015e11145849273810a3eb4938c4691f5d49be11c926d0c2e2ad41968329064e126c05c80b715760e0c3ac81dd0b752ad619483270172146c28b864516062ad43e983830eb22c62936c36715be146c3228ad68c2f1c44177836d0e7e0d9c1a2802b002e0f9c1c38325110a206c43d8307060a045c0fb81f903fe262c4bc898f0a36145c22292490d26185a518ca3124da28b28eac159064a475442151dd897247748de4847908e24a4451526d8e6249b451185cd24de284c1b387430dc21c4c91a8a350f8628e2937c7310fba1f4451a8a390e261d343a183290f7149b639887e70fb6284c51a836724d71c4c3a14a7f87fe1d340a3c1470f71298e53f8a6304da2b4a934c3d50385499e3a686fa828f126c05c80b7005600a400f80170b6a051c0ee52658e460c82931c0b9016e3e847d981cb1f4d0b2e00b802b088e26345908b57152a2c0c21b81ff059549860ee85b4a4bf497c3f387db15e9497e57187dd16c9497657887e716c1496e8079259833a4312874c44f21d1495e3ef8b5ca4ab205c42452539736490456552518b62079a8dcc2f92371493e17c87330eb21bea926c2f706390c8617b8320a49702d40148017045e08b41ec82b0a49326344cf87df12fd25260428948a48f059c05751b98eb246e2922c2910cce1a22921c93f11ad3f5e3a687b69f2702d47c982911fb90b2e0428fd685930b2419b82ca9083244c42047a18a9a062a18dc2f706351e763d086e10f39490617c8753070148fe17c837aa47b1c743cf46118e6a091c2f3862a884718443718616883f108c194841ea477388473587e31cdd48e67138e810f8e3a0a91bc7210c1948d63f983ff0f7148ce1b48268a4630154907522f816a014c065522d8a0a117a47fd20b0bea1976458865d101f203c47f40cd816a0a9c02a80cca457481c9059229920a489e49188aca44b014c0db80caa447015c223522192522222230c42f08c1487e05a8057019948765cf8b610fa62bc2135c2430c5d0996132832b04d5051e0a481470b6a126c019521b816e03b290cc041052a485e05f921585ca484e414892f10e546ee05b80eb01da02b40558151080e0da48dd51e588da4792908c6d1240d483e05a80cca41b24b4432520b884e17d401e843ca41302fc415880d115a10f2903c5f50d0d48161ad841ca40715ac900c82d23ff244c47051fd884e17f4024843ca3f71c6c37d51f980760964045486d901e21b28fbc66d093d47d60248427087a08248f9c8b110c323b443051f18a9e1bea8f7c66d0d2d219e4978866a3db0af406e51eb81ba47168e28866a3d3154c24f51e78082470405f51e580d2022a8f1c669057209da8f0c04904ae17ec10351df86ca10828eec6dd11b224d448e48b5925a22d28edc6c70d0d47663338686a3af0c9443d91d5927e22128e9c865125a209a8e8c06b01b904a6205874d0251473e06e848b04ed473641391cb925a20ca8e4c92d1095471e42691c5925e20d28e1c90911da20ba8e0c20710562176491885ca37f157c384877291e723d447951bd897213ea094c7330b561fac3dc4121824204a401951bb8e6a090c1a151b9880a0e0a8dbc4050eb20dfa8dad1b51cf6192c6bf51b58c6618e46c051b38c6618dc72651b1848618aa8d7c0c7038d46b610682190065) (ReplayFast.packedGroup 6 0x2c5605c80b516292ca605c80b50ac22d84297899b022a2c7e92d90b2962b496c85d4b09817202d481b90c5032a43fa580c49b017202d40df81bd07b61612569c14712e628c255dc49b156f174c2c34ab58ba6161254ec3cd07b62bc45cd87dd171d2a4e2f0860c908f211c0ae49e987f20dea165c2cb1462051c290897b962225ce32b8b8e8c2f02e405b815124a10b2e0a38b8f16c21c9417b87db0f9e49745cd8b9f06b60f3c3a6831f09d21e6a0a3c147059628c44b98345152a1cc44bd874306ce185c543497b8e262aa43ed8aa092e70d1427c802b003e14b422f8a8b0c8a2a741b9865115310dce398871512de0cac3a143458e621c641b08742828f0b2c27c8731146200ac013801f002e0bfc1a287430e2a1c5c22581470a6214b409c80af08be2d4c1b9898f12f62c121b9c6510c962c320a3c02905fe005c39883450e861c5411787170e261bf451882cb12e6051c59a87db1659051e51882cb0e620d143a186fd0e2a1c4c38b802905fe005c117897306e61b840a38b790fb62dc20a3c49b0b0a13e4398865113d214cc58a87c516320ffc0a349e983fe0d2417f8027002e04e44f4899f0fb6265a4f4c2ef0e5e050c08b830921a621ec2df881b156925ce24d85850056005c225834905fe0bbc397802716422d5c5b284b903fe194458185330272263408b830921a6433c43d87650bde246a1b9c34905de0dcc4b98b2116ae2d940ff839f060a21f440988450ca22c0c29992490286260e08b815892e70dcc1a487df167a2de40ff8973249214cc3288b1492e70bbc0a1811713260c224a4c93510890dce24d85850056005c22582ff004e2b6c5718ae715ea07fc2af916b086e2b5c29981392492045c869434594620bfc165872f09f21cc424d80b9016e009c00b832706520cb41b3873f06da0d142968527027225244b98adb15c625fc38881170286260c55889e915f22a4c56d871115c6126c05c858515ea157c85d837313ed27a639783f313ed260e05c83830ea61d6457a87c515f125ce27c802b004e126c262832d06520c9c39789730286260c5908711022e2adc37789e9157a1d4c9278b650f8e2da24f4c7110e5e27a255bc0b907062af44f4c3e713ed246e40d891b0db9260e0a1832d06560ca419383490e5e13e405c87e70fa6260c4f48383165a050c3978711022e056456988430f72206c2c78ab591ae46f24f4c1430e5e1bbc4f4862d0972045c226815909fa279e921884293071f4c0158027093613141a489830dde27a4388811713ce493c55a49e9967a1d3459c49e78fbe0d241778711022e056456988430e9a206c5c48acf110a08e455d49838fa6126c1a480b9070627a42da87b9130525ce24d80b9016e2ada4a4c2cb09f200ac24d83450a4e14b41b68367065a0ca451883490e6202e405b801f129211944b989e7156f49244c687d313462a4e3a692610f71279e1958329064e0d24177872f0172050c5498b2113ce2cf43e9815d1672210c3a6881b0706221455b8abb87ce0c92549c14305de1cbc05c84b90e22045c0ad8843108a206c40988d710fa233c8de830709aa0e141c385bf247e2af24b9c72f15b62b8c4bf84b90e22045c0a1815b1086211440d881311ae233c8de85bf09a925261a285270a5a0db439f8367065628c41a482ff05de0b2c398894912e62b6c4bf8ae70e22045c0a181ff02b60c244c3cadf108925ce55d814312e5260e59c8711022e2b4a4b9c97316ba192c5ab497386920bbc3f3815d165a2dc44228711022e07fc409887d06112526014801712de178423a86130c1a08a4349925f1726495c576484986560ca43db86ef0c550d161b382cb09f21cc451883450a462124322801f0056117c195894892df178431649498cae2e0431685e10ca22dc21a2c2cb09f2007c00b836d015e0d9c51882ff0e6202dc05a8027027214dc1a2898713062a4c4b9896f01f6252256fc93510f925be56f9263023225bc05c80b515fb174c0df4adf817202d42e381bf12de04647d44a93865a0ca44f4c0b9016e07721a2c0170056111427c801f08be0cac194834905de1cbc0a1834515fa2b6c04289e702ba210c40d8885064a0fb41f383eb16722adc4f485ab14d71d643dc49e7847208dc5948a6b0c5e1adc59687d116710d160a184f9003e00ac22f832d06520d2439780b9016e1c4408b927315ae0d142e681e713ce0fac4fbc34905de096412991d70611262e40d888506490d160a1832d06521cbc05c80b702b63e847d388431036235c8de858f0396079c4f342cb8e6228c40158027003e005c165874306da0d841a285230a2e14b409c8445163e2a4c4c5845f160202bc4bdc11724e50d1639882cb0e860d9c1a2851b13ed0d1639882cb0e860d141b683671462007c00b80af12f614444fb497b8e621d0c1b0836d065a0ca405c80b70056009c00b81390a6e11144bd8a95164226345818117028202147d68b4513e125ee398874306da14dc1b08367065a0ca405c80b715be2c24543897b0fa60504556925113c12c2600b802b088a009c398874306c20db409c8367065a0ca405c80b716122b6c4bf8ad7022e05040428fab13c92d1674a81e69613005c0158445004e1cc43a1836106da04e41968329017202dc3f387d3161205045a289e924a22ce247dc93f11f52d1605c80b70282045c5a28b19140a)) (q (ReplayFast.packedGroup 6 0x28b45cb814712e60b2a500c14302822d3c30b8a0092e725cc0a387e1115a057c05c80b50052005c3a68a5707a625d43ce8a310f36071456386930e3e27341178b7115420e440ff8a4694df2be43f28b68915b051c456897312f5296e45189279252249a4b9c973028d22b60a388ad05970b2c3ea87e116c9282656787d5158d22b60a3815f115a09f4014801707aa0f3c1148a09002e009c0998a6f14b619544e64a6f952a1f845504a5b83f2195452d8113132d296e05c80b521a642d40ce90109413051c51187e1145922b613e88ad0fc21f5c3e58a08948f02e405a9169221206748204a418d6e0b32518c027002e1d343cd871d0e3e04e2504c49d172e2e4c3ce874d0d2e27de38d879a915b288c32a8b5c82bf051c24d8027002e057c2c388ad037204e4518835b083a0ffc4c6c98d13e32da43e48b5c931b1f843e58b96915b051c0af849b0b0a161c05c80b5115a06f41ea83dd14b522b60a3815f093616142c380b9016a00a400b827d037a2c041ea83c90f2a08a44bc88ad0fca2a1c56d8a1312fe07e408b90bc915b09f4014801704521ce429c853d0e52288c590898d16d22af454a8ae3115a1c0c30b81f9022e0f9c24189f11f2605044fb49e9a4aa24aa191c2f70645057e0a384e909ca139c0af49798f961f34571497581720be44f449458e9a1e6243fc0b50052005c1558693045d07f617b835b063d057e24d80b9016a057c0de858910fe25143f08aa1132e07f44e64945817202d40de8a95131a07f44e2487f8172490405a81bd016e0bdc18f8329065a0d6c0ee8973138a2af457189f1071605c487c41fd822602e405a900f2166066c85f415f898e02d40148017101a160c3ca815f12ea288c4d487e514260f3c1e98a0d141208a408990bd0512403a0afc38506ae21fc53781fd152a263452789c505de1c1408983d3060e2b8c43e87e31026430486488450cce057c042922a83fb0d5c3b08029002e1f843e587e5148e0f4c4d68979128a29041148113217a430486481fd03fe199c34492290881291e1c280b9016e2a1c5238af912fe26e41778705078e044c5588307216621f40b8881313ca211420581dd027e0562537c3cf07b2296e52387e5149d21fe43f83cf146325cc4bdcae30fc62d724b9c7e111af1f94576487f84fa00a400b822910fe22b6327842316ad21fe3f08aa103f2193c21189c9131e044c85e480d901a288c3eb8a34902b2b7c492480d8caa0b2e5c987d716b9051e05c80b50052005c518814705962a94177834914de156c40688ad0ba62d8446b84e90b0613940de8b9b070a1c2c3ef8af107a20ef452d8229159607e43a4830510fe205449b87770cf21a0c2118b7491af266c552849b017202d40148027002e2cc409c8585022e06f41ee8a5b045207e485e48ad94de203424d80b9016a22b446b81bd120b13a455a48d794de22b40a382cb154a2e6c3858a3106920bbc24d838512e6296c0fc830510f6220440d881711ae234c4bd89050b0925ee2ad80b9016e171c292852f0a32077c5988b11169a27f439784b9028a13f423484d292e720341e88147115a2e6c5378af10fbe174c5b048ad9462051c40688ad07aa0f7454e494788160772456c14714de20342c08b6105962a9405c80b5037a49040b48acb115a0e1c578841d07fe2e3c3e78b9e915b051c05c880d14620b2c5528a6f016a06f4086858316621c442ad834905de0c1c440881711a6135425c8b4d0a3a25ea406ca6f059622b440649058a5225ea456c027002e13a409d41e387fa07720efc1df0672078a406c14714de0b2c5188abb154a274474a80b9216602d4807819b217e251c24d84c709ca43040218973162210ec29088ad0b1220343b08795120a432436792449d2b02e405a802b003e04640898b3113361394289852908be2c445c48195206a11a48194b89a1f611a487e4a6f828e02e405a8a6f16a706fc4e88b29962a2c2658481a3163f06648114b15817202d458f4a6f828e28c4537897a94ff1ccc53f4a6f821a2c54518814705962a941a482ef017202d401380170a52143c4cd8133169a070c0a1838516520f545cd870b14dd2ca62908b52962b28c40a382cb154a0d2405c80b5004e005c5988b891d2a2e6c58a8139027614bc0e183d516a52c5605c80b5037e274408c8b2916293a565528b310e220bbc05c80b5004e005c74a81bf0386043409c83850a5e14741838b61169a22042af84b9102e234c26a4e9596622a94013801713a204ec08c856516292e26518814712f52e0637787968c2f102c30b4b3d93a22a9405c8b3d07560e449294b3d93a22a9405c80b5004e005c4cd81330226404c569d0b7033a436a165c2cb028e2b4c4e88a31017202d40de83d7079a2a7652d82db15e10b2e0a38ad313a20b2c54e81b90ba6126c05c858524822b2c59e8b53a4ba2e3a59ecb61093602e41ad841d07fe0ff45cf85b713fa1654899837122012a760a38ad3153a274259ac71f0f352a7605c80b5153a070a452c81911492b4e0a38ad316220b2c5988a31093602e405a8027002e064c59a813502ce14bc5b085870ac243fc81b819b1f9644c412c831322452cd60c9814715a62c441658b31093602d459a85870b1614bc4cd8115167a403c0cd90bf07b21e5452d8b458522432259ec0b921652cd60a38ad316220b2c5988b291611) (q (ReplayFast.packedGroup 6 0x1ccc3a689dd115a148429789c10f72102416c8a78938302e405a85c714022d4a4cdc74d0f36266c3cb48ad8e6627744e082431159266e34b82a504c522b64e08b110e9a1ccc0158027003e005c45689fd141a48b422f87b90c2e143428c850106621884598899b0df61c7c5528139022e25d2506c96f0c922dd24e2c3dd0d2d2706588863d1709264e3a68733093a27024c6c993133d215e3e887e3027e27845cf480d827e20344f08856901b203409f836307aa284c38d8147138a2e3c4e68a1f1319271609f836314261c6c0a3880d07aa271450f898d1419287e38d83cf07aa127405b802b004e007c00b87330e9a0ffc3dc8fd714361aec12185e112de48b4282847514fe1834099879503c5286e11f82c4938b27143f089d09427203409f83d3002e0f3c014823106c6284c1314a178e6249aa509c49d066e0cfc11f82430d763f5c4c6926b171e28365cf87cf16c1282628285b4940b121413449f189b61bea4f6c3fd08412796378879a901b04fc40689e18e6227761b5926a93831ee430b88d788121aea42bc85716ba235c5c74857a4ba27043f08ae2901b04fc4ee880d16c21f3c42b8b9e901b04fc4c689c10fc2203457149dd827e2d745c787e5131a203457649c18fc61f945ae497b866e0ca4134497982ce04e24b9c9792439215e5c7925d101b0d8c3a1c3ff08350b2e398836b0e85051e3988742827f051c42b87e50f961f8440682cb027e2bb45168b9712e6147453f4857901a0b2c09f81471446215c4f88a7f0a3a19645814857828e0b2c4bd41cf839e0c94910885692f325e453749a3955a046459c4883834a40a243ec029002e07f419083cb0459078e0f18b14901b051c40682cb827e051c05c80b5059621f457e481b880a206a43ec0b9016e17340ef85190a5e1494086812b02ce21f43818705151d21f64d180170056111439489731436285c50f8a0d13ba12e40a283071026236427e846d08d23f1a183c2ef017202d443e88cf060e13541c2855b0385206640c888293470d5c1a68a0c933f0bbc18342cb827e14bc0a382cb12ff284c4d442cb827e14bc0a382cb12e627b230bc7330e9a1ed2165c2cb0c2e174c58a46178c2e009c00b813f0a4a04ec442c3cf083d21fe49a88ce8c2f051c09f887f0a5e25ca165c617059626a230bc13f0a5e051c50982cb8ba6078e08680b9016a2c220afc19921f505764ba8a04827f051c165813f02ba2e8c3ea8b9682bb051c09f87c90f822e4a09fc2cb028e04fc4d187c9132d04fe0af85d3028e057c165897f146228d40ae8a47027e22144cf413f92fe0574523813f02be28c42908a09010a2a2c44289bc82bb04fc4bf82cb02be051c0138017146204d42908a09010a279209fc14706b225fc0af8027002e2704518813f021a04cc09a815b079e0d6c286841d07fa185a09fc15f12fe051c1ac89c1146202e405b8a4702ba056c09f814113c2078c4d349e1817202dc00f8017162a3ea42e380af03be145430b415d82be25fc0a38359138228c416580b9016e27841fe81dd027e05724f0c35913c228d64ec87c91399278608989e1028205724e0c14712fe0b2c0af88451026233c4e08a39098e009c00b8a31026a291c51a4a398f92195451c4a358e0628b451a8aa112e6156c08b851509aa12e45a44a35898e267c44289cc938325fc0af8a35138228c62c08a309383009c00b81351382291c54785d31109291e17b83cf06b61c7c18f4a359412051c0af852112e528c605c80b524d1284e32c89bc94130b2c0a38a390f9228b24f2cb190f922c324b9c65512e5275639a896e92ff0b2c0af814712fe2754500852113ca1f3451c8659163127964f28a12940302e405a8027002e04d409c83db03852796290865915ad27564bf89b1016a02e40df87cd165227624bfc0b9016e009c00b85c70b0215f40ef813512ae1f344d189d9167228045024957804e005c09a80b9016e077c4dc8adb12fe28044f242cb82be051c01380170e660b2c3a689570b8e16042be88ad246a04d44ea8a0913722b6c500897e9413009c00b81350fc6265c4e68b2d140304544ba4957828e057c16585cd12ad26c605c80b5037e2ca44dc499f951e267c4d849578e9a1ccc91a87b9080a10244ab89ed94261f8c516495793da1c6c3cb869314021f8c563895714e9280632a8aec93db19543278b7093ab27943f189f892eb02e405b9075218e072c85943ef8e6617343dc42cb82be0fbc2e982ca92af09b452b43ef828e0fbc3ec87d515d90fbe5c987e315e90b2e0a382cb07de297c3ea8a5687df0ffc0a3895707de02dc210832b0589255e0a389570faa195451a495782be255c25689751459267e08a8b1492eb051c4b9c6591619255e1ff881b04da255a456c0b9016e16ac0ef481b81720be43ac83828597051c40d8017004e0b2c1e583d10266051c456888513aa1f544e648ad95521f54550488582262c52165c14710360b2c43fca350faa28b240dc99f0faa265a165c14707fe206c90282ca8c2f050c0a089ec85970fbc11b82cb0286050450087d51692185c4fc481b816e0b14195841a87df29d43ea8a7a85970d5c4ba8729017202d450482f107de0c94442881b10f6070c32a8b931542273437f839302260c1a0afc14702be22b44b982cb149e27c43a6897b07a61e743cd871f10fd25ce0a387e10f96) (ReplayFast.packedGroup 6 0x49ce436885291170c94453888a966320045988802909b24bc4265271805a04e2937c42d088948c605b855303aa48c2936d03124d744c40ce90f8a4d3096c0475263903e20a64978828a4c3086c132525f8862127a92ec829125e207c84352578b9a12ba929c42d00ba111a8c1d17d0ed2460a843c037205141ce843819f034a41ca843d07b032e421a563c0b9158d46de17c91b6a4a32b9457d87cb15e549260238489090e133c2b6843b11c3238448988aea463062c01080eaa05748c4831819f205548c60cd81a7223148ae3ab87b8a4431dbc344521d806e096c05f921305d5485e6c38d730f96362a902d21305cd475e036804d015145a63d782c30d794426596858886ff0be4201837ea1b7436c0d3819f2045436e81b819b21fd2c0605a80f503aa2c02869c6fb16c210cc24f50b78ed61dbc8ab50b586560b1a820c411076521e644e88789d2b005474a499b8b8e266a814c25b23c9247648e86dca02305ec006827a9f57014c0d48fa1820604ea7c9c02304593a5601182289747010c2fa92088f631ec437d4091981e12b4709408f812200040474b9f885a161427884e116c92e6e08e883f924620fa5cbc0ff02f5212e425892d11512e4e11f82c686fb0be41be4b85816e01b407b80ea96d301b4079921a95c71eb45714b65893e2d8633a86730df52d7600a8023056208b25a9c35b0831252611783110685233e4a488ce969f0a143444b4d805e127a5a4c7b30b6d2cf637186ef0f3d2ce63d686bc96631c4c3cf4b2d8ea60df2594c4330df5225e439892f112d2c861b28418963316fc2b54b1586c6106a584c31102712c0e9068900960303ac00a80ca95fb03d49184af9920e0ecc44cc913113120c644e883095eb13942c34af190e60b9a432c865125a21c2576c25b01152b8e2e785b695b7151c2db4ad78a8e1eb42e585b6959f02d403680f301d52b2e05c81030f412b1e081855303152af66d780c718252aee01b80be8b771cdc39985ba95631cdc39985b2955b0ccc37b862a95531ccc3a0884884bf097c057465d8cba10f2552c0370115214609a83cd02711e1e48988508efb1df43c386fa95430b143604a9d84ae486229dc7410a752a1e54380be952b29ac4714a8f85fa0bec0194a8b817a2a1e8e1868894ff09541014a7b84b6357a484c8ed12121a2253cc03704b6485a43bc8ed10ed264e021899294eb016c279844494df00fc06191c30d0d29ae476890894c712642da4a5f8e66101453547b98e661ee21bdc3c70ea61e6218ec2f907820c7c18e837b00b20844081803294af01442418448949f0dac1344a398e8a1cac3e186a50f4d28d617b812b06be0c7a518c7ff0a462002516c1eb23cd20ce419892d1039232e4658492944720ac50fc08b1043248c4104a1b858a092c35c4a13906a240e497890282bb1efc0ae4a0d817202dc1fe815103b927f605a80b713f312bc25a89dd890a03ea4ecc32b08410dd6178817106e927361788374927f0cb419481dc927b24fc49e49c18a8a072c0bb49b5867210824d7c98d017d22ae49788aa92eb02e405b8974935b05dc4d1d1c9104d264e4c980bc933713a42c3499388762636418889d116525d620382c5067a07724b7c8b9124620da4abd1cd01b522b608b899e911b24fc4464813902644fa42bc19d2171205e05c83c32481204e05c80b7101b42340e590fa8a2b26bc4da826d13590c1e0ce8fb883c7090c316415d901a04fc05c80b502ba145457683070a461c74292857d0a1a2e3c4cb8b4906b21f340a18b970e9a1e6c1c281e307b62a8438281bf021a26320f1c12913f2206c563857d0a422c344e6817103c6143400f802b0a42117c05c84ed17110c1e40685d3017202d442b81bf10ae057409f880d0a2a2bb40868b2d017202d40e18a01070a0f6c298852f0a322a845c78b0d16920d1c388899f0e521f3425c830711022e5c40988170252236446989f9115a11a426b485782ba04fc406851515da02e40158027003e005c4e681e3026a14c42978519171e111422f8b0d0f9a2e5c40d8129158e27e40b88b888a2b145420f8b2d1462273405c80b7004e005c1e7813b154204640f185c703be25d44fc45159462273401380170a4a15f44cd85250afa1c7451889cd093a009c00b879b0f3a1bcc42b899282bb203409f849d016e00ac013801f002e1454518815d0a461c74292857d0a42143422f896f12ae1e6c3ce86f10de6215c09989a313630fec50d485786c6215c18e82170d2d268e05c9241146215f438e802b002e291c27b8b3d088e1f243498a6292af28c44ab8027002e266e1e789938266078a4b7c7330e9a0ffc3cd879714363f5c1e986970d76090c4b7415d827e14541b1815d129b0ffc210488583c625320aec13f0a2a20344f088851462255c05c80b7004e005c09d89930b8e077c4cd87c9134605724cdc0b9016e077c5988aa513fa04644ba4993804e005c518813b03c6255e4e887c913b1215e38d836305ee0f3c10e831c8a2b215c406813f13c22bc43e48af90a2a1c6c3238ae6915b051425c84fc8a2b1d3439989e115e2145419483690f72171c4d886531402148456b451593c22bc428a865315ad1456290852f0a2a171c50089b08a2b1484015802709361454262852f0e9a1ccc24e87b913260cc419b86fb0bc2266c2c0895690af203409f87e310ae)))) (q (q (ReplayFast.packedGroup 6 0x1c9409a537b852a4de612b8a2ca6ef0d74926537580860a542fd9373817e4dc64c6843ca6df20d441480bea6db19c49b5c66f0df54d0e02182b7268647429b4c133026a1c9492653678e460c8a9b2c0ff032a27029b1c229045a181c18f536188aa0ad430c86baa6bf0a2495fc66903d64afa9aec2830cd22aec41888caa6b749d437d8671093d4d663268c8e91d323044745357885a127a997d32f210d4d5628084c4a6a712a494c535184a2022a994c4a926514d3e08284c4a69b00b411651ed895647b29a5c60924a54a2e945831ea693421c496c92d10394d1e252861d057e04f622a896f23a104de09e8019026d4d169318aa4a68720d44149341850602fa99fc27d017d4cf601b825925e64a4455253358c0e180499a533b8aaa1bea997c81f10524cba99cc69524bf1e3c3bf927524be1bea99bc61908a94cd693a85890b0e1dfc4f853338802229a998c669110d4cb69969086a65f0a0c55d532da4c62aea995c1a3099e264a994c1cb01b54c9e234931aa64b47348e853238f121a52497c82f104e21b48e5892ea643002406e531f808207ac061931da3a6478a98dc5fb08794c66267843aa62f24a441a882901814c563b08694a627209c061531180ba1824225530f880a1d643de530d85724c2e3658a78a613178431553078fd21e6a956c4a325594c168e98276a53712ac94d530384b611bc045929108754c062a180fd02f54bfe2a288cb10aa05da97ec6710cde137427586faa5f7150c0bd52f991664bde41880bca5eb22d445452f38bf64bc6237843c816702cc45b52ef8e3a1e6a96fd2df25d5036600480d8a58f011c96352ed8f5a16ca975c0ff033205da1bfc75d06fd4ba60a5814f00654b9e8e580daa5cb03848e28276a5c71c8427b52e18ed21b4c346467b8cf615b296fc84b25654b7601080aaa5b707ac13b52d99152150c44352d780e600ca96ac7690da61a22967c285259d4b4e282845ca5a317b410352cf856e4b3441a80dca59b219c33382b71182004413b48118cce07ac40888caa597199c4605209a52210f28f5c2b723d64822964c88712014b0e9618276a58f1a1c91492b2a58b221c4809210a58721bc46552c18c92192c04552bf857e09da95ec61d0d5d4aee2a088caa573150c0bc52b7834600fc06152b58c06182c37d52b3899e1102958c9150d5d4abe2a18b96a55b187422a52ab88aa4aa635788bb922a22ea953c10303154a9601b80bca547016c279844aa543199c443529f80c6036a94ec29d15754a6e03191eca533018c06e52978572364292cc07901e1482633391bd856e09e28ddc5b723671d64202837ca2130af48e84b2d8396270400380da935b199415e86b0926b0024070493380f203aa497c0dd001209da496d1cb12530adc8e8492380c6248615b80dc923f0be4884465d884e197248ec06d237524660219208921b00fc4d6487d86b621f247fc46f11fd23f60ca925890931ccc424461f8e5a187a21dc427087510fe213843e8883109c2204439884e10e221ec427087913ee39784fa91eb1cbc8de473b8e521cea27ec72f09f91ea639587a88f4f1cac3d344578852115a22ac42908a9234631a91b286170bbc185430585de0c12184c2ef0611114e2148452914f0be45964893914e224a192c9290649227649488d090232274408486f913a21ba431c89d10c5215644e8854907b227441e48c1925e2302009c92f0025216e497885a91a723d446948bf923222fa47cc935123923b649a8932911f24d444745df91da177a44dc8ed1135202e491880a91cf248c47e48b9924622e2443c92d110d201e4968806919324b448648c7925a239a36ec9210db9231648f86dc8bbf23e42ef4493918e124a461c8c50925230646184929113232424948879182124a192c8890649202644383248027202400948119022004a405c80b0025201e4038012a52b109c23785f5007a4a128e8c4a523a14a4e028844694af10b452b4a3987ee28e20f1c73503c53f5e3998fd6a46b1ccc91a47a181721e82135c73504d5063605c818c831302e40c4418f8172063a0c8c0b90321482e237920a88cb10bc232445d885e1172078c0b701e11ed639987b487070be41c1438185f20e023dec7330f791ede39987b6831702e40c544c588621312067c0b5019d034605a80d0819302d406447bb8e661eea085c2fd02150c7e17b831e8c5b1cd431646318e6a18c2314c7350c5146c639a91b08c571cd4315462f8e6a18ba231c42f08c5117e217845e8bd710cc2f54443885a110a225c42d089511262168448888f10b422341f585f607d2077c0b701dd03ae05b80ea819702d4065450b8e6e142a947c42d251d2ab63768aac94eb10b453a413f8f7e04fa912c0b52449488e21692229227131c2c348eb922623aa4d6c19501fe26b406152919156207a947c05d09e2182c22552758a9649d25d1c427174524564768914a51b199c1488a6e89071e94358444580a210b4272848308894a2e02c822ca50f10a42358ba385222e8a037c06f250d4a2614880bea50f01c41a15285887a4a0e9148686904b227441240b3905202f2058c0b1002a02ca940c42d09ca0174222527f8bae12d293ec76f0ad5173e0348aa48467173c401422b8466006c11540ed816e01dc16080eca4f70d6c1b28132a4f312ec2ac527783a20d0a93ac5490df5) (q (ReplayFast.packedGroup 6 0x3421d3c05d08950e861d083a7072a37f264acd95072232541c38c98872336541c583911b2d3586a728d610c7635726dcc06325ce022a6dacdb71b6a191c6dc4d95992e36541ce8d9c9b3753fc6d78d9b070e369aa7fd4ff1b3a0e4c6cb54ff871a0e7c6ca54fd8b2621faa76c12f29d953ee02180bea9f31e342c654f784ae35e2596d1c9239612a459654f584ae0c0c10554f3814a0992a78c06300d63e5aa77d20b25234a448f2539580864e52a76c7250641533603584a501c1532ea6694caa9d7126434a54e9903224ea678c64319e1539e4468930a9cb195431f8e48a9c718f432986571afd538602189af0875537e24c94dd8e6a1ccc35c54db80c6022aa6cc05902654c0e01e93029233109c48c54d7892a126c19a807f151d53562fa85f71e9d534e9c094d1a38e2702a67cef523a23dfaa21c059026e04d417b9442a99b5334a6786570c9235eaa67d4cd1b02194473b54cd8ca619643268d78a997532ca668e410c9e3932a66c64b0caa390aa65cd5f1ac2191c6ad54c9904e02fa4abc06312ad531e14e86c70d1153160e485b4a987068ca5594c1a40215a2a5fc51108bd52f60358454a977101c163487181ea032a06cc285056e0b9c439887110ce472c06c941282c702ac056823f02c5114e0358452a9734abc08e83930ad952de3b7856ca96b11fca59c05724dd4bae2a192eaa96323842b654af90aa23920b2c165061f0c3c09954ad8cce09eaa55c03f034602f2a54c06908a5529e0ce88a7808602f233dc4270086133c0d180bd104e20ac4168887244e47fc33d84408f430054010854d0362063c3d080d10b12100c1e388a6a94b012c06546d9868a08a227dc14306960564421884524862b7c27d86d9133d528e2a9818ca94300cc547824506851d3e3a78751093d527e00a80230461527615c8278a8ab01042fb9454a9371d343f58796a9331d2c4e65497879a1072a4ac0792435524e3848351073e22b2a48d13d0ed24502a47c07308be146405549e98e0605644f4873aa91b0fac209548b87b628d2a44c71f1469521e0a08982a90b52146b08d5d0c6a356aa42d4850c9e190c71f54859c9218e47214a5b8fb20d4c39d8a5b0825520e3368698a9031d343dc4b198a822c62a22c1cb0a8a511406d547f8a8e127aa3ed2750efe1612a3dc041053e02faa3cc29f28ef17dc8f348c38852230aa3ac40b0f7951ce262936aa8af1754a2b54718b0e163429f876128df221c480868894c7298c2d9840b0f6d51b63368694a74719b49d1849ea8035004953546b89321a5aa34c54d0b0d519e24c8586a5db172c976546580a606dc068546389b6139c9b6546183524a9aa2fc54d031d4b9e973881ca8bb47fc2b3536b8d3a1a5c3a7936aa8b70ad407754598ce219bc27884e10df5204607f85431021218e431890a91874ab433288c2945b0a2451654578f121612a2ac68728a7470c05f52ff81fe4bfaa28d1cb10e1097e0b2825ea89f10bc5b2544d83d601242fd91e123e610f2942c4270bea1b44942544b804202baa24c55303c9511e33686bca88b20f44654ac783aa2b1aa0ec7232839081e0f58206a88704041a1538b807a4e2aa20d2b1111150fe004808aa87b199ca1c53c1856a4f02a1dc37d0eb6127aa1cc6d1252950d614b9434a86f07aca02c049280950d633292c927c950ce8f98206a86300cc0928230a7c30a149f0542f904a022aa16d2f508794b1614292c4a857178437d54298aa2153c9fb54278cce0a149648686a84b01242fe8440a84725043d3542180d6129406d48c39172230aa0fc50908bd4efe48d93be9337151c0db899aa83b088c926541b89da4fa2a0cc1db159d505e15e80dea82b0adc13a54138cce0a1413b5411856e503e3338276a81b063c9cd818a923b01cc230891d08bd502e039842f08fa48b2a04c1b10195501e19e82c6a80b4c9c8f991e0a807179423253c7a78e1e823acc5890b0e1c743a786fa880b1d6420287b6a803100c0c75319808e4c629ffc1d5159d4ff64768770a7f701f4315845ca7f3155c2aa93f78bfe181437d53f5903a4fce45a92aca7e320d4481816aa7df1abc9f6c91510754fae27293e988ea49ba9f3c2470bce07d29f2c5fd02d5476e2e3858482d719948ed416382d6058c1a153e3894e221a9f0c66724214f7e1af831ea7bb4dc406153db88020df29ecc43715d14f5e16082c306854f56271936ca7a7209c45a882f10da4ab400491e2a7a3151c2e38586a79f07640ed8342a79b0b5469453cb835a4f26081818ea78f074c9e2c49f031e1d6c1be53c3903e20a495253c1839203c29dfc9310ee14ef6415922724154eee10a8032a7730ca40f053b78a8a05da9dac5d50b092c260b48b08a76719a413b53b180ea01dc1a1527783a649da9d7d36d093d21fe25c84fb09aa21fc46c53ad804608ba9d5c16902c20d0a9d4c42f23ed491e0269246a74f01f41a153a582060134274816702694e8e2199338a74313fc26251cd81b6473405e539f8cda47a605c91e8a73b162c0c7939b8806229a9ccc25923c94e5e0318088a72b4dc405e53938b7e159a9c8c2b703d6473a087c1eb04fe080c087880aa71f0a9c9c6c05501a14e2e8f0886111624bca9c4c98d25654e1e420882ca70b0a5405f490d839624329b7d36f23a14e0e1b18262a70312a40e580dea6ff083c019537d8266) (ReplayFast.packedGroup 6 0x1a044e48a5107a2070a139c13f10362b041c683e704e61b044c7835101ae0fdc5ba42678102099a360c273027e206c56083e7071a0b4c06b8b7487ef2d5c09f881b15820f9c1c6874901aa1efc20988a111da46fc592830b8a4e12ba169c533095d04fe09f876101aa2004139c5d901a904fe139813f14e109ce1fd849d016e286c164413f96fa1d143b080d50f7e127405a83f716e21a5451c894115be223c47682d314a209ccad482b107a20abc5608a99070a27240fb870b0ee627340cc830a81ab127400b801f004e02dc06a813f02ba2de44a68b7d0f8e1f043e28ae716ea2d5c4d88363068a14c429685230a2e29c454c8147131e2c1459281391682117c371811703c62db436086a921d1253606a813f12c20d8c4a6496181aa05745bc8ae70fba2dc206ac0d5070a02e405b9099220e0adc1b88a712b322b0206ac0b7213225840c995b7093602e405a82b714e225d44fa903f220e072c0ce80d522ba455c8a285cd15e9258689c95b714a2127405a89c907ae0f74ac78a9916f22b9c1a3870b12c20adc538897513ea25e418281f70d2a0aba4bcc3d715320d1c56f88a1291925864e480b9016a005c01380b72016258407d8485088e429c02188a71056489c22084c72b8e25e40df55c789362ad2423c14106a2211ca4655c58a5604caadbc27d093a1a5c05a95b7050641baadbc0b5052240fa139c81b16fa20445bc80b505620abc1c283bb078207dc5738a9907da0d1c3858273060956a605a95a8ab6b2944adb95b4ab871c2c4cf55c1817202d40e189c9071649b2adfc705060956f638f924cab6b02d40148017046240bc014801714a208c4ada55bb825606f2adcd08b06e2420aadbc289016a0a2c81d55b58522449aa91c7052a45566605c9598ab6710243dd556788020e0a98bc4010d794a96535924492af255c9524a5b822e530a408c0b9078e490213cc045102109ce56f88a1082505ee90691c904f209d4248800d02f505ce476892482df12acab340d78dfe296a06ac17302de05c42138043017e20bc413886d2396035498b848b04f1035606a80d7100e09cc44355b188125202506c0b9016e077c24d8a0d0ff21fb42d955af867a0b32098c49b017202d40de81c3026216123d4c74b0f5156b605c80b507b616040e153c3806e018c9e1808aab570d74391821d064156a61e582b0ab4f17b49ca55a58e9616543d455a386c20c7aad0c3610e324932444c4a51111567e1ec858aab3b030c1da8899913220b2159c49d016a0d7410b82b3249a1c8c38f869483fb1c9409881fcab3720840435599880248faacbc7950d314c5e06f80dd001205c413a495f85064c5a4aec95f12ba00ca3a1c3670fe21d0a0b1c40702c5555607c9554ab2b1e8c27c85b2ab271c541655591839627048e394ccab1f0f4420f558da8a20b9aac5c1bb2ae556260d880d0ab0f07ac8f1558580824e12ac1c7930df516de2a385b6ab0301e401945b78b9216daabfc5090c4e0d0aabec1a9245d55de94d82bd2aed4a7e254929eaaf70adcabcc9212aef5144172557380aa55caabac0550546483aaa8c54306e25544006945aaae70a8c06843b388220ecaa4ec669293955c615b82e4aadf0d7c18d425f809e097aab3d56701b955b62829518aad701cc056529980d64ab28eac5432aa1022694c823700c6036c01b808902820fd48ea5569892e00ca8bfd057051a45fa7c9c0151f25559e41d89150d615596011861108c14e6601d9398a553128c9549540aac71abcab0c86f122d557e23d955d80e61182aadc5e10c515566144935f23a64adaaabc06d24355556025920eaaa713e4355861908b94fd68e5929aa3cb01a423693f523c9485615e848da42a03021d9c76d0765003e246800f091e55441b8885310da09eaaa8c371033e05eaaa7c1b1294955361898228aa97480406053618c0e180437d4b4d8172155c1bc8b4c88a71294229488980d6472c45a936101b9124e333828f06e2124c444878710da05ec00694acaa930aa406755398b9a12c2a47c485009603e4a479538a8b74724906817904ea0724a2d54c5808610ea229c8b5239601ac22980db09f25312aa3c5d3095d4cf62378063267955162e9954388f212c2aa0c06908a954fe2e484b09227064c489553d887623842b3553b8bb212daa9cc47b2a6f03e425852f78ad64bdc47255358dea1b8c2f0844709ed54ce08484c4aa63174425754c1a982030a916c42f08ea48b2a97c0792a5b10bc916552b8f161a72a94d4c10181549e2a3945693070d2c4c15525828a23d226cc55f0e121362a91c34d0e754e9e03d93a6a8d306c4a34552186d25474a8fc33d04d15476050836902d9546e0ea81909b3b0dc46ce55198a8e16ca8eac35523a9545e02b844aaa2311e4a88551580d211ac0445513805a006c09c527180b249c411855118a0a14d2a86c0c70561380625c84d4997f0ff4a864c53882244d261eccbf187a04540898e00987b314c61e4c57885e127a629cc530232315aa87c07908bd21fe0a2887eaa1b0d9420e550b977a193c5d74b4d969a063aa84c47508854eb600a93acaa0f205418455059056489c979c04925e5540e016822e97fb0e245fe550189f253fe2528452997f30f46588117197d4a7e0e5929ea9cb2edc5dc843717794b9e381873a9b2f15f438e87969b2b102c3dd4c998376))) (q (ReplayFast.packedGroup 6 0xbc40218c55105e20ac4369227087a110426384511d5e2e6caed8e912ba20a0c8e981830302198c522849e9d235764141846f176203dc74855dbab9a17b49c28f1c9d5f0bc4179846f050609d475782b52aad1146ae685ed00864e1462a882b244e10f421382f305ea209c4038f35173611426ccc5d30b11247607b891c88a3018423382ef03263c7477c810300b20c4ca6c813b0a260a0c22f8d9908a23cb2aebc1030356575aaecc1032baf0164189813aabab198c8e9533b8aae4ceaae9c043087a26349a055d185ea0bc41798043084e0a0c9a0882f104e21b4403827500c20ad407851d385e20bcc02191d2ab9f126434d559d85e20bbc0218299034e5672ae6c2f105e6010c34b866323a70a0c8e955cb8a021beaae4c01d006208a2186c30d0455571e0818190ab831c8c92655bf8dc21bbc30955b78f1652024d1cf1113463cd2241c4a7090556d6234843cab5f187436487a51cfd544638d8612a9eb1b243d28c32a9c7069c9ca5445862608aa506c04914194b7e02294f4a59b12a4a2251eb808e4b7a4f4c28523d525e614292cc874309fc4bc41fd8e2207f21c8c3a1072124362a2890c86b30d644f454878696521aa2ac29f28a94c7e141931e935b1b1c4d64a7f807629fa098c7070261003e008800ea9af1734a88543d850a50f26b0d4e31ac105960268164a92f0ccca6b532b86b6525a993c049264d177e213932a885710ac2ef52b3808e4acaa5ec34d2b7d1ea625294bc87e70fcc3d454a581e65292a4cc3f329314e862a793a0a837016ca0d52af83324aba941d283087956b60ed840901e1555e07b9556a9db0d7ca76548b8e3e522aad4c2f105e619a413d55a5a38e05f29c2c0432709566661b8c150fb230e2945d28b0455564605c854d18ad553623492aca3a702fc8e9827aa74b06b49d2554182920792a92c19b1e454e460219391105e4d02a62c79524d94f9636386aea70b4e1414a882f10c24f92a53c9010d15167e2a0859e861f05a418754898e4618324d1c19d294e268c17a82f125f5235e46b86b8a8f3013421780b90206559401954338bc246c2a17c47d248d2e6e02182f505de52ac2678b9aa82b0164aa6538980864e24a5553e585e60bbc0208208a72321b414193909737068c5cd882a9227531448988a69327109c4c953c780ae0342565c1ad15954ef6240929294ff0bcc1778a7ea73b1b44343539185e20bcca0a538b8ba612c29a3c29727c9476e2a391daa4db15340d9858aa39f0aa4907416381ee058a8dfc541298523964728831295543a62de84b0a14f01ac9a3500b931a4ada62ac04326812df607c94a490d321744344b7983d64e2a5bac123006515ce2b9849e96e3174c25a4b6d923624c43b94b2988622ca25b2c03d05224ef405f4b4188de2d025abc6392a812d0612d894d24152c9607a8b0588f212ca57ac1b10a9a02d44388aed803200749e34ae7836e040c2a6939d28c12b0608c8c54953311cc2594a7188fe488a528c889103915c621684e10ae22d92520c5ed24a528e601b908724c64a22450c2591141289e21485410942221a50dc5ab0f71230e23688c286ff17b42214187830e0dfa506d433087927d612a827f00c600ec4bc808a82b34c640ac49c988de2bb24d8c05709ca49ba06dc4a901b5263e02980d092f320748e5881f10ce4e424b0c2b7239d2536a1788b2928715049f1494188da4ab2450c1eb28f1227e24084b290fb0a54061416380da2e140b19556903703fcac8481782060622408c5070b691e9e35a849e8e8b1d243b943f78e1e267a1a9c0b9016a0b3686d926c84e7164ca9241fd8232158470041e78e4a04bc9ef413f8e4a04bc43e41318752080418240d5817203543df813116f2079c1c29241158209cc5288389071e0e545738a9913921fdc09f81fd29122dd44a18b25131e249c159c35925cd09ce0f3838502622de406a87bf04e62b9c3fb8b7116ea04fc4a189270caa289c1599523153104fe05c813116f2079c1c29241027e2b02139c13116f2079c1c280b924822b041c38a990566289c1708b7083cf04c45bc80d50f7e02dc1fb8ae70e8a079c5be881b0fd22b045ba8b7104e60d4c45189270e761c1432a863b1532289c5b683d9048629441368a71081229020f3c0d502622de43a2878b03ce2b0440888172b69079e1fb8ae707da03540988b790e8a1e2c3df80b9016e09cc3a5889f111a24f4a4c87a90f4e163c34f88a114e20b344a089f5080e56bc0f3494182622de42ca817116ae2724ad695b4859b2284538874b01aa1efc1fb8ae707da1d14139889f127a1e9c34f888d293204c45bc80b707ba2dc44e486a102e22db44fa824b080e0b32450c74b01aa1efc1fb8ae707da1d14139889f127a1e9c3528b708e8b2dc41fb8ae7017204c45bc92411582035405a82df14a20ac43c495c08d8313a418f43f781aa04c45bc87f913f909ce1f3813116f203543df8413068e2a641ec8a5105be2dc209fc13116f203543df87f90fda28345ab8b7d13ea0fccad2413181aa1efc09f827315ce1fc45ba8b710dfe04c41fb8937124e1cec1ac83570c76194c4c78a2716da2c1412180a7246504c63b0813f01aa09cc57387f310362b041c2839307322a6409889c887ef04fc06a827315ce1fc45ba86ff16e21fcc5ab881b15821d243df80b9016a1dcc3b8855b0ac6) (q (ReplayFast.packedGroup 6 0x5a3623c9546ad17176425a568988f212bab1ac2f72c695a1e30c92d2ad0b11bc2348ffaad0721a410356818ab2127ab3fc6650bea1b0c94156698ed659a24c6d2b7131a4acab3ec4a9110d59ee3b49668acf30d1411752e583d64b92af7d5ef105d59de8ff856caceb1bc43cb52078d9e481a96cd2d9263159ce33286c50d0959c633286c30d0959be016801b027559b62a38452abe317f4af891fcacd7219c13b56698d8a1a22b33c1a101854dce2f6937290071cc43998802aaff201440087410f5e4e9c22f957f08c159969d3952cacc719943619294acc312acb2fc2bf125f24bc05f565da6760642990c0bf105e209c43691cb2642503a0bdc371033605ec989565b905222ac489416982d213bc29e49f189ce27c2b2cc5d7095d595e02185850b12131c0c98e88acab15340d98588a72301340b1442b86264e420f7c1ef08554e8e0d693a2aca70dc40bd5651847e293ab27c1b90b1959360cd9134a9f306e4a7c564b8cca1b0c90355b5808617d4ada54b7899e1504a5b56498ed22a2ab23c46b0b9d2c2602c8b08ac8b128448f564384b6479292ec04324ba4d02ae3d5c7105d590614e85f508d22462b1fc43303e600cab1ec2f7027150d60219289286a20bab1dc50b0a6958e62a68190ac6f1c6c30a563586b60d0ab19c195219147ae2a191eaac631d845a7562f894e247ab16c37129394a4601e920b04b64a42b15c4ef063204e2b13c665288152beb1394af25d52a5654a868cac534c6447096278a86133c0cc856886230c4409b56258cce0a1494256238e6e1ccc2dc562185361dbc346561f857219a40f592c2ac3b2304487561b8ede067c2b556198fda3f5ab0bc1e7063e1c7c2c6561587f6106ab09c259040d584621e92290d15583e3328942ac1b1d842c655f9a3c62194afc560b8cca128c443543f807a47f42fe829704aa22cc5068825287d4b16213866725894eee14d876f277558261ff87baac0b137cb025551833e5542b03c75b0701581608293a085670acc32f5603903e22ac979560187b204daaffc1f30bd52d3e3338b4eabfb18642304af988222be2afdc04725091a263328688abf30ae414082e6abef1adc23253c983524f22af5c6650d8e57aa958c4a3256157d6a4a88b0ab531b44ad452b18c3a4ac2af9c3d7045d4ac62fa86c70cca10f4941865d11620b3c958544d84fe5132a03c339280d57c645895ef94d61a32af6d20d282557ae02485fd052e4a0aaf4c2f705f608baaf3c5f512c50c6e10b835d07ae0c6aaf2c5f50d1908ce3d68232a637012498d55e38c9e30baaf0c2f705f61b9c37b860d045d577e30e9200abbb0cdc0f055db8356063aaecc5ed23b134de16d82d11a6d57560a48342aba306e42c355cd8cce0a2c96d55a98bea199c14295a9000a4a0aae3c9152401124e2a1819f092556a69f08b03282548063349200ab3f00b4114559d85864962a92c5fd292b0a5c5358667292a4762910c29b24410ed60ea83b50321476614291d8a92b21b4430820705ae4b6aa1aca6b27c14f8e15a9494a7970ae435853bb8cca1b1ca374af985361b4c3b58af90d112b9e7d581a90a9a5194acf8ae6911f0a5c333888ea767109ca1a488f911e4bc29d1c54d0b15223e58192da9013223c4045391820606aca6c538583624d462a6818ca69b154cae352f18bfa0a5c343526b8eb2127a900c2b90d5d474e1fe8418a01706bc0f04fbf8352205a7afcf5b0b0e1e4c93a4f5b8b12163427392749e9315349e54f35816e01b40278a8e91fb23f479a81a321fd3cd647e90b29e5b089c9dd4f2380324d3278ec2f705f608c278bc06126a23e4a788c0bb21b649aa780c043033a3abc773d20101853abe2a1819d0ad53a8e24c86989d371cd439b807908c93a2e74581a7034642fa745d13103424312744c0c3131a10ea6ccc5430a823efa2d8d31910964baa283d00b2631054e2d585b10a71040603a81d90a0e04040b08152973717ec0f58a0c96af1cd42324a7f83d64eca4d1c6950932161248fc545110d22662a0866927c50ec64158821104e22d42508b570b9d0bd617b82f907c90bce17e82f9031d0bb6891819d21ed06069c88ee7123e060413e82f505e20bcc0218427017e20bc413882b10da226c8e48807244e01848e982752b52124433182b52aae03c40e4817d11323a6c17685ed25e10bb605b82ed07621a52176c2ed1d163c5c7af854d27450ec63c4876105e20bbc5cd83b0923f010c21382f305ea060413e80bf104e201c417889b10da0bc444c8f35134609d415a95571d3601a479182f107663cb47a4891d88f23a4244cc04305e6060413e80bf105e21b443082f1054a09d415a95571e3a29fc74d4181a722060477343af818622641d743b5804203aa0c0c0b705da0bc4177804303022474ae685ed270a247c05e9395105e20ac44d92271e3a11043038601098e366414c83af076a3a24208876124ea4ed47a44d9985da3a2caea927508d2127c2178f5a923f064ca928f231e2206842a68ef902062b2c0c781d30ba6247a5cdc4111e9124760c082f100863cd45cd89a3017a20bc44d8d990bda4e549c284671e3a247414c83b31e923a462ec84ae923b119c1768f0100b211bc2348ea3123a3d6a6cccf232b3a1d8434e49a3834e3c8a0c0c18123a6198cacb44518f2a06cc2a68d988303268cae685ed016e) (ReplayFast.packedGroup 6 0x95c7ea57518f465d5ab77c7cd2ea15b5e1c996eea91b0d44a4653f388d24fcaa88c42d2a2105a639f8168ac8b10a4b22562b80b258aa4d6c4ab1359561e13f9586839f18040e7540182065002184c711061104262aa8108ad9b5b5cb69466b80865b320f7c66b03dd4f1605c93c4a8630164a18475989321d62bc0d2c108795dfe3aa849ea50311fc940577d88de177abbdc827114d5de60319302ab3703fc0cc94d2ab0b03d425951e784aa00dcac291e710560024acd556b843655aabbbc7ab0d7104f635e86b9056a186409e577581ea4892bb9c665094e4f92b05c4292c15258623c952e87eb0004002896086ab0944ab84237887a23842b541cf83e618842f5415787ea0d5411b8157039d5dc61538696ae031b2cb8052a98c3a0ae4954576f91ae0b12bb6c6b911ae48aabb5c46b14a15da6286950eaecf121474854c78cca531abb2c6cb057a2a72992c2bd264959c6235888889db016c27654178956505aa9bc4812a6d26c623f89b0a4d311bc934565f8522597aaa7c0f92a9d10e62fa8665084e240c45588c1087259c296ec01925b9480e0d19203256d466636886d523314a663d1859c91774a6445d97638d86187433284a30d5d57ceaf9822caec310243db575f803200840565177852a0a748bb575dae360b1abadd75524725d66baa9758aeaf5d6c91c97552ead5d6e3e487d10f8638b2bacc7dd1d0d5d563f187cd2ea95d5e3e487c11c515d563ec8e84aea71f4491c57518f821f2c70f561586c658526d6c7c90fa236b297cc04325f21102ba7d74d208745042fb9042ae9b17d42fd9048a8a30adca28892089db11fc276574b89e62b9aba4c42f016a06c42a685d30212127c3d087590bca1182ba3c1cb25d6471ca1044ed89da49baba2c07d2dcd5d0e2a681ad0b0d43a623390e8a4db03dcb574cb1996249b2ba0c50b0a7152de0d294b6a6430a7415b9320ae7f154c05c8c56ae7b0aa464c573ba39647b2ae8c5c92ba15ce600a807d2612111ab9bc1b5245d5cd633286c724415cce2a7855109321eb4a4186970d721e14a15573185525cbe3c59482abef16b4afb572d88fe551ab95cc91018e2f82b94c03701855a760d79572ac3f091c2f3862c996306e4081969d1e9132be13f961e86130d2c08b8308992b18249de4391992a0e44b948caf071232c2b94c39b071e32d2b92d7252e5238743e88e6eae531f3c3f38e2eae4f36b43f38dd4ae4b1f8c3f087c91c415c8e02c831304615c86827901303324092b8fc7c1182517ae33785eaa97f149ca5f571d88d2429ab8dd21b080e03aab8cc5a5093d5c5e3c49482ae2b067405e414d89820534085571381ea2dc206dc06301b5404642a886f20215c4603c846082ef21340bb570f8c324802b85c2552e155c36199832704d25c1a8f1c00523c55c2e03183a129b55c2617d82f700b208bab83c2fb05ee01541538228acc30a0cb305581816e0bec17e842f2b015c16336947eae07095c75040838012020ab80d1e30572219643282e4adaf02dcb6b56ff85063b72a28d45105c55bf62bd96fb8306070a766c28305023b32447c2b7111d5be63498614ac7306bc17955cda38a5732a24c2f905fa58e25ffc11717fd0bce198833505f20bf40c4944905e55bde0b68538adeb1d842b552d785f60bf421792d6add706c4b7543b58aa60ed2b6bc06d2dad5bce0d996eaade301340b3963caddf1c2c3a256ed85520342b75c54d05e50bd60dd879505520bd2b74c13506be04eab73c5e50c5504262808108a7e759fcb25800127e62402b72c26b2ab6184411656e38206070ab5dc7530f354bd697a894082130424b5d561786be585ab70c5c709fe298ab6fc55303aa16d2b6ec7610add5b6e2ea87891346518c34a494180d22502aedc1032bb5230e03484a3118559ce01d825923c950263b4967295db02dca04854d03622bb2b6cc71f06455b5e2168051151d5b56242816291df215447751bf898e46faab1c6692ac629fab69c0510902058ab68c28b0522410ab67ca4303fe294ab66c041007e433a2aec28b040d10e62ae8438a55b243c48888ab117210f400092acad9707042e481e0a63722a498d55118866125c34c95110d2d4136143904c90bf210442f53698d321a743378612a21f065488750bb82924da24f2c6e513c92b4e569819b034e42eab64c7952ca95b1e3c69654ab071e0cac156abad564242b62cd611c9a391c3218d5ead8705d40bc800d092209eab26d64d22055b0623c85532d4254b40eb93a6ad7f51240c756bd87ae04e2489d66d0b92209c4548912ad77136c26256b98a8e2822b5bd135034e454ab5ac4792a5953e627494f8ad67153455bc4e9156d0926039847b08bd046ea5082490685020e10180070106046ab58c28d2271569e34e8ea32b4e1622281c50309895abe242938aad5b0674596566d8b9259b2245c48909164042b55c1a721155aa602181a71dce5a9e3b68b18ad4b172425a56a38932162ab30c6692cc15a862e68a08ab4f064cad3569fa2a606748815473a8d651cab4ec3c302755a6e1449126ad331e5434d4307860e3f2ab4bcd6f1aea1f446a7542f80e650bab4ac3ff0d7958f617e963cad27121425952a783564a9ab30c0432cc15a4617b82fb045155ae23d956aaa731214a9c568f8bbe3f2a4a4c0592bd2008c03a8948a7372b2c7a4939b2745))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c0918d7aae43339c3ea87c119f15b163eb8cf6999f1f546674e4986be3922b26c1f10459443e24a858695a7593481d488391065b1456981a3221d5b164419720acbf12ac332965ead7f45f482581a321b130866138c210b362f328c1c7fb0b1939ee39887330ff933fe67f9183226933fe3b6876b2321339e67b8cfb0f9233fa667ccfb0fc2339a662ccc3199e157c6624d7d8a620b4a6b0c42d0c1933ce73d96c51ac2190432c8d7c92ff25fc4e84cf199e633c4645863b191933c632a8cf099e7323c67a863f19e540661fe9018a90b16e463791329993332432086591915332664086431991514639983ff2c694e46091963f04824d56217862ca0570fec39a824b2c6939eeb628d611cf619146c05019ad7e0772806cccd191e19146794e49825605b2723c6bd09324d545b048d191a25e5c72486471c8d39de52b816c9ceb04ac0e34e738bda51449c84e43851e412a441ce43110640340cf90189107065c4414e4383422b4a6a4c7c11ae90e561ca8c7d19220e5c63c43958b7240ac68583ad072a35226bfcc810c9e33326bbcd77290935ee18f86e5021526a6095835313a2193c4d44d779aee18dc328864d1afd35de6bb86410c8a35ea6bbcd770cb239d271fce3f1c8639cc3298e749c87190431e8e769c7f390c71f863b1c815e5e324864d1cf55afeb5f8188a8a3193c3238a2ea72328cc5c8864b16ed46d69c891b51cee514473a4d5d8aca158c5914c1b8aca158c60d4cdf99b2337c6748d7d0c6e357a674c6390ca2391a66fccd91af239043228e7299b3336466f863f0cae38fa66fccd91ab618f46bb4cd98c66192c3248d5c96eb0d7c5ba4c778d321832638c3f906f931be6378c7119b2166c6744c718b2a164c66f4c6f98e231bc2c88c76994b01dc0754bb9993e2eec2af8bb8993f2f0c60e85611849327664f8ca50abe3272bcac51d08c2142a5bac3f9083109060968b74847b090411e4089807a12a49e185df017a20ac410882723960222bc9c675093d504e3b48b188763229c1d893949227151c4895371807a4dc455d413d80d6129409e52cb90ce4b2c15c801128251de610b8778847b08f4019578f8eaa1ed2bc1c5470f12549c2c484c70326264ab7ac4cf29854ff62df94c2a3ef02dc8fb4a0988fe12ca4a3c7890b1901ee2e385470a0a54b4504951900f6251a105d3fd12490816105800504095a0612b825b1fb159de37a86ef0ab1584e01d9612abe359dc4835543886a49caa30c03103ea1bd437785e92d01516e2d581e0a8a318fc6bd5391a72251446bc86351af9514632786431ce54e4632a863b0c8e35da939d273224e17ec8a052738bea17dc88f51e18ff212d253ac44f1ff127a62e884b4931f06d44c74261866e0ca4130427baa86457413d8fd301f24894abe973722ae441c89c89e922c21e743b78a752132077c0e58bd294eb03e491291572e6e44e4abe89e922c21dbcaaa827d1e963d34b69939128c24514233912b0da257c24f4c541220e555413e8b7d032603e47a58f4d019a44acbc181eb13d24264b69945b228a21648f049e983960adc939427baa86457402989e904f6455c91294652e7a03d413e82a72272426489584a900c60adc0f5825500762484a28883510b6219c101838704e909ee4f4954322ba014c2a08a752256095401d978f213221c407a8193036a06a49079139220e09f4bc181eb001e516c42c88dd040e17b4b7a827b10d61e1c95c81c9126603bc8a782b509424b0ab7ac663096a1a542de96f4af1f550c8ae89e914ea44ac01d82550952018c15b892103d609fca28883510b6219c103820325b609d42f68663070e1a5c154913894eb03349c780f5032606d40d490992272441c94f81cb106a2134bc192b893d3550c8ae916113d2455c2a0978f2256518453a9098a8c3014c43881a9220e199c3689460af1f07dc029978f213221c407a81b52f230ab4907578fa2c2550c8ae89e922ae5d2e2a08a758952018c96749e9a44a03d484c84a900c627a489582552f1e00ec8a28a752e96119c88381cb1b715e3ebc7922493d3562c89c89e906de3d24bc1554389da45148dd8fd300a6550cbc8920f019a09f45bc912aaf2303d484c9791103a472c94d91630b9a19b4b449671229d5e4607a90991393018c01e89c8aa8713b48a291bb1fa64584aa1978f81ea4264bc6c063168300f45a05543a2c213b48a291bb1fa61734aa19291229d4aa633492a8a8c3150c029887101ea064c0da920f019a44e413e91610ede0dc45a7943ba022242a954c6cb25514ebe2ae886323b14d962169429275d4d362a994612792075cb4e943aa37703e4a9c47a98aa64d3495391ba816700dc05987a8a38f19b49ab4cb38d7a1ae4125862c987f4d948e3929e91df154c504459fa5d623bc2cf4ac1987e04545604c3f987e045c659467b8a8212a433d578b89ce476abc4c2c301e15e1e25e84bb031d263e154898ea4e74ae49398274ac07580ca6d5785858249da4e6c7490ee2539c4e6477986ba56f23bac7750dae1de2360c3610d815e0e1b89106aeab0bdc1ae83429bfb1fa430b4dcf8b7e44c26e5c7d11ce1344e1d483971bf934363e687d11b01342e6858dcb1a1a166c6ec4d0b9b9e342c2c88d129b9f164c2ca8dce9bff0e241d1839b1bfd48e6ba892392eaa38aa23bc05108ee01cc057575784b6) (ReplayFast.packedGroup 6 0x25c9bf48f3839652ba43fc04f1f2602b23fcc099079e0f2c34e42d380ee0b4a2e0cc1b17710fce1f985c12a161fe40ce819920411fe6834819521e517062e087f902e22eec3eb8bc28ff330243eb8c048b832f343eb8bd287e72f04603817117a10e563eb8bc085a70cdc19f82d286eb125c34d42d3816e528490d411f834652ac9c3811e84c333bc669855f19c102661af8099066e10620f3c3f106e902761cc874481332dd40f3835f05ee5144bce979f06760ff413082d31af60264add809d0e3256841a2851f063e1fec3fb853302ce52142c682690b8250743fc83950cae0fcc65045c184d217045a485e503e64a2c34a82b08b8321fc66c8ce91919027613082d31af60264add809d0b811fe66408ca9059e326a04ec35f04c648cc04e8097014e087410787f911e619344e989d1006523ce4e580d500651fe64de89bf0065170616980992b7635ec130979f06765e740f3835f0b821c8c3fc95c08b83532c2e094510a5e1ff420f45c183ce5e74bcf833b04c20b4c6bd80992b761c7c1af95bd148e17043fc892b299633c41fe945105ee23cc28e8b49083e16e437a84330dde17943c48559093e26a406a492b82ce48ca479c1e72f3a5e7c19d826105a635ec04c95bb0e3e0d7cade8a470ff204b4a2882f719e2492c5a48b5d2c7d1fe6a2882f7043a33c44ea85e115a517063fc841e87e733dc1cb8cba863324f41f9409985a635ec0f380b506321704a458a350256392420f86e50e3255bc2ea91db276a125404c979b04225552380c6832281026603980992c75170618c81e7083e17043fb91828b830c6413082d31af6107c73a94650b82079c2ea858d0ef21c022e0c3190ab60984bcf83fd28a2079c1af85bd2c2e16342c394650a9250743bc841f0f7e1fdc63a85c11912323c3238c8c8b832a4c2e088f319ea192c67648f386ae4b9a2e0c92b11e61702549ccd70caa3352380cce519c61954643431986321c7ca45835f2b7a4e3c3ce87f7167a09843808a9318e531d62c78c6f2d12142a639c2d31af60984bcf833b2f3a51440f382f719e22d263168ad39c8e18aa549c35f014209a2380c35f2b7a522c02a80c9283a2f045df864717790c6672e812d06be079c169979f1692327c13083fd28a2443c91983192b4214cc298851f0b7231bc3808cdb10ff3224663865719d51c069c78701198a19243288c8c8e033ff48c7943d23490c6608681e7063217b48768d7f0a5e14745698c6f0e02335c63a8cfb19ba1c3443f47018e02193c6418c69192221fc6424319825a04341af81e7193e38fc18c938f18e6332454990ed1afd3326664900c98e70d7c0f3852f0a3a31bc6398cdba83a0342639cced18e6334c6778ad319b61bfc43fc55f10fd38fe0f3835f2b8243b46698cef191235fcb40852f1c7d443e0b38e5ca1db43b43289358a1db33b432c8c889cbb0d7c1698b491cb939d61af816d063e1c8c38c86e32ade015405a910f01a2032c10880a301265e6c2178d76969304ac0e042d384c25e7c1fe945116ea079c1698663093206340c8948b146a04ac7248019083e1b8437187190e4655bc52b93b51cea443c791827d235e0a9cbaf867708ce14bc28e8b49179644cc94b938d231e43b4afd91a49cc70a0489a4be997d22fd43268bf085a7079c169948b146a04ac72486e30e321c8cab7804f249a398c73a910f291e12146bb538d8ede456294bcc2d186a193cb95524d85a63924095956f146a1c8c0278719083e14bc2ea8e752996443e10b951d241d35de3168d769cc715342c24e5d96fa05b26bfcd7f198d38fe2af8ad399ca33843278c8685a75e745ba979f07fa0624010835f102e0c7c39187190dc6291ca2886bd083e1ff4297851915a50986bcf83fd2f3a51445ba835f03260b4c20f87fb04c2205c0c4818d063e146401084990dc61c8c29786bd15a7117c31888d191a238fa130c2d3083e1fe40c9979d28a2079c1af8d7b15a602d472e849704c2034400a801b2f3509860f382d3083e1fe40c98e5d092e0d7ca28979d15a602d4bcf941d1cc655bc917924d083e1fec297809304c2532a72ec35f03ce5144bce82d3083e1fe45698e5d221e507434a85d51cb139761af81e728a25e74169841f0ff22b4c72e910f83264e34ab7812d01a1397672e8e6386be5074169841f0ff6085c29794ca9cbb19e41564ad383260b34b5186bd15a64c8c611d41d0d310b4e0c9979f07fa5e74a288b7503ce107c611881705a60b342c694670f121af4569c2b115a6398c147910f1cba4412887c28f0336397481e4e63850a44dc72ec6c7252d39668a99135033e440a6b2cd650ac2158c72e4d659cb215947314c9faa2e50749e3445ba25a327c89e42d388b6107ca2882d30ff9116e05a8193184604b40f3835f2b7a116c9129465221e084412080931aca5a3403f4d65832621c222dc19306be56f4611812d08b6085c068445b9846064c1af95bd271e2cf405a812d08b6034264fc19f21f5116e20f87f706be56f4611835f283a532c108812d236a18b422d93909847107ca288a4706be0c7c38c87fc984300249614c1b8326306c64f4bd59aca15946b94bcb9842308c5ea85911795308e2c9859518455e7e1af8418af3b0d7c1fd8418a49b0d7cab7924d04821b8c0fa579b86be0904019956f009e05b2bccc28d02f55e5e1fe81e09af7)) (q (ReplayFast.packedGroup 6 0xf341308099079a027463d820f0a5e32a2107c099079a35f432c8cac813b02746be8099079a0ee410742d38f8633f2107c52f041e0b4c1368cbc85a719541368c7c841f33d46468659199502766be809907960f3404e820e83cf0fec210409d9afa02641e583cf013a34c46f286590a5e36ea04ec3f31afa02641e58ddf07e602641e583b91b460b4c1f98099079634b43a482f10e521c242b2809907960e141ab841507e2079c4488893127602743e086590892514428c8235064a05142978db2889302641e5852f1b7910562ec809907960d7c4f68d0e85a717642928d7d01320f2c1dc83cf070a0d7c6938dc51b3e0d5c3a484151b921f0416981e713da3422169c2d311211056292809907720f2c6cf82f11afa371439485d9070a0d7ca28851913da08d46df8d0907e2079c0a2880885a7249c16943f38a4a35f404c83cb07e60d7c04c838507720f2c6be85250bb2112420a870913da158c3ea86551a4624e468045638e1235f404c83cb07720e146d287491a22079c449893b013a1b3c3bb44499afa02641e583cf1a6219546f244158aca0fce69386551b890bb604781672b550b4e1ab852f0e761c0c37f86591c6d09868158cf0841f328c650865518f1057e9378612827f0ffc3f88420825f01acaa6411f93a240ca04fc8fd0e8a40da04dc75723e1025e813905303324052047c09f0a56027c097835f02da023c04c83cd0796027ca76809b025e1c9449e83cf0a4a14a443f8885012e12f494984f6812f025c107804f125625744a7856312d5029e02789a8811f023c141809b01320f2c04f852917d1023e04c83cd0796027ca76809b019224f43fc83cf081e0554832811f17ee2fc45fa867d027e09441758875104219345f4808f014e3e6209fc3cb17ea2fc43278bd6823f24f43fc828520c9032602a80c88137027c09794ed127a1fe404c83cb06be5474289816d0a4a026cb26815f023e04fca2890651db20a14b1a83fd0b72342c831413fa8a2454c79c829d2c6a0ff42dc889c823f057c04c83cb013e04bca8e94ed06be05b404d964d1f2604fc791963f0146149428984c7127a0f341dc8155023e4064a878d76823f51441e683b905fe06242dc8261023e23f463790c684c351442dc83cd0e8a31bc81c415f81320f2c04f812f06be05b404d84148247057c860409f8b82048c49b809f07e6026418983cd079e1c0416982610a62532a169c3f3025a0264189809f08920bb43fc90430ff20bb404c83f306265d32091c3f3025a02641e583cd0192027c224831305da1fe4ba783f3025a02641e583cd019224dc09182ed0ff20ee41e7835f05ee09842e685d920763b2c81f82d30ed25e5c8118d1f19de05c470842d3902e576c80c9277092a0b4a49bc2ed127a40dc2e0c09907e604b41e58415879a03421f9c099079a0f2c1f9835f02da170449e82ed206e0fcc04c83cd07960f3c51a809f06be0fcc0b68099079a0f2c2e08e77082a0bb41e78937139640ca49bc6830d02396c2b28cea8e8b2c7c80745c18096032220ac35f02da0bb43fc8099079a2df481d43f386be05b404d951d013e02641e585c1082a1d14398871907e658d23a2d51d013e532a2e0c345299505ce0b9874485db027c49b82ed0b825474a6549d1a27a068c86045c185da026418985c10e03028413245c1813e24dca65411f807e047a176c09f127a1fe404c83cb079a0ee41e7835f0b82274451a8a4702da146409681230626112438082ed102e4064a87969b053e447c7e192872241291e04c83cf079a0f2c4e88a35126e027c3fc8167148e2edc5de864d1781291e0d18b448e032f0c5de94e50e010bb6176829f2d3d28d65fb8bb10aca2faa4e8c937013e02641e589d117d1170649b809f01320f2c5f48099079a0f3c2e089d1852224f43fc915292731d240f394e7013924de04f8531095d2276685915087e75934190409f8a661fe404c83cb079a0f3c1af83f30146027c0b68313113a14bc1308a3501460a0c068847f04ca5d34523825b1f29227604c83f306be028c0b68313021a027c28e852f127a1fe41e583cd07720f3c1c280d1152624e413296811a5a191c69743f381320e141e783b9079614bc28e83cd0b822274a288931127a1fe41af809f01922a4c189816d014e3c8c49b963507fa10542dc8bcb03120fcc88c49379f120a7476c493197da2fdc5f28bef15a627445fc89310b220c6244ec099079e0f3429785c10a3a24f43fc83cb07720e141af8337013e108406487bf167a2a4c5f88bed17ee2f945f589d10e5e12e438382f10e9224dc5b6889d0bde134a59ec09f01320f2c1af83132c9a029c0b649399bba370c6d08ddb1ba237343a487031c021f5c3b988d31271027e1af812d013e05b2130cd6504c128d664e8b3d146a375a59ec5650ac63702523cb3d148e158c2af8c82967b35a46b9856119212b4e3eb87c51bcd2a4e8bb9065052e411a523cbd5190d28d62b08dc693a32fdc5f28bf50dfe1d1224ec49d2ad1126e24d84950065272e60e8c2d086e305a4dfc54d0a92042a4dec28b228124f62e98099079a0f3c1af858d025e05b404c83cd079e1634a7683cb009e24f44d4c25d2c9924f604c83cd079e1634a76804f025e0f2c28984db0a5614a44d4849b092a1534085892b127926a604c83cd079e162249ecf932c7e117c6bb492b809e) (q (ReplayFast.packedGroup 6 0x119c1fa90fb0c4e3ee407c8bbd819a2edea2690f68c4f058c23385ed07ea43ec12d803d0c4d2ece0b184671533440c1fa90fb287a56a47dc82b5056e555c841491987ea43ec2f6816308ce24620b1c3f521f6058c87b8a9920464dd41fa90fb1532408c0b190f704ae11bc5c48fb9177e12cc07b8bb724312a661fa90fb153211bc5c4948f1f712a660b19585210612cc1fa90fb21ee012407c970b1f710d563658bb282c717b41fa90fb06aa43f45c481631f72096c01e9371204624b484180f5019a50f4881492d925a536a0b1c3f521f63c54789804f02c6420c48c902301f20334881885b856e56a21aac85b06aa3ee242dc5ed07ea43ec237825b007a4dc481195852106189e90494da86ab0fd487d8f151e2601cc124804f02c6420c3139023008602fc4178877177e0d5405785192d11189e02780f92ad655521facf151e26189c811885b22061b4454c96d3277a0fd48414a99977a11cc313885b22063ee412d8bc124a6111c87b8265002a17dc54c8d5a9783189c811885b22064a744178a6b0da257625decf131e2a189c811885b220643f451c8fb92da6420c36893bd07eb17b41fa485b8c4e408c78a885b2d9a3ee45de932d21f92ef678a885b2d9a11cc9a582651f72096c313941b177e551c04f81bf19192a66a0d950909ca52fc04f81bf21d9216e8418a99220a216c87b934b08ce11cc85390fc90b712ac15e86cb0c4e408c12b80412aee55e41728fb9001221cc9de885b25a12a6631390230cda2a647dc93bd192a17b49bc90f69533420c31390230102096c01b80fb153212cc87e84671689189e23f862694a31294abd46278c4e096c4428fb88c4f22149118bbd21fa3ee423680690c4e1b443659103220a4d2c259866d21ee03d48fc8a512105189e6db92611abd118603e862708c12ef6a478fb908e6488cac2908300ae4fa439080b509ba2efc9f58bbd21fd2efe36a96890bb2441a5dec06304b611cc78a8f130ac644145b0944f24ae156c880855909521d5cabc82b50d792ee62869688976f0adc8414bb38c3a0ae4ab14bb1ab8e4d025d7d34b21f52e6e44494c896eb5daca6d486590ca561a5b6c06329b620cc8f649078a824b843b485bf28ba241a5aec6c72aed15e633392208ae315fc2bc8583173d13c6278857096931b0ca2a4b4580d229440454b3d8506478c9a04b3184b2449a58fcbaf177e0b845da4ad380aa032a549c7e92901291e1b38146946b0ffc9154987880e5752182c70b073e0c1236dc4b9022e135a36bc309130e260a26ac6d70db61352509c3db1669279e38c95a286c31c641b0832082b7050c0ad49cb828612e408b84fd13ce056a3b9c709133e220440c88d31276135436d8772935f001406149a9850252724bfc13502720c4c0e1495d8d3e1efc36487a50c2e394473f86410c8a3a0c1658d84929f03dc25a493d8a82230a465c6690946232a49cc66d0d7124c649894ca926f199425588ca92631b9c193953b028d24ae1448b9a913f0be417e85532a3522763d68b309127149c290880491230ccc19382692bc1221607c889e90ff03e4b494809aea25d6c71847f98dee1b9c17d82f7045208ac02e860c8e8b0a44768473ba6be471494d4729858e03ba381c0372c851c063e08afa8b8311e4b884515806e145405f4565ab0e21b441d91088ac70af425595788a2b498cb2344c19a8235141c98d54897b47645098920889311cc91143f5a3b2240448591cb241a20c41fa928887e721cc43392da85db096cb814261856e57344944099905e027453584c72c1a1a32049c60526c9023e1af8099079e0f2c0478723012605b418984ed089108562d6922a82171aec3db4093890a3a4404940c98192323c666865719e903260648c810ca63232064c6590caa332a04ec043135e1102049c701012602642b1831305da02746be808f07960f341dc83cf070a0bdc064810b06760ff41ff82150042062404f855b0b1a4cd4289826107e624c2130c09f0ab616e45e58931050a41aa10ac227090a02b2085c35f0841024e1af809905da0f2c1e6809308420fec2b2409386be02642b1831304c214a40478227042a0bb404e8d7d0e460f341e780930216126c0c68f2d079a25fa0c6c431085a162427b410b87720c4c39183cd05ee12f4085818d0841127624e8ce5199e338a24ec5c119f61f6c67a418d86760ff49a8818d09ee155c95a426186be02642b18313013a35f4047872307960f341dc83cf05ee09840f380a3012614d439b842107fa0ffc28a849d029a1304a51818d0aae50acbca449d844e085439182f709391c0604e80a3095d1276796849d093604b22e0c7e12d89098604c82ed1afa0f34130809905da0f2c1e6856597662ebc1678bb08ac7023c1af816724c904b63af8b28813b023c04e812d2b550d5e78a81951dfd0276292809907960f341e78357041e0d7c096835701320f2c1e78ea3079a17640b68b7d013a0ee404f89ed03190d5e1af8099079a1764096816d16fa02742b1809f13da14bc047872301320f341dc82f7031a15542ab83570e6a50aa2b1c35f025a023c0b68723088a158c30643f385220fca2b1c08f0a5e35f42f08cf2825b14bc096852524de0264189808f0e460f2c1e78449a6d2108a20ac7c117c50fceb19910287e310b434c861486af35f4679420fad46565a04ecd7d0132) (ReplayFast.packedGroup 6 0x3bac7748375072f0ebc20f43758d820e5a050c37517de10b484680a121120eac13f83a503d60b8450643ad892e0aa41d643a5814242240f583a506ea2fbc1d5842d211a47d45b98a590d262e541cf908b05521b7480443a5885a42345f780a1211242548fe88b106ea0124a4a4375885a423405085fb211102861d5842d211a10bc847837501420e9480484690dbb10b484680430db90e9610d827d0bda10b484682a3054e422c84a8667074a2fbc4c29282874b0b841d24985854e4254111821b085a423400e802f1dd63ba40239075130a2ca4390813b2b52031c16a8950930b10b421986e10c1902861d58bef06ea17b4216908d01421a6eae9900881430074907869b212a10b4846842f211e10cc306923708d21c8cae4825101423e8c01e94ee8143007401780a501422a344c28aff0272045c83a469b803a034436090990822422cac5869b21211b0624b8eeb1dd20ebc34c437587560dd48048bf1054e1b025f8c3ab06ea4024216908d212a2fc45fb43a5892a00bc4a880c713560e941c58a37142250349204bf79f4603e4af34bf1885a50f484646c1892e1a5a1bac6c11dd23bac1ba908b17e2104484c437597da0a941ba4bf1892e3bac77483af0d292fae1529722915f10b484685f514a51c0623496248d8310b48469095085e59048474657a12a10b42fa908c87570eac84a86d115dd0eae1d58a490cae0a048454657875629241419009085a423400e84311dd63ba45f6898f2e7a0dd483a9091099e4b8c56e43ad97da1a621d5c3ab1dd63ba432b43ab8d820eb41d546c184fa10b4846842f211e0a94a1b9088875740247758ee905560eac32bcaef075e1b5484c43af8ef61e1459443aba11610b4846849715ee1a5457785ed0436088c50a8a890cae0eac9ca43ad885a4234217908f075a42245f5827d286d0eb6217908f003a0a9ca4196e5212e18745754397915e0e5c84590990822107c1c98ab3085a4234217908f23662bec3e287c115ca2bcc23483998a5a2b621cbd099211622bc3b69091072e104420f83ad15660e644dd83af15120aacadc8223042e3d245748a1513ce193c57943af836256e21d6d08b2132104420f8a89072e09f4457876d21221dac84a842d211a1254219843106de0eb48048043075e064c0d0858b20ea13d4360924f0e010eb615395a123661c021cbd08b2132104420f88af0eda42445248283075a0ea41cb900913762a2455981b128ca279c8db87018e022bca5f7c42d211a10bc234908e97d7125c34c48afa132422c20f841115ed1a6e24b81931dd63ba44c781af20ea029c5f6869b0bda2fac457909697db1e043c88b2897d710bc84784a30a8610b484684cf008e10942209331115122be2a1842d211a133c023849723de17b422088af23fe15b43b0869897d315043b4939287e70fcc172484181fe150c2679319115222bc8e4884123fe52e211bc6990d2e1d842f6823697cb010c3ca95970d2a1b7613e93728bbb1c1c3a385dd0db92f562a0967c97a7173425a4bcd8d8a2f2e3b48a9528250dfe263837e969319945a44bc1852e09545ae4bbf81ce03ea5dec3d108392ede0e5929f0a8a56925d7d4d1253d121e0098e6282ef4a7c0e5854501fe05dc41a4013850640ec13e827f224e015400980a7035e0342009c283207609f40098baf2129004e13e8283207609fc893958b22a6015415b801301a206d4864959b22b209be233925680270adc13e8283207609fc893958b22a60154aaa80d11f9e06d403190c901fe00e412d94db103e207442691cb255e0374137848700252ece27c845c975f03d490780cf2e6e487c00a81bb219245040759153039216c487494ae90974abc42592b29533041454c4b899dd63a6c7994a9980b206e418984e3027524b62a7849e923312fc9b046b388fe4d2a1facfd3228a455cbbe90cc82c7172cbc140a7814e0a14881828320460a0487c898f216609f4aaa8fb9007209fc87b80cd01ea420c02a8c9921fe096c0b194db125a207c87e88ab263243ec239934a82c7029c13f90f7050a440c233846f175d029e1fa90fb014e440c0b1846f17123ee4a4790230086514c9f041639532029e1fa90fb014e420c359891921fa2ecc882866d1736058c8114b9b80862e6a0b1c163176644148f786b307ea43ec1538bb69767029c841891921fa1acc8534b858d96096cabb491988f2495c23c8e91220e2efc35980a72106440448c9105057a1e946f895b31ca1246623c8e91177e10bc359816307ea43ec33691ef161a1a54720968d27521d3c2fd855921ee1b94152879a8d67029c841816307ea43ec233846f17123ee4217955d0492523ca058bbf0a023a4430c90232202441c02180bf105e245431391050cda1a54b46815d0e9e15649d4462789520af43d286b2814f0fd487d80a708ce11bc5c4950f1f7201e45c280f7281614240e7d71b03c1029e1fa90fb014e03d45de40a782c60fd487d9023289a43dc0e791ef220a1b2c15c8a791f72555c5c280a72975073e1fa90fb2046513487b8043016e058c78a8f13054a189c7dc825b0a2a2aec87e882b10422a940049701220a19b40e793a90d2a4ce429f876121fe0b3497b85bd2d11189e1fa90fb289a43dc78a8f13009e5b520b1c91920462ecc313908301ea033487b816308ce0fd4a2690fa8c4f2ecc48c902302c6)))) (q (q (ReplayFast.packedGroup 6 0x21ec44687731b0a0ffc388c71129011dce92d94988e23007400b87330136127a36bcd2d081e0b441ef8d3d080219843db87a72902153c9274661881e361468687d30a5a5a5a2eec25b043e1a3c34995971a5a089c6a180550c121c6c2f685dd0bcb0a0c81945dd84b617942ee879b0de21d4c27b8d471ace0e3c08c9395209d17766af85dd1ace04649ca90368bbb149c29485211b02311c2ee8d6e8bcb357c95984cf1162359c40784f70cc214a429086f1188e35bc3cd85dd82261f9464683d51aa114de04086f9064e0cccb8682692d22016429b8ebf1da2096c2ee8ecd2b2e1e2c27b8ed71dc2133c36a8d668bbb3b4475f86f91a5a1b2c36a8edf1dc25c5c27b8ed7099e349a29bc33301020c9c134851f1e060a0c12d8d2d0daa3ddc3c58f57034231e43c481c68a3f0a0c9b845118e6e1d4448c44fd8c5a18bc2f284d98f661af226bc1390cae568226acd3b13aa34e2201c3370f5e18aa06ac0d5080619243238b1088072c343268b8e87ef12a41f5c541259d0db6a599223098e17b454a856c86d3128c955430186d2261a139c74d0e261fa43cc42538b064bba0fece8b03fa403c0d2903684971c5430641fd9d1640c20adc3fd07f603ba0a2c4b902b6233c26b41318262291c3fd84ae82831fdc52341318e32381438b8e390e26395c39e873f0262050470c8253070a0e4c70783f90839050638c8e050262317c1a587171c72045c39e82ef0e2a39143898e57028a0e7ca49887b1102206492188d309fa145c71e855f0fbe1dca098c73d0e32381438b8e390e26395c298851f1c7a38ec0fe8d1d04e6236c45281311c320d1c1f5839f06da104a098c7171c721c6470281fd1a3a1c4c72b873d0a6238f42af851f1c761bf40a094fd0232334413988d915be164c2dc87151c8a336c6f9824b0262563c6de424b860244ccac784d483fb1cf439f81fd13da38620fec7171c7207f40a487131cae1c6470287151c8a0d1c1cf830507ee07fc0868d632a3a30620fec1490a3e38ec25c87131cae14c471e855f0e7e1c5472287191c0a1bf4373873111022064469893b03fa134c668840309b237cc12589871c9618e46b144d989b2100e39e87191c0a1c4c72b83fd08063864707836d2dad136639f873d0e2a391438c8e050e26395c26c8e19073e0db42fa877489b332fc5de84d5877a333c6de42538e32381417787151c8a395c3848c5f022e0d2c4cf887b11022064921925511a624ec12984fd0a2e38f42af84d909aa17d43bb44fd98be1c242638b1b1c7614dc39784b9028623d427e8e010b7a1774250854111d21682129c719290e38120a2c3451c0a0d2c177814103920fac0a28e390e2e148c28882cb1c7a38ec2dc8d630e5e164c36b8e57073e1f7ca4688471146094c19246d78dae13ec899811319a20f7416d8dbc8daf0e141ce838719a2383c2c196ba828b0d14702834b0e221b5c4c1884515be22b4a49839b070e395c6de8e0f0e2627841bd8d630d2607fc72241418282051462f851f1c75336e1fd8cd786ce10821b6c36d0a62285c71e87df1cad0fce33383f299ab050c36b477987b21de2669c3630831333e1368e0e999b0d6c1e58418998f17d48a24cc58a8e162265ed3a708c932c612d8db8995b4ec40784ca9823204544be4ca3a18206548194ca181ea027a125c73504960d0a64fc93f23a5327635c824b0d79326630486969913587c3168433006532160d696b289c7138c27a90d299074a6c15e84ab27dd31d641994da98e7104414095f889b7181c9b684db28ad09de14e82b72642199c002800104ee471449042078092081a637c0f92d5d23c6b41958686330c644784c1b850a0a0c13f9048981301449374c078cda5374594927523ed01eea97807a930f08fc4c34c05854a1a725fbc04325112fc615c848295334a8c54c92b497df152c3a7858a9587399c73487d91c352a3623e86212ab9002e8e58665110e002c8f64a678c1a46d2506cf5b1ebe136cac144e189c249d493549858e6e1cd422e4195832a029a457c29523cd1b767378e710fb23882360c32d0652079234dc68f093d083e3ca820e8caf5af409a43ab80b613cc65843a5a852471a1cbc1b52ae50dd62aa9360814310b48468bef072e17b434d80a1072e17b45f7842d211a0dd484a83a50546422402495f523f90e96050839706ea4254216908d003a10c40688c99036a424483a84cf050a4b8c52640a1a1160dd484a829b0142125c24a8433005e10bc1d58419066e0fe41fe83fb03220e94adc90970572299a1d5c375212a10b4846842f211e125c219832b06520b141d293f3212d0e9631686ba872f10b48468375212a2fbc1cb908923fa22c402483a529290e5e5f7842d211a0dd484a83ab072e0a8c5d190088757007401880a10cae0eac20c465786b60d8c11743ab874a028424a802f07f20ff456181912b710e961ba8656872f0dd484a8285115d0dd6216908d085e423c234842d211a0dd48048043092e10cc0158eeb1dd20e5c21e88b310620eac34b8695267209f45f683a487570e5c216908d06ea402424b843308623bac77483ab0d322fb438d908b0df61dfca719090875710b484683752012010c1cb843d116620c499f43978bda028424b8eeb1dd21a5c34a83d3072d0e96b5580c286eb10b48468375054e42245f7944c86eb3bac77483ad0142) (q (ReplayFast.packedGroup 6 0x5c3a7879b07ea100c23383be8ea34bdc2df913e88cb100c233853700b2013c10f8055003a005c304868f0d261c6c2f6849f0aa6119436b8751108a23a23a8c7350e6206fc6784465802e1a3c00e849f0aa6100c233853700b2013c01a80150c121a4c38d85ed0f6610f49ca88f5152a23a428888a9032a119445a8e971e12250478743b18762100c233853700b2015400e80170c121a3c349871b0bda2c443a888e9093e588c76c8ec11da6154c0e491eb1d851d463a8871b0a6e100c233801d002e1d3c3d7879a8ea31c6c29b840308ce25743a8879b0eee100c23380350bda233a4aec01d002e1a6a467d42d076209c402c804f00aa1a3c4ae8f8d2d122e3c467901692bb0fd4201846700aa00d43b084cf2072215e2a085bf2a790fd602a903f0a6e0164027860907e90dd63a883748daf065442b43b18bda1c6c349868f0c1214dc20186d7076209c4300893b88f224ea42bc85721bd24ee5c786288daf119c42343b18b9a16f420184670a6e0164027821f00aa007401a8017002a006430086090d1e1c6c3b0849f0e9e14fc288879b08ca14b436b8cf1037e060c1e4965d1d964bdc7c28eb31ed60ec47bd46d7813e15549b08ecb1e7217760d18efe8b473dac0d18f04880714dc02c821f00aa007400b80150d1e12bc20185dd0dae0c9c1998a1719e6275424f85a308bd1b5e49d8781043e12bc20186d700324d8447a8cf30a464e8249dc055043e016429b84af0bba007400b871b0e9e1e6a201c21f095e14dc02c8055080617763c587f50bb9236e0c988830aaa50322eec1c703fa0322201c059009e1774201893b08de11a474988db1f5d24ee02c804f0c123eb4781846d11b64372201c5dd009e0154304840312763e54768846d11b6414249dc04f00aa11bc2348e8d11b63e5a201c5dd0a6e09c402786010d1e17b449d846f08d2100c46d8ff50e362e3c3148ffb12ba3fe249dc5dd04e2013c30086090d1e1c6c5608b8f0c5224ec2368ff11fd625747f7493b9276461a560c4af0b7a14dc01a80170c121a3c3b088db18ae3da429f8b0c92771c6c5c78629231a25748c545dd8a6e182434786930e3617b42ee8ac112762c4602a87b31da124ee00e8017095e1d3c347849f043e1b5c29b8271044e016402a860111b64d845c786290aaa06fc49d4ac184e201640278055006a182434785ed202a3e3475f843d11b622a480b8b8f116a233e4a0901e8bbb12bc2de853700b200d430487610bba233c7b68f0316223da2467c21f0dae12bc2de853704e2089c02c8055003a00d400b86010c121a3c3b088db171e18a467985230a62127c3a789d10a7e4d8497b855521be06fc46745dd895e14dc1388227043e00d4304868f0d261c6c2f6843d272a1ecc4548193116a2c6c5de893b0bba180446d8628927733cc2918531158224ea5dec53704e20164027868f1f62236c8728941171e43c258dc5ed271200d421e88a9116a1c6c349868f0c1214dc3d98271163617762ee8b8f993a275435c4b1b80b2013c38d8bbd16363edc7d988db2ab6257258dc27100b22e3c58d4bbd80b2432a5c7c6c91ca21e948634b1b80b243d446d894121d5236e00b80150d1e236c62b4b118a822c360d192f68daf1cd436b45dd802e1a3c62b94df0bb92a56138868f11ea1ae22eec0170d1e177462b875126c1267e97a843c91cb23942b64987a9624aca4c1cd850b2235aa49dce331ab218fc71a49198b7e4bda47ac73511d3007400b868f093e1d3c2a7936091b7144422f48a58aa24d82446c88d114a37643e48dd491b30adc85248cf832a2b0466145378a6e551a29ac7310a691b5e3988cf28a6f00642f6871b0d261a3c3048017003a015402780590a6e1b5c3008573093e144493a857706820cbcb7b48a58f9e1f846f3488d9bbe378c3e58dd28daf1dfc300871b0e62149c9b092750a3613121abc3571da505ee15c817a8a6f119c3c4879505f20c9c19888a50a6e3b3420d8ea51d763a642088d9c84e3089c00e80170c121a3c349871b0bda1b5c2338271111a211c452c54d093d211e0278846911b0be4233805900aa22343c587890fda07143d983911ead223619884670e9a013c00e80170f723f5cb8288478f66211629b8ea88f67016402780550a6e3a347498403a7123ac2138c6d708ce1d34399822700b2087c02a801d006a005c30086090d1e1a4c38d85ed26c224b4201849f0a7e14442aa84bb04e248ac46b833708f227523d7c059009e0154304905b077e3e523bbc059009e01548348f99077f1b541df42718ec21e2c3c487ed038a46dc1c89133225a08de4418427272a413c8129013249208dc42592d923d6133c13885931b7d100e3a6873300b2015400c87110c2e51d43de930f0f161e24b2e8403038a220c67846d78dae1dce3f584ae8a3f11bc28f46d78ee61d34399821f0c021a3c38d87b906621b5c9b04773803a005c3479719095d1c463f48a1706523f5a36bc74d0dae37f430b87bd080633ca36bc05900aa007400b85dd0dae1e2c3c487e9093e15540e2888301911b5e3888337065218b450b8cf28cc30cdc31688d68bbb005c00a845f097e4ea21dfc7810d1e1a4cacb821f04b634b411380550c0218240fb871b0bda14dc6af85dd077e0f546a882d10cc234f42048710877f0e146a1801d002e323436b8d51077e291c6a38d81297a) (ReplayFast.packedGroup 6 0x18cc31c8a2e952b0fbc525c6350c662e421f7c08d07de292a534c36b11b5292e36a8b9087df103c04684310e721f8c3f287cd04f62dcc5af8b990d261ccc3a6951126c20cc41f74a3f8e661d345944305868e0c124daca9b164e26445a1834b0289267e08b90ce828b045c0a249638abe271a4aec42d085e44ea49dc42d085e3d9430e8f7492331c5430946c9885e10cc314842d1eca1b247ba41c5806200740e248f597222e0c321c643145d23a6219842d08625724309936a91b7125c50b81470e2a1a52467c3270dce051a364c61d0d922e0a423cb8b170e1f64575427b84f62e545c887d915dd21164228b6316ce1f545af4845908a2e543f08b9c908b1f6c3eb8b9090831d342d18b990f9a2e42403ca970fa62aba2d1c5a30fa21f8c5d047778eee1f443ee8ba48eef2e643e38b948b472bec3e48af284f709ec57b87d515e509ee3f187dd173904463f18b6281433b9c2b5408d885a4514088808d0eee3e7c01e85a320de3b8c770842f2d0a09ec050849708621a5c34c95110bda4d843a68b8f133e41c23bbc111008610bcb42827b0142125c3bb86970d3217b421e88b310622094a7d90292d623af475d8bec8eef04442d1827b24ba401a2d1c777022310bc8a785a3090a0284088828308d2292a3d9c4a504ed1ebe1b896c288cb0d8c0f3442596462bfc256895a8143023481f842f229e09f42d194fb1056489c05095b522c1028605085a3085e453c13e94fb1056489c152932722550f2631d863f14650286046903f0792107c13d827d01410efe3198aea814310b48a280a1077e3f4a050c425085a451402180f701411096216914529f620ac41084b312b2119c17085cf090a3f4a1e4c08d207e09ec13e842d12ce4514a7d882b1042109407b83c8884b10b48a280430143028415b936e8793421c7e943b1856a096c17143ad83c6285218dc2430c6109ee217914e822340fc046c497003a1ebc04683ad083e0aa4b7683d50d3102363d7831b0b46109421783b104fa0a9c1549139229e3f4c13d912b00d200f42358255060607ac101885910c2201c41188b1011a044421d43b1803a483c07a831b0b4610bc8a78fd3014200f423583b105a20b6c63a91d0876311ac01e849714b20b641708a3f16ea0b221d6c3ad22721ebc24b83b114920f24559869715de544429b82dd043a28521d8c7af06360a9c13283b114290f2617c831b0f5e125c2188a490d321d4c34b8aef2a224d8416e832f067e09a450a43ad8f5e125c00e82a92dda0eb41e48698875b1ebc00e91cf0552292407a831b156609fc1368a69059211941d6970d1ea91ebe8b0831b0eef168c217914f25223f4a1d8c25b04ae3f7a18dc5a3085a007407c9555063644e48e782a30846258c2fa83b0863755543bb82a716fa03e42d18433085a44ac13d83030636184c39189548eef555413e85a3085e453c8b0827b0cce011c23492848bbb4f6456e427b84f6433218dc10d04ae17ec2ee831b14511b665b98a290caa2dda2eec3030bf62a6a2d1c42d228914de29b8a49071e2a2229bc389070e290a288c65512d1119624b873506760cfc3998aa088070b7452443bf84b614521d8c5fb22f50e4612d8b6c84e3065c1384375904240a2138c047108108de38d860c844f02dc2a89792844309642379602842308441108032843f0cb44da41c5ab261b620c3c05500b214dc1d8878b038e0ec40e287f7030e1e2c29b8059043e015411387351db23b0476781a519e1089e1d881c50fee17b438d86930d1e182429b840308ce061c5888017003a127c3c5827100b2087c02a860106ea220c2d141c58bda1c6c349868f0c1214dc2018467030e2c4400b801d077e127c288853f095a0ec43bd878b044e016402a80350ec2200c9b088e906ea12ec0e292410722412c11b9132877f14dc1d8878b00b2087c02a83bf03fa071c58f43f5899e5de21dfd1e10761061e1d8878b0a6e016410f8055030e07f40e391e1163d061e20183b10f1614dc1388059043e0154300868f03fa071c2ee853700aa01641d8878b038e005c347801d0c12013c1fa849f077e09c411380150d261194a2380f1030e0e447f091810ea30a0c98644658806015425683b10a6e01643c581c703fa005c347801d0c120fd424f83bf0ef609c4113869301ce4f6c1c88f570a2252121fac465077e0ec43c5840308ce14dc02c804f043e0154304869307e917763fb85a3927633c21fac0fb07ea5afc84f825b278511961df804f0c123f1a1dfc46507621dec3c5840308ce14dc02c8055003218242f683bf1e1a3c2c86f936111b64e521dfc3bf0c1214dc89e43f584b60a645eb43bf8806119c2f693950bda100c233871b0d261a3c30485370f660ec43bd878b00b2015400c81a11eba236c9b043b18bda1c6c349868f0c12100c233853707ea1ecc1d88059009e007400b9395093e0efc2d181a3033a3a5c1ba8fa68b4714dc02c804f1d663ec41ba819488cb005c347801d0806127c23385ed272a1c6c34986090a6e1ecc02c819d0bba0dd405343f587ea0ec4232853700b2007401a80170c121a3c3b0849f0eee14fc7b585a30ea11dde20184670a6e007400b86090d1e1a4c38d85ed093e1ddc42383748eef005c347801d093e14fc1fa83b108ca14dc02c804f006a18243b086d7077e3fa448c8fea877f016429b871b003a))) (q (ReplayFast.packedGroup 6 0xc142bf851711022cbc5a588d30972134a0fcc1c507be07e440c95a103720d8240cc1f9100f1d140e283df07ca042c046827b011a16041ed871f128a0bba3b1ca9b14b907e61f2808d03f209ec0fc8745038a0f7c046858102231c5c0888b5e8e2f1f9c3f28b90861318d45ad42ef85de2dac3e68b6285df1f943e98ba083f31d140e283df0216023417785810e2607e41848273059628943e98a3a8be30f7c0e285810e8a02344f085f08c6f2e643e98b5e8be328bc3f38a2486131cc40e28433086207fe467958283f30bbc38983df038a160418485ed0e8a042c046842d03fe1bcc7a7879907ba07e20ffc7130e6210cc21684312b062ca41398753100e07fc8b28387157e1f4c56a42ef861217b417785f115fe17c458b8433085e078c31b45f1838a1254293852d0b090bbe1848745038a0f7c04682ef0e0e1f7c3ee855b15462d7c28b81ff0afe2d2c1828b2f097226f444042ef86121c1c3a2808d0fbe07142ad83df021610b48a087630e2e283c51282ef0afe145c50e8a210e5e12e426988cd11aa246c40c85f106091c5e24a871686131d140e283df0216023455a8433085a1604184963716232d643f28b7686130c245ac87e716e52ad63a2808d156a2dec3ee8b72956b042c216842293b71f2c57d4745838a0f7c1f2810b011a2bbc3a28af704f60f940468aef0fb62b9429695468e8b10cc21684310b022b943e787e115f62bcc39982732b0606ec1ee8f710e8a292238bc2cb0e2e2ad24dec8d309a507160e2899f87ca2c4457741c5838a2106046810b085a52420e2c3df07ca042c0468031003a07144cf879d07b60f744de82310e3621043cb49bd82161e741ee808d137a29743f18a58937b10b44de86da933f0714484c3e5108f09ec046461596f618d442341c587be24240e282010c2a0f5cad0461584022aac4cf82cb02160c245bd842d003a00bc38b8b3713b6268430a84d7022e17dc87049db886610bc29981e3162e18de31b8b8a933f2aac085830916f628dc0ff86db885a447a30ac9a1085a00740178b3709ae267a184c433085a1852100c10b086610b412581f716f60d14555870f04022d9c2918b370a622684184888111a6145c36d8b50840302343f38b94838b00c400e8201038a0d141184201921229841ef810b086610b44ed82010c2b1c5430a49db885a56841b081b5153508064848b7b14c20804555490987be042c046879d0e26271c48487d116e61f441ed8aa30fa20f6c1ee8031003a1c4c4e3823114b208062168201223d24261ef810b0f3a0f6c1ee8031003a1c4c4e382310f2e1d342168a65155e24245bf867f1645271e2198d6092131c4c08587970e9a2e621efc3e5021602344dd8cbf1986274c1ef87df0fa6275c4ed87130e9a1e5a1efccc313a60f7c1a289b287bf271c66189d3197e0f944dd810b011a125c216801d086200bc17f8ccf12e204cc66d89d70f3a1c4c27b87972936270c5a6875313b6045c1ef87d121c2437c85c827d0a8615ac47186671211336e17f8cc313a632fc1f289bb02160234219842d08621d843e38cff13b60f8c8a0924f0ed21c5c86f81171385333e661853113a5330e1f289bb011a1f8c4e74cbf87ca26ec04685d3138e1f9c4e74ca197222e643e08b9498eb1f2c5c84c5f9e06560a5dec49716eb0fecb4a4b23840245ba58fc67d14a52c6e0b880a687cb0f944b38b118216023421686cf22812c362d58a5e9583007401781330a4a04ea54dd6d1228123668bf82911c850f9620f810b085a00941f283d107aa466454d836311b12a6e085808d152a2a6c5604aff946e2c5c3288b7a958310b48a04a9b8d9e2964341cb730d062e5236cce730db12a56219842d00620074211860d062a08a21f2ca95021610b4012919907ca23d446cc42103ce0ff413688d914ed23d6219842f06560d8c31688f487cb0d141b38a1707ca0fe42104a95821610b48cc89cf021610b48cc802f092a0eec0c783d30796007454a8b9515462a6c09989991946044cab990cf21c2108c2fb8b729537023429891df17220ffc3e08b98952b00bc24a83bb031e0f4c1e5810b011a00742c486d7026604ec29591df07fe2a5236bc42d085e328c65081232ae645ac851918504c2464204bc6d7012d2a5654a8a9b16d61f045b34a9b8f961f5c5d24a95973a2e843e28b6294d31c7427b41fb82e244320fcd6cf03f207ec54d4a4b95ee0234217827b15de0dcc3ed8aeb15ca113c28b8ae0940b28145d287d316cd28163ef87c716d51b263648b9d0fca2d9a4ecc497086610b434c8695054a2462474cba10f8e2e7246cc0f10572236246dc41122591cfe3eb8ae48d931f643ef8b62875b10cc21783ad15d519862108af28c870cdc4ec410b811a1b5408543ef970e191c5b7426d892e10cc21786608217042c219842f1706078c316832b066e236c73983ef08422bba085c73f11d2292c04686d5011a190c39f88e9079218645b98b9115de19041b18b0f021609b41998a048217023424b842d0d322e5410d87c12b7e098c5cc8337047e042a321c49729ba1b22136c69314b21c6c5f68b292c2a1d4c53b826d15910f261e48643172123a646d8a6906ce2bbc31f8a148e7f023454a8731068a233c46d8a690e7e23a45508ac10c7e1f745148693146d2b065508b73145e1a4c3228b95161e1f7c2968b5e9543) (q (ReplayFast.packedGroup 6 0x5b821ccc07712910d8614992de86af10cc21781e283f7063c04f413186ae02343ea839903f204c40fd83ff11ea10821abc399011a07e409881fb07fe10841958363069310cc21783c90c5a2e1a0fdcba10faa2e62098c3610a5a0d84291839903f2025c21783e503f604c41008b3b155e564c1b985170a6228ec5c68b55134a0d241ab43e587320d8452386e10b9a48d21b0c39906ce02340fc813f06c10e660e2808d07322b943ed8aee8733211c0e283e515120e640e2851715c2148c56e8097086e2ba4ac98a4b142a14c41a48981010a272a20ec1cb014d0f961a28846875b045c27d436197321f6c5b542398436108a0fcc08d0f4607e411c8ca086bf0d6c1fc83b9083909ee24b849506760fe409642398f921f0c5ce41f98f4602340fc82390a4609ec0fd835f15560d2e04b842f0a2e14b42988b51162e268421b834b16f6564c1b98a3706ae2e2a0fdc52305ee07ea1afc08d0f8608e4291827b012e10bc55185170a5a14c45a58b0f133204641a5959306e628bc5c18357810a113c4e5427b966e1f0c597423984721f0c3e28b5e84732e543e78b6683f71cc424b8495003a00bc298871916521d7c1fc83b9265604d44f341f9838a023457b87c315dd07160e281fb085e07e4ac98373146e2e2c31f8b9483f307ec04b808d16f607e42968b17086e148c59b41fb811a07e40e28523047202343ee8097023207ea11cc08d0fba10cc218842f2b261c541b985310eee2cbc51789991706145c9278709069e1cb411c8b4b1592050c17883e7071a262c43d88ad068a2a8a100cb1d16fe10dc59d41fb8a5a2c3a0e2c08d081e09ea094c40b143504665b98437165d042e6548a910226262204bc08d085a042c1f281c5032604a408c81fb06be025c1d68361228208045d2876921be148c1ab4201811a025c4cf842d038a0d7c0fd87c71556160410089a08b0304a40468119012e0f942988361940a2bec57b87c515c9025e08c83e5011a025c2c081ff86c22bec3e78aee812f025c0948731086610c40ff80970afa04a4298835f03f607140c983e5011a10b486088db1879160608c83e5011a0f7e1b08ae4812f04a4389835f038a064c0858497085a00743ce8797169a025c36b80ca86bf07ec09481c50326007401795c50275046608c812906431c4c177c8cf147d046609481c50326042c24a842d05de14ac2c5835f038a064c00e81fb005e04a4177852b027612542c5842d15562cdc08c90df0ac22d9c38b832085df0bbc0e2819302520eb4420435f86be45021d6c4950b12148c2c5435f811a1da4216913c85df07140c981fb003a00bc099842d13422aac100c113218107ee1a2812883f307e45ca87e716cd07e63ee87df16bd04a61f2808d04f60eb40e282ef03f62b341c585a3005e064c24a818f011a10b4387835f025227fc0b88f19147e080438f81f883f70eb42d189090b0207ec17b871f147d0eb61f2808d04f60f9457985a3021602341ef8a3f0e362ba43278635075916060e28193003a00bc2f885808b470f9404685a315de02341f285a30c6e1f345cc4637811a0f942d18b9083f3064c216843103f21c7456084f6840307140c98433085a0074218802f040215f4ac18aa702762ccc08c8f0486bf07140c9810b085a0074017879d040215f4553813b1666046486c42ef838a064c1f2810b011a0074017835f0b460bbc36486370ea60c246cb813b03f62e42364c08d07ca0d7c2d18aee85df0bbc928435f87ca02342198431249e1d141af86c915e61cfc57b435f838a064c0858495085a007401783090e3a04ec2c3835f0f391d160e2819323721c5e24a802f031e2c340c5463791d21f643e68ba48be3042c18481c507ca023417b871f147e168c2f88aee8c2b199c9648b4e8be30bdc38f8a3f032610b43e68ad5071644b417b871f147e10b400e83d90626034454d8a648b0304ec27481c503260074017813b0e3a0f94085808d0f2e2b043a682ef13b62b921efc42d1ee21b4c57741fb811a10b421887e50f9a1f8c0fd871d09ee15f45af41fb838a064c0858495085a007401781fb0f3a047c06880cb078e063c36b435f878e034408f4321885a048c86f41fb838a064c24a842d0b0e0c848608193092a10b401783570252062c8db835f03f62a1408c8ab883f70e2c0fd435f93c604644f54321892a064c2c38433085a10c4017879306420d5c3998129249e560c0c58f1913f605c45644357967604645574321886610b42188f0518bd080604681c507ca2bcc387857d1666064c0858495086610b4218802f05ee0c240c78acd07160804190899d022a3c14ac190d886431c7c17b8193086610b4218835f27be0c84ac1957306ad0c2638f875307861e62100c193085a2b341c5912d085a00741ec831301a21d8a0fccb33032600740178aa70276046421690df03261254017818f0245071610083e502160234219842d038a183438d827a838b17c410081f90e8a07141ef83e5011a10cc018801d085e08bc0f186370fb218543f28433085e078c2c08309162118de1008745038a0f7c04686370b021c3e38b8b628c6f080448445f18402201a2bfc433085a5222100c1f9021600c400e82012cf2092e219842d04950d8631b87e70fa22daa100c345011a1d1412885f12b2607e40fb81c50ab60f7c10087dd0fbe2a8c5af8b730e1e) (ReplayFast.packedGroup 6 0x44421984310fea1df41998327095e1efc24a842d003a146c242841b12d609a42d9889108060bb45178a3b11a60c621c4c70b0e26044413983a90f7e1fd425789c70a4e146c29983df075a2bec5cc8ad5070e0e24557877905c228ea1d6c96b083614441d68b590c662d6a1d6c4950b660c642be8591075a18cc5a143198a6e1a8456283190b8514de36891aa8a231cac5af8ac916e62cbc4cc8b4b17060bc43a5870d0bb6050c2c891dc87bf12542d9913522661b441ef440396be2b941708a2487bf2d7c1ef8b98875b272c5ad43a9822209cc04681ff0222174c3ce41118636044425684f70e261fd40468523075228fc201836706d6046434983ac88070c6c08884ad129613da1d6c3ad15de28bc16d8a58875b100c51d87d114290ea618d8111095a13dc3fa88ce82230ea417783ad011a0ea4399811107fe194c31f8bed162a1b621d6c3a90e661fa44e983af095e121400e802f004a00ac2178c89064e09a44c443a9803a14443bd84af13a61d4c39887f70e160ea447a8327090a149c28d8533149e58f429b95e905da28945088a21142a283c50e897711a60e1c1d647538a22274c257831b08361dc41d783270ea51dc620d84af06360cbc3a9c9890bbb02941344511811a14442ee808c8e170be43a983a88bbb05040ff45378e3610cc2168031003a1834309878b0d264d8a1d4c7310e262ca21cec5371566278c542438b873a26cc1c58a84873b0e741c389b6874732241a442ef8e261fa417743058e160c14a7487708403080457b83a9151108061008aab07362982100c3a31231046619085dd02321f4410048ad835e5bb2201c2e108051fae4d589bb05c2273a3b9c33104f519062bf842d006200744b444f789ee0c8420d8641172218f45c3466192da2e72329c327066210822cdc2bd00864dba2cac06b259d14464a88ba10a222e622bec57d16d622b4503457d8afa27cc2c889ee8afb16542cd8b3e89ef12bc27b83210bb2256227bc6610e66125c21684310e9a23d425787eb0ca61c742be8d970f36271427b4653895e1fac04686530cc20c8408c87e31291194e329877291eb10cc21889ea8ee719844a48af311ea0ffc3f6832708411986190864112b618fc198832717221dcc330871b086610b417082df146627fc52e465386421906219842f0cb219043298967145d256e19084af12b617640e2496d97221a0452e43a985fe0ea448c49698452108a4b3c1e31705256e3f989598262256238bc7f302620ffcac783bb043e275c38b8ad11636516c501418d892a06324accb950ca62e720c6c72103192556a12922925e118fe38d8a3e864312bc58783210c7e2c4c219842f0c76078c585463f86420dac31f8b1712971fd450b463f86420d5c5878b0b0ec21a0c3198b0686432c3c50c894b16260c8458b81310fde106c31f8b0a8643252c5898b0f0fea02341908b1d0fa2050456c494b94321954587494996662c4c21b8b7686375a2c04684b50636252400e802f13f625644b3895512da1f8c4b485230e2614c44ad8a3f129604e408b8efa93ff086cb7c49c5938a2b024fdc94905ee1c7c51f896dad16023418d895912ce1f444b649eb85ee1c7c37d49e3873629124efc74d0e264c1a1efc59116950e2656a838914c904460888ae515e61f8457741ff83fe0f7a4edc29b090d234e4698a3a92cb0074017927a92a70cbc19d841892a325443e787c916c5254663a8b5e91eb1c7451f4881886610c44c486d90e6a106c38d92668a231f243f08b6a883710cc217896b0c510c6e4b3894911020ffc288874d0e660c6c12884330862106c37d871b0e261b6220dc949064e0b7420d83d312a52206288808d129225b44b387c9028225a2288c31b12921fdc2888966863725244a888810c6e0c6c4b6896512ce276c3fb88f493b7252404687c913c225a2440c95112d62ef41b189490fda1082352c6a511022e62352c6a50d522e0a469c8d30b2a277a4e9c33f06660eba469c58f0b22234c51049cb8b1e16444698b46937b2cdc33e8b2e934b125c611869491ab010c9ee47058e0a23524cfc13b013d262e1e8898a908321044d5498b892e1a6454a4989879228ac5c18655170d0d261a483c9145525ae24b801d00560094017842f193a322435c494992d65a2c09849458c762972496caa317222cbc1a694bd102a4b9a48cca49073e290a3ffc7310e661ffa1f7c3ef17220fbc5c1863516e50fbe1f786330c762dda484c43326a923d631d8968863710cc217831a91d30cb4a8f48d5869a541ca9148d3886210bc0a8850a8dff10cc21686fd0dfe1c1c3068b76838b07140988af683f304c40fc8ba4919718cc2fa85fb132a2cac54f811721a91a0e24b8433085a211c38a821b18ed19fe33f8a61163e296233fc6830d0219fc5bd48ad8b262d52440c6a3171921ee3508a7290bb2dcc31f8b6e908f10cc216891886930d241e48655170521064e98655139d0f962a483e490331264531427b87fe09ea0ffc5bd03fd201e01e951490070a04b164777886224b23b1c4291195026e399809a8e8b11b4954473f8746344a387c7d12eb11bc62a395d08daf010c21e413f86ce04fa364c5c72d71050638981408c9f1204604463787fe5862098c761026117c623c97488b47200cabf410f90ba043a041c001010516068e49550889f103cba943e58de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c219842d08620f2434c95110e361e2c10e82f129ba25ac1d787ed249e0e747ab42f1811a025c4e98143063624ec1d783270bb908d613e86190286023404b831b092e10b421781ff0c8202942ec880506c609a411f86bb050a462430e919684531cf4594420b8e6e14d20e2c6a514ee1a9443d8a80828702347488096826302344ae4119811a025c3d5896a822304644d0408d8636044404681c5041604c40528e908263044404681c51d22082c088808d038a125c233835706322014293851b0642594411481310d76157c0a14131826204445ca8b7b0c662e2a114c131164e2cbc3198b2a8287050c088808d038a0c644028527092a4ed424b81310d2a10bc8d4919f252240020a1c20b022202340e28319100a594423383570a4e146c1908433100210c439e924f0a6604c43df8349069a157c1a5811906160d4452786d10b8a08d45a58229159223dc397814305e2222a1a6cb2f16561a8c536434982220d245ca434b822202340e2820b063220142938495276a094424b81310d2a10bc8ce8fff007a47921a4cb8b0d4629f2190c433011a04440e288010862201439e924f02621efc5ac8b5f15ca2d9c5ad8425167e2afc383867d0e5a176c25c82f10e920e349df4319895a0c6a185c131011a2bbc33e8ae8845310cc21883ed07ce2e649278ac8841704c41058321045214b436c4229822202340e287ff026210cc217880510021cf4111862d0c520ccc3d58b2884470dcc5508b830c9628aa105c111011a07140fcc4671d2104c6088808d038a0c6c098884709ee12b4402413182620444046818d838a17644024131831a14b42998111011a071439e89c7026212549da849708660074218802f0d32200434189d9054e088c9278139038e00bc00e8139011a12540c788830fd50636088808d1d220712098c111011a07144498e90811b07e4257822905de02340fc84af031a0444105813104521ff41ff842f06160f446698419065627541a4430b892e10cc2168699246d063604681f9095e14a40888433085a0074017830b0e42063409989650632269491b4319892e10cc1e5831307e10c2e0fc84af05de08a6293808c841707e4046811104160c2c5ce420b82222e542018111172a0d5c1d641f9811a148c29084f682e7270c0858971022e26ca095c3d1235d04664cc867d1321023e32082ee811b023408c83ff003a00ac012802f085e1d0c20c832b06c60e8a046c1f902320ffc39981110636125400e802f070a05cc18c8365011a04c43df87f10fe613dc2c280a302c2023c09d83d1077a06d4105812b18360994b408a0a8257125c2168031003a07dc4488229125a0d0c1ab834d0a2102360888b3702e604340fc8119003a00bc0958aab02760d2c1e881b5011a29843df87f1173a306c0fb8704825705cc18c81f90222125400e812b07960ee42bf83130b1603444eb95db16f619fcb4f974c82e704641ff8111092a007401781730fe61c5c0988b3706962aac1af932b031e162c068809f13ad0d2e3f9813102220d2c1c4831a8807195451b4173870a07e408c81110636125c24a8585011a1efc3f8841709ee100c1e883bd079a082c0b98b95173a144432a8a3706ae17741a6c23f0d7505ce1e683bd07a21fc43df84950b0a0e1418d86ff02e60d34553866121de0bbc08b898b133a0294a90434d8f7e12542c28385069a2a8c521868122a50d362169523124a2b7c47694bd0eea07dc211867e82e72ccc5488ab902e6548a105c5610dfe0d345998b2f149a2a4455c86812a461d24105434d8abe133c5b18a972a460d3440a95c28ac3044418d8b37172a2e7455584cf0caa1c1451b81f729e5100e08884030a6f15f459b89d70ac22d9a201c11903f202343f884f708ce044424a85850806273c177842d0bda108c9ca95730da24192201c403023207e404687f109ee044424a85850636125c216802f0a6e108cab9809f031e062c1dd8a9506ae02945df86ba8a6f046404687f105dd100e08c81f9011a1fc43df8111092a16141c284030afa144429b82ee8afb35744b189c28a6f10b42bf842303ee24b2288c6d10d9646a2201c433085e18a45ca8b9d075b18ec5c5408d8222023409f884483f304641ff8111092e04fc27b83ad03f21a6409f83ff003a00ac012802f085e0aa420c832b07450eb618d8497014a0d8c1328699054a10620fcc119027e0ffc0888497092a1a5434c81f90b0a0ea6666849508660074017842f131218b4195841913160eec09d81fb108107e63f98717083d0466088831b03f204643fd8389895a13da13dc01d005e04e418c8b5282330464257412d8e62125c24a82f70e322ca43af83b904f6279a08cc111092a07e424b87fd0e62046429984850e7a106c4ec89c707120bdc1dc812c871304444ec8731092e1254018801d0712293c132833304622ca41dd875e87130c64018801d045e0dcc4658aa117050dce42e8a2886330074017885084f70d9c00e802f2c7a04e438c827b0831046608881f90ffa0d9c0fc841906621cf413d4111823204440ff82ef886610bc1f781e30db107fe219842d046d04660a082ef0636125c00e8025085e0c6404681ff095a14c42918517064204641b995930d7202bc1c483a9142a26045778ae115d602143508a7487531f445c18645145d0e2651d864517190c661c4870b0e62) (ReplayFast.packedGroup 6 0x4661ae821d2b81044600e8247049a00ca085c01d24565dfc3dc40a5abc630a2051d4cb13aa33ca04bc03f032a030a047c47f1d210236038824e806316bc915402f88e6117cb9c845c805711e4a874025873e0c1200ec01d0dfa009433c89c700561b445b9402b804a17cc00e4025811e023404b802b004a1fa44b540258056007437e808f0e62023424b842d004a1a547b8811916510096047808d012e125c2178b8f0fde0092015c08f0e62050c0468097092e10b401591971ee60ebc34a852d004900ae017808f011a025c3f48433085e18a40e2802b02861214b288222805f00ac00e808f0286023424b8433085a10bc34a91890a4e18a430e8b8b0e122caa015c143063612b4012c08f00561a0c24b801d0dfa050c4e3869913b2029404680970a4e1d044d280248057023c04680970fee028a012c10b02221dcc13d401d811e023404b8025003a1fa43fb80a315de2ba420d83be803b023c0a1808d012e0c6c24b8495085a00c400e802f085e029409887fb0fe225ac293851b0b0a04b409c810b02561a64125802b0cfe08c48c491972ce645ba098c02515ee023c3988143011a025c24a8433085a10c421785270a5a1cf428d858515ba2b944008ae10972157c927872f09a646147b48f671566233459487491236046430d862915d502960478533028500960478143081e00941a78351068e029409883570a661a0c4cc89910c662652098c08f028614cc4bb40a5811e050c098853312ee1de44be4025881e023c0a1808d012e0c6c21680250fd2028c20d896b028a02947b94145804a103c098808d012e023c3fa870b0fd21cc40a1831b086610c41d7877d0a3605143bc83df2a1a0e2a0a2c08f011a025c3f4841b081e028c11141318146023c04680970e62125c21984310d2e04c43be808d012e023c24b80a30d2e1fa40a1831b085a106c4b58145232e029611181c5014a59420a2c08f011a025c3f4841b0146050c18d8031003a051411680a52ca207fc52c8a550c66294a0a2c08f011a025c3f4896b0e1610b4ad0834b073a2964361918082630234216801d1ee23c74a6a834b14a5028e04787130e161cc40468097138e1dec185869311ea0e72012c02505ee023c39887191652103c0a1808d012e10cc218852d10020464927808d085a450c0a1808f0a4e14b4219842f0c52028c30e8130814712542c2808f011a10b45c58b8316b62cac56286c30abe0e348c889d922f900960478143011a0c6c24b842d0062007421780a302e6009434c824b028a19fc11880a52ca246247f6916f0d7659cc8cb4173881e023c0a181730e2a271c4ec85270a5a14cc088417384fa023c0a1831b092e1a540a285330a4e12b4085818d0326031c0b9418d811e050c28d86d11695051601282228147103c0478143011a025c18d84330862028c25685270a661cf4400924f02220f840a1808f011a025c39e831b13b2271c25685330a4e042c063827d0326007401882af045e05140b9c08d085a0d2482b4145811a10b4217913b147240ca088c49702221a6410089c70cfe44d2088c10b005e007409c84950b0a46bc18d410b805e007409c84950b0a02342168238814713e40478143092e00ac34a8683108e07dc293853301460b8404689991546051459740a392ee283c66a8a1c8057009401580a30286023c37089c7011a0c6c216801d005e10bc2938533027226d411180a51fda3fbc7f38fad022226f430e8117153d028e0468097092e5dda015c08f0e62050c0468097063610b439e89c716523aa40528222804b023c398808d012e10cc00e802b004a00bc217841b191218a419987ab0451023e04780a30319023e051808f046a0c2c0858aeb02e60bdc17c8a9f070e2b120b9c235021605cc5ad808f011a025c3c28495085a0ebc51f873715622e345a385911edd05ce18c81428217023c046809713a62422051c08f011a025c21780a313a6042c1ab89d50db1042e04680970146125c3f686b9046a2e0c047878b085a254c1d786cb1ee5028e04781430636125c34c869501460e244c440a384da125c047808d012e1a54177869907fe1fcc399814306361254219842d003a00ac012802f085e0d5c3148c890f560cf4199832b165205cc2c2827b0a6e0dcc86f810b014605b213dc98b164209ea177c35b092e1a641e589a484db050c0468097063612b43fe4239821614dc86f41ff892e1ae4046842d038a0c82047c239011e08e411a8143011a025c18d8495086610b421781e3170629542568b5b05de07fc91b8b8b276a2cac340855f232108e60a18485086210bc11c841b011a025c21986290f5a007401780250056322419e850b06560ccc136842d02860d5c18d84ad092a0bbc4408423246e20149da853902da2c841cb83a884730fbc11c898887471b4490e4349885a10bc04691890286119c18d8251014a3fb403482f1806e288cb94423585e20234216823522810bc61a4814306360bc41e48389814a49821b9c143003a00bc1afc13b0a5204ca0b9c4970e3a1c8434a410b821605ca11ac3490cf208d41af8a59079208e6216823886bf0d2433c8235085a0f24211821b128909ee18d84950b0a09ec095434d806e2d1211ac23506910d2e046828b0db50d2630c83ee86430a3c8c0430b811a025c3c5842d1eae3d641d7423584fa08d4178c08d012e)) (q (ReplayFast.packedGroup 6 0xd8c18648938fb6224a466c9851199242690b87c50fae362247bcbc317761f7c5da48f5868a0f82476c345059608aa1cac3951785234e7358e690f8e386a466d3a7283e0d0a270cc0f09c230c2465c0192b3d227623793708c97192c44e87e30fa230da44ecc2f0f9a30ca44bc14d0065224e3f087e71c592246203959c9117222c6608c8d05aa32aa445c88b05b20b5c63f488b98f60b846534883a3664c5c91f48819586220473687e31c3d22063ee87db0faa387243dc7c30fb638820a1d59902865c7c608441597c210545ef4865a42e35246b8485f8816042a42ec0431d11214627781368dbb1b74b778e6d0f8e3872390c73716ad0e6e713864d1c450e3e1cd838f17f90e6e5fd839b1805192e6078c110f923052052c721014a19543258c2a858b327416286bc8c6b389c31a8e24880f102c20386bc908f1c749334809ae4a48ec73387cd1c351cfe4238d9b0e7e380c1c78e0c8e1f5d4440492390e1e1f547174847881e37fc6cd474f8bf61d3a422c46f26312106237944c9067018c25494db106603720bec28102f91d763ae837c902b46cc98b837c8107218441f80828ffb1ff46a7480b88ea543a403c05303520342400c8db22891ffe20594808ffb35cc3e38d748ff7541455d41cf839e03aa3a7c74f25651fde026845c805300a4a3047f58fea411414691668feb0a2482647f38c261a521a4d2b311c20d223f8c2992d511fbe26789868fdb0adc1d9c3710502067c1d9965311291faeadf870b0f722e3a3d5c5bf24050c8e19187250c0a295a3d3c04506060d8442f811c847b08f4131430d854a0c323bac543033a53023b9c7cd19f11dc62a68418887f131c2f6843e8ebf0d3c596800326251d4e02a80cd016a5c1cb86809507cd1d3e8f983608e970aa4acb40878076021a3a4c03f2ccd1d0e20c854b09ee18043038c0688ef484c11743a18bda4c52043c25512420e840438836821f14a423b4087821e021a3a0d715014d1cf623485de8e5f0a9418992708e1b23a44bd870c8e570adc13f95788e3356fcb3b85590dca184a0e2c1c50d291c1e08281030ab1117605c810300650e6631682468623095c0d2822f0822225c22e4247aede1aea111c2a70e0d05861ef82230f35046e0b0811b0e320d0a120c0b927f20eba117c6d5048d049e36a8d2c824b07cc02c80b7073258fc1178241024a049c188472197ba2f6c3238bde8e33044435d4717807a253421e470daeaa08c2385c33713aa235a384c4cf26051c1e30491ee8e0b19b41528c988dff13fc3d846fd870e0c6a318c1110c611b863b590408db7137493746d9aeba486a2e5c795180913d627a93d4875713cc1d5939a885f13cc2178a98849b151c12685cb0f1a1cdc5cf46c1a6c20a94b4c46ab854a54aa352c4530d472074814469b8a86586a341c0192a05158633885608d0319bcaff467f8cd24f2a33ec66917e119869fb84428be7419c2f990588c8317b436b463f8baa251a31dc40b2f1118a607f834e8c3747fcb6e86948c0715242c245f3888a3e722edc8610409171614b829b1fa9170e0d291348b77207440345af8ce627c22c8c6731419162e294889c8aff00e44948375106d080e0f5804501fe0dc48ea830310a62184436820305ae09d22bec04b01e6473c0e080ca8ae7065c07f81eb06e2202c4278b96869f01ac1a744c38986126a2b8c53f075d0c4618894428ac315441d74305833e0c1229bc2cf1bd914d615294448a53154433a83ae8a270d0419d81dd0b75144622b95950d5513de336932289e31e2473d96da87df19bc1f744e18f8e30ca269c78f2f1512e60d4849f820650041df4497a9be2ac224ac0192895124e16b8d8c88ef53748f883ae88bb0a4c181876d076d0dce03583728867065c053421187be156200ec01d0421089e00e82268863007434d442f803a2fba216c01d0ae5109600e92e88237007408d441b803a4d3211ec01d0479090600e8240883300748fb4417803a4e7a201c01d2e310fce00e970487e3007479a43ef803a4d6a1f6c01d0f4d0f9e00e8a8e87bf00743a743c9803a51fa1dfc01d27890ef600e9430877300748f443af803a127a090c01d02410eb600e91ac8067007401943a9833a029a1cfc29707e50e761b783711e92029a1c5d329014d0e269b095ce870f20a44338b3c86e70afc334836886af0a1c95f434fa9a24ca20bec2b7001b0dc42a281cb270220d44268867001a05f21a5d6310b110d262678568801b003413a42298bee095c1144347a89a44aa190d12d289a447218ec75d0701003e00784928637243c900431990ce561a185c01d251e02dc223926f0c0615c427884e0860b19a42a1837120221d8a177c19702ed088601d822084f70ffc3f6948084db069c896424fa79e32b2126c54725d9092e1428486848f10441754239806e00f48194235834e49f2114c68d040a0e7c17542238dca156210ec2b904aa09fc432405b803a040c02d8032840319a415c961d090507fe20486b71fad07161ec95bc831b090c4ea418b839612a40ce91cc82e705cc6828d1505ae34620b9c1731a060b64683417385aa0b8468b414f8492557c9de864f2866144c23b4145836e519405a854d003a040c02993c9031650040f286c10292053c9be831d0265050e3e387cd186904c633286c7190504b636090bb03c904ae9cd87952745) (q (ReplayFast.packedGroup 6 0x172405c852888970f7c22545298a5229f62a680b909c65d0a53dd141146644ea1b0d0c306c244ba524d0c1206600fc5244a7788f601cca3c400b9192002a53ac1b716f929ce4a0919c94db15542ab936128d5299695a925281271ddc0494a2185322882531c29b17092986b9a876f2be1297633293e4801712ac00549998102266218dc6c70635112e02e844a8bef11a495842f58da217da146c19b0519083e17a820e8be35bac2f84a1988d2286252cc4992ed9251e2518946829b00640a64a578aaa54ca375c5ed23690c461498310824b1bac09242038502080a185c05d0615166621485990a7e287252ac3df0f2d294e30b87b50eae1612526d65f22a5292e39d8fca9493597c8a04a4583922b2c20e4a438d96199414d9294947f00f4237839086ab128c1aa4a3b9be234d41708dea946f175cb634a33857a44249f6976280031994942921100025cec4804997932e213c6334a2f8d863e6a515c5c919890c6618c883494533f1c8a08bc1223d288e8a286cd144528964ed966894470af47e39145225a4a6c46d89db2b19255636389549443104436682e6943b1b1c33282bd00d644240b788370f4622e4a8085b292df25bc94d4a1b9f8a562c7e148bb857a22ea50cc5f52559285633482b905112816a26902e8a6f14dc502497d883a029c2a2897c885f1534217432582fa029a11dc23b064916260b2823c885f06c42c441b9837210ba1b0c35710d20d823d3c7a72265281e12b8a0694235c8ca1994149397272c060400ba396002a25ec2b7097a4762507c66725a9282e1328a7a940b28146c74a0783d609fcb804a05a79a36a24f9c25b13e5280eafb83ec93ff306c157825b04ca34b24fdd5cf0b090536a329589029927ce01c8b6c9333096c4cc465d968217d412d80612bfa19724f7c5ed26e127ae3488daa893f15340d6849e93c73f2c0cf8fc493b3066c053493f8cce4a84a5347a183924eda3acd407039d02260d380888e930dc4147848a8d9322dca5446058442449a289c22122e50a2614481eb260a53ea22ec05908b90426084851285430a843a441098362153408485050b8e5cfc3d08ab128061d62289c0b50a0a151c28986c90c0a0ebc49f840b197a077419e96e68c0b171cab645ff867a5772231c73708c5082e2ff860509ca082ca3e93f693af107406d419f833e029a3aec6e31701198633892fd0cc11d6e0d18fa88afb261425cc60509710df61be875b0eb912e69b68240846b0a8411a447588ea48b491192d300fa4c22090c553097103ce03680b701e64ffca0c8b69294a15f41638b9323ae091409049d3892a04ca431c5590e0e12ec09a43898a920e2204ec29d01390dce30e846906e517de14d830304ae17dc43149658bf64e22497c41112c9124614182b709131224248892e92db17dc4b649cf9bbe16f43f287d7111a36ac31b8de093974a94417489788be559444b49b7809226da46ac5f511a9271e36885f50c1526b6214859890a30c5c428487d808221f22b1c2bd095619a41418387125e20d44d642958d960a5412b8562938b19243288994801f0a3c00749c3965a029a345d2c10d15118e39a846281330264a7d469b91ba1a6a4dece9b1ec926ee2a281cb12f926de2fe95f528492556332895484531b4411449b589521b444d9c5f527c20adc25ec4bd12020024af649ad800247b24d5c2b704b611bc41948e1a96e238498c479f884e1e7c94d485b88d2216a4d2c4a90a824b124d0d59b014d16663cf910880171664005499d8bea2f6a4c5c6d1131508a614d82288b3326b42cc9416933309945ee4995850655c218dc4a725960c6a1cfc2b7073d25c62f68970846b069caa582349323364416a8daa8bb720bc08b85da931717dca7b49898cce07ac15b92c2930f12a413b4981853a095ca3b4863ac42218c10245d58baa53e24bfc2512be525f6a0b879f907a24da305c043053a57bc944444b8f3e48f4305844a92ef17dc12b86d100824eba4b8c03b275d25b612b93ae92d71f2c6a881411b0125a6291852d2965020e01d808290f721ec6e58e1e8f5f0ae4141838715e10a3614687ae92cf079c1fd90b4909f5e3c3da8757075d083e3a581bb0552518c1074803a2660a640bd47fb90da200a2b9c541084e080636684a704010a1e14a87fa81070c0c14385450ae60dc40cb8b9710a6020c42746b18d9a129c3d282bd0cd21ac4ac3496585324814a7d46b1aac21ac248dc76d1235258e25581eb0cd20afc14392c292bb31740428d5692b718e473249599aa234346c2416182c20eba3e6cddf0f9a36aa404d725101225643f287d31d05256640497251c561f2c71349538e2623b24a8ce131c9a1f34728477399ea1dcc660494d8932152c2a493610d29252e7268e510f82393a3aec75d247e252605c83ae89b30b0c26c4883ac0e220a370c29b0dc1251e36595de89e31754278435584fe0d5218ac607062921ee3ee887a908f1ccc42345dd86c61772227c7a3089d016e05c805a8d031804340494589d2593a49dc05912fd24b621392d889fb0cdc27e49298d9a31ca313c6cd0c4d249639c9720883702e420d444f8f9a113a123c66d048d246e0d392f69233137c9a747278dc61bbc3cd45379a6e14dc6a746838d065362162cb7505890c5618a87910e4d2036406913e85b7386c6e982db1add22962a788a4861b) (ReplayFast.packedGroup 6 0x3f2c26792b30742159a062c44d008e19b406985d32a8e12d42338485111204f44548f910aea01fe03f863f087e13da03fc66d016a0ebc2a587b9159a296419c833723de587c4df807f018a126a04ec453013a450217ac81d04df09bc92b849909110a8623686a4813b0274150845300c616441df913a8543114c860845305ea44fc04e803908a6018c61f80a7054244f44e880bd105a47fca0991450bb2209c3338a272d1244ea150cf271e5602ec01c85d3032e1534547912d11b2198c33a8673054227c4417882b0b0a29ac41087610d16491217ac453227e0274229903305ea0fae254806307d644f217ac09d08a6174c17a85b12cb217e62338a9a8b63466425484f580c62afa17ac0d309ea3cac17a445388a643242fc8453013a00f42c8846f0b62452cb3686a28bf3114c04e91590b7700f44d545b58ba60bd22d8c3f513e9168e23588688b231734b444157904a055a2afc667050a2b0c8de4157a84247449cb815729b5141eb3885ba899b072c2d844c988ce551a229d78d01390b3e23584a5007a018ca34842f098e1d8421d88b1115222cc53591cb104a0374a6d82cf2bc907b607d9544813b07b47e3809d03da3f3a17aca8f28d219d42d7409d83da027442d8fc884df1734137845283db07b417a9140893f03e425942f5813a07b454482f48913119c44442f5813a07b417a8485227644f48198429094a46ec74886d1227e45142a094910c290bd6b5780f9206507b60f6809d268650d48a541ed813a21fc0f642298bea2f2a0f6c2292076011c0f642bb88d24c6213ac5f50d9e199c95089010d0908a680e885b202d07b63809034832f2a3c0d9859081bf199c147961081af171c2a385b50dfe2b6a04ec09d1f8e5a3404e827501be035c7da8fdd12ca3ffa06bc09d1f52027413a80df2d1a035c14f85fd131a2b9206bcae11fb1027613a80df013a4504aaf86190cd6065c14e89d1018620bc5358877101e430489e9273223e0bd412b86d1091a0bac32d80d70d19027606f8275013a065c8649153090e550c4c6409d81be09d412484f908f61a7c2fa940b0452551c85e8ef91dfa431c8628bf7013a271c12b89810da212a42a084c9099a209c3b487670abe48640f688c711f2167415d94228727209c4e190c68453502c2fa955f0c325a341c9829f28f620bc535887710c2203c11489c704ae1b4490c82eb0cb6035e15d80d68727448c33d912484eb037c13a8fcf01be09d4211826513163f0a13ad48f2066523c81d948f04ea523c8074275aabe188412480730e42108c23d81972816140481c902f052e17d423090371d8e133c3a78907206240fc3be85d90b464e0c4c5419788f6551a06fc19701be3f1ca1a8fce81bf065c06f9141039b502c24f40df832e50d4864940b2d1a010c15b8283268212244178827105620b443691cb107e47fc28384a9121a248406f91530012001c0e6898d0346133cb7a856d04ea04742fc85bf0725141e0219341105e21dc14191a50a0e27144c64197936a065c7e38fcf1f52133c23c8e9124ae0a147e68fd30bea241a0cbc9b515be3fb47d68fe91d563e5423c958b2cb217c47f082851fe23eec0cb86e095bf26d456f8fcf084e11e492b8fcb08f226142f88fcd050a0c2618480a6936b26d45748ae72816523c3338285134a17d436892c7203526d657389b515d3523c8194ae7a91e40ea4dad40b291e5a344da906295cb11e4aa38fca95c317d49c44adfad1a3e6256ec281158a207256cc1eb28212b563368acc95a328d41e9872719652b365c7870b0215235e33686b911ae56da52fca5f2ace511a44acfc102fa400a370c371158a22543704acbac0e0c741d74ac9816a0f22562c2b72ca52b0e5818b4e90af1da442b43098cce0adc1844abf84b62afa443c4a50852221c331888895831b94b3a4abf850a55ea543c66705222a1a55cc6cf179521a622984992ce1157614b81eb0aba21a4a084ab59472451a3afc75f014d2ace8a592e1229d27d6bc6915290673cdc7e582b7007a27d412d912310665dc44529150955f3f2c551cc5500c62a8a555d343228d2a9e05c8a6d08612a8e12d93449543430c177912e953f27d48924a9b81a644fc40690c1095200e46584655895210746dc8bcf0caa2f4254bc6d70b4309f42d04a959f8e2e8c7e74a91a292430c141890c951f02e42a683ae893f261c89f41ad835a127a544d1410f6644ea542c66d171d2a0653e81c292eb19b42d385ab075e25d4a234a7d8cda47bc1ee86948fd719b44dc87eb054a520a528c71b0bc2184a2bac66d016a0ebc2ba857b096a031ca4149cd8cda02d41d78b7d01f215d425a421184220eba1c9c393139926e65c7870b290121ce5c787b914b20cdc4ea44f5866a0cc40f294488257153405c83af09ea04aa096c66d01720ebc2ab8417020606a440a812c8b4317b48f7458b8952472c46380df0b420ad43d19446825b3efc203812c869b096c1a645298cda537412093bc89c717442c5435381720d4c0e189b8861312a42a28c212599036636980d8835b1534b7981ad061214a2057c87305c901be037823d015d0eee1dd8c70827704ecb7495bc86f302d47a4814515ce04842a9837909c50efe368825b050a2942184c5c9156106b605c854d035a040c5658f4928020efc0f283792a820d042718a7d026e4e8c2eb83088a53)))) (q (q (ReplayFast.packedGroup 6 0x64c13e856b11c6226c1044049a072122481b8541090a12bc2de8167009a034c0e280a7083a162c42c88dd0092064c2b585690ec2131c103948280935d9c81f848902ce0134242866d02ba520c34a827d054a17b4024902e84130edc17f813909de094c104933a869347bc4fb94828613155c08182f326fa4cec3cd82098bc21a52103c2b70cae03f4a69404983d6081c024820904a20bfc4e9415d82ba1e0443183ae838b059c02697670cda537405c8103035610ac1d7830f26fa04cc1798a59267617840e291ee827b109c03f813d061221fc7e78fcd1f9612a42a08349083a06521a4cfcb1f9a15042548fcf00a6109c0d480d104fa0e2c7e283490bb23a44b4484671f9217d43688887120258821a4cfcf1f963f143b7879d083e3f4c208834887170e5c4c48fc286931b4c7144309827a40ec81c89a5206d083e0818167009a10ac0d5902f026a131c4db41ef8a8a06563338285056e25e49618835126904f6069807f035a109c091922528ca03e413e8fcf06123f32091c0d3018b174c244809c8167173404ec0fb096901fe03f90c1018a00e404e85cd2d1201fc107913a813b01fc86080c5024602ec040807f013a19b4069813d023e44fc89e84a9187e52ac4ab80a7104e20b440991cb23fe0ebc9a98557056a1aec30c80b3228a2c643b0869501f62c1443940b39d22247423380b32275048e03f90c1018a018c03f809d0cda537409e9033016a0ebc89f913d0952065489d891d228a096c0f780a7024605da0f7c6d51e4e0efc395911e832b12a4793806308525d1c05383bf010e447a09ec0c500fe02743368a8f0bf2551a062c0c500fe04f492b40c580fe430403f8fc70692031403f809d0cda06544e8803f2ece121425785bd03de11c489f913b227a45142548541049252ac97b84f90a2e209c3b086d5118e4a644a541ef8b7a01fc4e8803f013a19b445f913f1e523c9489d913d228a1504aaf94ab29864bdc30c882f09a2132c3b08765118a1a542f681ee86930274336807f018a065403f89d112bd0656547968d09123eec0ca8fe70c523faa062c07f018a04f62428fc6818b01fc25980c501f23f1a062d03300ff0274062807f069204f217ac82711522a5c55d413d827a02ec2e683930969083e17a9028827b1734b44866d29ba04f480b8f07016a08841d790d1114a5dc209ec66d007a495c23385cd071609bc107813d1152055480780b5075e16b421d843d098e17b429c91ef0d2a0aa44ef438b9592403a1a4c09d00fe03142e684b52d12020433680d301f62b241a483f5228d0d262e6803d0b461a8a03fc07f218e01fc062803d00c6020404e866d29ba034c1a48479160a247407d80b5075e0e2c0ef89d7083a20d441b88ab104211bcbc08d1a871702042378efb219a0efc24f434988de430c336803d08a501fe062807f013a0d2405d808101a603ec25984670bbe2aba1a4c0630cda2a3cb46843f032a229c4138259a3960e2c8a4407f84b201fc062809d014e03fc1a4849b09ee119c23c9149099a451a27bc4af0b7a13dc237962889ef19b405a83af010253742378832893700f4336846b08a722243514349814e40e404f8bae84b301fc0628063013a09641a4845308f2126a229c66d01720ebc03194dd1d221c240408f3708a6455a24fc6d51415126e384914686930274062807f04b240d423c834884b319b405c83af007a53742358889103a22a4a6d93191e6e40dc1df82592245114e1df86d508de282a107c66d0a0d01fe062803d0102027433694dd151e5a345b880a70726083c03f8aa1229101fe2ba954708ce5a3433680d3027a2224454807e8727020406980fa818b03141c99257090a3ea2227cb9b111209f4454864123dd0e4e062845309363ea422788fd0726229a227c09d090a12bc2de9767008619b4a6e80b9075e14fc9a190c5218e3bec86190cd095231541418249151a246c417882709f2145c99d90bf10ee231c2ce86d50f221e8c22782e7056a511a24dc0c51f521226242954688a7031422980c51f51114e242849f201d0c5626785df062a530a1d0c5bd095d0c562de8467095d031604e80c50b9a495cb4484851f92495c242846704de22a498c8fcb0cda2b244898f90818b027433680c509120aec1d084af1d2216f4229849b0b7a027433694dd228e455c79b915104922a342548c55050613e428b850d104e243436a88c7014e02e41d7853f267616743d19447056a2a744979123062a44c2229c66d08a51226062809d087e122423384852d1d122621f866d095e16f4244849b899e4e24a5581a30bda186c4164489889a2aaa229cfcb2dea14fc4a48d98887f19b4aa38a8f08ce0654444977a818b027406282bb074212bc2de8e91096619b4a6e8349016a03e41d78fcb099e3f3474e8fd311e6029c36a8555077e3f0c13282570bf6359c9718d788693027425785bd1d2212cc33694dd01a603ec81b84cf206a40e481f8ec704922a342a088f30a2e143428c80a70daa02e472f8e3518c24ea4326933b0692396c08987231c0d0e8624284791f910aeeb469547090a3f22062c09d0cda031415d83a1095d0efe1538a6c85770274062866d05760e862338485111222a498c8fca857716f4062866d09660aec05a80f9075e14fc1df83a0857719b415d83bf88d2222215dc8a9057640da1d0c8a911ba) (q (ReplayFast.packedGroup 6 0x1184aae8a8d00e6059c026940b01a602e49d287f707ce048c8a0913d227e44b448e84af275215048a285bd0eda10440ae41458026012404481cc8247059c21581f4811301fc009942f04a2502c02480430112048cb4681450e8220bc413887702d2029cb5691330532247409541698092010c009807f02460224b4681450e82209c124850108fa059c026940b02ca5a7c0538b2d22b10596257850d02ca009c50086572905059633682112752520c34a8559054a56fa0a2c47d2816029c8a8915318aa151420e84af104e16f42c54123802611f47488049002601fc62a882f10ee059ca17811b04a2502c141812302574574117913282470124009847d00fe50bc03980890206013405c83e702ce046c0918c55105a47fc9d28985151a02ec09593a90aae4cec1a4962b055504aeb5b91352d4e4582091d76702ce50bc08d93a504a2455c8988c55050611da08dc103017201341304089a86a0122001c19d00d6062c001834e80270224009913a814b22948f740138092046c04480130cda02ec0698fc701f612cc233834c8113004c33680d30246046c02480bb01a602cc05280130092060408d80bb00fe034c09580fb096612d4b4584670a5e1484044813d8cda1fac8f7869514fa5802044cfc91e62451c8a48089225d04ae33694dd0256551c15d846700c6096417a40a580260294024411b802619b4069811b02470ccc37b83988237004c024807f023644ec24284af0b7a495c244807f02ce0134bb3866d0092034c89e8283227e45142a08123017207141d788db225a29643b6815c8247081c3af411b890a495c244976701a602948a38c55104e0a0c8a791492d525ab489781c5014d02963368469089d004e0248013023602947b88f6314723aa2052c0a50237012400982f705fa01fc02681672de204cc26381931e4e4be44538827239617d40b4401380922a2400980a58092029408d820f15463fda08dc04908d24cbc54a40a5ac8201bebc68fc8802701fc02481230026452c009848524ae034c052806f052253ec4178a6b0bea451c08d912e814b2fdc4139147014e5ab48a4401380861294035964100265adc45391cd104e22d41378469110e53fc2cb915880275904052826f104e004ca7d40a5ac8201ac252804301a601bc8ac969f083a4732037c48502ce013405c8103014a06ac09e8165028a53740374261835610ac2c44123809202ec091425388da3f1a107c46f1fed081e1d4913c831f209c62a416981a60adca67414586ee101c0c441218326131c97c404980fe034c02481210cda53740a296050b9a164492b84b5090a27f407d8561075e014ca4b81ad22763f1c0b4911e828b0484024807f01a644fc819898f025a0c948964121809201fc0698145040e02d48dd8121133645047e386d104b608248a0912d0536116c05380d3031e1b848a24209872e0e7c88f41458092081c1078145227e029c024817d2259051603f80d3028a55f407c8208841f01fc02980d3036a0e5c5be80d104fa083c4068fc7228244fc88f80630952199c15b92e4841f01fc0da8b7d01a60514104cfc722820fac89f4207809240ca0b4c26f103a4e6209dc4e90de10296081805903560c4c21595d706be1494257404980fe034c0249605014a19b420b85cd0b2212d424b84af08ce12144fe80fb07e615841d78053131e525c0d6816900c600f412d94db103e207442688ab0b46144c38b843b0bda131c8f78695018e04ec07e820723aa44ba103c5fb221505a62e684af090a119c2c88fc302d23f220d6d3612ee105a6137931a814b01240528169035a5e3430241ad816a034c03f812102d2266c1cb818f2f1a396489a81ad014e1fb48b041ada2362b744e4418f8f5a138c64f8ae309320b120b4d1bb1f9e01fc0b491bb0b223f0c1308fc88243173402996050352040c2a983b902420344179818f15622d841e084ef1f5505a68dd899b08360e5c7e791bb13c606b40538fc506e205a20d6cfbd27c23f941428ac5120105a6368876f0abd0296052978d2075029681d8049014a048c7c8940b206e029c81a8543094a1652052d03b01a601fc0d680491d8e3e447659037014a083c81a90310bea1b44b10826f1201046e3689620801f1d2400740df8ede00f406f40a58aa61734b0284790a0a5b0496985b302d218843d8404980fe034c024803d040e0294029898f025a041427481b70ba6551c9c7858d0276119c07e8a9f014e0204254841d176e36e41ce9756820b19b405a83af131e014ca6e967704125dc415387532906084408284df13ca12fc58485d9123a32cc3858a93023614e2104c66d016a0ebc4c780530e3247bc34a8211020a137c4f2813b018e5a2a052c049007a020406980a503be03ec25984b508ce14b432a9038814b0124103866d0102034c05c8a8f075e03ec25984b52d162c142968acd23de1a54568903f014a192c4bd810a840f01242dd978d22b1037e2fa846f01bd079621392ba82a35e3482e413d83560bcc24c92a728020794aa0834102a2214448c8b60809301fc069813d0092263c43f8207025b263c0298807054e04b2103cfcd064a3f12024c13d1f2219b403f80d32ece12140268167091212bc2de8ec7207240dc81f85410092107c818876d08220d4c1d78a5902ba077c16681c3083a31b20aec66d29ba040c2ab83090692) (ReplayFast.packedGroup 6 0x158c00180250482083c27693bd192a17b49bd90d68483000c17a8241232a465ca0587b323150bd64c382f509da158c10742f58006009486090c921963254bb290bc84ef174c13b42eba85e50ccaaf42bb9f5213b47e3429589da3ea213bc795128909be01290ca8483000c01284ed219507d60018fd0803f54b400f8240838b11e4a96801525a614144c28aad023a5994a9a8aa929ad05de2fd8a2c804b000c012411da7f6117a07ec997017302146c240258ac607d40bb803f225211e4ab2826f041e109c13b940b00e6013c8ad828318aa243441788271056029c43b883f017200cc07e848922aa068c2ef84cf271219ec2a096f517aa19440e2811d0c9216fc3a3802505d509de0fa912904de083c0bb8fd108de177cb46915484df05dc017805d17724fa20fac17703ea09bc13b814f1fa109de0bb826f029e05dcaac968d149509be0fa826f1f8e450caac8489227909be2fd81f527125d948aa84891fa107d639d933d02ee083c01785050a02456c61f80a703ea22848af41f5817211e47a38f45123a198425c91632b22315ca8491550a7e131c9fe417783ea0984997817684c3000c8a6420f8026450a0fac1f502ed068623f820e82ef06847e480031fa202ec06982bb22123f1c41a8177105252ac7e541a183424ef40098563229a4ef414a41a184c2000c13782770bda000c13782ff05ea0aec01f810d017644f42e99109050620d441480c319460684b64912c85ff4e24a55932522850bd6137810d01760a5452482bb8506166a14ac00304ef4d0c8a1426f800600fc222826f04ee29348aa426f800601ac359826f04ef068c4af426fa2aa0a5489142618006158c8a642598d8a120a120d2d32a5a5d141e4422f884e24da107c05d0db629920fac06323da20ec43b825b0d9626520e2c1a311c906960019004833b1b1c10e418b878a0ed40df4169894e32ba0aec6c71515001612d815d000a5c020aec2b90d96096c172970110ea002450f4011850600dc253854126ba4d04008931c81131da454340878cce51ba001c0130006012623f92568007004c069847f09da023c04380bb000607140ae81a30506022486690c7277a193c02485ed098e241c864415d810e02ec00980d308fe02240698013010e02ec0bb91510952023c00181a50389000e04380bb002613b423f80d302ee000c863915102ba193c26383a10339000e043801309da07d41078169041e004c2768087014e07d40c580031521083e04380d3002602ec23f808903ea004c043808f09da4ef43278049098e15044c3916127fa43220fac4a901a6004c04380bb02ee13b423f90c5007e0a0c0618827165a029c044808701a6004c05d8177011e06969de804904ee454a0cec03f0922530a0c5c64f177209220bbc47f031505a605384a9083a2cb44ab882729563ea2043c013011e13b423f8177032606744d880572966488c5be93c7098e137427585ed04fa021c0538169033e066486390cd217e241cb7690c882d309f48a890c51f960bbc94f9131106a5bb4ab9886722a62b6489140878026064c9e3827d2966131c5be922300ae02d406982f3045e05a40d2915900fe083c2548086834b064c00993c704fa17b40fa90c71f9a069401c91332d3a096c2ae9124841f170c864408780c622b4b4e90c9224e0adc491808703d620d4247966a83eb241cba58fd2833b05dc009808f08fe034c81c81f5038905de009808f09da11fc10789b12966488c26384dd0bda0904053888504b2150c0bb90c722ba03fc13091590d6606743d3912484c319e43b486d304960db20bbc01309da090444280a7011e09847e981772199098600984ed0482029c23f89b1110a096420e826111ba034c0ef94b309ba131c2df8be90ade1db413782bb0d6606741329757038231a215dc177219109be7e7819d1f8909868e591c925d64a7c7d44259a2a243140bb8fca8483004c23f94b309d6137491189b1016a023c276822f04823cf479d915d16c212e41d791590a7e155c3b486d314ca0db414b91248483004c23f84ed011e26c4a5984dd09d608bc911888504823d2c7e98f4d00c612e41fb91608483034c009847f09da023c4d894b309ba13ac1178885016a16fc1208259035e098433684b326ae031c2ab834884c3107c243879d226a314c3b68abc84b311fca5984dd2446015c4d880b5011e0bcc9e3816900fe13ac26e84ed08fe3d0c5b083af0aae4cec5328b3124c254d46438523199101fe7e78e9f1d3a01fa120c01308fe13b44d894b309ba13ac11792230bda504c4718a6b050a4b82117c013244617b405a8f391e6e43145b084b9075e454c2ab8a652246095c022855c841f004c04784ed01a640e4807903f0952083c0ef80a7083a03fc4e08787239220e446e929f1f224ef43278445098e40dc0df8be90b7e167c4d3903b09f2092456a420f8026023c81c847f01a607d6b968089206e40fc76393bd0c9e14a42f684c7207607361428906838b13b423f818b013d067605a866d05520844a41418b888a174c07d84b082d315f456a407f8cda0902024c05101722b5496b8528802701fc009804902cb11e40aec0d3028b02ec044c0fb096501fe0098049017601fc069940b009a059c23e82490a0202240a2815d101a077cb468207228224740b2841f03862004636415d828a0224009807f08fa))) (q (ReplayFast.packedGroup 6 0x23415f82011f9e1acc7e383191f9a002441e82128013023403986b31f8e0c647e6811d057a12aca0b80dd221210740048fc92d3a24747e289291fa50c6608e82bd0956023418c80dd22120184b5a8fc88633047404686cb095620ec41b8915117204bc7e484790631080608e929b107223ac41b88b91076245415f84ab147e1b2c5c28941090e1acc89d8479123a4514100913f06335c3c96942bf823a0af40468073016a0afc7e18f1f1e42449c94d8a3f106e447c45c805709da11fc223926f09ba250485e92fd2242024c2be89a122490c2618c929a85d71e946c242bf940e0472137c4ab14524ecc3cf8fc284d744ac5e08fd2843b1b3410e4261a5663ea2109c26b1f8d079621382bd09561b1c3cf89ad2c4e3f34b438fc883af3f3c9dd8fc4823b000c08e820f011a3f440eb978d22bd075e001807303ae44a40f290cb072e44dc0468fd1023a083c01e82a7271e201c0c980a704b611bc56e94da83cb000c08e820f011a0fd47e841d7823a083c001808d04423f4208ec00308fe01cc02b926f023a09840a7cbb9005d0476001808d1fa213b42bf90ca811b000c03980d301f25554a47848504fa0474046826122be0a9c1549129226e0b2415b9437228613b425b83232196176418191630daa37a2046c11d00e6523c0a7914b03ae0474039948f029e452c035826f090a555407c800301a64ef432781e50426086c164955b0162023415e86690c3a1b2c29584d506d219646fd41e5823a053c039948f224e0d548a5414f80e6012c24291bb2aaa03e400180b5054e0aa40f282bf029e12dc9de864f0bb225a420f86930a4a4b74058823d06521eec387835522550afeb8e81e580e6555415482a7095609bc8dd948f2292448489783610cd20d5c276886f03ca053a137c11d090a01cc8dd948f2aaa17b491181c5057e09bc8a59149054e0aa42a0912112c644ba15fc073090a17b4911814f023a5554001915f054e17ec894426f80e612142f6922303af5c740a7c11d00e65554a478003227645048a182a706aa447a08ec48500e6523c08e85ed2446053c0e2c427085244ea0a7c073090a04742f692232376053c0e285f5227d071624285ed244603e4a9d955504fa19944a189012cf6331a0a7c073090a04742f692230bea083a08ec073090a46eca4780f9000654ec0398b7d0326555413e814f023a10a48a48bcd229d053e5be81932aaa09f48ad8ab922c5047633280732aaa09f40b589011192250c8a482bf2ec501ce0a782eb023a071403980030046075c82f940b134a41b20ebc14f05d6109c08e81c500e6121401184ab0cca1b0c81a82bd2816557481c86190a8251020a7c023023a000c039814f206904760018023207a28cc0e2407d8aa6173423c850511de04742d981d700f901ce18488a904de07149058072861309bc9fa815680e701cc175c023206509de00180231f3a3e5c7ca8a2f0956199450c82bd257908062a084ab0f4a189c2df8619176616720e2c023040240ea039c201004601cc81d415780460baa039c023000640f42768003004612ac184858f0b9a01cca7883490a7e150c1a68ec51d92403c81a8277007211b40e2815711790d360118a331f2d0d260118f91118640d2184c665095611fc01183090a820d2448e903f0d8a1e942df834d118e2324aa9859c8693008c18483491f210d3646e890128120dfc5f44349804624f481a4317a7e24a6a100c00304020274184c023207102762e69257090a034c04e42ff8046416c7ca87a502dd080617f83090402008c819902f2b0e21b4433883b121e4a6c7c8814f128e40d2184c20100461acc8194201884e008c2a084ab0cd208040f2903f107a2474884903485ff008c81e42eb800640f213bcf91128240d2137c0231f2109ae33481e484b3199412c425f94325d8a12ec28117090906235843c838b199441b88b91076245430e86c30a21063e36583731f2d05be03182bd02dd01f6377807d038905de23c92d28047158c0114165853a2adc48281930ec204d606091c3298d008e001802280fb11e4a96807d130a14142e696a10b66102c3db9665275614ea039c505005d01c6871972d21e1008e03880231fa101c6038802302c9007e23c801e80e34d24130402380460902012d6e3026d008e039825d004a008c128807108d204d48538435002644a209ac469125501c621a801302ee158c8ba4023804a10d4009826f04ba01cc038848502ce01349238495004604d405d8cf32b4204cc09c81210326131c2f6899319b211a417f86510fea485209ac18f026a17b466f4135886a048412f8317098e184c32b813507b61a720c7c66f0bd617b4090825f098e063c09a425f80861104459883118a9063e1ed83d70d3104860998121027101c6242826b0c5e01c4923407380e60974aaf93e70fee0924280942f0486009421a801305d609bc48e848508c6502c0b3804d0176098c9c18aad23625b9c1b5835d10921b8c12f82772cee063c1d78027027214344b980a722ae5ab48ae425f85564daa12ec26f004a10d400980d3061201cc23e940b048250bc12f82c904ba29dc48e955f05d618ac0ef8aad0c222fac46686ef083e0e043da840c848309040124309804a598417fd34304c10bd6aaf9565142109be1379661004909be0128435002650d48af4241acc210d4009826e804b) (q (ReplayFast.packedGroup 6 0xaf40e24151a91e00340018151222628cc888415181f2523c0018151222e11a45e4415181f2000c06982c9057a2f1a06dc0a70952004c097806b0a8a036c0e589b1001a19e40b786651f8e09bc213958b02a23f120b7c1f501b7004c2a281cb025e01ac4d8800d0cf2036c177883d02de07740f2d12d2b1628a20eec22f001905be4d8800d2f1a083a06cc00d01b219940ee842700d604bc25486790d8e0af40f287a5090605bc487890311824d1c5128545014e553c50d41e5801a036433281dd084e01ac09780130952079489c81f3083a05420f9c0d9001a1b1c03585d303ba04bcaa782011fa60b3c8a741e5801a562c0dd8b7d04d5036606c81dd001a000c8b191290da6223a06cc06b025e003433c80550ba603640e4841d270a51a4217958909ce0dea06cc00d0006458c035812f2b1644dc20880d883bb0794035812f001a19e44d88157223e562c5118b7d2a9e064c0ee41e580d604bc4d8815703ee04bc006867903ca2df451441e5825e01ac4d88193037606c40eec12f0026003433c82bd1446523c0e2c0a7103644ea0abc06b025e26c410740e1801a17f42139471098e1a1c914942480d701ac097858f001a000c33c8009020e455c33286c7057a1e94241816f122e06947e5883d228e55545be94cd2b1e10740d7879d226242dc2088e312b6637ba035c107025e004c03589f3001a00240d288bb228d01ae2ec84a902ae002409781a50952003400180d3228e0af4035861d2ec611a41648911122e44f445c883d14e2115c070955b0b2637d20d2d48f1f95055e00686d109e90546053843325fd002e00686890016240208ec00d0cf2008c7cb815120a22f0408e412f8006008c81e812f029b00340118a33206904beb46818e823b4a0482240138046403c08e8013001a26c4bc690c0823b000c8658013001a3ea44d8948f2a9e07144be409d80aa5622009c009218900360068a07023a0274009800d000626c47e882212285047604e8c6f00250276009800d00120274a47810706aa451a04ec09d00123f2a04ec09d020f00240019154813b0c24006401f836e2ada009c09d02ae00340119039002640fc48e85652069004e358800d823a007c02a800d019a0a9c9c7875301f2004c0d2958b0ba65194ac481d7083e082408381dd03e6053409741dd84463a9a0a6c0b500260694153875303ae0334104878f0df605cc07c958b00aa041c7e2841f2b1205340f2889482e70f943bb414da71e15ec05a8430820f02d406682a70ea60694104958b03ae107c00980550ba61acc9c780f9020e44e40a681f3025e15ec21881e4825f27c4301812e829b3d8451f8f58825f27c49b089fa820f0694153820900aa0a9c06680f9002606942e9938f2b165194ac4875303ae107c11181f313e2041c1c48584820f1d4c0d28055054e033407c80130ba64e3cac594652b12075c20f822303e602d43c7857b020e279c18f832b06ba18ac21891b4820f1d4c0d28055054e033407c80130ba64e3cac594652b12075c20f822303e627c42bd878f0df6041c05a814d086204ba083c1070a0505361538753034a075c00987b700aa562cac4841f01a60b2435981dd0b6e05344f08173101a107451f915a829b06942db82a7271e033407c958b0ba6519402a958900261d4c0eb841f044607cc3c786fb0af627c405a86b304c205342808631056e14f42338809153628fc8b142b78a3a54746794261898a14e4a8e88ca84471cdc1a0832f06761b7c3748731063e05b41c185390b061cfa104c6710efe1a620f9c68103e61804b7286250e1a08b20f2c9f103ae174c3c789530df61a5c40483e514a5075e2e9878909e21a6473d894d09b5069606680f900123f2c0d286b3001228fc89e41a5802600248aa40138446004a006c1a5001a44d20d2c01f0012562c8a9400d8006075c004800d1ffe09748d4400d801a06940f2801e840317c423c898483cb029c7a185f1229500360049153056e069400f800301a63d048a58487021200348ac41d7834a007c07c8b7d0326075caa79225291e445487380ff23760adca6991a0834b007c0d280f92aea44d40eb954f23760c948ac41d78012454a0d2c44d0012000c0d291a91ffe25bc53941a5a502075c7f684690349075e001846d03ae429c8cb41d7807a0e448af41a5a14e069200fc01f004640ea00fc01f031f00240119036803f122400f80230d663e540ab968d031d007e0018023003e40f20a7c9f10b0904be4bd822a803f020435980230cd2007c3658a3f0e8a415417f891d20a1007e0018023003e495c23390a720690476011902f023a26c40049122823b004c894811d223e28fc7e1411da91e4484b8e911e81bb28cc7f1408d9682465203ec8190b6601ce2a88755075d01be02b93e88013000c03980dd00de002402b814f24dd002606e806f0012047404680030ab604bc74e8fc70bea075c7e6807d014e150c0f241d79f8e109c3328679095601cc2a08bd504de075c454839704c104be08e80090d8603740378679011a01cc0978a29057a04c4531825b0c3244b496982092d3a44fc4d090c0825f5e3400440dd825e002404680dd1f925e3489d412f823a0024361807300ae01bc22385ed095612f206ec11d14660022037c009023a0234233847f08f201bc45d913a80df12ac21c88b7025e01ba004c11d0956) (ReplayFast.packedGroup 6 0xa9c084416b88de0012037c479112d00be191855b02d619e434f80b5005e0c640e2806f02125a740a8829b2e6a096c3b78901116a2504097844908960b2415c8d9324c234fa037c16b033a0712017c0a70d8e0c8c0b586650a860cf40e2825b118604bc01781a508de23fc4968619094e05dc098402f867a0c8c2a1819902d60714461812f00de054434f8435005e112428285ed0262129c19286c70d3e0a8c1648285057228f4a13406f82d6071419180df14c20694263806e867b07b40b581c509da0ce6a1e81a4864b1b1c0b581c5034a0424538825512e10c8e00589b106330694a1e81c502d70c6424092230bda555413e948f02d62404464831b928e04ba18cd55504fa523c0d293f3025d0c5e03487168613482cb0788a88467150418d418d848604cc0f1818d0dea47bc15287271d225a2cbb385d90bba23a49198a4f04665d0204acb050b2203ec04a87f704210bfe0cc87ee826719b4a41821b0d29048e9718a690d29040e121804d02ce040c3fb937d0266179c091937685df04c4a0981b0859f3104665808519190afe05b83c882d315040b442bdaa0a229a15bc28300090a8633385790a8650ea13bc6d1150d09be3698a8683d30a74060882f10da503c0f48a6b23b212342f6897e800300045c4426b800256e2130c0012d55097e000907284bb000477a424f80024022117c0011de5088e0008fa48443000484a420f80023bb2100c001210107de000907e83eb000477241f3800241ea0f7c00120f907b6000907483cb000484241df800241e20eec0011ddd072e0009076838b00047d141b1800242620d2c0012119065600090ae831f0004858417d8002425a0b7c0012159055e00090a082a30004845414d8002429209ac001215104c60009092825f0004847411d800242aa084c0012111041e000909a81c3000484e40dd80023a3a06dc0011dd503660008ef081a7000477b40cd80023ba204ed79927820a32046c421101101f61a0833d06720cb4a03824e80f71b444b6407180420054099406b835e0df41da406383aa1ea201dc8530f0e21b441689af2959008e63287c118c5007e14e8134801b3f2c00580f72d25002e0009090801303d425a400381ea0332000c00d00165e3400580090006000400f812f20025c740d28ff28017007c0978001001600340018009004640047f48ffd08ea28cc7f940238002041c5c282850019007e09780010016003400180092376523c8d38a3323350006006800300460004b96801f0912018ca78803b16823e72031c4890002034c0f6403b8912000408e80010912003401d85c72e5a007c33c859908d609da01dc00d2e5a007c000800b0006008c83684ab0d8e26ca00fc00100160034001802301a6416482a801f01f6502c5199050803f008c000800b20aa151c2e3800d00064164a9f954508ce28748284001801a19e4000801f0076018c4d891bb03c9018e031803b000226c48dd8fc680c7097400f403b803e003401d829b00c604c45ae8639062d018e00f800d0002000c8dd899b01a63a747d48109008e17dc7e4403b800200348dd801f0d8e199425585c700c600ec14b8bc12bd64d1c0708467120206c40dd91cb00f644247f14063801a5e34ac58001001a000c8dd801f01a63a9408480dc807700048dd806b1f85007e00085470b8e266c001800901a6007c4d891bb00e23dcc7f7810900720a848c5401f801a5e34000800323763f42000c00b0006456c00f800b001a12ac33286c71362174c00091330376562c5be8fdb1fd60a5c07040019362002c89f800d0536003415e84ab0cca484448088c914ba242c43c86c700021914172401f8016003400f913314c600340058063000626c4046401f80160034001958b003e45e44d8803b04aa46542fe855c803f562c0dd800b001a1b1c94d8bc1106a240c4d885d322da1e7c29f834a802701f41d7400b8026018c0068b41003e002c27680092279007e005812f0026519413e8b85001604bc0098c8513ae20d4433946504fa13b40068003003e027456c9170813b004c035d78d0019007e097800b190a13b40098063001a562c5a08003222605f48c04013801613b4005800d0006008c009818f190a007c7ca8f9d1f1e109c4dd401f8016063c64284a9001a000c0048023148a007c2f9902d084e07ba00fc18f0016291400682bd282e20ec48a97730c32557c0a64013801600340048013003e01ac7f4948f14664612035c00b036e2df47e3401f800600248c98a751fdd004e009841d01a6163c0ef800d00060024035801f0da2400407c8bce803f004c006842700161074254801f0a7e0652035c00d084e002c25486650d8e01ac0db94650ba613a413e947080d70af40068009034a097c8a3401380160024642957d01f23f2a005c12f00d626c4009800b00d6036c097800d0cf2080453d401382ae002e035812f01b6080406c85d7085e1d8451b954f001a004c3638151059e002c13e809d0b89054603580d90bae04bc06d9469098e00344aa86c7085e1d8451b800b04fa0a6cac4805522cd004e035812f01b608040098047025e01ac06c85d701b651a4263954f02a21c04006415180065de47fc40db80d604bc00984a90b1e003406989b101b62df424281df083a064c0a8816f084e199c97f416f825e036c5be8193002601ac4d8948f041e))))) (q (q (q (ReplayFast.packedGroup 6 0x40a475b40bda9d61062019c24501460ccc37b81ab08f218b4193848504d212b40fa82f905f602dc37c83350a16119c0b080bb0dce0bf465986bf1272198c24c82b501ce03943068191006600d48da8527045e4ed42c3878d03260ac414180bd0ff2342c4178f8b1eda54947a9422f85260ea4117825f1f150a4e7c38f7914723ac2117c3a90e82097c4138f7f2c8a3c6a0fac6f70dce233c52c841914cd06ae05181610176091437b86f30dce0cc419386f905f20bf4aa384b31d2210843dc88cf019a02dc07b81f50e1e1e5c3cd866d288e32cc07382112b0206240d5805f030e29f20fac333064e09a44678ebb1eee532c14180d988de27ba051c161048a13b423f808f2a8e12cc25785bd014603dc327822f03ea46fc06c40a3817603ec17c8333064e09a446786f306621ee437b86e70df20bf405194cb2b0217b401a805d05da183c1418419288e156415a80e70312064c061882f10ee218417286d51d76584c7aa427b9efe5bfc9968eb684bf1b4414e8a7911aa3aa20b0c0cd0dee1b9c19983270dda058407b83f12d9a121430982631261058617d8245019a0ccc193825f06321bdc17e8e8d04d205842ec808f1da250f476e866d123a12d420c862d19661aec072803305361fa413d829285371bdc37394eb2906089430942938dee1b9c8da8805030e184a0b0ce8d04b60ccc19382690de60cc43dc88cf08420584770425f848a1bdc37986e706660cc419380f5001221fc259968b160a09a423f852d0f7218b4659866d14cd021e763829d1e763cdc7a58f2f0a821da436984290942021a122c25f019a253c0048aad0b8209147c08eb91dbe421c257881f08fe20a462a8f72848b0ccc19882c7155a033412f83310de61ef419983272aae09a4122829b05260b5c6fc86a11be90a6e6b78d6d0d4235d2122c25f019a002455685c12aae091476d8eb50e063df2122c0cd2aae1be419a8aad0b82142c12f800906621bcc3de84a706660c9c13486cb1306096c74682451d590a4e7328e6b0d5237da12fc0cd0bb2097c79d8f4b0ba63cdc7a285731e4d097e2e985d90b7a0cc437987bd0dda5b34276847f096603d479d8f4b064e0cd40b682f71e6e3d1477d8ec70a821e9436694c318ce045c70442458c3a1bf2101c06f265e093a0f7c03f150d067e0cf806e83c3501c07481cf0db205fc1228032835b01bc049819f81ea28220ccc4090215024e0498671016a0f7c34a809300de000cadf409381265c4c03740c781ea5a92049c0c70125060e20480ee818f01bc07a80c70cda55248e781af002a486c3ac806f020b03d45e940238046319a079cd851b021f046c140c7818e1b9437a810501e505de36c807503c21ca2082c06f0552000c309869681e7031c03780030012176437a86e513ca1fca063c0b5075e031c082806f01ea2b3c5be806d16d203cc0c18758820b01bc07a84b500de000c05a83af018e0414bab826501ea12cc2e685d90a5a1ed420f913902c31b544ac410580de03d4aa491cf035e00542ac80eb0b4e12d2063c0b500de0ebc07a84b5012655248e781af002a15644ba80ea812701bc07a84b308ce000c1904083877203b4582968b0e4e18b452c406f812601bc082815080df01bc05a866d075e020c2aa8557151e024ca6e94b502c2520c34a847f27ee12cc06382f282c3023c977410580de19b404180b5075e15542ab8a8f29ba041400580cd034a06b43a781088107024c03780b50cda04140868083079215840e08815271e054412f800b014e09ac0848203197504b633684b52d1610b40b04083812601bc05a866d075e21fc082810d02ee47bcbb8812d063a020a0bbc09300de02d433683af10fe041408681770aea152c9c79367102a020e0e280a702a204c4084826b01060c0c54141778bda024c03780b50cda0ebc082819907be1d5ca4182a7058a05dca5a8a310362002c0a88311021105de0498105021a05da0ccc5ed012601bc05a866d075e04140869279296a05de005826b05360692049c06f016a19b41d794dd020a0434154874b290647bc3b087810bda0664066809302ed066603782a929061e448f780b50cda0ebca6e83b92c724cec2f088d68127024c93c806f055247bcb9880b500ae4fa456a417780160a8c0d2412d8cda0aa415396d926ce1a52082c19900de05dc2ad819f03de04b4082819f02ee13b40f7419f80de02d433694dd0ac2105c3bb80cd03da06b44c7810902a2220c0cf829304d621fc33680b50eee53742b080cd035a071412a82651a8e348c63e86d5018e27a40d841d784b60b6c69482df1a9d05de0f68177033b13b40d2417782ee0666037866d29ba03340f6800b06f2263c2ba89cd271e0714274888304d6096c132863f1a8e1b540d8406f80de05f20bbc06f02fa07b42c784350ab604b4082406f80de0ae4084819d00de1a7c16481772aaa095413f82651a4101be0ce819900de263c0a8828102d501be3a9938f02ee1a7c164832500de07040eb832280df562c1928055033a066401e869f016a07b400584cf04b64794981812f00c201ba192d69d02ee1a7c164815105720a043658d908647107c0a881b105720a042088d8c863302d405b824e8547029c2a182a285ff355c3e28d54854707b417f80a6853707b442580a6833b05dcaaa81c483330664503810883331acc0d24177940e) (q (ReplayFast.packedGroup 6 0x3f3c0e280bd1f220a443338e9f1d3a3f34b228fc9024a20bc53592071f8e11cc1854125838a01047e780bd25123e4204bc0411f9e071405e8f910522199c05b8e9f1d3a24044139207012e03a67e381b91f51020e0208fcf038a02f47c88667016e3a74b2c9341105e209c535808323b217d47e3824d08e63f34b228fc880ff071405e8f9100823f3c3b0807f0f1a1e0c7e9826f038a02f47c88e9f1d3a010c01f8fc715323ea205ec0f52ae901fe3b0830700fe024e0208fcf0522199c545808380821b447e7407f808600fc15d405b8522272a020c1c50cda106405e81c900b6029c02080031f220a0c03f8fc5054a1c14acb9483041e5cbc7e38fcb0ec23f347e985bf1e0101fe0e280031f22029c29f837113b205e43c391c9105a23744538fc72622182426386950ec215dc2b68fca8083016c05e81c5083202dc020807f01ea067c0498009070a169c096407f80b6071433680bd080e02dc02083df07063f0c13f80a708323e4403f8fc505560dc44ec96fd192d01067e181eb038a09fc02d84190cda1a541098245044601047e5407f80b6029c0e2866d017a101c20c87610f161e540188fcb060e511c43e80e7105a12d48ff85bd1d5d016e0e2866d017a101c20c853f082e1dc403f8fcd1f961a5434b876104fa04947e18265010605c415488d70f1656dc7c893e71fa6511c2df80e92406016c7d441258cda01fc34b827d0d2a07143b88fcb082e3f3420c80bd030a101c05b8e9f1d3a000c1528f911f8a069c1178fc72d52229c7e9882b1d221e14b45922708ce4cec07193190d02188c1d681251f51020e20c87710cda0aac07a8082817b19b405e807f0d2e09f434a81c50ee23f2c20b8fcd083214fc74f8e9d03f2000c1528f911f8a08bc7e396a91fa645a4748891d0f0a119c99d94e1062a1a0431184c71f520634092422f8aae3a7c74e81a083f319b405e807f0d2e09f434a8761038a1dc47e584171f9a106429f8fc304ca05c40cf8f9105560f1c53e878b102e3f4c3d58fa882e307ac336807f0d2e09f40e28fc7289a50142338fc9095e532c28b802a80ff071420c85550aae19e474f8e9d0bda01fc9b08fc71f865134233958526f63e4205ec1c51d3a02f40b885ed045e091400187430c123e447e3830703f24e52122c1c5083219b474f8e9d1f8609fc0f580411f965c5c2a585490bae59649fb800908ce3f1c7c88be5055501067e182570bda156c38c819f1f220c1c02091c110f908be0e280b7048a0f7c1174245817a05c41118fcb1fa617b405381c5083219b405b8ea3159a24cc92c80f5056a3e441d98fc526f60a947e1422f838a106405e81710446156425f866d005621ca111c1c5083229642f08fd30cda02dc74f8e9d24be152c93a894d10e61c547e182650daa224412b810b01e505c605e80a7038a19b405b869507be088c7e98a5f02e21e547e2841f0daa0dc42088e0a82e3071405b866d0d2a0f7c05e822314be3f4c34b80a7083215644f282a502e1088e0e282231f2203d4b454223814e19b434a878b1f8a0dc40e28419016e0f7c05e93230ab212fc4f192791f9645a41c1869704fa1d847e680bb15020aac65c8c6b074e164c7808fc6817b029c33681c5016e0f247e5820f04fa088ca9885d10f5a2ce400486b90b720ad47c8845901ca2a1406080bd104e1e2cb298fc48447083c0e280b70ac219b426c83830792029c20c8e9f1d3a3f4c11182a7054a22947c88a811f8a107c7888371082232d2111cfc3042605c67e1826504ae1b546838d4706e205c47e28a7d1919084e0f5820f04fa071405b8e9f1d3a0e947e3940502c1083e0e284191d3e3a748f79733114a3f4c1328fc304ae1b5413f8d2c83b707745e941838f6e076c0c141dd8d3e071405b821300923f340ee820f1f9e3f4c42786cd0d663f0c132825705d5084e7e38c551062088c7e684a70425088e0e28c55050625847e4846927a5083e253808f1f8e3154418821283bb19940e280f51f221b1c14181dd1f8e083c7e584ed08fe2d247d4875b1f862904537420f83ba3f1c0e280f51f222d240fad2811f8507760e280f51f220a0c3328bf7105e29ac90841ab88ce595a0b1d3e31f9105864b08fc881cb064c1d48ac70eb5037623f8fc681a700b40f88b090685023604681c5014711a4069408d8086028c04640d384b64cb42d083168147128c30e86cb176102369978222810f5cbc3f591ee80670ccc37b80330092173404396890c5a023406e820f03ba096c01e929123ca097412380d2811b0ccc19382690dee18b42578467016e227c004808d1da23b54746803d2522096c03496431dba3b7c3368cb30e2e1eb446786ea811b0ccc1938269014602347548f691ec61c0c51c8f7307e63dc2046cba3011a3cdc5d186f306620c9c2a3965b103e421c75b83f302c61edc467842110123aea046c6f306620c9c7bf8f7907e6058c3db88cf011a3e0a051c3a91e4e010c45385df272a4dd441585ed1042028c8148f512e123c1a051ce932e123a82043c0330b9a12142574033819a0ccc37b81ab08f218b4242816101760914019968b16e22964043841904f500ce1228333064e06ac24282690dee11e43168467014605840fa803301ca3aa49978f6281cb010c072882b26810396199832704d21bdc31692270dae17b4410804317461bac3f480bd1efe) (ReplayFast.packedGroup 6 0x36e237803d03ee1b4432e40cd899e06c442b8220816b015c00b81ed034a4e242fa82208167005c0d240578132002a00bc1310132002c00b8057001e04bc32784c7291e02cc127405780ae02d42398081028902d6127806f0442093c23994b3098e023c0d88be911c61da453586d3169d015e09780178132002c02b8016816711fc0594057811e131c02b81b10a8216fca6181ec80af150404784c7094210a404c824f00de29c42f68057001e02d40fb82010da6509a02bc24f14e2023c275831900de295402b847f01f22df4aaa95372b1e149429180b125ba086c11e83290216050c0d840b5836200e4037822117d20dd446f40b38a8207b4a6185bf1d2206c200bc0990c9e005c00780e502de11fc937805d2ce6038200bc0b3094210a4226809903e61504047847f0402110ca59926f0bda093c00b805d15aa072c0fb829f0ed224fa059c099011e11fc22194b324de017400b824f0bda113456a800b0362088408481a3053e2ae204cd72d034a02d40598221033e07b436885f50ba602640c9928c816702d41278221016a067c01780b301b603340f6813102fa06dc0a886670b6a029c219826b27c21514a1d41b783762df40d5d43d001d067e141824f0442276c14b81512b16042205ac06f018902ce059972d034902ce05984850b9212ba059c0b30a8e02d403783af0442198c12591bb2872003a0c8c49910e5061616a8d5e81cb0644098800f030a093c0728b650092069204bc291012d0646007817d030a093c0728191033e0694a5584ed03d9067e0c881a509da07b4413882d23fe1504b05824f0346163c097891d05dd0646213830881cb003c0be8185049e0044072418d85324c2a072c221031a0394098418d8406003a0c2c17d005e024a0bcc0b701d6486c93b82c103c105d60de8c9682e70764408417183220084ad64163816e00cca6e8acd14b21884ae5802a82c30f7c8fd414facb2119c0a0c5d70f12007a096c0b7075d037606e8789024b174c0a740e986fa074c20080ee815f0a0c15c80ae81cb049407480e512c245343a89034824b03942e68961033e03d400184b108ce4484a26913a81d303942e6894f02c1039692b8479025d02be1c380ae81bb134c0198547075e05cc1f740cb8e5a08ea060c4a308d60e1c36440978cce5922049c06f044101fe03f8c45095a2e9a03fc07f188e1f843f38c490282310a03fcc4b0fb6311a03dc42d129901ae31686be80b70bfc3ef87d31b15011603780fa803f569c13e94fb2cae20ac24c92270c821a52007c1c5003e03d47c88283008a12b4233800f1fa25a2423f8fc91f8e4f4c62a401f803e12d2022c4b3095e003c7e881c501ea3e440ee85d31f9501062e984e50416542200fc01f1f9a003c7e881c5016e17647e9884f29e900fe233938a803f003c7e881c5007e03d47c88283003e3f1ca7d882f14d60104b258fce8083003c7e881c5007e03d47c881db1f960afc05b8e9f1d3a158433789f1038a00fc0078fd101ea3e440ed8fcb05720a0c00f8fc729f620bc43b91db2a4e1e547e98a211f89007e0078fd1038a00fc07a8f9103b63f2c15f8e9f1d3a007c7e794592622281c7e1401f801e3f440e2803f01ea3e440ed8fcb0d8e007c9e88a2b09e61d840f78fa8803f07140078fd10d8e03d47c887af05720a0c0c9801f263e03047e1882f00ba07a44368fc5071a26a201fc00f1fa200fc7c881db008100fe0078fd1038a00ec053803f019e48bc0658ad304fa3ea400a8fc301d6486c0e482b514fe21ac3c392eb00835a947e5403f8326071401d80a7001e3f4401f81c900823f141b88045036e3ea407f817510a621b44d44045814e3f141b88193001e3f447e592b90ff6214a020c00f1fa207141c280bd2e6e06ec0d68fc31f523f2c7e7828b25d6150c429885510da1d8c0b18a7e807f071401d80a7001e3f4407780eb1266329400a80611f92483c21484a304fa0b1c20485b71f9600fc05e82a92e6e3f0c7e782791f5100fe0078fd1060a3f1201dc1d516020ed4077840100d5003e01d81c501ea12cc01d800f038a03d4abe8fa900823f3c142866708ce57ec06e403b9f2200fc01d80411f9e0a143338fc700861324942403f801e00ec0208fcf07563ea401f807b03e900ee0208fcf0da20a143338fcb28aa3f0c01d8fcd008a4adca7d82ba808b01047e782850cce20bc4138a6b144e4f849ce8fc91f8e17b42399252807701047e7800f038a154c0ea80e500b61da45718fd2801f01047e7800f00763e42007c0411f9e003c7e181c501ea01fc7d4804500f501feb9b80532f2100ee00789771f85003e05380411f9e01fc7e2800f1f8e00ec7c889d901d21dac367805a80773f141b880411f9e0a3c0e280f515a6064c36882a113623f2a007c0a700fe3f141b880411f9e0a3c33381c5001e3e4407a8ad303262be47e9927f096a3f2c2de85810d35003e0208fcf084e029c1b8828f0cce2764021803b018620bc413886d001e0a342458fcb0392247c7e68ad715f23f4a03fc1c5017a3e4403f830701263f1c0208fcf038a02f4a1a8f9081273f2c0208fcf038a02f47c8809701261da4074c08f1fa5025e01f829480ff071405e8f91016e3a7c74e807f008600fc07440838a8e17240d584ae80ff01fc0e280b71d3e3a7404183c9044e16bc8ed4083814e020c7e980970082))) (q (ReplayFast.packedGroup 6 0x12bc06484b909ba295c28b8cf2819306fc04f8c81191618f464640418016040c23f84ed0066202c28080410afa06fc04f84af0a2e0322097d64322b5004686390c50022432a095c01122990486005964d1f261b6208ec00b00ee08fc90d411b956a454a035c3fb07fe01ac5ba4119804a002c42f819901dd0356005867301a9042637786751965041e8f7866d07a61a52082cd291a621f5c697410388fe110c2578523299611fc92993bd04c903ee36e80fb0fae1f2c3f28e3081f703ec3e987df1d0d03ee71687c51c5d03e663c8c9b010a30ea028c00b00a201b407b864f0962149405540e5801e0384235825281c311bc89d4013804a17242a3801281bb4504235914a81b7002c39987351ede3dd4ad789bc81af249467382d319e901ae339806a81ab59dc09640d1ae26002a066c32d2771031e00585212ed10316005855303aa10140b88fd68187252c0618e570f92394a061c7c30faa3952060c881112603043ef87d71c4d03064498e290fca3a0205bc87b11a502d601b826d018502ce005807503a203aa000c0011e990286296864a8003000479e95af1e8d02560d380370141024e30482648077002c07a8ad3001600ec05e81c0811b002c02a887080a740f481f821d205d011e2c7855b00a6011c03ec00b004a0afc33785610a8e1724558803301b9014e00580250b92151c017805324da003c049807d011a131c8ed93d1037a1e3400984f9001649b40078961012a40ec8a580c122bd0256005926d035501f6274807c8127031c005408d80162584053824b287a40ecb19914b08d6217203ec00b057e198c8ed86f127a21d8489b9031226a064c021829102b9014e01280a7005e0e141b88acb13b601ec029810d0866009c158817480f7002c936800e80a7002c4ed85c90a8e014c233846b096203d403d8591206a45340b290c280f7002c4b0914a80a7002c1b88385057e198c03e876100f6066c029407d80160afc33185c90a8e595c029c05300de40f4521903a80f700940058081057e198c2a385c9156210d4029806f0562325c6d383df0cee1bdc2f185e900fa36849398059077a08c4116807712f65d52037d775001500be012800b005e00fc1f980470912003cb5280f500af50f481d4053a8724322023c0250176029c1f984350792198c244800f008e0a0c62a82b1105e209c415886d2392208428f80450bda50e40058043226a02742378f16808f12240078025050602ec1f98435008a147c2f680250016151c2e48ab1079219cc1138033027628340b9812513e25a941ed83dd0f261e344a995830456035c27f951d02a616ca022c081055e108c132825b24e634aa01fc00b008a00fc07b800f008e50f48ac404798aa20bc43b82830cda053c237825b17ca04aa01fc03f008a011c5d19158808f002c0128f3d1e76106433684b5096601ec233944d224901160059713207100be8a88027206e002c4b09147265e003c07b9538804f04140054025816e002a00bc47b001d002e0228025004e002c127805700a606c2005c00b01ca005c276802f23762df4aaa818f029a06540c9827d0daa08a2013c0930506088402b8043004e00940be81090bf6095c478402780ae010c213800b004a0394242801702ce01142ad817d0362009c130815101861fc44178131122a502c18d402782fa039400b82a508560bd4053812f063619a42a184a32c3900960128221008e015c013824f00a71b3c2fa800b0ed2182a023c0450361009e02b8025008a06c4110801700a6002c3b485f50d9e21fc007920b116229ac346827d01a206d44ed8150804b015c037824f0016156c00b808d08f22c14b4480fb009a059ca178a8d049214340598025004e1c8c189815e804f005c582806f01f6059ca17800b0ab6093c026968904921434012811b0bda1404023866d09da0484a898027012a0ebc0998718804b17b408c8025024102ce582806f01f6092428096890a2e143400b942f02ce11e4336800b0ab647bc34a80d50ef2544c04a408d808e015c037824f008a002c00b84ed016612d425984850a4214bc09e808d019902ce023806f049e015c021800b0cda01142ad8017016616f425680fb02ce02d413088a7105620b491391ff018a131c0668469272a17b434a8761140215c497b40cd823a04d43f88156818b10ec2b484690a8204d205ac01702ce16f4037824f00ae010c3368045001613b404387eb027a09f4152869514fa131c29183d911ae53843ba94cb00e2040c23481e4816701bc4ee84ae808f01bc2e689f8808b5a2c02380450441024e049824e808b5d9c0224099aece003a023c04700af067400b4047808e093c005968b01f23a4423385d92d12003ca1f801701be4a440ab8397020d011e00b84ed286a0692005c00b008e02ec0624047849e005c91280f9001e13b40378056802f026400580170092005c0f681a50166003c42288b3104a011c2c89029025d02ce00b81a503da46eca05824f0e7a04ba02bc3390441005e00b81a500ae02d405980570262150406681df094201bc0fb80db01f24a4400740db80de07dcb4582010ed201bc0fb842704e90336097804700de036c2428e9108d2033206dc06f001e4a4411040b3802e02cc0d2805700de02d612781310a820c540f640b388f2015c05a824f291e3a4400780b3007a11bc06d80cd0261) (q (ReplayFast.packedGroup 6 0x1c0408a05011e0204003825b00c6029c01e80bd206206f42c8807d21b60dc481a903703860a0463e902904e232dc64b82170432207c807835f109a4c0205ec08f000e3b2c01e8033054a029481e96430b2240d2052c0a502e1023e003805680c7001c2a98591206a00f4b219291207a05c481d4007800e164402385910102018c03e808c81030004235859101c1011e62a882b104211bc0404007895e119c141804708f20234003825b0a2a451c89083a90579023614194e1265e451c26790c2800f31544158821000e02065d190872295001e14193710bda538426380a718aa20ac4108827239200f412d908724d2022c8a38155000e0ea439792fb06e244ba035c11d03d1015603583fd035500a60148173007607940e740298052012400080bd004e5a2c04080ab04b6108c4ce805481030124036804b011e055c081920f0102402a02ad199133100a60248029011a0324912815102fe01540ce819f00da023c0ab80812d9606120cfc03b02ff00a40b9c04904960ab40ef804b04b602ac5eb408d8092033c04682ac81930004064824b007607ba064c027009201b4047804b241e020408180c90352067a064c0490096483c0148103055a01b404781c102fe03240564029809202f40f9806d0096023c08181bb035e009c2ff819f005205ca0f9c0bd0002092c0f7d12716f245020dac36303d105b603680c703d60794027816d011d061606381e50961052e1ae821704cd052651d8149030a384a0a4c2d705b2352a08ac24306d607a2089cc5b010a3552054cd510fbe360a040c32d029605240b980a9041a06d200bc4ad10110036141810d0326068c006808117f22f8c5d681150226021460f8c0118321c94293831f07b2050a006c6cd0cd20034056801928be0dbca4e8867121e19fc24184a32292005c25940ad83ca02b20b7c0b301da0d0a088d4dd2cba05bc09e81110d7507b61958329058d07ae03680c700f105b60568301001d0206040816c80bf020402f41e9810209a2055c08104c9003e055800e815b02b400740a98152003a058c0b1001d0796242800e82cf059c007404b8096003a026c04d001d031e063800e809f013c007406d80da003a0f0c693154d00ee024803a81a70bec0694125806604920c5c18b038d01ae19b806a8307060c0d840e981d206f2072c68f01c903160628616815701b405540ad80da02b2054c06d0151017602e94a283bf012490741dd86c6108200dc01b061d076e20f814283b3178c306418380e6060a0eac5a50b5604cc049417989324d3c9b641539b2a56cc049407d82a601f208dc25b00b500ee0ce808d2d16563c0019575007601bc0bc811b000200240e785cd0a5a046438781d480772dc401d405b80b61ff20ead145229e4a448b040e58bc608da01dc081007655d40ea811b0002039400181d903b6002429681ce83b70004b4581190e1e45148b0915722ba44e447090cc83b355d4b45841e83ab55d40018179ad161e72005c17900150096012885e82ef05dc00540e981d2002a0c1c18300150666012819883a71b6400541d18b82002a096c12d0015058e0b1800a839f561400541cd857e002a0b0c02502c102f605e800a80c7018c0054073804a01ca004c0090015000e001800a813b027400541cb804a29520c5c18b001507260128acc838b009456a41bd804a2b2a0dcc025042106de0128a02836b009411e41b1804a213a0d5d59d0015069631d800a83432244005419f839e002a0cecafd0015066e3a1800a832b1dc4005410f804a043a085c025021500ae015800a82230094088401d804a00720c7c227001505f6012843082b7056c0054175804a1dda0b9c025084905c620c800a82df5e140054165adbe002a0afc02508050576b88800a82af5c6c0054153804a0fca0a8caed0015053e012963e829b543c0054145a7ae002a09ed27700150406080800a827749640054135ab5a002a099c02507d904c657a800a82372c94005410390e2002a07bc02507bd03b6076800a81eb45a400540f1a462002a077c1d3001503ae078800a80ef01dc005407580ea002a073c2c30015038e160800a819300941d640c781ee002a036c06d0015024e077800a811f03ac0054079a436002a02ec1d50015014e071800a80a3039c005404981ea002a020c079001500e65d48c0b010a2f62000c47f00160094024800f0002282407a8ec71d96040c01c808f00a240ec04983a500822b52028c00b0092003c0008a0901ea00e4047903f1d8e3b2c08185ed00a2017418581a124de40dc11384c7039a40e2028c00b0092003c0008a0901ea19e4047903f0daa27fa01cc00b141203d4024800f0002014401c9547206d01460058049001e000450480f50d663a440294039801601240078001141203d4276900f007240f481d825b23ca40d4b8889610c3208cc81c404989020142000c049000211fc08185ed2a8e12bc2ec80c900ba49bc063811b05062aec4178a6b265e2aca064c47f095e16f4aa3800109da040c2f68283019243248a99159224e068ca55854104aa22bc2ed952881930a0c23f84af0bb216f4aa384ed020617b494e882f14d62184064915d22ae4334895854104aa22bc52d82048193040c2f686d323b1000623f80810176040c049825b24ae009423f8e910206010456a884f2ab613b401995470002) (ReplayFast.packedGroup 6 0x1f4c74240199b0a35bc3e9896a802702dc71587c51c51001602d8103000a027412594fb105e29ac48a8019014e004c037807b01924564017866508d60ae43d791490f8e074430c86ac8193016c0818005013a092ca7d882f122a006433e806e814f004c0378005298e19f48ac4019800a00648af8103000a092c04e94fb1056489c905807a813b000400c9143000200148a0810300020014125801300de01ec55d882f122a0ae412c913e80b71b540374013803201bc3df85c70a8e01ec000859100265a9409695470a1e146ca3391db01ee039402180172ec21edc19b832909fa07a48da404387aa107a00cc0050052174c000806f0f7e0014125809d2a8e5a34021801902122234053852700b603444a981910191016e2e98033000a092c037888d0e62065c3df83452a8e149cb4681090b0a126465986bd0dc6559c52383e08033010c04e85d3006601bc3df8733032e46e400c805b0216015447a80c080b707342a3818f0ce6049200cc733008602742e98033000203dc3c9805b039a19cc5b080e5141a27c49d083db003200b411880d080b702743c980432d1a000403787bf000a066401280eb01a200fc0ec81c880875a3404e85d3006601bc3df807b000a0abc021873300b60f741ec8a0d0ce607344dc95ff03320094085862301d60ca40f493ac80b75a34aa385d300de1efc03d805b0182149c1a291db0b0a0664012854b0322296407581152759016e03787bf07a20154515810a808701ec2e984b52a8e0274002800100de1efc06b9655128a036c8cc8ca304b6010c1e886430bba3232021c5d3096a551c037807b002e010c02d40db8ba6035c25a954700de1efc03d80ff2b1e005c06d804386d6045402186be81ff01ec2e9954708ce0014125858d098e538402b40db8ba601bc08d807a81af001403d968d000201bc3df876100d208e4023803c81a30014125804500f5029e2e98033039a151c558818f2a3213fc33995830249027600282b100de1efc20f824b0ba6000404e8da91b561f843ed87cf2e4e36bc1398db0813b01bc03d800518a650f446d406f800200140378029000a01ec02b8c551056489c04e920b22c1027603d800500ae3a4423c804680df01bc03d80052282451451b813100d228e4b46913a80df451403d800501a201bc2ea9141014e08e4034912d253a28e44178827227621b48e480410139034603d800501a2450405390c1194601a42f280ff04b61b4451c929d091a44ec41382b50b22472409d87a1227d01f614e83a2807b45041379144803f04bc8a44005800a0e140d6801f0ba601a40c2401f800a1e5401e87bf2d1a01f400f81c528d9007e0028385035a11442e98795128a0004aa38467003e328c03e803d0f7e06c406d81410182035c1e88ea30d32082433781248283174c00287952a8e01f401e87bf036201ec293858d0b0a268c75195932b1e046a088c21f12ce5e5c075408384b6105201ec03d050600cc00080050f2a020c2eb84af08ce05048a1946d033617b49bd911e810700040028795228a458c041946d2d1a071201ec03d050600143ca8001228a020c8ae84271e9a19a415c803329f60a244178827225621b4b1782a50b96181ca4e80a70d324db41b794c503665e1a01ed27f0bae031c2578467056d00162e9803d000200cc00484b5095e031c2338069003e0a0c7958005228605c4a41894d055500f608185d3030a5a34141803d0002096c08888db0822145489741118ba6061401e86d502060a0c90e41038ba6061400480698002015c819403d8ba612bc233807d030a5a3400480010f124574081905b20c200f481484a100d2590c40e9071116a05c499b8a5882075ac412d914f0a2a451207dc703229d010e11f81e8807f01dc036949f1f260d740f4402f8176174c0178007030900be2e9855b00663cf401f915901f6029c017915b020604b42a5854900861b0450a91248087156c2e9803f22b203ec017915b014e0a0c021817b2265040e14180430932595c3ca880281f70a0c2a68195151e5b24b2b915b22661e248ae841f0d9a10444f5403f807e0a0c021967f22b5034e0c08f3e81031b4436586d50b9a176407a916322c23d348ab81cf0cda12cc81f80c705064cbc9ba85df29c24dc48a7912b219a131c2f68041005614240d0808101a6117207ac6d501ea079407085d900760d1a07ac00901c31b2c36a803303ca11e412d800700ae4dd41418c55265e011c04694e126e220ac8a6914f2242016426385ed104251b433681710d5603d41be9269154a03dc3c2870702aa018449d814f1612044206ac25b14f22a9415a806101d503260008585025a161c07b87130f3203941ee88ec817b056c210408f82b60772043c66d01aa32ca040c66d23de51b415289e50371018ea1e906480af015c81e80630e8a40d202bc0570cda001c81c8063206a1284034846b007a000412d9029103e208c40e88ab10ee22d422a86190d760ad404082e50c660902040c27d0502021c8184063800e096c237943d2076018c33681a108f200ac48e9689021640fc28b94470daa25442328d5e80c711e481e82b90cd21b2c0039039094e50f481d846f04b655940ae8619140e05ac357902f04fa0a044878911122e40c445588e710f2284432f82e9201e1ce42078845123a40dc0d8903f0f2a174c07d40078b9a)))) (q (q (ReplayFast.packedGroup 6 0x4c01380390e2a051c2e68329021500e601c86d50016013c0634027804e00e400986d50016031c02a8045009f096c027404582e2092c0058049018e00043df812d026619d409480eb068a011202ac005004e00e400986d50016031c00087bf09321d5ca368055095a057c094810b033206ac298806b0292524406e846b0ed2451a02ac02728da092c01c80130daa002c02487bf009e0d1402a8dab1c460abc9d6804b0d6e18e47124055a8da092c00580490f7e01543ef8dd31cc20abc9d6804b0d6e256a02ad46d049637841578e79275a18e402586b71cf9013e0548d6e808b4eb4022404b834a00c4075401380721b5400985310016004c25680c7009601ac3e38e510172319a01cc0270f7e015466b40359a5234b43ed8d30804f002c06387bf00da01e425680390a46009c2e68531006a58244b383fd07f203ac12d804f1a6634b43e18d30809f0014010800b0092031c3df958f0212062404f82cf19261f0c648402780da01e401c8027006b002c25680c70f7e173429881b1009d009e002800b095a012406387bf12ce0ff41fc841f01d6008400a8531006a3a54013958f0312027c16786d30d9a0a948af4035800a107c01a8313079a062404f80f880f301b403c83ff0016031c12d86d51b0a360c3e28d6e80f31b54002806d001601243df8013095e06c420481350a4e008400a85330a360d1409c8165037e027c445403d800a002c02480c700021efc0348239000e524401e406d8016031c3df8cd7007e046c3df803f0016335c06384ad0b9a14c4027c04b009e01ac3e380fd1ca101ae6328e4f010a360a027c7dd05c21f446c5404b801612b4063804b009e25743e18112809f385c3e18e188097024462c80851aa100fe08580730f6d00e613e824b0d3a1a647518715000a1efc298824b00661cc49b6800b095a012406385cd0a2e148c52b8179098a06fc04f8021059e0444006c2dd05be31fa005c00b04fa012c1259483007201b40f58157172600fc0068531030900fe01c804f03d500e63df8089009600e404780a1010500e63df8089009600fc0a180d70a5a14c4055825b00722f843e38be2807f01ac01f801500f2013e025800b04fa1efc1259483011207b405e8142807f013c025800b04fa092ca418121023a00fa035c04f001609f43df80a7068a08aa027c00b0496181c02787bf0016092c044804b04fa520c08e82cb03a601b403583630285013e025800b04fa092ca4187bf009e074c74a834500f60d6c05e407b8f7e0224325404f8016092c30387bf0656051c044804b0c861c3a025c00b04fa01ec125804b00ee0cfc076811d009e07c40588120809f002c056827d00f60674034804e816303dc019818726c2130c0be404b8f7e0224058802f009502c6005824b01ee1efc13e807b007e0004072871b011200cc9b081e1016205d40bb815b009500fe8f7803f03a502c601991ef02e202943368162815b0a0c005407b801601ec04ec28304fe40ba049c66d021e1ae42f091ee80f70014005824b01ee09f43df81df019e06b400a804314260e1403c9333071d016e12d800f92122192005c7bf0112012c3df80890016003c04e808f0142004404140358796107a013c5310a4604e2008c3d3083d003e0f2800e8017016c3df8119001601ec3df8143017a023c1b2841504b600360f280b08017001402d807b013a009c06487bf0e62028406d800d015a035c06885310a5a148c1e283d7037e002c0778157081a01b407380a7007201a400880930f8e30745ff8baa8017001406481bf01660f5c01980010f7e05bc1a18077023a02c401c800b006a017c1128069054a004404987c7185a307460b84370079024e6008bad022e307a006c00501b61cc402d809d004e032401987bf013e00340a980ff02dd003606d87bf01421cc403d803301ae14c4296800d02da02c408e8262801b001404e80270192027c059819301b61efc050873100f600cc006811d029604f41a183e30802024a006c0050f7e028403d809d004e032404f819301b61cc402d8069001a0d141f1400d800a02cc019837702de0d0c0088077034601e48a89155056a1e9400640db86d61efc050807b015a04c40a040ad8f7e016c08c40a186ce02f202dc00500f6027401380c90f7e173402d80f1013e02b45dd80bd06ce0e5203dc005013a009c06487bf07a60f7405085cd01e2027c5da8bbb0fa601ec5e240a18f7e027401383d301b6012e02584b4804f1efc20f8027096a173406d804b814212ca013c7bf009603a4013811881d3001402587bf083e07f40e38119015b173447b404b800a1efc20f804b03fa071c068404b8f7e107c05689e7014e00a402581ad082203a412d84c0815b1efc0ed404b809602b20a0c4e117c20b84609413189c21f743e18c14825f00146e79132824b000400391428213008400a84d68207001436f86e90f2d03fe20580e70125036ead887ff0125035e06b8c1518261f1460640d781ae30e43ef8c2681af1f1c3e98c2481a32f145da87c7178503261548028809b00140c981fa801f059c026800e816f36b43e640a7823a00cc398836b00d605b4131409d813a2fe40538be70fa22fca053c09d17f21efc05e836717ea1f245f9409d8f7e022608c807b8306075425a406f8da6022202dc005031500be197833b0841004e00980b70fbe) (q (ReplayFast.packedGroup 6 0x2c063800f001a1efc01e824b00220064115801512a6004ca40805c803300340078055000208da00ac005001a01543df800f02062b0400883cf07a600cc00a8161293e08ac23280ea802b0014019800f07a60f3c00680550f7e040c560801113da0d8c0b0822a801b003c00683cf00220a9400a830d293e013a00ac00d0f7e190c329802f0022003c1e782a50f221e04005868f26c20054063817503c204440da8e94802b05c40528162801b005400882a5070a06b400787bf0066003400d80190e62564c1a28a1703c2229474a81ed019a03aa00cc0190016031c000805d002e1b544a8846f0bc9006e006849900220a9434b400d80220a9400a80190016003c3c887bf02fa04b4476866f002e00348d888d0801b0044152805d070a06b4007822b0a6a3c8c1e183db009a00343b940198016031c019800f0f7e1ccc30b8fd7006a004c7c988a502f9005600882a5001e1e443c087bf02e219b48f7803329be22940b14011801e008c00880150032006c1ee80ab04b6324c64687d118fd006e00a802500da01ba00cc025002a01bc33686b9001e00045288106802b003c3df80152b6200f400280250022005400587bf001e56c40b885a5095e039c10a84170b1e038c39980490066008c1c280ab04b6006402183dd07b606fc0eb810d275601fc00d87e7013a34b200dcd4109f6353200ccc87191a1f9c3f08c7f027e323a00ac0150022002c024803300020094011800f0f7e01bc0b8804b004201d403b801b2b6e0ca400c83dd0061006e002866d0d761e440b8800100be1ccc01984170a9e026c2d285ad14d21784a398107015600fa00ac005001e1efc00a8ac100660154423874d0f2e1c7c0168011004602ac00d402d801e1efc1ea83ff23be04da00dc88b07ba092c031806b13210056008803300020094011800f0f7e05c433686bb0096008400a807500ee006c5288a7c80370c3c00cc7330686099c1ff888a802300140058049006600040128023001e1efc0c9805b00220f641e3806f02e219b43c0879129be01cc25d81230df6006400d804b00420054029807101560624292803e80370014012800f00b60f1c037800102e201cc25d866d02461e44a6f80330f021bec00c869303261efcad886b7020217ac0a2802d00350066002866d0326002c01194470d72014431088170156096c04386d50b9a0062039c005004a01bc0b894df00b6003c34987910cda0f1c1ec800b009200cc000802300e601e4a238c9d01ce01ec08f80ab04b61b542378019095a357a03dc19300664eac09b4079800a05c40c9800f0f7e012cad886b7082e026c04f966f0bd501ce00281930092008400a80530312267a037c05b00160124157405b80b6002c024809c80db000400787910066024c018406b85c2124a031cd2d1a420b64692405b804602ac02d405d816e36c46f387e31bc5016e12d8126806347bc52888d6804b002c063825b004a00c402d86d51b0a002c024800100d201743d29129050e450a02ec00b009201a4057915a80330064007405b8b22002c024800100d2049400387032275013e3df804e80ab001400787bf0eb9013e4f681e701d500c60028025001e002c3df86170e9a3f5c0628637026a5d840108015009200c437187970cde057c01f85370e221b5404e89ce807f00141ec83dd111612bc1af809e8063002c399800f0f7e185c7eb833100921d3401882af0f221a440ba86fa80631efc007874d2ec218dc01286d504b634f469682d11aa100960558022801f003c01283630f7e10840098022804b002c063803100920004007825100d20a0c55d882b1042009489d846d0b9d009601f800b018e0124034803105062aec4178a6b001e09443df80070a2a4524012870f2b2604aca368a0f2295009600580c70092003c00387bf004900fe002800b018e00c40248001001e09440348283228e145489e40318016031c00787bf008200c43878035034a042c02780c0806b06c409a803e806304540e840258216004e19b832903d1003e00580c7001e004c12d80250062361c3f18d8280631f643ee8d80804b004c6a98d550faa3542007c0130016008c0078025095a016a012d2570061003e01892570f7e002c1ff821f0c8651440188049001e008c256803f00aa009407580350cda00f201ac6bb13aa1a549d6824b055e00d2012c7bf07fe00fc35a8133000a00c400583b9095a0124000802300261efc0128ea32b1e12740348007040d00d612d803480ab01040db813a809f12b42d4814c8063013c3df96090061013e3df802502e228d4018c0130046096c0184025800a002c024800100460094027806320a5013e0028025001e092c20780230002013c8c894fb105e21dc996919d02760ad436a82e6809f103c03e404584964cb2012c0250073008c005804900d10096007824b081e008c0008037017e20bc43b8039004a0ec40754039806e01ba012c041008e4502011c0c70015003e005805103d6004c0078025004600c636a80f28047003c01280130016008c04284ad0185008e01287bf13da0d94005805100460b5c6268c4f0f823142012c7bf0b560092007c25b0f7e107c1c2800f004f06b4014400f800a1efc1fe8013001e00c44f6836506b60004096803f0ce619b412581052b1e0abc24e810b00e60eec02e809f026e48dc34140138f7e) (ReplayFast.packedGroup 5 0x4414194fb1056489c410882f101e00dc003920b08de096c979889d265a49a4a70808b0bda17bc1a8806500ce00248ab91530d56448a004c00b000a096c237884502b20d6442188fb0c3e197c04084ae800f002c0088009001a005400c8007003617648ae401b800a002c0088009001a005400c806918aa209c213801b22ae22648b1401b8bb2002200cc029000600642ec80050016109c8ab916302d244aa00cc00b0bb217348ae4015801600240008014801b002c0048001001a00562ec9144801b002c00485bd002200342ec85cd003200ec00a4019800a002c8ab915d0a8240fc1418235012a45843b080d928d90026008800d0012006c002800b000245148ab80df22c2006481f96890146453a00dc005001600440008009228a455c006801b01be458200dc0050016458c0009145084e455c00c903f000e31548ae81b1104e250c331812d0016001481f8001228a455c62a882b1042209c213800722ba250c0d3828301f611bc365818d01aa11e435396fb19a100660058001228a000c00ac8412255002600280110002003400480690506005400c801b227a02d44158821003b000448e90872275006e257800900d2000411c800718aa20ac4108021034e247400f801b210e453200dc06918aa209c2138943000a01a4233891d011a0a0c9b885ed000e198c09686970d2a1dec00d4019801a004400a84af001201a400c8c551056208400e8021800a24748439146803b0014034828308ce4dc42f6946d0ef647bc0038171034e2474046801b8e0e00140348c5510562084233828304b64dd4996926901c20bc4890815501aa018400e96fb29b10066008800900d2005e0008283265a247489d4015801201a40008239001a005400b91410ede09da00bc00900d25a240234015800a00240348283157620ac913800122a6482c89e4011818e003e0f284b2801b002c89c8099004e40c4141800b22722474996912e8017001400787bf001a1e74393800b018e096c20f80f70daa27dc3cd87130022005400b8e231aa218d48d881e303fe05c4020804a8023001400687bf001e03dc9778b350016031c01c8037000202ec3b088db082211bc0039133025e44c49ba854125ee004488e4015800a003c00687bf01ee1e6c38989f70daa107c1cd8e12802300140c982cd03fa01647d0400d8daa005413e800b001a031c0648069157620b48ff8001047200f400787610032004458c809722b10066002800f0ec22a1c8a94011800a003400880150002032400580c7047201a400787bf00321e5c38e87610752068caeb8a872191006607b800e802b0014006800f0f7e005438f81ca802b))) (q (ReplayFast.packedGroup 3 0xad4030804b0d7900763a8801b80ae000e008804900065a2c00d88410029006e024968b0001001e003807c800b001407a400b800e3852000c0010016451200cc00b2345005e00382e2802b002c8954011802201148a5800b123a4582008c0290002015c82b4009a43a001e0038385002200240138068801b002c0008017228900260058283002200040048abb1056208400e914480130044004846708f20a0c9b885ed000e0a1c005932d008e453c355912080130044004800b050653ec4158821105e203c01b8007070a598c237825b261649a436580d329c2022c1f4835100ca104c451892701960aca004c00b000a) (q (ReplayFast.packedGroup 2 0x40074003818e000600086790052001c0344001800601a41418001001a3a44233800500110006000846f00364dd400a801b0506005c0158479003611bc008889d001217b432396890a2e532c6da800b00260a9458a4017803a004400d925d08de096c00c8c5502e219b4417882b10ee20841418017154a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38182 : (runProg 6 (evenMask 217) (s38182,get4 s38182 0) p38182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h80 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3314 u120 120),Z6872,(R u1 Z3 1)⟩,⟨Z901,Z4246,Z901,Z901⟩,⟨(R u91 Z1590 91),(R Z4837 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z5599,Z2574,Z2574⟩⟩,⟨⟨Z141,Z3569,Z7052,Z141⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4420,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u104 Z1857 104),Z5078,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2768,(R Z5869 u120 120),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R (R Z7302 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1319,Z4558,Z1319,Z1319⟩,⟨(R u108 Z2198 108),Z5193,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z6189,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z647,Z4080,Z7695,Z647⟩,⟨(R Z1498 u85 85),(R Z4694 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2371,(R Z5412 u120 120),Z2371,Z2371⟩,⟨Z3193,Z6594,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z6916,(R u65 Z25 65)⟩,⟨Z926,Z4284,Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z4876 u8 8),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2632,Z5737,Z2632,Z2632⟩⟩,⟨⟨Z184,Z3615,Z7119,Z184⟩,⟨Z1115,(R Z4454 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R Z5098 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2811,Z5974,Z2811,Z2811⟩⟩,⟨⟨Z486,Z3841,(R (R Z7402 u16 16) u80 80),Z486⟩,⟨Z1357,Z4594,Z1357,Z1357⟩,⟨(R u108 Z2260 108),Z5313,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),(R (R Z6296 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,Z4116,Z7788,Z688⟩,⟨Z1514,Z4728,Z1514,Z1514⟩,⟨Z2406,Z5448,Z2406,Z2406⟩,⟨Z3210,Z6731,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6948,(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z4318,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1737 u38 38),(R Z4917 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2655 52),(R Z5775 u120 120),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3661,(R (R Z7192 u16 16) u80 80),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1193,Z4490,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z5144 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2858 u103 103),Z6036,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z518 27),Z3882,(R (R Z7450 u16 16) u80 80),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z4626,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2278 37),Z5341,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3097 108),(R (R Z6338 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z720 u80 80),Z4154,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1531,(R Z4765 u8 8),Z1531,Z1531⟩,⟨(R (R Z2456 u40 40) u44 44),Z5474,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3265,Z6778,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7008,Z88⟩,⟨(R Z1036 u88 88),Z4364,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1814 u103 103),(R Z5025 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 Z2673 52),(R Z5839 u120 120),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3746,Z7254,(R Z326 u5 5)⟩,⟨(R u24 Z1219 24),Z4524,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2148,Z5172,Z2148,Z2148⟩,⟨(R u121 Z2931 121),Z6098,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4026 u8 8),(R (R Z7487 u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R u91 Z1424 91),Z4662,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z5379,Z2342,Z2342⟩,⟨Z3158,Z6528,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),Z4202,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1548,(R Z4797 u8 8),Z1548,Z1548⟩,⟨(R u121 Z2516 121),(R Z5504 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,Z6829,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R (R Z6886 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z908,Z4254,Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z4847 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,(R Z5649 u120 120),Z2586,Z2586⟩⟩,⟨⟨(R Z163 u8 8),Z3575,(R (R Z7068 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u21 Z1101 21),Z4428,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1879 37),Z5082,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2777 u38 38),(R (R Z5894 u16 16) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,Z7309,(R u65 Z450 65)⟩,⟨Z1331,Z4570,Z1331,Z1331⟩,⟨(R u108 Z2205 108),Z5213,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2952 57),Z6200,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,Z4088,Z7738,Z665⟩,⟨Z1502,Z4702,Z1502,Z1502⟩,⟨(R Z2379 u102 102),Z5416,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3198,Z6664,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z6926,(R u65 Z29 65)⟩,⟨Z930,Z4292,Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4890 u8 8) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2641 u116 116),(R Z5748 u120 120),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z188,Z3632,Z7140,Z188⟩,⟨Z1141,Z4462,Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z5105,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,Z5990,Z2824,Z2824⟩⟩,⟨⟨Z496,Z3861,(R (R Z7409 u16 16) u80 80),Z496⟩,⟨(R u91 Z1379 91),Z4602,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),Z5320,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6311 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z702,Z4126,Z7840,Z702⟩,⟨Z1518,(R Z4740 u8 8),Z1518,Z1518⟩,⟨Z2414,Z5457,Z2414,Z2414⟩,⟨Z3234,(R (R Z6749 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z6956,(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4328,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z4949,Z1762,Z1762⟩,⟨(R u52 Z2659 52),Z5780,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z294,Z3668,(R (R Z7199 u16 16) u80 80),Z294⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4500 u120 120),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2122,Z5152,Z2122,Z2122⟩,⟨(R u52 Z2864 52),(R (R Z6043 u16 16) u80 80),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3974 u8 8),(R (R Z7456 u16 16) u80 80),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),(R Z4634 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z5361,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),(R (R Z6345 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,⟨Z1536,(R Z4774 u8 8),Z1536,Z1536⟩,⟨(R u104 Z2463 104),Z5480,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3269,(R (R Z6784 u16 16) u80 80),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7026,(R u1 Z92 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4380,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u52 Z1821 52),Z5057,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5848 u120 120),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z343,Z3752,Z7263,Z343⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4532,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2156 108),Z5177,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2935 121),(R (R Z6110 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4040 u8 8),Z7516,(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z4670,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),Z5388,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,Z6546,Z3172,Z3172⟩⟩,⟨⟨Z830,Z4218,Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z4803 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),(R Z5517 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,Z6842,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,Z6903,(R u1 Z17 1)⟩,⟨Z914,Z4268,Z914,Z914⟩,⟨(R u24 Z1621 24),(R Z4856 u8 8),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2590 u116 116),Z5696,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3593,(R (R Z7076 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R u21 Z1105 21),Z4436,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1885 37),Z5086,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z5961,Z2788,Z2788⟩⟩,⟨⟨Z463,Z3821,Z7353,Z463⟩,⟨Z1347,Z4578,Z1347,Z1347⟩,⟨(R u108 Z2252 108),Z5219,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),(R (R Z6233 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4100,Z7756,Z670⟩,⟨Z1506,(R Z4712 u120 120),Z1506,Z1506⟩,⟨Z2388,(R Z5427 u120 120),Z2388,Z2388⟩,⟨Z3202,(R (R Z6716 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R (R Z6935 u16 16) u80 80),(R u65 Z33 65)⟩,⟨Z934,Z4302,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4899 u8 8) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z5752,Z2646,Z2646⟩⟩,⟨⟨Z192,Z3639,Z7172,Z192⟩,⟨(R (R Z1145 u85 85) u88 88),Z4470,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),Z5116,(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨Z2830,Z6006,Z2830,Z2830⟩⟩,⟨⟨Z504,Z3873,(R (R Z7438 u16 16) u80 80),Z504⟩,⟨(R u91 Z1383 91),Z4610,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),Z5325,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6315 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4138,Z706,Z706⟩,⟨Z1522,(R Z4753 u8 8),Z1522,Z1522⟩,⟨Z2427,Z5463,Z2427,Z2427⟩,⟨Z3251,Z6758,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,Z6992,(R u65 Z65 65)⟩,⟨Z989,Z4346,Z989,Z989⟩,⟨Z1774,Z4978,Z1774,Z1774⟩,⟨(R u52 Z2663 52),(R Z5785 u120 120),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3710,Z7206,(R Z298 u102 102)⟩,⟨(R u24 Z1203 24),Z4508,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z5156,Z2136,Z2136⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6062,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3988 u8 8),(R (R Z7474 u16 16) u80 80),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z4644,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R Z5369 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z6366,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z761,Z4178,Z761,Z761⟩,⟨Z1540,(R Z4781 u8 8),Z1540,Z1540⟩,⟨(R u104 Z2469 104),Z5488,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3273,(R (R Z6791 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7036,(R u65 Z117 65)⟩,⟨(R u21 Z1051 21),Z4398,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5066,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u101 Z2734 101),Z5852,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z352 u103 103),Z3758,Z7281,(R Z352 u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4542,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z5183 u120 120),Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z6146,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,Z4052,Z7529,Z621⟩,⟨(R u21 Z1455 21),(R Z4678 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2356,Z5400,Z2356,Z2356⟩,⟨Z3180,Z6558,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z859 65),Z4226,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R Z4807 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2548,(R Z5547 u120 120),Z2548,Z2548⟩,⟨Z3297,Z6847,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z6911,(R u65 Z21 65)⟩,⟨Z921,Z4276,Z921,Z921⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z4867 u8 8),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2594,Z5716,Z2594,Z2594⟩⟩,⟨⟨Z176,Z3602,(R (R Z7081 u16 16) u80 80),Z176⟩,⟨(R u24 Z1109 24),Z4446,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1901 101),Z5091,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z5966,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z478,Z3830,Z7383,Z478⟩,⟨Z1353,Z4586,Z1353,Z1353⟩,⟨(R u108 Z2256 108),(R Z5264 u120 120),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z6254,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z678,(R Z4108 u120 120),Z7767,Z678⟩,⟨Z1510,(R Z4720 u120 120),Z1510,Z1510⟩,⟨Z2398,Z5435,Z2398,Z2398⟩,⟨Z3206,Z6725,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,(R (R Z6941 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4310,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),(R Z4903 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2651 52),Z5760,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3645,Z7178,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4480,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u57 Z2067 57),Z5130,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6022,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z509,Z3878,(R (R Z7443 u16 16) u80 80),Z509⟩,⟨(R u91 Z1388 91),Z4618,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),Z5334,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,(R (R Z6328 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z716,Z4146,Z716,Z716⟩,⟨Z1527,(R Z4759 u8 8),Z1527,Z1527⟩,⟨(R Z2433 u103 103),Z5470,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3260,(R (R Z6764 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z6999,(R u65 Z69 65)⟩,⟨(R u52 Z1005 52),(R Z4356 u120 120),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1799,(R Z5008 u120 120),Z1799,Z1799⟩,⟨(R u52 Z2667 52),Z5796,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3718,Z7238,(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1210 24),Z4516,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2143 u44 44),Z5165,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2917 57),Z6080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4008 u8 8),(R (R Z7480 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z4652,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z5373,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z6496,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z768,Z4186,Z768,Z768⟩,⟨Z1544,(R Z4788 u8 8),Z1544,Z1544⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5493,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3277,Z6800,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7044,(R u65 Z127 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4410,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5073,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2753,(R Z5858 u120 120),Z2753,Z2753⟩⟩,⟨⟨(R u104 Z392 104),Z3773,(R (R Z7296 u16 16) u80 80),(R u104 Z392 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4550,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R Z5189 u120 120),Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R (R Z6173 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4062,Z7559,(R Z642 u5 5)⟩,⟨Z1483,Z4686,Z1483,Z1483⟩,⟨Z2362,(R Z5404 u120 120),Z2362,Z2362⟩,⟨Z3184,Z6578,Z3184,Z3184⟩⟩,⟨⟨Z894,(R Z4238 u120 120),Z894,Z894⟩,⟨(R u91 Z1580 91),(R Z4812 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2555 52),Z5571,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3306,Z6854,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),Z6877,(R u1 Z5 1)⟩,⟨Z904,Z4248,Z904,Z904⟩,⟨(R u91 Z1591 91),(R Z4838 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z5606,Z2577,Z2577⟩⟩,⟨⟨Z149,Z3570,(R (R Z7053 u16 16) u80 80),Z149⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4423,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u108 Z1859 108),Z5079,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2771,(R Z5870 u120 120),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R (R Z7304 u16 16) u80 80),(R u65 Z437 65)⟩,⟨Z1324,Z4562,Z1324,Z1324⟩,⟨(R u108 Z2200 108),Z5194,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2949 57),Z6194,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z648,Z4082,Z7696,Z648⟩,⟨(R Z1499 u85 85),(R Z4696 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,(R Z5413 u120 120),Z2374,Z2374⟩,⟨Z3194,Z6598,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z6917 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z927,Z4286,Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z4882 u8 8),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2633,(R Z5739 u120 120),Z2633,Z2633⟩⟩,⟨⟨Z185,Z3616,Z7131,Z185⟩,⟨Z1138,(R Z4456 u120 120),Z1138,Z1138⟩,⟨(R u37 Z1970 37),Z5099,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z5985,Z2813,Z2813⟩⟩,⟨⟨Z488,Z3854,(R (R Z7405 u16 16) u80 80),Z488⟩,⟨Z1358,Z4596,Z1358,Z1358⟩,⟨(R u108 Z2261 108),Z5315,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),(R (R Z6305 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,Z4118,Z7796,Z689⟩,⟨Z1515,Z4730,Z1515,Z1515⟩,⟨Z2409,(R Z5450 u120 120),Z2409,Z2409⟩,⟨Z3211,(R (R Z6733 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6949,(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z4320,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1759 u102 102),Z4941,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2656 52),Z5776,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3663,(R (R Z7193 u16 16) u80 80),(R (R Z272 u5 5) u38 38)⟩,⟨Z1194,Z4492,Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z5148,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2860 52),Z6040,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3883,(R (R Z7451 u16 16) u80 80),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z4628,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z5348 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),(R (R Z6340 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z721 u80 80),Z4156,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1533,(R Z4766 u8 8),Z1533,Z1533⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5475,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3266,(R (R Z6779 u16 16) u80 80),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z7022,(R u1 Z89 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4366,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1815,(R Z5051 u120 120),Z1815,Z1815⟩,⟨Z2700,Z5841,Z2700,Z2700⟩⟩,⟨⟨Z331,Z3747,Z7255,Z331⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4526,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2150,(R Z5174 u120 120),Z2150,Z2150⟩,⟨(R u121 Z2932 121),Z6100,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4028 u8 8),(R (R Z7488 u16 16) u80 80),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),Z4664,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z5381,Z2345,Z2345⟩,⟨Z3160,Z6534,Z3160,Z3160⟩⟩,⟨⟨(R Z774 u80 80),Z4204,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1549,(R Z4798 u8 8),Z1549,Z1549⟩,⟨(R u121 Z2519 121),(R Z5505 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,Z6830,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,Z6900,(R u1 Z11 1)⟩,⟨Z909,Z4256,Z909,Z909⟩,⟨(R u91 Z1598 91),(R Z4849 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,(R Z5659 u120 120),Z2587,Z2587⟩⟩,⟨⟨(R Z164 u8 8),Z3579,(R (R Z7071 u16 16) u80 80),(R Z164 u8 8)⟩,⟨(R u21 Z1102 21),Z4430,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),Z5083,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),Z5910,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z455,Z3817,Z7311,Z455⟩,⟨Z1332,Z4572,Z1332,Z1332⟩,⟨Z2222,Z5214,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6210,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4090,Z7739,Z666⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z5417,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3199,Z6678,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z6927,(R u65 Z30 65)⟩,⟨Z931,Z4296,Z931,Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4891 u8 8),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2642 u116 116),(R Z5749 u120 120),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z189,Z3633,Z7144,Z189⟩,⟨(R (R Z1142 u85 85) u88 88),Z4464,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),(R Z5111 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,Z5992,Z2827,Z2827⟩⟩,⟨⟨Z497,Z3863,(R (R Z7410 u16 16) u80 80),Z497⟩,⟨(R u91 Z1380 91),Z4604,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),Z5321,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6312 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z703,Z4128,Z7846,Z703⟩,⟨Z1519,(R Z4749 u8 8),Z1519,Z1519⟩,⟨Z2418,(R Z5460 u120 120),Z2418,Z2418⟩,⟨Z3239,Z6750,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,Z6982,(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4332,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z4950,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2660 52),Z5782,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3670,(R (R Z7200 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4502,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2124,(R Z5153 u120 120),Z2124,Z2124⟩,⟨(R u52 (R u24 Z2866 24) 52),(R (R Z6044 u16 16) u80 80),(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3976 u8 8),(R (R Z7458 u16 16) u80 80),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z4636 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z5363,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),(R (R Z6346 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z739,Z4168,Z739,Z739⟩,⟨Z1537,(R Z4776 u8 8),Z1537,Z1537⟩,⟨Z2464,Z5481,Z2464,Z2464⟩,⟨Z3270,(R (R Z6787 u16 16) u80 80),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,Z7028,(R u1 Z101 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4386,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1822,Z5061,Z1822,Z1822⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z5849 u120 120),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z348 u103 103),Z3754,Z7264,(R Z348 u103 103)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4536,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2157 108),(R Z5179 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),(R (R Z6112 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4044 u8 8),Z7525,(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),Z4672,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),(R Z5393 u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3173,Z6548,Z3173,Z3173⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4220,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),(R Z4804 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z5532,Z2537,Z2537⟩,⟨Z3293,Z6843,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,Z6906,(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4270,Z916,Z916⟩,⟨(R Z1629 u16 16),(R Z4857 u8 8),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2591 u116 116),(R Z5713 u120 120),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z172,Z3596,(R (R Z7077 u16 16) u80 80),Z172⟩,⟨(R u24 Z1106 24),Z4438,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5087,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,Z5962,Z2797,Z2797⟩⟩,⟨⟨Z471,Z3823,Z7360,Z471⟩,⟨Z1350,Z4580,Z1350,Z1350⟩,⟨(R u108 Z2253 108),Z5221,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),(R (R Z6234 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4102,Z7757,Z671⟩,⟨Z1507,(R Z4714 u120 120),Z1507,Z1507⟩,⟨Z2389,Z5429,Z2389,Z2389⟩,⟨Z3203,Z6717,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R (R Z6936 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z935,Z4304,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4900 u8 8) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2648 52),Z5756,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z193,Z3641,(R (R Z7173 u16 16) u80 80),Z193⟩,⟨(R Z1146 u85 85),Z4472,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z5117,(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,⟨Z2831,Z6008,Z2831,Z2831⟩⟩,⟨⟨Z506,Z3874,(R (R Z7439 u16 16) u80 80),Z506⟩,⟨(R u91 Z1384 91),Z4612,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z5326,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6316 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4140,Z707,Z707⟩,⟨Z1524,(R Z4754 u8 8),Z1524,Z1524⟩,⟨(R Z2429 u103 103),Z5465,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3257,Z6759,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3447,Z6995,(R u65 Z66 65)⟩,⟨(R u52 Z999 52),Z4348,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1787,Z4980,Z1787,Z1787⟩,⟨(R u52 Z2664 52),Z5786,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z300,Z3713,Z7209,Z300⟩,⟨(R u24 Z1205 24),Z4510,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2138 u44 44),Z5159,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u24 Z2874 24),Z6064,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z560,(R Z3992 u8 8),(R (R Z7476 u16 16) u80 80),Z560⟩,⟨(R u27 Z1401 27),Z4646,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z5370,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z6382,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨Z1541,(R Z4782 u8 8),Z1541,Z1541⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z5490 u120 120),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3274,(R (R Z6792 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7037,(R u65 Z118 65)⟩,⟨(R u21 Z1055 21),Z4404,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u104 Z1845 104),Z5067,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 Z2738 101),(R Z5853 u120 120),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z380,Z3762,Z7282,Z380⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4544,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2161,Z5184,Z2161,Z2161⟩,⟨(R u121 Z2941 121),Z6150,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z622,Z4054,Z7533,Z622⟩,⟨(R u21 Z1461 21),(R Z4680 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2358,Z5401,Z2358,Z2358⟩,⟨Z3181,Z6562,Z3181,Z3181⟩⟩,⟨⟨(R u65 Z866 65),Z4228,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),(R (R Z4809 u8 8) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2552 52),Z5550,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3300,Z6850,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z6912,(R u65 Z22 65)⟩,⟨Z922,Z4278,Z922,Z922⟩,⟨(R Z1654 u88 88),(R Z4869 u8 8),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2597 52),(R Z5734 u120 120),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z178,Z3603,Z7086,Z178⟩,⟨(R u24 Z1110 24),Z4448,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1902 101),Z5092,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2804 u102 102),(R (R Z5969 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z480,Z3833,Z7385,Z480⟩,⟨Z1354,Z4587,Z1354,Z1354⟩,⟨(R u108 Z2257 108),(R Z5273 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z6282,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,Z4110,Z7782,Z679⟩,⟨Z1511,Z4722,Z1511,Z1511⟩,⟨Z2401,Z5441,Z2401,Z2401⟩,⟨Z3207,Z6728,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R (R Z6943 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z4906,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2652 52),Z5767,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z247,Z3649,Z7182,Z247⟩,⟨(R u24 Z1156 24),Z4482,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u121 Z2096 121),(R Z5134 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6026,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z510,Z3879,(R (R Z7444 u16 16) u80 80),Z510⟩,⟨(R u91 Z1389 91),Z4620,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2274 108),Z5335,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3075 u44 44),(R (R Z6330 u16 16) u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,⟨Z1528,(R Z4761 u8 8),Z1528,Z1528⟩,⟨(R Z2434 u103 103),Z5471,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3262,Z6769,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7000,(R u65 Z70 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4358,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z1801,Z5010,Z1801,Z1801⟩,⟨(R u52 Z2669 52),(R Z5803 u120 120),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3724,Z7242,(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),Z4518,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2144 108),Z5166,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2924 57),Z6082,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4016 u8 8),(R (R Z7481 u16 16) u80 80),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),Z4656,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z5376,Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z6497,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z770,Z4188,Z770,Z770⟩,⟨Z1545,(R Z4793 u8 8),Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z5496,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3278,Z6801,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7047,(R u65 Z129 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4414,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 Z1851 104),Z5074,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2758,(R Z5863 u120 120),Z2758,Z2758⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3784,(R (R Z7297 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4552,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z5190,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z6174 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4070,Z7565,(R Z643 u5 5)⟩,⟨(R Z1494 u85 85),Z4688,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2365,Z5405,Z2365,Z2365⟩,⟨Z3186,Z6580,Z3186,Z3186⟩⟩,⟨⟨Z896,(R Z4240 u120 120),Z896,Z896⟩,⟨(R u91 Z1584 91),(R Z4826 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2557 52),Z5578,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3309,Z6855,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u120 120),Z6881,(R u1 Z6 1)⟩,⟨Z905,Z4250,Z905,Z905⟩,⟨(R u91 Z1592 91),(R Z4842 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,Z5616,Z2584,Z2584⟩⟩,⟨⟨Z161,Z3572,Z7059,Z161⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4424,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5080,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2774 u38 38),(R Z5871 u120 120),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R (R Z7305 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1329,Z4566,Z1329,Z1329⟩,⟨(R u108 Z2201 108),Z5197,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2950 57),Z6196,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z657,Z4084,Z7735,Z657⟩,⟨Z1500,Z4698,Z1500,Z1500⟩,⟨(R Z2376 u102 102),(R Z5414 u120 120),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3195,Z6656,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z6921,(R u65 Z27 65)⟩,⟨Z928,Z4288,Z928,Z928⟩,⟨Z1659,(R Z4887 u8 8),Z1659,Z1659⟩,⟨Z2636,(R Z5743 u120 120),Z2636,Z2636⟩⟩,⟨⟨Z186,Z3619,Z7135,Z186⟩,⟨Z1139,Z4458,Z1139,Z1139⟩,⟨(R u37 Z1971 37),Z5100,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2815,Z5986,Z2815,Z2815⟩⟩,⟨⟨Z491,Z3859,(R (R Z7406 u16 16) u80 80),Z491⟩,⟨(R u27 Z1377 27),Z4598,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z5316,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),(R (R Z6309 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z690,Z4120,Z7834,Z690⟩,⟨Z1516,Z4732,Z1516,Z1516⟩,⟨Z2411,Z5451,Z2411,Z2411⟩,⟨Z3219,Z6746,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z6950,(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4324,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1760 u102 102),Z4945,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2657 52),Z5778,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z285,Z3665,(R (R Z7196 u16 16) u80 80),Z285⟩,⟨(R (R Z1195 u85 85) u88 88),Z4496,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2112,Z5150,Z2112,Z2112⟩,⟨Z2861,(R (R Z6041 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z531 27),Z3915,(R (R Z7452 u16 16) u80 80),(R u27 Z531 27)⟩,⟨Z1394,Z4630,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z5352,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R (R Z6342 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z722,Z4162,Z722,Z722⟩,⟨Z1534,(R Z4767 u8 8),Z1534,Z1534⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5478,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3267,(R (R Z6782 u16 16) u80 80),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z7024,(R u1 Z90 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4368,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1817 u103 103),(R Z5052 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2703 37),(R Z5843 u120 120),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z332,Z3749,Z7259,Z332⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4528,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2154 108),Z5175,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),Z6102,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,(R Z4032 u8 8),Z7512,Z605⟩,⟨(R u91 Z1426 91),Z4666,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z5383,Z2348,Z2348⟩,⟨Z3161,Z6536,Z3161,Z3161⟩⟩,⟨⟨(R Z775 u80 80),Z4210,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1551,(R Z4801 u8 8),Z1551,Z1551⟩,⟨(R u121 Z2525 121),Z5506,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,Z6833,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z6901,(R u1 Z15 1)⟩,⟨Z910,Z4262,Z910,Z910⟩,⟨Z1603,(R Z4852 u8 8),Z1603,Z1603⟩,⟨(R Z2588 u116 116),Z5661,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z165,Z3589,(R (R Z7072 u16 16) u80 80),Z165⟩,⟨(R u21 Z1103 21),Z4432,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1882 37),(R Z5084 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2779 u38 38),Z5954,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z459,Z3818,Z7343,Z459⟩,⟨Z1344,(R Z4574 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2250 108),Z5215,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),Z6212,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4094,Z7740,Z668⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨(R Z2381 u102 102),Z5420,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3200,Z6714,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z6930,(R u65 Z31 65)⟩,⟨Z932,(R Z4298 u120 120),Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4892 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),Z5750,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z190,Z3635,Z7161,Z190⟩,⟨(R (R Z1143 u85 85) u88 88),Z4466,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 Z2055 104),Z5112,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨Z2828,Z5994,Z2828,Z2828⟩⟩,⟨⟨Z499,Z3866,(R (R Z7434 u16 16) u80 80),Z499⟩,⟨(R u91 Z1381 91),(R Z4606 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),(R Z5323 u120 120),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6313 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z704,Z4130,Z704,Z704⟩,⟨Z1520,(R Z4750 u8 8),Z1520,Z1520⟩,⟨Z2420,Z5461,Z2420,Z2420⟩,⟨Z3245,Z6754,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,Z6983,(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4336,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z4976,Z1765,Z1765⟩,⟨(R u52 Z2661 52),(R Z5783 u120 120),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3707,(R (R Z7201 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1200 u85 85),Z4504,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,Z5154,Z2134,Z2134⟩,⟨(R u24 Z2868 24),Z6058,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3978 u8 8),(R (R Z7459 u16 16) u80 80),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z4638,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z5365,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),(R (R Z6348 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z744,(R Z4174 u120 120),Z744,Z744⟩,⟨Z1538,(R Z4777 u8 8),Z1538,Z1538⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5482,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3271,(R (R Z6788 u16 16) u80 80),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7029,(R u65 Z115 65)⟩,⟨(R u21 Z1044 21),Z4388,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u52 Z1828 52),Z5062,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2729 101),Z5850,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z349 u103 103),Z3756,Z7278,(R Z349 u103 103)⟩,⟨Z1254,(R Z4538 u120 120),Z1254,Z1254⟩,⟨(R u108 Z2158 108),Z5180,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2938 121),Z6130,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4048 u8 8),Z7526,(R Z612 u80 80)⟩,⟨(R u91 Z1430 91),Z4674,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),Z5398,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3174,Z6550,Z3174,Z3174⟩⟩,⟨⟨(R u1 Z840 1),Z4222,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1560 27),(R Z4805 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z5535,Z2541,Z2541⟩,⟨Z3294,Z6845,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z6907,(R u65 Z19 65)⟩,⟨Z918,Z4272,Z918,Z918⟩,⟨Z1636,(R Z4858 u8 8),Z1636,Z1636⟩,⟨Z2592,Z5714,Z2592,Z2592⟩⟩,⟨⟨Z173,Z3598,(R (R Z7079 u16 16) u80 80),Z173⟩,⟨(R u24 Z1107 24),Z4442,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1898 101),Z5089,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z5963,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z3824,Z7367,Z472⟩,⟨Z1351,Z4582,Z1351,Z1351⟩,⟨(R u108 Z2254 108),Z5224,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),(R (R Z6236 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,Z4104,Z7761,Z676⟩,⟨Z1508,(R Z4716 u120 120),Z1508,Z1508⟩,⟨Z2392,Z5431,Z2392,Z2392⟩,⟨Z3204,Z6721,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R (R Z6937 u16 16) u80 80),Z35⟩,⟨Z936,Z4306,Z936,Z936⟩,⟨Z1712,(R Z4901 u8 8),Z1712,Z1712⟩,⟨(R u52 Z2649 52),(R Z5757 u120 120),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3642,Z7174,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z4474,Z1148,Z1148⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),Z5127,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,⟨Z2847,Z6010,Z2847,Z2847⟩⟩,⟨⟨Z507,Z3875,(R (R Z7441 u16 16) u80 80),Z507⟩,⟨(R u91 Z1385 91),Z4614,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z5330,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6325 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z714,Z4142,Z714,Z714⟩,⟨Z1525,(R Z4757 u8 8),Z1525,Z1525⟩,⟨(R Z2430 u103 103),Z5467,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3258,Z6761,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,Z6996,(R u65 Z67 65)⟩,⟨(R u24 Z1001 24),Z4352,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1788,Z4981,Z1788,Z1788⟩,⟨(R u52 Z2665 52),Z5787,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z317,Z3715,Z7212,Z317⟩,⟨(R u24 Z1206 24),Z4512,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2140 u44 44),(R Z5161 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6066,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨Z565,(R Z4000 u8 8),(R (R Z7477 u16 16) u80 80),Z565⟩,⟨(R u27 Z1402 27),Z4648,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z5371,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z6398,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z765,Z4182,Z765,Z765⟩,⟨Z1542,(R Z4783 u8 8),Z1542,Z1542⟩,⟨(R u108 Z2473 108),Z5491,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3275,Z6795,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R (R Z7038 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4406 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z5070,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2740 101),Z5854,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u104 Z383 104),Z3763,Z7292,(R u104 Z383 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4546,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2162,(R Z5187 u120 120),Z2162,Z2162⟩,⟨(R u121 Z2942 121),Z6158,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4058,Z7537,(R Z639 u5 5)⟩,⟨Z1470,Z4682,Z1470,Z1470⟩,⟨Z2359,Z5402,Z2359,Z2359⟩,⟨Z3182,Z6564,Z3182,Z3182⟩⟩,⟨⟨(R Z878 u85 85),Z4230,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),(R Z4810 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2553 52),Z5567,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3302,Z6851,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6914,(R u65 Z23 65)⟩,⟨Z924,Z4280,Z924,Z924⟩,⟨(R Z1655 u80 80),(R Z4874 u8 8),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2600 52),Z5735,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z181,Z3613,Z7089,Z181⟩,⟨(R u24 Z1111 24),Z4450,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1903 101),Z5093,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z5970 u16 16) u80 80),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z484,Z3835,(R (R Z7400 u16 16) u80 80),Z484⟩,⟨Z1355,Z4588,Z1355,Z1355⟩,⟨(R u108 Z2258 108),Z5276,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),(R (R Z6293 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z4112,Z7784,Z680⟩,⟨Z1512,Z4724,Z1512,Z1512⟩,⟨Z2403,Z5443,Z2403,Z2403⟩,⟨Z3208,Z6729,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R (R Z6944 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),Z4315,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),Z4910,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2653 52),Z5773,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3651,(R (R Z7188 u16 16) u80 80),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1158 24),Z4486,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2100 121),Z5135,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6028,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z511,Z3880,(R (R Z7447 u16 16) u80 80),Z511⟩,⟨(R u91 Z1390 91),Z4622,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2275 108),(R Z5336 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3090 108),(R (R Z6332 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z718 u80 80),Z4150,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1529,(R Z4762 u8 8),Z1529,Z1529⟩,⟨Z2435,Z5472,Z2435,Z2435⟩,⟨Z3263,Z6773,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7006,(R u65 Z71 65)⟩,⟨Z1018,Z4360,Z1018,Z1018⟩,⟨(R Z1812 u103 103),Z5011,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u52 Z2670 52),Z5805,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3742,Z7248,(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1214 24),Z4520,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u108 Z2145 108),Z5169,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2929 57),Z6090,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4022 u8 8),(R (R Z7482 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R Z4658 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,Z5377,Z2335,Z2335⟩,⟨(R u121 Z3150 121),Z6512,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4190,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1546,(R (R Z4795 u8 8) u120 120),Z1546,Z1546⟩,⟨(R u57 Z2493 57),Z5497,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3279,Z6803,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z7048,(R u65 Z130 65)⟩,⟨Z1095,Z4416,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5076,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2764,(R Z5864 u120 120),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3795,(R (R Z7298 u16 16) u80 80),Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4554,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),Z5191,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2946,(R (R Z6175 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z644 u5 5),Z4072,Z7691,(R Z644 u5 5)⟩,⟨(R Z1495 u85 85),Z4690,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,(R Z5408 u120 120),Z2367,Z2367⟩,⟨Z3188,Z6582,Z3188,Z3188⟩⟩,⟨⟨Z897,Z4242,Z897,Z897⟩,⟨(R u91 Z1585 91),(R Z4827 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,Z5587,Z2560,Z2560⟩,⟨(R Z3311 u120 120),Z6869,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z6882,(R u1 Z9 1)⟩,⟨Z906,Z4252,Z906,Z906⟩,⟨(R u91 Z1596 91),(R Z4846 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z5621 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R Z162 u8 8),Z3574,Z7062,(R Z162 u8 8)⟩,⟨(R u21 Z1100 21),Z4426,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1878 37),Z5081,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2776 u38 38),Z5872,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3814,(R (R Z7306 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1330,Z4568,Z1330,Z1330⟩,⟨(R u108 Z2203 108),(R Z5204 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2951 57),Z6198,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z660,Z4086,Z7736,Z660⟩,⟨Z1501,Z4700,Z1501,Z1501⟩,⟨(R Z2377 u102 102),Z5415,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3197,Z6662,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z6922,(R u65 Z28 65)⟩,⟨Z929,Z4290,Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4888 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R Z5747 u120 120),Z2639,Z2639⟩⟩,⟨⟨Z187,Z3620,Z7136,Z187⟩,⟨Z1140,Z4460,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z5104,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,Z5988,Z2821,Z2821⟩⟩,⟨⟨Z495,Z3860,(R (R Z7408 u16 16) u80 80),Z495⟩,⟨(R u91 Z1378 91),Z4600,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),Z5318,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,(R (R Z6310 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z691,Z4122,Z7835,Z691⟩,⟨Z1517,(R Z4735 u8 8),Z1517,Z1517⟩,⟨Z2412,Z5452,Z2412,Z2412⟩,⟨Z3233,Z6748,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6953,(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4326,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1761 u102 102),(R Z4948 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2658 52),(R Z5779 u120 120),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z287,Z3666,(R (R Z7197 u16 16) u80 80),Z287⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4498 u120 120),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2117,Z5151,Z2117,Z2117⟩,⟨(R u24 Z2863 24),(R (R Z6042 u16 16) u80 80),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u91 Z541 91),Z3963,(R (R Z7455 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z4632,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R Z5359 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3110 57),(R (R Z6344 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4164,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1535,(R Z4770 u8 8),Z1535,Z1535⟩,⟨(R u108 Z2462 108),Z5479,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3268,(R (R Z6783 u16 16) u80 80),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7025,(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),Z4376,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1818,(R Z5053 u120 120),Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5847 u120 120),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z334,Z3750,Z7262,Z334⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4530,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2155 108),Z5176,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),(R (R Z6109 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4036 u8 8) u120 120),Z7513,(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z4668,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),(R Z5386 u120 120),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3166,Z6545,Z3166,Z3166⟩⟩,⟨⟨Z776,Z4214,Z776,Z776⟩,⟨(R u27 Z1554 27),(R Z4802 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z5507,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3284,Z6839,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R (R Z6902 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z911,Z4264,Z911,Z911⟩,⟨Z1606,(R (R Z4855 u8 8) u120 120),Z1606,Z1606⟩,⟨(R Z2589 u116 116),Z5671,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3591,(R (R Z7073 u16 16) u80 80),(R Z166 u8 8)⟩,⟨(R u21 Z1104 21),Z4434,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),Z5085,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z5958,Z2784,Z2784⟩⟩,⟨⟨Z462,Z3820,Z7347,Z462⟩,⟨Z1345,(R Z4576 u120 120),Z1345,Z1345⟩,⟨(R u108 Z2251 108),(R Z5218 u120 120),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),Z6228,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4098,Z7754,Z669⟩,⟨Z1505,(R Z4710 u120 120),Z1505,Z1505⟩,⟨Z2382,Z5424,Z2382,Z2382⟩,⟨Z3201,Z6715,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R (R Z6932 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z933,(R Z4300 u120 120),Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4898 u8 8) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u116 116),Z5751,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z191,Z3637,Z7165,Z191⟩,⟨(R (R Z1144 u85 85) u88 88),Z4468,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),Z5115,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨Z2829,Z6005,Z2829,Z2829⟩⟩,⟨⟨Z501,Z3868,(R (R Z7435 u16 16) u80 80),Z501⟩,⟨(R u91 Z1382 91),(R Z4608 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),Z5324,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6314 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,⟨Z1521,(R Z4752 u8 8),Z1521,Z1521⟩,⟨Z2424,Z5462,Z2424,Z2424⟩,⟨Z3246,Z6755,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,Z6986,(R u65 Z64 65)⟩,⟨Z985,Z4342,Z985,Z985⟩,⟨Z1773,Z4977,Z1773,Z1773⟩,⟨(R u52 Z2662 52),(R Z5784 u120 120),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3708,Z7205,(R Z297 u102 102)⟩,⟨(R u24 Z1202 24),Z4506,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2135,Z5155,Z2135,Z2135⟩,⟨(R u52 Z2870 52),Z6060,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3980 u8 8),(R (R Z7460 u16 16) u80 80),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z4642,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z5366,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z6362,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4176 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1539,(R (R Z4780 u8 8) u120 120),Z1539,Z1539⟩,⟨(R u108 Z2467 108),Z5487,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3272,(R (R Z6790 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,Z7035,(R u65 Z116 65)⟩,⟨(R u21 Z1047 21),Z4390,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u52 Z1834 52),Z5065,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2732 101),Z5851,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z350 u103 103),Z3757,Z7280,(R Z350 u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4540 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2159 108),Z5181,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2939 121),Z6134,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,Z4050,Z7528,Z619⟩,⟨Z1447,Z4676,Z1447,Z1447⟩,⟨(R Z2355 u38 38),(R Z5399 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,Z6552,Z3178,Z3178⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4224,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),(R Z4806 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2544 52),Z5540,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3296,Z6846,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6908,(R u65 Z20 65)⟩,⟨Z920,Z4274,Z920,Z920⟩,⟨Z1645,(R Z4866 u8 8),Z1645,Z1645⟩,⟨(R Z2593 u116 116),Z5715,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z175,Z3599,(R (R Z7080 u16 16) u80 80),Z175⟩,⟨(R u24 Z1108 24),Z4444,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1899 101),Z5090,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z5964,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z475,Z3825,Z7368,Z475⟩,⟨Z1352,Z4584,Z1352,Z1352⟩,⟨(R u108 Z2255 108),(R Z5231 u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),Z6249,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z677,(R Z4106 u120 120),Z7766,Z677⟩,⟨Z1509,(R Z4718 u120 120),Z1509,Z1509⟩,⟨Z2395,Z5432,Z2395,Z2395⟩,⟨Z3205,Z6722,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R Z6940 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R Z4902 u8 8),Z1726,Z1726⟩,⟨(R u52 Z2650 52),Z5759,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3644,Z7177,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4478,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),Z5128,(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨Z2850,Z6018,Z2850,Z2850⟩⟩,⟨⟨Z508,Z3876,(R (R Z7442 u16 16) u80 80),Z508⟩,⟨(R u91 Z1387 91),Z4616,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z5333,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6326 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,⟨Z1526,(R Z4758 u8 8),Z1526,Z1526⟩,⟨(R Z2432 u103 103),(R Z5469 u120 120),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3259,Z6763,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z6998,(R u65 Z68 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4354 u120 120),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z1791,Z5003,Z1791,Z1791⟩,⟨(R u52 Z2666 52),Z5788,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z320,Z3716,Z7213,Z320⟩,⟨(R u24 Z1208 24),Z4514,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2141 u44 44),Z5162,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2915 57),Z6078,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z567,(R Z4002 u8 8),(R (R Z7478 u16 16) u80 80),Z567⟩,⟨(R u27 Z1403 27),Z4650,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z5372,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z6494,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z766,Z4184,Z766,Z766⟩,⟨Z1543,(R Z4784 u8 8),Z1543,Z1543⟩,⟨(R u104 Z2475 104),Z5492,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3276,Z6796,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7039,(R u65 Z126 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4408 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1848,Z5072,Z1848,Z1848⟩,⟨(R Z2748 u85 85),(R Z5857 u120 120),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u104 Z386 104),Z3764,(R (R Z7293 u16 16) u80 80),(R u104 Z386 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4548,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2168,(R Z5188 u120 120),Z2168,Z2168⟩,⟨(R u121 Z2943 121),Z6162,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4060,Z7554,(R Z640 u5 5)⟩,⟨Z1476,Z4684,Z1476,Z1476⟩,⟨Z2361,Z5403,Z2361,Z2361⟩,⟨Z3183,Z6566,Z3183,Z3183⟩⟩,⟨⟨Z883,Z4234,Z883,Z883⟩,⟨(R u27 Z1571 27),(R Z4811 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2554 52),(R Z5568 u120 120),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3303,Z6853,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6915,(R u65 Z24 65)⟩,⟨Z925,Z4282,Z925,Z925⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z4875 u8 8),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2620,Z5736,Z2620,Z2620⟩⟩,⟨⟨Z182,Z3614,Z7118,Z182⟩,⟨Z1114,Z4452,Z1114,Z1114⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5095,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2806,(R (R Z5972 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z485,Z3839,(R (R Z7401 u16 16) u80 80),Z485⟩,⟨Z1356,Z4590,Z1356,Z1356⟩,⟨(R u108 Z2259 108),Z5301,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),(R (R Z6294 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4114,Z7785,Z681⟩,⟨Z1513,Z4726,Z1513,Z1513⟩,⟨Z2404,Z5445,Z2404,Z2404⟩,⟨Z3209,Z6730,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R (R Z6945 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4316,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1736,Z4911,Z1736,Z1736⟩,⟨(R u52 Z2654 52),Z5774,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3656,(R (R Z7191 u16 16) u80 80),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4488,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2102 121),Z5139,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6034,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z3881,(R (R Z7448 u16 16) u80 80),Z512⟩,⟨(R u91 Z1391 91),Z4624,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,Z5338,Z2276,Z2276⟩,⟨(R u108 Z3094 108),(R (R Z6337 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z719 u80 80),Z4152,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1530,(R (R Z4764 u8 8) u120 120),Z1530,Z1530⟩,⟨Z2438,Z5473,Z2438,Z2438⟩,⟨Z3264,Z6774,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z87,Z3493,Z7007,Z87⟩,⟨Z1029,Z4362,Z1029,Z1029⟩,⟨(R Z1813 u103 103),Z5020,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u52 Z2672 52),(R Z5811 u120 120),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3745,Z7251,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1216 24),Z4522,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u108 Z2147 108),Z5171,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2930 121),Z6094,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4024 u8 8),(R (R Z7486 u16 16) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R Z4660 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R Z5378 u120 120),Z2341,Z2341⟩,⟨Z3155,Z6525,Z3155,Z3155⟩⟩,⟨⟨(R Z772 u80 80),Z4192,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1547,(R Z4796 u8 8),Z1547,Z1547⟩,⟨Z2511,(R Z5503 u120 120),Z2511,Z2511⟩,⟨Z3280,Z6805,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z7050,Z139⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4418,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5077,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2766,(R Z5865 u120 120),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z411 1),Z3799,(R (R Z7301 u16 16) u80 80),(R u1 Z411 1)⟩,⟨Z1307,Z4556,Z1307,Z1307⟩,⟨(R u108 Z2197 108),Z5192,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),(R (R Z6176 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,Z4078,Z7694,Z645⟩,⟨Z1496,Z4692,Z1496,Z1496⟩,⟨Z2368,Z5409,Z2368,Z2368⟩,⟨Z3192,Z6590,Z3192,Z3192⟩⟩,⟨⟨Z898,Z4244,Z898,Z898⟩,⟨(R u91 Z1586 91),(R Z4836 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,Z5596,Z2573,Z2573⟩,⟨(R Z3312 u120 120),Z6871,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38182 ok38182)
