import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954483085370) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 1062958375723958342) (lf 31338833158153) (lf 31338833158153)) (lf 5839167571) (lf 16980599021)) (node (node (lf 110512261177481) (lf 85771571003420) (lf 110512261177481) (lf 110512261177481)) (node (lf 864788446912512144) (lf 74775381278728) (lf 864788446912512144) (lf 864788446912512144)) (lf 1056865) (lf 3522857)) (node (node (lf 7895918115861830975622) (lf 1135039060378615872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 7305793443383040573466) (lf 16845856923) (lf 16845856923)) (lf 16711753897) (lf 3457381)) (node (node (lf 10625756967207516209176) (lf 806241100657721370) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412670170696942895236) (lf 8707755023276515573828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007219) (lf 1135014318682636312))) (node (node (node (lf 1597573) (lf 1026930679290298440) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 5903597689503081414664) (lf 12416524425) (lf 12416524425)) (lf 12618104419007622332438) (lf 70927023808609)) (node (node (lf 1171471) (lf 1026930675867746376) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 720654011073822734) (lf 12416622757) (lf 12416622757)) (lf 64328208785445) (lf 3359035)) (node (node (lf 32437673631771) (lf 1135043461646352504) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8707601881097975398432) (lf 1564735) (lf 1564735)) (lf 1941739) (lf 3309935)) (node (node (lf 7084274890716363292816) (lf 882803943993278496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1477220814650114056) (lf 8389566517) (lf 1026927928028200990))) (node (node (node (lf 11074084997) (lf 1026938375871692886) (lf 11074084997) (lf 11074084997)) (node (lf 11879702671) (lf 8781343808202534502408) (lf 11879702671) (lf 11879702671)) (lf 16711950537) (lf 3227913)) (node (node (lf 11879456911) (lf 1144046256949018648) (lf 11879456911) (lf 11879456911)) (node (lf 1368215) (lf 882783597659455502) (lf 1368215) (lf 1368215)) (lf 134706081079493) (lf 3227975)) (node (node (lf 10805813403) (lf 891787500996575240) (lf 10805813403) (lf 10805813403)) (node (lf 12819226783) (lf 8781541979780278698016) (lf 12819226783) (lf 12819226783)) (lf 1080994218402152652) (lf 3383707)) (node (node (lf 55528894308389) (lf 1112496871106445348) (lf 55528894308389) (lf 55528894308389)) (lf 1679555) (lf 974935) (lf 1135014319756378152))) (node (node (node (lf 11208351879) (lf 1135032463510175844) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 7305703361494888349704) (lf 35737416622121) (lf 35737416622121)) (lf 8389304349) (lf 3162395)) (node (node (lf 5704687641) (lf 1135039058768003112) (lf 5704687641) (lf 5704687641)) (node (lf 12416622761) (lf 720660608143589402) (lf 12416622761) (lf 12416622761)) (lf 16175128805) (lf 3490135)) (node (node (lf 105014032031887) (lf 806241099852414990) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 891802894763343908) (lf 581699) (lf 581699)) (lf 9372026984762366017742) (lf 126456924602470)) (node (node (lf 1368103) (lf 135801497845808) (lf 1368103) (lf 1368103)) (lf 7449747535) (lf 8523833403) (lf 1026927929101942830)))) (node (node (node (node (lf 155655) (lf 963877535526600768) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 129754385449040) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14430134419) (lf 8658083951)) (node (node (lf 7379454313395251101828) (lf 1026906486611935260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8855301943827497287824) (lf 5903651735997144842254) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8657838113) (lf 3309873)) (node (node (lf 3825475609) (lf 9372081002112122585152) (lf 3825475609) (lf 3825475609)) (node (lf 12550840477) (lf 882790197950447642) (lf 12550840477) (lf 12550840477)) (lf 1117019166727536808) (lf 3539303)) (node (node (lf 106113677910161) (lf 882790197346467866) (lf 106113677910161) (lf 106113677910161)) (node (lf 98530627489893313900199942) (lf 1071964470836330564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056419) (lf 878307490923020316))) (node (node (node (lf 1335443) (lf 1117002671837872200) (lf 1335443) (lf 1335443)) (node (lf 15704998062) (lf 7305550239107557474312) (lf 15704998062) (lf 15704998062)) (lf 15101255893) (lf 70926889590849)) (node (node (lf 9961593105864873598986) (lf 1008922874427998292) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123072213014) (lf 6493992582353198022670) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15906676963) (lf 3350935)) (node (node (lf 10404224882845061103626) (lf 806222407751811080) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523358271) (lf 7305703374689027883040) (lf 8523358271) (lf 8523358271)) (lf 1925347) (lf 3539315)) (node (node (lf 8265006124671490523280) (lf 891811143248035872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1646791) (lf 16712114405) (lf 1144021518340046878))) (node (node (node (lf 13221798021) (lf 1144031966183538774) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 7231844327605877866504) (lf 131404458762415) (lf 131404458762415)) (lf 1117015867253227720) (lf 3211535)) (node (node (lf 10805715081) (lf 1008892084880769052) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 891790796914212878) (lf 1515577) (lf 1515577)) (lf 9003074083391570215076) (lf 3244363)) (node (node (lf 1302559) (lf 74774777298952) (lf 1302559) (lf 1302559)) (node (lf 70922862583857) (lf 87969520812064) (lf 70922862583857) (lf 70922862583857)) (lf 1957999) (lf 107212585435160)) (node (node (lf 88255274378863047984037892) (lf 135800692539428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1794255) (lf 2023639) (lf 109964249595948))) (node (node (node (lf 7305658333200028598407) (lf 1135033563021803622) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474381430824) (lf 792708309798223880) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 191323345420316) (lf 3293467)) (node (node (lf 10182981059645553180690) (lf 139654083887148) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12953526425) (lf 6493992588950267789338) (lf 12953526425) (lf 12953526425)) (lf 16175128777) (lf 3277149)) (node (node (lf 855771900802187406) (lf 891811142040076302) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630403) (lf 7305793455477668479024) (lf 1630403) (lf 1630403)) (lf 9372026984762097385646) (lf 136352529252472)) (node (node (lf 11342766243) (lf 891820483057057843) (lf 11342766243) (lf 11342766243)) (lf 5302181903) (lf 16980599003) (lf 900827139937992756)))) (node (node (node (node (lf 286731) (lf 131954280783936) (lf 286731) (lf 286731)) (node (lf 11342766217) (lf 135805658841168) (lf 11342766217) (lf 11342766217)) (lf 696403) (lf 115457138711704186634747966)) (node (node (lf 122891) (lf 900812294115098664) (lf 122891) (lf 122891)) (node (lf 417827) (lf 7305604285601620901902) (lf 417827) (lf 417827)) (lf 70925010214945) (lf 3473717)) (node (node (lf 10805780631) (lf 1080987070233313366) (lf 10805780631) (lf 10805780631)) (node (lf 16980123829) (lf 891797397205205018) (lf 16980123829) (lf 16980123829)) (lf 7449976939) (lf 3244397)) (node (node (lf 106113677893785) (lf 84670381948954) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486430125394151096454) (lf 1071964472044535876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1728691) (lf 1116999920441557020))) (node (node (node (lf 1089541) (lf 1008922877850550356) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 639585922467348488) (lf 1433647) (lf 1433647)) (lf 16711950551) (lf 3162371)) (node (node (lf 113811198713999) (lf 1135030261064368224) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515671) (lf 8781388847497343172622) (lf 1515671) (lf 1515671)) (lf 130307497681061) (lf 3547567)) (node (node (lf 981871590655615122) (lf 806234502379896840) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 792721503937757216) (lf 8523341871) (lf 8523341871)) (lf 68726792478765) (lf 3449251)) (node (node (lf 15235063971) (lf 135800424103968) (lf 15235063971) (lf 15235063971)) (lf 13490495625) (lf 16980549845) (lf 900827139132686376))) (node (node (node (lf 1543626759) (lf 131956428505155) (lf 1543626759) (lf 1543626759)) (node (lf 12819226767) (lf 8781370829800298774536) (lf 12819226767) (lf 12819226767)) (lf 1117015867253129368) (lf 3326223)) (node (node (lf 792721505079378056) (lf 131951998894110) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8120639541) (lf 1062927584633421838) (lf 8120639541) (lf 8120639541)) (lf 13208400242012120989734) (lf 3178833)) (node (node (lf 18144022421519) (lf 1062924286836965384) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806492703664705568816) (lf 7231916400593078714404) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 13503584176538450182222) (lf 107212988088350)) (node (node (lf 125906229469349) (lf 882803945067020336) (lf 125906229469349) (lf 125906229469349)) (lf 1925339) (lf 1693419988264583224) (lf 16106676268))) (node (node (node (lf 9740205143286557491204) (lf 139654083887171) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132503030849705) (lf 8781532959386884407304) (lf 132503030849705) (lf 132503030849705)) (lf 8523620383) (lf 3277089)) (node (node (lf 2080579607) (lf 1080987067951611956) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8707601877799440515098) (lf 1531963) (lf 1531963)) (lf 16175112393) (lf 3211615)) (node (node (lf 35736342749213) (lf 1062947927880466446) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042054213) (lf 882802292578353200) (lf 55531042054213) (lf 55531042054213)) (lf 16175194289) (lf 878300893584719896)) (node (node (lf 15503581351) (lf 107764152664132) (lf 15503581351) (lf 15503581351)) (lf 16040714439) (lf 17114816699) (lf 131954483036212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021520621748288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 16576938064) (lf 12416524453) (lf 12416524453)) (lf 14295916741) (lf 140204243271870)) (node (node (lf 112160656195716) (lf 16107307052) (lf 112160656195716) (lf 112160656195716)) (node (lf 1466531) (lf 6051252710184853962766) (lf 1466531) (lf 1466531)) (lf 15504023779) (lf 3424567)) (node (node (lf 12416458905) (lf 1144046261780856928) (lf 12416458905) (lf 12416458905)) (node (lf 138551351525556) (lf 6493992592248802672672) (lf 138551351525556) (lf 138551351525556)) (lf 13355992209000642732130) (lf 3162479)) (node (node (lf 106113677861009) (lf 738678307805233184) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120453701) (lf 1062958372301406278) (lf 44535120453701) (lf 44535120453701)) (lf 8121131093) (lf 878307491057238046))) (node (node (node (lf 303109) (lf 1117009268907638868) (lf 303109) (lf 303109)) (node (lf 61026184060943) (lf 7231817306008113594376) (lf 61026184060943) (lf 61026184060943)) (lf 16711950549) (lf 3547567)) (node (node (lf 927837191354318991) (lf 8412471985918548705304) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466519) (lf 792711605111881742) (lf 1466519) (lf 1466519)) (lf 15906676901) (lf 3260741)) (node (node (lf 2214830107) (lf 882780301741817864) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 8781532972581023940640) (lf 17114341567) (lf 17114341567)) (lf 1639378441399468076) (lf 3187075)) (node (node (lf 55528088969251) (lf 1071944680231256096) (lf 55528088969251) (lf 55528088969251)) (lf 647179) (lf 16443416757) (lf 1026927928699289640))) (node (node (node (lf 10134560903) (lf 1144037463741677664) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 738665111048454152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 137453652033690) (lf 3277077)) (node (node (lf 945853788618670227) (lf 8265006128515753967656) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825541145) (lf 6051252716781923729434) (lf 3825541145) (lf 3825541145)) (lf 16040911015) (lf 3293521)) (node (node (lf 4228112399) (lf 1112473779885522958) (lf 4228112399) (lf 4228112399)) (node (lf 106115288670369) (lf 8707745998485074772004) (lf 106115288670369) (lf 106115288670369)) (lf 140203907735783) (lf 107215269789760)) (node (node (lf 1026913085091496068) (lf 1112497971423395888) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1941709) (lf 2056315) (lf 878307492130979886))) (node (node (node (lf 84122371432583) (lf 1144052856904466556) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751733905) (lf 8781541966586139164680) (lf 106114751733905) (lf 106114751733905)) (lf 1576329145255313438) (lf 3309861)) (node (node (lf 14429659287) (lf 9150593972437638709312) (lf 14429659287) (lf 14429659287)) (node (lf 16845889723) (lf 792718202181648410) (lf 16845889723) (lf 16845889723)) (lf 15369576617) (lf 3342687)) (node (node (lf 10625612834976808796184) (lf 1112477079225761818) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11953940565910645915652) (lf 1071953475720052784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 111830139851395718072385586) (lf 1008913529116033048)) (node (node (lf 22542605918217) (lf 1112519962998456388) (lf 22542605918217) (lf 22542605918217)) (lf 1513262256791076936) (lf 8389615725) (lf 900827140340645946))))) (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 1112518863621029958) (lf 31339370061833) (lf 31339370061833)) (lf 14430150867) (lf 16980549869)) (node (node (lf 110512261243017) (lf 900805697045331996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564880040) (lf 8781713103371979554824) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 794657) (lf 3440943)) (node (node (lf 1253401) (lf 1144046259633373248) (lf 1253401) (lf 1253401)) (node (lf 12953542837) (lf 882790194729222170) (lf 12953542837) (lf 12953542837)) (lf 1117024664420122824) (lf 3359079)) (node (node (lf 88521357631633) (lf 1112485875318915098) (lf 88521357631633) (lf 88521357631633)) (node (lf 8412670172895966150788) (lf 8781541999571487998020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056439) (lf 1144021517937393688))) (node (node (node (lf 1204359) (lf 1035937878545055816) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 6051171642093026263048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430134471) (lf 70927023808577)) (node (node (lf 9961448981879698046982) (lf 1035937875122503752) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 8707583856803861233678) (lf 134702591025317) (lf 134702591025317)) (lf 13134604257418382426180) (lf 3391803)) (node (node (lf 10404098780955983101962) (lf 1144050660901109880) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592315) (lf 8781388857392947822624) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3482023)) (node (node (lf 8265006124671624773784) (lf 882793495881351200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13490512069) (lf 7852564565) (lf 131954482855966))) (node (node (node (lf 13221568645) (lf 131955758227542) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 693629117995892744) (lf 16040468655) (lf 16040468655)) (lf 15101141145) (lf 3260681)) (node (node (lf 88520417992841) (lf 756690502258327580) (lf 88520417992841) (lf 88520417992841)) (node (lf 2023591) (lf 8707745986390446866446) (lf 2023591) (lf 2023591)) (lf 134706081079461) (lf 3490121)) (node (node (lf 10805813403) (lf 1112497968739041288) (lf 10805813403) (lf 10805813403)) (node (lf 17114325167) (lf 891800695740088352) (lf 17114325167) (lf 17114325167)) (lf 1135039063399416012) (lf 3441023)) (node (node (lf 55528894341157) (lf 891811143516471332) (lf 55528894341157) (lf 55528894341157)) (lf 1794253) (lf 2040055) (lf 1144021519011135528))) (node (node (node (lf 13355835527) (lf 1144039662764933220) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 792708306576998408) (lf 35737416605737) (lf 35737416605737)) (lf 191323345518676) (lf 3195163)) (node (node (lf 5704687645) (lf 1144046258022760488) (lf 5704687645) (lf 5704687645)) (node (lf 12416622745) (lf 8707583863400931000346) (lf 12416622745) (lf 12416622745)) (lf 16711999717) (lf 3178845)) (node (node (lf 7010483411371519295630) (lf 882783596854009870) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 680003) (lf 1062939679261327396) (lf 680003) (lf 680003)) (lf 9372026984762366017710) (lf 16107307019)) (node (node (lf 3154452519) (lf 1062947930162167856) (lf 3154452519) (lf 3154452519)) (lf 5436465167) (lf 8255266875) (lf 131954482987054)))) (node (node (node (node (lf 286727) (lf 1008913531800387648) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 129750358917200) (lf 92919941079177) (lf 92919941079177)) (lf 14698569875) (lf 70927023726655)) (node (node (lf 7379454317793297612932) (lf 1134992877669023772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564830864) (lf 6051225688587089690638) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 8657838161) (lf 3326257)) (node (node (lf 3825410057) (lf 1080987069293789256) (lf 3825410057) (lf 3825410057)) (node (lf 16980074677) (lf 891797393983979546) (lf 16980074677) (lf 16980074677)) (lf 1117024664419893416) (lf 3539307)) (node (node (lf 123705863954577) (lf 1112496870435356698) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217785703672605851654) (lf 107760730112068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056403) (lf 954870333855924252))) (node (node (node (lf 1597587) (lf 1135017070347386952) (lf 1597587) (lf 1597587)) (node (lf 15704998050) (lf 639585919246123016) (lf 15704998050) (lf 15704998050)) (lf 16711868629) (lf 70926889394241)) (node (node (lf 81605370723245044522893318) (lf 1135023663994601556) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515699) (lf 7231862345302922264590) (lf 1515699) (lf 1515699)) (lf 15369789637) (lf 3375425)) (node (node (lf 87421711769747) (lf 806229004821676040) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 792721500716531744) (lf 4228341791) (lf 4228341791)) (lf 2056427) (lf 3252619)) (node (node (lf 1335331) (lf 891800695136108576) (lf 1335331) (lf 1335331)) (lf 13490512009) (lf 16712114389) (lf 107213658357800))) (node (node (node (lf 1105927) (lf 1026943873429831776) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 7305631303900850290696) (lf 131403519221903) (lf 131403519221903)) (lf 1008923978503880856) (lf 3244303)) (node (node (lf 11879456905) (lf 131951864676380) (lf 11879456905) (lf 11879456905)) (node (lf 4362543157) (lf 8707754993589701623822) (lf 4362543157) (lf 4362543157)) (lf 1892455) (lf 3260747)) (node (node (lf 18144022454287) (lf 135798813491208) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862583841) (lf 8781713116566119088160) (lf 70922862583841) (lf 70922862583841)) (lf 61030076833839) (lf 85771570872331)) (node (node (lf 88255274414894044026257412) (lf 1062947929356861476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1925327) (lf 2039929) (lf 116561319460908))) (node (node (node (lf 1122313) (lf 1144040762276560998) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 7305793433487435923464) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1567320846488993820) (lf 3326235)) (node (node (lf 10182981059645284696068) (lf 1080987067548958766) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16711688377) (lf 7231862351899992031258) (lf 16711688377) (lf 16711688377)) (lf 16175128745) (lf 3293533)) (node (node (lf 855771900802154638) (lf 1112497969141694478) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1728707) (lf 882802289357127728) (lf 1728707) (lf 1728707)) (lf 9372022478413690945710) (lf 138551552508028)) (node (node (lf 11745435815) (lf 891820490371940420) (lf 11745435815) (lf 11745435815)) (lf 909391) (lf 16980598971) (lf 954870335466537012)))) (node (node (node (node (lf 286739) (lf 131954483134528) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 8590590003) (lf 97318121808009) (lf 97318121808009)) (lf 7852433477) (lf 140204511772910)) (node (node (lf 221195) (lf 98965710602284) (lf 221195) (lf 221195)) (node (lf 417811) (lf 693632413309550606) (lf 417811) (lf 417811)) (lf 1843360) (lf 3522869)) (node (node (lf 10268893321) (lf 1080989269927690336) (lf 10268893321) (lf 10268893321)) (node (lf 16980123805) (lf 1062934181703188506) (lf 16980123805) (lf 16980123805)) (lf 7315742819) (lf 3260781)) (node (node (lf 106113677893777) (lf 135800021450778) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466154191170060422) (lf 1062958370958999622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224480056518695862450) (lf 1135014318951071772))) (node (node (node (lf 73733) (lf 1026937276360065108) (lf 73733) (lf 73733)) (node (lf 26941189316623) (lf 5903651732698609958920) (lf 26941189316623) (lf 26941189316623)) (lf 15101255833) (lf 3195139)) (node (node (lf 783713206245908614) (lf 131956831551590) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2023609) (lf 738668412804562958) (lf 2023609) (lf 2023609)) (lf 125909316706469) (lf 3178821)) (node (node (lf 981886983818403986) (lf 806241099449761800) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 7305793446681575456800) (lf 12953575611) (lf 12953575611)) (lf 68726792429613) (lf 3473785)) (node (node (lf 1368227) (lf 1062947929088426016) (lf 1368227) (lf 1368227)) (lf 13490495625) (lf 16980549813) (lf 954870334661230632))) (node (node (node (lf 2617368583) (lf 131956429316192) (lf 2617368583) (lf 2617368583)) (node (lf 16040583343) (lf 720650715760164872) (lf 16040583343) (lf 16040583343)) (lf 1117015867118911640) (lf 3178773)) (node (node (lf 1204243) (lf 8412526032412612132894) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 1071934784022380558) (lf 4362543145) (lf 4362543145)) (lf 16040911075) (lf 3211601)) (node (node (lf 2214846479) (lf 1112518859460280328) (lf 2214846479) (lf 2214846479)) (node (lf 11806492703664705568800) (lf 792723699739787300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13503516619794991923246) (lf 9664225324)) (node (node (lf 125906229436549) (lf 882802291974373424) (lf 125906229436549) (lf 125906229436549)) (lf 1053962173398220994) (lf 1693423836756623416) (lf 16107724844))) (node (node (node (lf 9740205152082650513412) (lf 139654084452478) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106114751783057) (lf 882780302345797640) (lf 106114751783057) (lf 106114751783057)) (lf 8523538463) (lf 3326241)) (node (node (lf 5838675991) (lf 1080987068354265146) (lf 5838675991) (lf 5838675991)) (node (lf 1414197357364863026) (lf 8781388854094412939290) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 16175112361) (lf 3277151)) (node (node (lf 35736342749209) (lf 720660606197432346) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940565910847266882) (lf 891809488611885104) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16175177905) (lf 878307490654584856)) (node (node (lf 8486285992611741450374) (lf 135802840023108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13893165199) (lf 16846119099) (lf 1116999922052169780)))) (node (node (node (node (lf 1106053) (lf 954873085252239432) (lf 1106053) (lf 1106053)) (node (lf 11342749833) (lf 1071986465699643500) (lf 11342749833) (lf 11342749833)) (lf 16443416773) (lf 70927023841401)) (node (node (lf 13691388036) (lf 900818891184865332) (lf 13691388036) (lf 13691388036)) (node (lf 1466515) (lf 6493974567954688507918) (lf 1466515) (lf 1466515)) (lf 8634112179769926238370) (lf 3473719)) (node (node (lf 12416393353) (lf 9298276029010826690656) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671697354908) (lf 7231862355198526914592) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16040960235) (lf 3211631)) (node (node (lf 123705863905425) (lf 1112479278651703328) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 1071986461069115472) (lf 40136939708425) (lf 40136939708425)) (lf 8121131061) (lf 954870333990141982))) (node (node (node (lf 565253) (lf 1135023667417153620) (lf 565253) (lf 565253)) (node (lf 11142328850567662002214) (lf 7305604282303086018568) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 15101239449) (lf 3383707)) (node (node (lf 927837191354310790) (lf 1026904284635430936) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564839) (lf 8781442890692871716878) (lf 1564839) (lf 1564839)) (lf 16443547845) (lf 3293509)) (node (node (lf 2214830107) (lf 1112496869227397128) (lf 2214830107) (lf 2214830107)) (node (lf 12819325103) (lf 882793496485330976) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 3219847)) (node (node (lf 29140078338083) (lf 1112519960582537248) (lf 29140078338083) (lf 29140078338083)) (lf 876611) (lf 991351) (lf 131952670171176))) (node (node (node (lf 11208302727) (lf 1035953271707844708) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 8781388844198808289288) (lf 1450033) (lf 1450033)) (lf 8389402709) (lf 3326229)) (node (node (lf 5704458259) (lf 1080969474959999016) (lf 5704458259) (lf 5704458259)) (node (lf 8120639529) (lf 6493974574551758274586) (lf 8120639529) (lf 8120639529)) (lf 15503777959) (lf 3342673)) (node (node (lf 88521357615247) (lf 806232303759261710) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194036617376) (lf 8781532974780047196196) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507192058031) (lf 109964250185800)) (node (node (lf 8412526037914533249156) (lf 96762392371248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695823) (lf 8523849851) (lf 900827139535339566))) (node (node (node (lf 110510650499207) (lf 702645114417414168) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607913) (lf 891787501600555016) (lf 132504104607913) (lf 132504104607913)) (lf 1576329144584224798) (lf 3375401)) (node (node (lf 10671546515) (lf 9298167925027583557696) (lf 10671546515) (lf 10671546515)) (node (lf 1532059) (lf 8707655920994969059354) (lf 1532059) (lf 1532059)) (lf 16712081609) (lf 3514795)) (node (node (lf 10625756950164884652056) (lf 738675004706947098) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670172896167502018) (lf 96765613834288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023669) (lf 1026927927625547800)) (node (node (lf 26940786663433) (lf 135802840416324) (lf 26940786663433) (lf 26940786663433)) (lf 184723389923400) (lf 8658067565) (lf 954870335869190202))))) (node (node (node (node (node (lf 286725) (lf 900827140743299136) (lf 286725) (lf 286725)) (node (lf 10920724719606218145828) (lf 135802974634054) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14698586323) (lf 139105000128748)) (node (node (lf 6198790635083801870468) (lf 954848892573876252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1080961229026295952) (lf 1062924287440945160) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8657838161) (lf 3178801)) (node (node (lf 1677910025) (lf 9298276011418640646208) (lf 1677910025) (lf 1677910025)) (node (lf 12953542813) (lf 8707745992987516633114) (lf 12953542813) (lf 12953542813)) (lf 1117024664420122792) (lf 3408231)) (node (node (lf 123705863954589) (lf 882790193923776538) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 891820486949388356) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 878288799225069596))) (node (node (node (lf 1335431) (lf 131954817695755) (lf 1335431) (lf 1335431)) (node (lf 12483674274) (lf 6493893499862860808200) (lf 12483674274) (lf 12483674274)) (lf 14430036119) (lf 70927023611969)) (node (node (lf 9961593097067773902854) (lf 131954818285640) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098979476296319140) (lf 8781370833098833657870) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 13134604257418382426148) (lf 3440955)) (node (node (lf 10404224882845128286218) (lf 1144052859924365436) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4362592303) (lf 738678308409212960) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3391859)) (node (node (lf 8265006124671624773776) (lf 1112496870838009888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13490512069) (lf 7852564533) (lf 1116999920575774750))) (node (node (node (lf 1351813) (lf 1117010368419266646) (lf 1351813) (lf 1351813)) (node (lf 131403519221927) (lf 6051252706886319079432) (lf 131403519221927) (lf 131403519221927)) (lf 16711950489) (lf 3326217)) (node (node (lf 97316511015049) (lf 8264898035527627112476) (lf 97316511015049) (lf 97316511015049)) (node (lf 2023575) (lf 8781532962685419290638) (lf 2023575) (lf 2023575)) (lf 130307497435301) (lf 3162443)) (node (node (lf 1286299) (lf 74772159815688) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 1062937480238071840) (lf 17114325151) (lf 17114325151)) (lf 1135037413930598604) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 1112497970618089508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1925325) (lf 2089207) (lf 107214463729708))) (node (node (node (lf 13355901063) (lf 131956831969382) (lf 13355901063) (lf 13355901063)) (node (lf 1369121227842879528) (lf 8707655911099364409352) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 191321466372124) (lf 3244315)) (node (node (lf 10182836931263069306884) (lf 131954817695788) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16711622837) (lf 8781370839695903424538) (lf 16711622837) (lf 16711622837)) (lf 15504023721) (lf 3195229)) (node (node (lf 720663361889681550) (lf 882803942785318926) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 811075) (lf 1071946878650286116) (lf 811075) (lf 811075)) (lf 8855513644349823500462) (lf 16107307075)) (node (node (lf 6912548903) (lf 98418102894640) (lf 6912548903) (lf 6912548903)) (lf 647239) (lf 17114833147) (lf 1116999921649516590)))) (node (node (node (node (lf 548871) (lf 1026927930309902400) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 135805524607056) (lf 11342766245) (lf 11342766245)) (lf 1744981) (lf 8658083903)) (node (node (lf 7379454317793767399558) (lf 1026907586123563038) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 434227) (lf 6493947546356924235790) (lf 434227) (lf 434227)) (lf 6510223393) (lf 3375413)) (node (node (lf 10330428900450345598984) (lf 9371954905720602493000) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980074653) (lf 8707755000186771390490) (lf 16980074653) (lf 16980074653)) (lf 1117024664285675688) (lf 3178861)) (node (node (lf 123708011454623) (lf 1112497969947000858) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489772093634) (lf 8781713136357328388164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056371) (lf 1008913529384468508))) (node (node (node (lf 1597603) (lf 1144024269602144328) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 8707502788712033533960) (lf 128655344124066) (lf 128655344124066)) (lf 14430150809) (lf 70926620958785)) (node (node (lf 96216999387271) (lf 131955757809750) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564857) (lf 7305649321597894688782) (lf 1564857) (lf 1564857)) (lf 15369789605) (lf 3440961)) (node (node (lf 102815008776339) (lf 806232303356608520) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341883) (lf 8707655924293503942688) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3375481)) (node (node (lf 11208532131) (lf 1112497970349654048) (lf 11208532131) (lf 11208532131)) (lf 13490512009) (lf 16712114357) (lf 878300894658461736))) (node (node (node (lf 1006706695) (lf 1035951072684589152) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 720650712538939400) (lf 11745419407) (lf 11745419407)) (lf 1117015867253227672) (lf 3260687)) (node (node (lf 11879587985) (lf 8412471989217083588638) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 8781541969884674048014) (lf 3825639465) (lf 3825639465)) (lf 13208400242012121219110) (lf 3293515)) (node (node (lf 34636831121435) (lf 1062924286098300936) (lf 34636831121435) (lf 34636831121435)) (node (lf 70922862469153) (lf 1062937481580478496) (lf 70922862469153) (lf 70922862469153)) (lf 69826438324271) (lf 85771571191836)) (node (node (lf 88255274414894044227608580) (lf 1112519960850972708) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1794243) (lf 1693423836756623476) (lf 125357412614188))) (node (node (node (lf 40134926082057) (lf 136355549569144) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 882780299124572168) (lf 106114751783081) (lf 106114751783081)) (lf 8523620439) (lf 3178785)) (node (node (lf 10182981059645553131524) (lf 1144046258425413678) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12416524441) (lf 7305649328194964455450) (lf 12416524441) (lf 12416524441)) (lf 16711999657) (lf 3342685)) (node (node (lf 855771350710796430) (lf 98415820800014) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 8707746005082144538672) (lf 1859779) (lf 1859779)) (lf 16175194349) (lf 139651064135806)) (node (node (lf 15503532199) (lf 891820486345408580) (lf 15503532199) (lf 15503532199)) (lf 647183) (lf 17114816747) (lf 1008913530995081268)))) (node (node (node (node (lf 548883) (lf 1116999922857476160) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 12013535312) (lf 11879653541) (lf 11879653541)) (lf 696389) (lf 1148555360443678910)) (node (node (lf 13758603409) (lf 109960827043884) (lf 13758603409) (lf 13758603409)) (node (lf 1482931) (lf 8707556835206096961550) (lf 1482931) (lf 1482931)) (lf 6913040483) (lf 3359031)) (node (node (lf 101715631349897) (lf 1117024664016584800) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980025501) (lf 1071941381092147226) (lf 16980025501) (lf 16980025501)) (lf 7449960547) (lf 3309933)) (node (node (lf 123705863938193) (lf 1062947928685772826) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 1071965570347958342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007157) (lf 1144021518205829148))) (node (node (node (lf 2483101701) (lf 1035944475614822484) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 6051225685288554807304) (lf 34637904994319) (lf 34637904994319)) (lf 16711868569) (lf 3227907)) (node (node (lf 927828394321764486) (lf 6198808653873847435288) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1564851) (lf 7231916388498450808846) (lf 1564851) (lf 1564851)) (lf 16443613413) (lf 3195205)) (node (node (lf 981886983952621714) (lf 882780298319126536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575599) (lf 882793493264105504) (lf 12953575599) (lf 12953575599)) (lf 1639378441399517284) (lf 3506553)) (node (node (lf 1859747) (lf 1112518861070893088) (lf 1859747) (lf 1859747)) (lf 1646729) (lf 16443547861) (lf 963877533915988008))) (node (node (node (lf 4764852231) (lf 1117015865977405536) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 7231862342004387381256) (lf 16040452239) (lf 16040452239)) (lf 14698569883) (lf 3195157)) (node (node (lf 188435) (lf 1080987066475216926) (lf 188435) (lf 188435)) (node (lf 4362543129) (lf 78073916162062) (lf 4362543129) (lf 4362543129)) (lf 15504007367) (lf 3244369)) (node (node (lf 2080595983) (lf 1071955126732570632) (lf 2080595983) (lf 2080595983)) (node (lf 12953575585) (lf 7305793448880598712356) (lf 12953575585) (lf 12953575585)) (lf 13503584176538449985582) (lf 107214061830190)) (node (node (lf 810740302977712260) (lf 1112496871911751728) (lf 810740302977712260) (lf 810740302977712260)) (lf 15906480325) (lf 2040053) (lf 138551552344108))) (node (node (node (lf 9740205152083657170950) (lf 1135043458626453624) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132504104607919) (lf 891787498379329544) (lf 132504104607919) (lf 132504104607919)) (lf 1576329145255379022) (lf 3195173)) (node (node (lf 5838725143) (lf 8265042170506912530496) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 7231916395095520575514) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16711983305) (lf 3293535)) (node (node (lf 53328528793625) (lf 806232304564568090) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953868501719538221060) (lf 891809491833110576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 132507124990128) (lf 900827138058944536)) (node (node (lf 1384489) (lf 1062957276212330564) (lf 1384489) (lf 1384489)) (lf 16040714383) (lf 9372081034554964132026) (lf 1135014320561684532)))) (node (node (node (node (lf 1204357) (lf 963880284506996808) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 129754385612908) (lf 12416589993) (lf 12416589993)) (lf 134154714497220) (lf 70927023841377)) (node (node (lf 13691486352) (lf 954873081829687368) (lf 13691486352) (lf 13691486352)) (node (lf 1482805) (lf 7231844330904412749838) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3506487)) (node (node (lf 828750302635278472) (lf 9372063005305799114848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551351525532) (lf 7305649331493499338784) (lf 138551351525532) (lf 138551351525532)) (lf 15906726115) (lf 3260783)) (node (node (lf 123708011454617) (lf 806241101060374560) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453641) (lf 129750962896976) (lf 44535120453641) (lf 44535120453641)) (lf 8389566565) (lf 963877533244899358))) (node (node (node (lf 4630814725) (lf 1144030866671910996) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 693629114774667272) (lf 11879702695) (lf 11879702695)) (lf 16711852233) (lf 3178761)) (node (node (lf 9731956873) (lf 1080962876816392216) (lf 9731956873) (lf 9731956873)) (node (lf 1564823) (lf 792711608333107214) (lf 1564823) (lf 1564823)) (lf 16443547813) (lf 3342661)) (node (node (lf 237595) (lf 891787497708085256) (lf 237595) (lf 237595)) (node (lf 12819325087) (lf 891800692518862880) (lf 12819325087) (lf 12819325087)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 29140078370853) (lf 98417029152800) (lf 29140078370853) (lf 29140078370853)) (lf 1486246156383567882) (lf 1040503) (lf 131954482937896))) (node (node (node (lf 13355786375) (lf 131956697751652) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 738665114269679624) (lf 26941189365801) (lf 26941189365801)) (lf 6510256157) (lf 3375385)) (node (node (lf 3557007385) (lf 1080973873006575656) (lf 3557007385) (lf 3557007385)) (node (lf 8120639513) (lf 7231844337501482516506) (lf 8120639513) (lf 8120639513)) (lf 131407143297191) (lf 3424599)) (node (node (lf 88521357582479) (lf 1112477078420455438) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 882795695508586532) (lf 1597507) (lf 1597507)) (lf 140203907735727) (lf 123158389719136)) (node (node (lf 1026919682161262724) (lf 98418102501424) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5436465223) (lf 8389615675) (lf 954870335063883822))) (node (node (node (lf 84122371432581) (lf 1008889889079164952) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030800529) (lf 1062924286098538504) (lf 132503030800529) (lf 132503030800529)) (lf 1843297) (lf 3408169)) (node (node (lf 14429642899) (lf 9371954901322555981888) (lf 14429642899) (lf 14429642899)) (node (lf 2056379) (lf 8781442897289941483546) (lf 2056379) (lf 2056379)) (lf 16712081577) (lf 3375461)) (node (node (lf 10625756967207516225564) (lf 738675009270349850) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7822338331541218279556) (lf 1071953476928258096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056437) (lf 131954482806808)) (node (node (lf 31339370061861) (lf 108863664291910) (lf 31339370061861) (lf 31339370061861)) (lf 184724396580942) (lf 8389566573) (lf 1008913531397734458))))) (node (node (node (node (node (lf 90119) (lf 954870336271843392) (lf 90119) (lf 90119)) (node (lf 10920724715757726105608) (lf 129749620490291) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14698602707) (lf 2089087)) (node (node (lf 7379382255801213173892) (lf 1008892088102420508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080969475564880016) (lf 1071931486695702536) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6510223393) (lf 3211569)) (node (node (lf 2214797321) (lf 9372062987713613070400) (lf 2214797321) (lf 2214797321)) (node (lf 16980123835) (lf 8781532969282489057306) (lf 16980123835) (lf 16980123835)) (lf 1080990369708572840) (lf 3457383)) (node (node (lf 88521357598865) (lf 882803943590625306) (lf 88521357598865) (lf 88521357598865)) (node (lf 56630687899719) (lf 1062957271447371844) (lf 56630687899719) (lf 56630687899719)) (lf 2023635) (lf 878300893853155356))) (node (node (node (lf 1597575) (lf 131954818703432) (lf 1597575) (lf 1597575)) (node (lf 15704899746) (lf 7231763262812585050120) (lf 15704899746) (lf 15704899746)) (lf 1108003719927611542) (lf 70926889590881)) (node (node (lf 9961593105863866925062) (lf 1117002668415320136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 466983) (lf 720654014295048206) (lf 466983) (lf 466983)) (lf 13134604253569890156580) (lf 3522875)) (node (node (lf 10404224881745549475850) (lf 9372081032898448162936) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4362592287) (lf 7231916398394055458848) (lf 4362592287) (lf 4362592287)) (lf 1958123) (lf 3473779)) (node (node (lf 8265006124671624741008) (lf 891800691847618592) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 110514274869385) (lf 16980582645) (lf 1135014319085289502))) (node (node (node (lf 1613957) (lf 1135024766928781398) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 6493974564656153624584) (lf 105015240155279) (lf 105015240155279)) (lf 16711753881) (lf 3162383)) (node (node (lf 97317584773263) (lf 837755296490553372) (lf 97317584773263) (lf 97317584773263)) (node (lf 9076653869361316282518) (lf 882783600880680974) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134705543946405) (lf 3195211)) (node (node (lf 1319069) (lf 98415418146824) (lf 1319069) (lf 1319069)) (node (lf 1581121) (lf 1071944679627030560) (lf 1581121) (lf 1581121)) (lf 1135039063399366860) (lf 3309953)) (node (node (lf 88255274414894044227608610) (lf 98417297195044) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1695939) (lf 2023655) (lf 107215269134380))) (node (node (node (lf 13356032135) (lf 1117019164512288870) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 8781442887394336833544) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 191323345518620) (lf 3277083)) (node (node (lf 10182981046451145162756) (lf 131956428505132) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12953526441) (lf 720660611364814874) (lf 12953526441) (lf 12953526441)) (lf 16712081639) (lf 3244381)) (node (node (lf 855771900802187414) (lf 882783600276701198) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1614019) (lf 90168544067620) (lf 1614019) (lf 1614019)) (lf 9372026984762365821102) (lf 16107724944)) (node (node (lf 6912598055) (lf 135801498239024) (lf 6912598055) (lf 6912598055)) (lf 7449731143) (lf 16980599019) (lf 1135014320159031342)))) (node (node (node (node (lf 155659) (lf 1035935129564659776) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 130853897093200) (lf 11879653543) (lf 11879653543)) (lf 5704933445) (lf 8523735103)) (node (node (lf 7379454317793767399556) (lf 92368640770088) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 483379) (lf 7231817309306648477710) (lf 483379) (lf 483379)) (lf 8657838113) (lf 3391797)) (node (node (lf 88520954929289) (lf 1080987070099095636) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953493661) (lf 8781541976481743814682) (lf 12953493661) (lf 12953493661)) (lf 1925227) (lf 3195245)) (node (node (lf 88521223381137) (lf 98416626106394) (lf 88521223381137) (lf 88521223381137)) (node (lf 7896134315035445444742) (lf 1062957272789778500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859763) (lf 131954482839580))) (node (node (node (lf 873787397950718084) (lf 963886881576763476) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926672416805) (lf 8781289765007005958152) (lf 59926672416805) (lf 59926672416805)) (lf 15101255881) (lf 14167680482238421270592)) (node (node (lf 113810124972175) (lf 131956428898400) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515687) (lf 738668409583337486) (lf 1515687) (lf 1515687)) (lf 130307497681093) (lf 3522881)) (node (node (lf 837756402579759250) (lf 1112477078017802248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 8781442900588476366880) (lf 4228243487) (lf 4228243487)) (lf 59930565189677) (lf 3408249)) (node (node (lf 1351843) (lf 98417028759584) (lf 1351843) (lf 1351843)) (lf 1646789) (lf 16980549861) (lf 878307491728326696))) (node (node (node (lf 4764803079) (lf 131956428505099) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 8707583853505326350344) (lf 16040452263) (lf 16040452263)) (lf 1117010369560772760) (lf 3293455)) (node (node (lf 97317584773257) (lf 1008893184392396830) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825639449) (lf 891790800135438350) (lf 3825639449) (lf 3825639449)) (lf 13208400238163494748198) (lf 3342667)) (node (node (lf 2214846491) (lf 1062947927477813256) (lf 2214846491) (lf 2214846491)) (node (lf 11806208975238511067168) (lf 1071944680835235872) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 69826438291503) (lf 107212853870620)) (node (node (lf 125906229436579) (lf 882802288551682096) (lf 125906229436579) (lf 125906229436579)) (lf 1925315) (lf 13872528070710259515448) (lf 16106487819))) (node (node (node (lf 9740061028098481635332) (lf 138554572824700) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524493969) (lf 8707745983091911983112) (lf 97318524493969) (lf 97318524493969)) (lf 6510272543) (lf 3211553)) (node (node (lf 10182981059645553180676) (lf 8265006135112823734324) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16711622825) (lf 738675006653104154) (lf 16711622825) (lf 16711622825)) (lf 16712081637) (lf 3162463)) (node (node (lf 1318945) (lf 135799216144398) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8781532981377116962864) (lf 1613893) (lf 1613893)) (lf 132507192107185) (lf 878287699444989976)) (node (node (lf 11745419427) (lf 1112497972765573188) (lf 11745419427) (lf 11745419427)) (lf 7449731087) (lf 17114816731) (lf 1026927929504596020)))) (node (node (node (node (lf 548899) (lf 1135014321366990912) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 8590909520) (lf 101716168319113) (lf 101716168319113)) (lf 958549) (lf 140204511772862)) (node (node (lf 10470162564) (lf 125353990062124) (lf 10470162564) (lf 10470162564)) (node (lf 1532083) (lf 8781343811501069385742) (lf 1532083) (lf 1532083)) (lf 7181492323) (lf 3408183)) (node (node (lf 10805780617) (lf 1135039062526099552) (lf 10805780617) (lf 10805780617)) (node (lf 105565599989916) (lf 84670985928730) (lf 105565599989916) (lf 105565599989916)) (lf 8255299691) (lf 3342701)) (node (node (lf 123708011454621) (lf 738678303241830432) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 108860241739846) (lf 1646665) (lf 1646665)) (lf 8121131109) (lf 878294296917508126))) (node (node (node (lf 4630585349) (lf 131955624009812) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 6493947543058389352456) (lf 61027123601455) (lf 61027123601455)) (lf 15101239497) (lf 3326211)) (node (node (lf 927837190414786694) (lf 756688303235072024) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466535) (lf 7305703364793423233038) (lf 1466535) (lf 1466535)) (lf 15906676933) (lf 3227973)) (node (node (lf 1286173) (lf 882803942382665736) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8707745996286051516448) (lf 12953575583) (lf 12953575583)) (lf 1639370194860933164) (lf 3539321)) (node (node (lf 1351717) (lf 1071944679626792992) (lf 1351717) (lf 1351717)) (lf 876623) (lf 16443547829) (lf 1008913530189774888))) (node (node (node (lf 9597689991) (lf 1135030264486920288) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 7305649318299359805448) (lf 131403384938639) (lf 131403384938639)) (lf 16846119067) (lf 3227925)) (node (node (lf 221203) (lf 1144046257351671838) (lf 221203) (lf 221203)) (node (lf 8120705081) (lf 1062927585975828494) (lf 8120705081) (lf 8120705081)) (lf 16040911047) (lf 3260753)) (node (node (lf 2080563215) (lf 806229005224329230) (lf 2080563215) (lf 2080563215)) (node (lf 12953460897) (lf 882795692287361060) (lf 12953460897) (lf 12953460897)) (lf 13503584176538181550126) (lf 107214867136570)) (node (node (lf 1026919682362613922) (lf 891811144321777712) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1679557) (lf 2039993) (lf 139651063988268))) (node (node (node (lf 9740205152083657170948) (lf 1144050657881211000) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 132503030849681) (lf 8707754990291166740488) (lf 132503030849681) (lf 132503030849681)) (lf 1576312651909808158) (lf 3227941)) (node (node (lf 10671562903) (lf 1080987068756918336) (lf 10671562903) (lf 10671562903)) (node (lf 1564859) (lf 7305703371390492999706) (lf 1564859) (lf 1564859)) (lf 16711983273) (lf 3318163)) (node (node (lf 53330676293657) (lf 720660610760835098) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 1062946276331094064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1007733) (lf 954870333587488792)) (node (node (lf 26940786663461) (lf 1112518863486812228) (lf 26940786663461) (lf 26940786663461)) (lf 1513262256791076936) (lf 2072701) (lf 878307492936286266)))) (node (node (node (node (lf 1335429) (lf 1008916280780783688) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 5682236760618164142088) (lf 11879653513) (lf 11879653513)) (lf 1761367) (lf 70927023841345)) (node (node (lf 13691486340) (lf 1008916277358231624) (lf 13691486340) (lf 13691486340)) (node (lf 11363716797751741530148) (lf 7305631307199385174030) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 59930162274341) (lf 3522871)) (node (node (lf 1269787) (lf 9372081019704308629600) (lf 1269787) (lf 1269787)) (node (lf 138550948823196) (lf 738678305187987488) (lf 138550948823196) (lf 138550948823196)) (lf 16846266603) (lf 3285391)) (node (node (lf 123708011454609) (lf 882793492458659872) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120437257) (lf 130850474541136) (lf 44535120437257) (lf 44535120437257)) (lf 8389566549) (lf 1008913529518686238))) (node (node (node (lf 1122437) (lf 1008923977362178134) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 8707556831907562078216) (lf 12819243183) (lf 12819243183)) (lf 16711852185) (lf 3211529)) (node (node (lf 10805715087) (lf 1080987066072563736) (lf 10805715087) (lf 10805715087)) (node (lf 2023615) (lf 7305793436785970806798) (lf 2023615) (lf 2023615)) (lf 15369543845) (lf 3162439)) (node (node (lf 270365) (lf 891811141637423112) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 8707755003485306273824) (lf 17114325179) (lf 17114325179)) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 55528357437477) (lf 882803944261713956) (lf 55528357437477) (lf 55528357437477)) (lf 1695949) (lf 974951) (lf 1116999921246863400))) (node (node (node (lf 10134610055) (lf 1117018065000661092) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 7231916385199915925512) (lf 35737416622125) (lf 35737416622125)) (lf 8389402653) (lf 3424537)) (node (node (lf 5704491033) (lf 1080987067146305576) (lf 5704491033) (lf 5704491033)) (node (lf 12953526453) (lf 7305631313796454940698) (lf 12953526453) (lf 12953526453)) (lf 9076870067985174806694) (lf 3473751)) (node (node (lf 105014166282383) (lf 806234502782550030) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 891802891542118436) (lf 565315) (lf 565315)) (lf 140203773452463) (lf 125357412974692)) (node (node (lf 1026919682362613892) (lf 96765009854512) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 663631) (lf 8523833451) (lf 1008913530592428078))) (node (node (node (lf 92919001391241) (lf 756690508969213980) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607889) (lf 1071931485487497224) (lf 132504104607889) (lf 132504104607889)) (lf 794705) (lf 3457321)) (node (node (lf 14429708439) (lf 1117024661869101120) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 792718205402873882) (lf 12819325083) (lf 12819325083)) (lf 16174882985) (lf 3391845)) (node (node (lf 10625756967207516225560) (lf 1112479278249050138) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412634141899923931268) (lf 891820483728162884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007251) (lf 1116999920173121560)) (node (node (lf 26940786647049) (lf 135802974240838) (lf 26940786647049) (lf 26940786647049)) (lf 184724396580936) (lf 14020102025499227619436) (lf 1026927929907249210))))))
set_option maxRecDepth 524288 in
private def p24276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd61af837486f30d7c1bc437386be0dca1bbc35f06ed174e2dd85d28b9f16ec2e745d18b761742210c5c1084118462de86108253024c09441278126049a092c09302490e2e1b0838a8247024c09140a9812202a214fc28d053d028e04880a28157024405540a5812202921c4c36107111ac61fa8c508d530fc461646a78d621a9a340c6b10d011a5e39886968c6f1aa431b466b8d5219aa32dc6a90cb5194635486508d8b1cec36240198e76006233ac73b0ce91b8637d86e08d871bec36147018e461c0237fc73d0e491bde39e86fe8d471cf435146ef8dee1d1a31ac72b0c691b0639586c08d371ce434d46318e7218c2366c7390e311b2e39c86ee8af31ca42bc46c98e4e15e228cc70b0a310ef636583bc8d8f1b241de46c58d8e0ef234ec6cd07791a6e36283bc85531a7415446998d360aa234bc699055118ce34b82a8803318cc00c46378c6e006231ac635003118c6318801897770fa40488bba97d7010c1bf4bdf8b8a2faa5dfc367183d2ea62e28bde872b0da41ca438d86d20e3230ac5c50c290df61b3837c8c33171430c40d9853603625d3c5c7174d137e2e384de974b16945d2439386d20e4a1c7c369071d126e1b6849a86f70d9c1bd438386ce0e0a1c0c36707010dfe1b3837e8e3f0fc45df44278b92109a12bc3f504ad1c761b38ba88aab155423c871d0de71c7c3794ca98d6a18fa653c21503b132961f883d2987f010461f47218dee1c82651c4ab0976164a61dc6090aa91a0e1fa8c3a811f033c1da808e80b3016402d82c684770aa434c87310d0608ea650cbd90a6d327e01f80988c8b1aa43224c9d873a0fea635c48507f9023e08b821f011b023400d808e83bf149c121822683af077c00f81d684af018412b80b68d3f0f94635422184420b1a338c2a90d621a7a331c73b0cc5190e321867098cf01140ed46e58a52319a337c66f0dc91ba632186e889331434285849909bd326e1b3804906fd32660838070992f202c40c862110293256374871f0d71324e2f78bac992309441634bab84aa2eaa647c48f08cd323612a8527044d198633080e70e72194a645c52b0b2532260d7822a990f149c114468b8d521a2a642c4030b251c963928578990700940ec4c6f84aa149c63746438e3e190a640c4650e1f314c36946558e1e1cec36940778e76195203ac077000201d232bc72b0cad31fe33087390d651b7639886dc98fb0db429483d298f714ac294859282f305e463cc6610e7219b263bc057017a02da628c25518a131d602b803f017a0222339c6a90ce531ce1e98c718a4a148c2c94c6f845a009405d4c6d86ce010c1d8837e98d70f7c1f58b9498d30bc41154c67836a08b2632c2f104511e163c281890f11318e022809e98c30db42c94c5f820e01ba62dc14118b6026262ec48108cd316e1e1813098b300740994c57808a30560d781d487730ee460a4c558e3e19c2629c73b0dc931462938566989f149c1e94c4d84aa312e2938be69893015c05e80b4988f0d9c1eb8047097e0dfa622c5270459310e34486d898830f1412681b3044d30fe0d7802e987b0f141df84d70ae2159261dc24b016d199e38f8666987306bc1164c378086022a61ac1af03b130ce38a86ea98630f04617c29b053200ba616c4d7074a0e42615c255016d1a2637b868898531bb42324c2787b2027a612c15d02be0b1a5d0c1e51741308e24683fe8e2b1bdc38a4c2187ae027a60fc0490701184e2e286128c2f171419f86168c8f191c39c863c8d9f1b3c1de4c1d8d6a1b4a320c72b0c81306e39d870e85eb0a3c09082f498330a3c17a4c1782aa048a15ec2bd06b5305606b81229827192435ac73b0d691d0637787390da11cfe2df8ba08d5f1abc358873e8d431d043504c118952164a607c0f508021082606c117010d302e19b835a82d316ec168816898130d0c2b246938b660a9231cc6390d25301e2e285e50c25301609e8adc8d2b0aa42e886950e821cb233fc7230cfd300e33f87230e65300616d85bb051a166c0de81698ba20a7c347872e82cb059415e81688cdf1cec3374bff86720d6a32fc7310cbd1c1e39187068d1f1cf434746178be2185a31dc63b0d2a0aa2381c7410e052f061548bc10cb92ff62db82a48d571aac1a74bfb876a045c0454bf9873224fa5fbc1d509912fd652c839914a92fce14b85c50be2164a152c29505492fc62ee82f297df0ed40444bed837e08125f5c5e50c292fa62908be7835e089a5f2c0e70d72196638f865897c70aa45e086aa97c3011c04c4bdf8672185a5eec3d917b7011404d4bd98e221ade39586b69753011c5d4439186d20e425ebc04707ae026a0f6c0b5016e022404380ff06820bb40f64bd5848615925e9c71f0dd12f461af849f007a0dda5e7c51b07a52f3635d86798dee19e25e5c239014d2f2601e81ff07362f1e0278072814f02440534bc5804a007c10f808897870ba41ad46bf8e721afa346c2a90d1a2f063a08694977f00b401284d707212ef6083817a977701540534bb9843602225dbc5e517592ed639c8646821f043c1634bb38e7219825d8c6630e76192233bc72b0ced2ebe19182f3851e0bca5d6c5c50c2d07b62e381ed058d2eae1fa80ba97530f5c1bf455f8b8a157c5d3c1f109bd03e621380f908a52e961658ba3851a070c14f420f843a083c1634ba1892a13322e6c5bb0b99) (q (ReplayFast.packedGroup 6 0x3816215838e9c0701541c54d75827235d2700c087011207ac0894dff97a611aa6b7c03f1add37f63048478871301541c44dfb8a4208aa6fccc9508d137de33586ec9beb0dd46f9cc9508c937c61cc8dba9bdf0f141e182fb026600a41154ded809e0e226f5cc1d06e935de083813901ae039c3298bb5176635da6b7c3d91add37a61fa8c769bcf079410345cd89de07622a3c5970b9914fe29f83c50a8d07be0178c2f03de0b1a6f2c0f102ea04322f3c5e70bd20f4a6f1c3310c2137861d6805d1a25377e1cc83f89bbb17943024ddb8b3617426ecc06317bf0fcc05b4353868615745ef43298c3e0ca41a94dd78ab218626eac3b71ba71b541fd4dd187c60fec6df80a69b9f146c2a14dcd809206bc25f8ca68d831b043914dcb89160fda6e4c50f0bee150a6e3c47f08c919f633f8690894b081433e84a4818f15c4063467d8dee19f26e2c033193104666dc83f88223046408882c69b872f4c231451d8a8e15042f3851c9b8312dc6824cf199e21b426dfc6510db536f60a580a49b7712341fc4db98c8a1b6a360c6c10da931ce1b48c729b6f032c6624d1b8ca21b3a45ec1bd117932d62938d1a8d3b32d434e4db5801601ca6d1c39b006e368a61fcc3f08ed36ce24e8db18bee15126d3c22f1b4d36be25b83af0e3936b61d78dab893a1c726d4c3d90135369e2888d9d1ad52f365e681c89b4b0304120809b016e0f1401282269b472f2424f8cc89b4300240374d9f8a6e367638a869c9b3700f424f83789b3301541f480a49b2f10941c74d95876a0232687c3b31a1d364e624834118ed364623b841f071d31ce1f88c729b1f08e405441ed87560fcc02e839103da0e3a6c6c03f1add2f2e1f78bca9b1710545f18c951ab5362620a8d7a9b0f17ec247846a9b0b1ae435e86590c8a36066c080e69aff00ec027839b1afd360e1d48d129b03002403846398c720a7a6bfcc9919ef32a45f1c03b19ed0d465f183508c87190c0bd4d498a560452260c15309063522257c4af0982164a6bec40d1af7356c69c8d798ca21bb26bbc04d077135d6019804d193218fc31e8663176a0ee26b9c3d718c530860238c209ae3011c1eb8d6f8196026a6b6c3eb0aa535ae24f8d3c844310546ad411b84220882089c11b02260b1a0b0c3b500ae021c044811b0226084464882c702c202ca6b4c4cb0aa1359e6aa84831766330a6b2c3eb0d35358e32d86ec9ac30dc44064d5f81ae3552648c24d192135762068d5b890611926acc1cf005d355e28885528d4f1a9c2bc4d55829e048a6a9c14b0246354663c817a9a9f052c67781229a9b18ec33d82089a97159c270856a85130da41444d499a7205ec6a3cc550c990dee25b837a9a8b019c1634d43976a34e61f68d388773052c1dc80a49a83035c0734d3f80aa0fa469c4d3d8a2214da69dc5110a6934e60a980a49a6f089c11581eb1a6b0cec12c4d338902118a283c4d70a0d34c61ec8c629a5f0f64696c0cd013934ae26d83929a53195c3324d27836a126a692c23d044d348e1f681550151197631d865d021930ae1fa8c2a8a3b14742c94d218052034c0ea829d01d5347e1c582310996159268ec51f0a3a045268dc255045930fe36286f084af0f5412b4c2d8a360fc42b68c3e898b0fb468d42898a36329212bc4c51935057e290822682bb11542c940c7818e30b4125825702be0574612820f06b20a2268dc1550149346629085409a2f0f6468ac03f0192026a689c3f10e71344620a80e699fb06bc10d8cfc9a1f0f5425b8bea9a1b148467c4cf5808633d219fc33f0be21852608c4b518211b2625287010d911a6638386989a1708c413244ad87de12b2684c6490cc61c2a683c49d0a81341628d856d0a81045620c841b0b25043e08a810e9a070e241ba8d018d7e1aca67fc1bf06ed33f60208cfb8972076267cc3d50ae612dc2a04cf7882a0dd2672cce519e532fe01d8cbe99eb0e9c02e808699e7035c09e812299e32ed40524cef8cce19340524ced83ea0992675c5b5083933a62fd853899cf03340ef801f012d339663f8cb899c7185c2b54ce189ae0e3266fc1c90cee1c4429b4cdd86fe0df420c85b50956164a66dc0a719b3193c344826499af0ec41be4cd5893a10341c14cd380ba00ba668c0d9005d333e216838e98d3035c0488ccd0462029c3248663003232bc0d58c68999b089c11481ab05e218d43328126999732245f3823105e2029c5d88126999332a41bb4cc787360dd2662c045012d330e3718464998303345eb4cbf8a6e2f6465c4be187ae2f82256c04d179506c60d884ac997b0fcc031823101751d1635387449977007c11344c78966131c2c9415782ae19c265cc41506f1004e00981c8996f132c2814cb58e42154a658cbb31962048a659cbb3024e32c600a869a995f035c0934cad8082084c0424cab8af2327635382f298df149c628c3f1187f135c2b244d3809a0292256c4ad09a6126a616c0c704960fd405c4c1f809a029a60bc3cb044d303e1f98063185513661f98063017507ce26c81f2974308e45dd474782aa1c2c39ec00901491cee1d483908e73135c1c8473180c61aa2395c3f300c602d2394c05d06d230fa393c2f10e4b0fd463741ed80ae07b207cc5c901f11c8e1ee8c9c82d3166c0b447198b82303a385c093182d1bee2df8ba0899f16fc26744d18b7e1342266c5bf0999) (ReplayFast.packedGroup 6 0x19cc5c3848d012a1124022809f0146053c0a28b049147013c1ce8dc4812b224405f8b37170e00c45b683bf012a123409f88c90066041c45a826304e2228c0318b80916b2cdc246818118aa229e36b8e7a914700cc4628271170213ac27f8390913704fc5de4891889200c444883c517ce09542ba489197b611260188db91122112445a8b80912302fc7488b3688932d6401a803116da07fc6dc8b87009e0f741ce889100e613f4279863d09d6229c45086bf1146165c24a8ded0946107c37b845108921cbc17685d11c620b4444d4e9196b200d40188b6d03fe2e1c7488b81009e0e7403986410daa308a748cdb9006222d6741857484d336e45ac803500622db40ff8e91166e2e1c246827117020fcc0318391071e107c74986d90da21a2436588b507be11dc0a78149160a02ec118826902e213ac0a288c4916b0fcc031838f083e0e445c3848d00622db421983df08ee053c0a48b05017608c4134817102e613ac0a288b49d2739ec5c34271809e0e741384e919b722d6401a803116da07fc05f8b8708fe0f7c73d86d10daa1b2c3208e8b1702013c1ce80729d170fcc031872b071e3a1e0a4841f08ed0b0616082229b733a1c6dc427184e21c8a73fc1ff0c8536e65ac8397006a00c45b681ff170e0ffc36a864100e6013c1d48b80814704dc5de405b8a4e15aa018c05b01460e5c5c380311b722e041ce8a6f018a3a4a6dccb8700b60f7c7438571171a2e3c6b4c60907fa227e0318e7e80b7028c5c38ac300b629bc2b88e87073a2e041f183fd171e2e3402683970db21b443908bb5014a029c1188d39166e227c0aa8609160a39ac1e5850f1ad20e4244fc1490046009411383d1113e0554582489f828204c202dc05b15850ee602e808880b7028c1cb8b87006227d44fb80cb007e023404480250096016c08b8113171e2cdc24883e3027e0ff436986d10cc62ed41dc80a7160a08c417f82249113107c1ca487f878a08aa43dc6d30cc632bc387c2f11911069e38784668147028c44f8b870062069c0668147198a220443f8b59037e13c444441a7966e21ec61186d30cc63a2c0d3487b966e36e401f8a6f020e3a4443d8443091a221a051c89f170e00c474b80a3027e2cda64cc04d09a6191c64c40a3826e36e401f8a6f029203341ab82811cee08c4368813d176a2c14051815b158536e604b80cd1cee36e459b4e97826e04fc59b8357019a068422181a49d2b0f3c0174e93807e015c044489f970e3a4c59b889f1d23030456183e307f636e60608ac30daa19046dc415180a20544052489f9d262cdc7488b87113e12445c74e939d22033444f8e879d0e2e1a748cb87006211f42b883ff0daa190465d8ac31d223a4c0668b369d272b0c6dcc0cb1b7229ba748c47d07fe1b5432086d1176a2e341f08e9114de01347498dc5166d3a4e02680a704620d5c1404e9188fa0ffc3688bb5011a3a4408b8b369d233a440258d389d2300fc0444e43867218626dcc04d1b89320e00d8c82806300c45c34bdf8df2194405240318062087c53740318062069e65d8ac280eb040c23e81a6806309f40fa8075013a025c1df801b0062190c1cb839d1c862e0203ac075028e2cda321c3e3009a0fec138cdb900e501d65c381f504fa09c410f8a6f00ea2b0c1f18215171e2d64248803507fa013436a864118bd01d6748801b17be02dc0598b81077e0524083839d013a01d409b84870c853a4604d83bf016e012c0318b81073a1c8c747c6d50c823712746c14b02493a2e0a28b0502963a2606b8e669d0f122c5c74e85828e025a741c0631a25130e2908e628963130c25885929d030c2c0eb4555816a02dc0a482310aa939fe1f986d90da21c84365847908ea052420f80bb072a08c426585569cfb06540c2872a9cf711fc73cc3df07f939de1ef83fa9ceb010c1c04dcb87c22f8c60e8dca9ce70a3c19586709ce30794737c495099d39b61f083fc9cd70bec11446c98a22145c3644da589720f646824d1f80aa2ed435f8d1f014d32ee06082411976026c00d801f182f305c05b4cbb84820efc1e28cbb1b4939a61ec809c9ccf04ec0914cd7807e0f5c66b4e65806e0e7c1ba4e0180ae02f46c9cc771b2638026c8c6cb176a120c69c815300963642731c1af05f608aa1c5c04f071539861ba8e5f992a118a72ec4b90a7d326e1d28c9a9a57019c6954d4580ca351272dc3d706f939661a281349caf01fc176811c9ba701341f180710c82374a1c1c0470705046608c80709cab36fc1fe40f981f21122601c20518061742729c1af03b9394636b83f89c9f1b4c1fe4ca586d23292726c06307e60e3a670c3f119c1392e2e886f70e5d39261cf83f89c8f0f841fd438987d20e22722c15509a5390e27583909c830d1430c4e3f8b760b7407886969c7b00dc6648e3b873e00dc0384e3987c6029a71bc6d107f91d1e5d98bb507da1d1a71ac6670dad38ce36983fa889b17242e1844c9c6316e415240a3809a028a717c3e3015138b602a83e9015538ae0aa8ac09c5330741fd4e2787ba0fea712c3e3156d388e2e385c50ac1388601a8e1f809a01ca70ec3d10786027c00f822a9c3701941c84e19809a3742654cca91791304e6098bba9c2f34246914e1592e22eec5004e138a220f8434d4e1180ba045c707c03f0192021a706cdf10732382e3698e098d6a2f8a703c3df0d89))) (q (ReplayFast.packedGroup 6 0xd346cd817f081a040c2274a0b817a00fc1cb8a079dfe0efc04d4125992204922a8c045035e3342092c3f3072e018c1c7841f1d060d7c2a88a0717362d1450583eb18b22c4c049814f090604ec61f84770a2a145c37886f918a6198c3398465024a05f42078413064632aa70ec1071abe04e406b86608de71054232455187e60e5c031838f083e3a0c1af855116562de428883eb18b22be4049814f077a1bcc23b848916f5317e0e4800b18bd15461f9839700c60e4426a84cb071e3a0c2128423118e3c2462c855107d614441af8ae11c3a2c7a2a8c3eb0a220d7c7878d6b0e1a1b3478085510c122c5a787caef1e1b024c367866b1abd3c161f5851106be296451e8e1d9ad619de780870c802319dc00881c89bdf3c141354c5985f605146f78e1d18b2027a784cec716c93c1660d86868d471a8c3194221827e088261fc483187d3c06049869a99230e5c741839f1e0a3c045338a47090e0f8473c889f0c1229a2463c06306d201140d788c7005e324410c81d9097a164c06c852b1e193c061cf83971d063c045278a8307c2121c73c889f0c122a12780ce8300c60fcc1c7839109aa05c426584251e023c245228d6b0e2a3c2e36c8e7a9e1301140d78f09118d3c0628883e1090e39e436986d9113e306c39086091ad6154c1188a5d118f018c1b48045035e3c040174171883e0fcc0318a51084a108c1ef84871cf21b4c36c86d118361a243658f0b0a1e11dc23a8149029e02ec520823119223c3452d822f04ce0d340b8814505f615a44634f0d808a06bc64482190602076425e85929e17018c1b48f0714b601140d7802f1e023c265de8c909e0f127c11785369e0b0fcc1cb8efe9e07306c6b54f0189b20894096c33d025a059a77fc057017a00fc6c94247848e02e419b82869ab3074c6ac4efd890a29ea77dc5c70b92018c1ca4df3882a37cc5f14ef997c631fc679435987c20f7453c421d86b208741454ef787c20f745a04ef5873e0e645254ef38b8e0e52778c3e71bd93bbe60e8c229ddb357c51e4eeb87be1a6a774c5731cb93b9e0a781249dcb0e641fd4e278732389a0aec45702b939e62438e789dc700a40974ee1804200b40ea4edf877e0f2c2a24c3b87d630ea759ceb306ed3b461db8ed0979b00f45e643298c3e0ca266ec3af19b9353e09d8d4e99cb00ec6724d538276354a659c093196532c60498cb09be30f746f84e3d873e38f26b3c13b1acd3b762cb85d09aef00cc6bb4cb9807632e20b4c28d02d1026605f80989db703347424e0387d2380a6edc2d11bb53b6609e8cae994332841bb4e5b8a423222693c0471cb50e0e1eb83828a5314a46934e3185c638c20d8c52303613b5e60e83fa8c7b18c431e8072983b30741bb4ed5866a0962769c21b01193b4623f854d1cf61d063a084789d9f090c7354ecd85260a3c0934c099812158231bc3e306be02441498291009a0e7c01b83fb0c6e1b6a765c6570dce1192764c6d701453b1e20a8d9a9d8b0f5c5ed4beb874e2faa761ce0b1b750e2e1ee839d071535ae1178d6a9d8330741fb4d8b827e362a75fc2f7047e089275ec2f7045102ae11880aa9d77044c0454c0d80ae030c6064d7d9afa396a75cc39917a13ade09883c901693ad61cf8e651d671adc36a8e769d6338a45f14eaf8ad211e2756c3eb0d393aae0318d829d53013469c4c6186d6318262acc551135357e09c8d5e9d4f03043414c29891a0e7c01b8415020e04fc32dcc290c8a196c6c04ea5875e311a6a0c1391a813a8e01a8ea183fe09c274fcc5308c93a764648bba9d37347c31e4d4980de002c0e44c7d86ce0f4c63e8d4897ab149c2b88bd49d331b4c73d43e586c20f9434d4e978c821b543914e51809e37126c8c46507be2f4c7284cef87da36425efc043074e0df25e6cbcd06ed1d160a983ed09062f7a308ccef19e515a619685e105e61d1430845638ad20f2c2b145ff8486312a194c5db0bfe0ca22e7c59705b6173a0b6c0ff02d91abe03682088bff1abc2ff4e9386861862748c68f053d348e6df8d229d1b1b641fe4e7d86862eda0e8c2e10b6e0744152469780a2014c34b4d1f87d2347a62dc6b70d8d1d763ae802e8133056c0a08c5b0132008c1df80b483e307c412c4bdf97be11da725c6510df1025601f8096806300c404a8a6f1c962b0c6f4c2551bd1392e0188b87012a29bc1f18e4b0462149c11482f11caa39ac59b8b05014604ec36986631d190a8602082a1042e075272ac03f01923a12725cb8707c600c404a8a6f1bc22e045c78bbb09163952042c08709fe0212018c0310ae939161638c9105ee08926dcc1ff04c9338e72584a299b3018c0174bbd854208640ea48c98462312a462c4ad0472336245acbb511231b4473d487b99c63112224c3ed1c8902565c7803116da0254561804d08922e1c2ba83e307fa1b442938bb5014e08c45f3822716b236e438f81ff006a09c45c0444989162e1a134c64901cb198c67940a3891a0ff204ac0a3012a2c12051c145014502561348b370146025423e81371d2600cc08380d70da61b6c62980770cc619cc23380e5195e06042fb829d05e20d1c18c4269817e09a4022809b012a028c73e8b8102822c141348137078a2e1c43d87228147028c59b80bf198a09a2051c0951d261b6c339803116da11f409f810703020d345c74095912202fc59b8e930db6) (q (ReplayFast.packedGroup 6 0x3be45894e8b9e56003a680cf1b1db1299605f872b17263cc477c8be308de340477847278bae142a34ec00f06be3bac1cb839f07321c9c05f8e8b003600fc75b8a6114ca28dc39d8eab1bb2024c34e4e8b817e02646068a3714c22994049806307e63aac6ec83910d3b299c1ef82310996144434e47278e4e0e641cf8397017e3cac01f80451d6e0f7c79b8f1308fe3a2c3788c1b1e7229046b58a349e73314c7974f1394f228ec7898a569e6f0e7c05f8399147e29dc395814908fe37de7978df719e51c9e1cf8399072e02fc7928c0d013202fc607872714753cd661985388e4f11fc79786e3176633cc3938ed89e6700fc6064f1f8126144478f489d882a2272798cf3117c53ade00d801d017e056c0a08eb69e631ae45e98f2f882a04f42324f2d98b228da795c0bf1d093ca605f8c2b1e4f006c7424f25803630aa791c03f076a3032790c49f19c919de28886769e3f316c5e84efb89160ffa39dc3f30e751b2628a86c89deb149c43d412b8b861142007c00f02563bd477d8d8b16553bee77d8d8b168a3c7c5a2835f17c61acc6268b470a220fac7808c5915c105e60a781791abd3c7e5e68b1e9e3b25fc1bb4f1b8a1e1c3a78cc51107ce1a6a6dac51107ce1b125e6c03717a2127c11781ff0d7a2f343228db48e4f05243934d85806e041c5f18415027e361277dcd8b1499398e2938e629deb003c775c3df1d6137fe11885629b8b2f8c20a813f1bfe1ae26aac14f08f132f662c8aec99430f145f34a03878a089a4e6c75b04e126ee09d8d54936b2f8c4cdc6b70daa391a4c1c0931c2525fe24e87068eb707d4383c04518691c162878be68b9f173c38387328dff012c6e243b78dfe1c1437d41718e061cb42e8412b801e1d6c0958a0d13c20edc4e48bd102e21aea1dbc03f017a161c1628a0282571d6c007812b007e02f404d83bf1892052404b81451df2260a095c03f017a161c1628057136a3b0c1db89bb0a223284095899a876f26d47618587058a32f44bf83b707c232844e6497f86be0fec36986b517a2273462c8f0912fd32f601f80bd1407015c095c1af198a026c1df83c1189200bc09580d8936b16144da8cbd14053b0e1fa85c50b8e016e12a805a9bdf181c2b54cd199a20fda6eac3b5043631d2650c03d093e08bc6504c319862026a3adc00f017a0ed43ad83f50aea2292621cc4304c91d6e01f80bd00ae3bfc3ad8c2e842f085c10582c69a232f4435b86d51c4d32f61ee8ec2941f144478049c581ee0b1a4aac3b51d75252e77586d0825b1adc36a8ee481f702dc1e383cb005e08b405980fb025924c65e8803d093e08bc35b8dd51941231e0a48cbc824b1b4473c400f801e04942c288c712960e6c4ff48c7873e0e644a1458587e63bea092c00f072e049450689e118ea086c4e4849f02e21aec65c41718e2a35ac6f48a10824b17242e3839700ae0e4c2c2857b06de0e6450189d9017a31d410d84c9138a127c1178896801f0e5c00786bb0e2a04940b888c7141227744a3839b13fa3a0c1b48063141e30bc6b58045138d231e0b88125001e1af432286b317661aec4638f1507ca25544984c5f91720e6c5ca8d6b16bd24c633c8c5f073600dc59e893116bd317e5268c3f98b23bb24aacc4d12a9282e09d8037020e035c688495587ca0d7c34f8f19073629fc2888f0118b228f2463c171024a003c35e86450d661b2c35d86790e2a0e5c03183f3071e107c74188c712aa2d145cd83eb18b22c4c0a7848308ed25561cb8e8306be25545bc851107d63c04503cc5915f125561cb8e8306be25542888d6b07d63c0462c8aee92ab2d1c53f8b65006e24c60ff849f045e317a463c3f3072e018c1c884d5071e109421188c6917329646b58a7e82e304941cb80bd007e05c45048a0682e30e5c63a8125043600fc02b800f0d761c5450589dd185e271c1e38d6b18ee09545074125801e1adc36a88b9024a39e477a4125917204941cf800f0d6e1b5435d8715072e018c1f9838f07223a0c26a81711cf2293a0b8c1711cf2291a0b8c425084605c44638d6b1cf2291245cc1251415003e1b7800f05720aac15b85810b1e049450489dd135e24c44a3839b13fa0da40318c2f008a271c2648223023a07fc24f8107117124c6504839718ea086c76389c6824b0e5c1cf8399024a253c499892d127e3a0c1b4806312aa30bc0228e7912623c0c36941258b1e16041b78057024a280405e803f18ea30bc10d89c309921d7e24f875e824b015c1b4803f185d003e0928c3f1416003c1f24d49869a37bc6744bf5830219bc23543e597260e6c53e400f9e2a0dbc0078c5907ca0e6c7638bf487cb2cf453a8b0b16be00dc0ff849f045e041c6af86690cca19e43208d48801f313478c839b149a29fc28880450076120c1f28415197204fc0078465093a1b9c0d7865703ba0a740764f19967a29d45ca8511006e0d7c0838483082a04fc23286e30dce359432b800f01cd3c5e09d84649e2b298c1cd8b729e27024c6d341f3836607ca6d3c35f1b4d330e1a6848902f90f961f28483027e10546614f11844a02b40174f098126028c668ce130da132ae0518cb10da1324610c8c82987f0e641cf8125072e0d7c5058ef514ee29841ef84871cf21b4436d86cb0ce6316451d8093029e3c0423b84791c26143c20f860714f21ac41fa825517ce15ac53d8a5709ce) (ReplayFast.packedGroup 6 0x1ec12d859104461bfc15c800f134227d44df8937045e07fc08e8107116d164602286ff05320a5414d81dd03aa13cc27c8591005e0da478888268b23011414b8591125b026c450c3c51911164603d825b05320a5c2c846ff80f6096c44e86ff00ae1d7e15b82b505320a5c112822b0a4e096237fc89d05320a5c5eb8591844a02b4068453581a22f5a03dc07b1e6e14d46fd875f0dfe305c4af80cb0b1e16442c0858d1e7225a44b883b51ae225942648399093e2282494c3dd014522761b38047185d1bfe3af89711256257c49486ff072e0e7c4b28d27081a123409f8ecb0ebe24a41cf8965020e0e5c09f8d27081a24ac4af803501ce035c4ab814511391bfe49482990536308c36986d50d6a19045e8896506ce011c37f802e92570114780475f8b1e1604499892b019600fc4eb8c171a86012c02a8f1b185e28044e184c90ebe27aa495c92d113a05144968933176a0f8c14c82971256013405382310449227644e892b184230a44c3493387c624ca79dc14511393ce601f89d6937b0f8c0a5896109a526ce3688e6c925b052c1f18299052e089411880a9024b2ed4092489d856a0ae414b829b02d604ba29ac07b1e6e26cc4ad83e30a6a268444e892d13530e7c758489d934200fc4eb89a90732032c2c08591076a107444e453586ce011c61782b705320ae414b8d7100d20e8c693871d081a1274610822b137a04dc28785350e262f4c23f846a937b17ec4de49b3936637ee14c82971bf5305e1098c169e6f32ec03d4f3188fe39b2788cbf9126e0e744f54bf9873e2fe2747cec91ab535f61d78d269a9f092c1fa851b0ade1592669c4270897124c22549d785320a6c1b48cd2933b0f741ce804f1d1e36ea03dc49300f526060528961976a24ce36880a280f72674246807b0b021644499896113a2107420a88a892c3267414c829b06ce2f84023802f028a012c4c080d700ae25841f18d4e926701ec4ce82ab057224cc08e810710f901ee4ce82ab05320ae414b829b091a01ec0688933023a30a408389d10ef2011c788407b817a25841f1803f091a04fc798804b00f601744eb8e0d1afa2742799c0d71a9d3cc62c085911e3630bc4e8841d082a20c2655c13b19553cae003800d1c250e0638686e30a6e119424e840d070119863308cf285470a8c25e81d69e4b260c3684f01842a3c02764c3af1a3b10346934cf997a63b221bdc37b1a3a33e2378c14f0de2357a78cc3611e310dee1ea83af06f53c8609d88b89a7717ec69d4f1f8e1a34f278dc367008630ba37cc66b0df1124624883fc8f8b1f140e087cc8cab195469e499b93362f4260bc0411e011bc633186f108f12f161f58f0c84832ff418c40c5876a09040628057178a305a656c1c102d12de632c82131906075c656829d16f11cf60a5873d1ccd01d65f186b917a6196420a8ef901ae3cbc0a4807501cd224e0e088929bbf0f746ef4f158ae63c5228ec53f0c0614724b5c14f152525a64b4896b0b253c5624e8d189e27052c7334f05875a0e3a778c4f70a7d37f61f781551bf937fe2658dfe848b09147784f038b8e170c2854f01852a0a640ea4ef184920b1a142c57104860a1275bc20f050903de07b811c9d5b3ab45cb839b15013ab61cc839f14f53a2e14b82990459300e4fe839b128d1a4e16d8c02863b0c7434983169bd70fb434d450789ae360c1f88ce10a0e142c21184bd0bae31c46f54e8584860a0a6f5cc091a89355e4a58a289a531b4c6354d218d7219640774c8f891617ec73686551a75322e02e839298bf162c3024c25861608aa5eac4d50a512ee62458f3096f3040c07745078752141a5a9c49d186929960ae8134941b37ac1fd43b9875a0ee24a5c3f109ae2f5245cc5fb191d1b9611686e519151ce600e8d208e37120c233469d8d6e32e233bc489069a05fa332c5af099115461f9839700c61ce2250c3e11aad0f962428b4287b7252c1fd43298996154a0adc0411771003e0078099017e056c1cb869d06be3ccc1ed832916ee3c5457c8b7900c60fcc1c88dd90a22132c118867686530f6c007815b072e3ccc04c80bf0d3a0ca45898a3d162a0e6c2888b0b06d2018c1f9838f072237642128423099608c41f585510aa62bbc781871a86530f6c007815b072e3ccc05f869d06be0ca41f2839b1e56006c02284a107e60e443958dd90996052411886650a2219de0498eac8ccb3c845b243e5813202fc0a38cc507c912861af8b950d3e19dc62f447b808a3a121f2cf0514fd0ca61ed800f02b60e5c7998099017e1a740b78a09141a2e6c1f28a7d06d2018c1f9873b071e1cac6ec803709b6107c21284230292309411883eb059215445b180d7082a33cc09e8ce50cd219945d9866309421a2432b86e30de203b4234847b03860ca413346bb9a5203b21edc00f017e3c9474540999d6e02620adc69d001e02fc532815b07b63a2c00d80451d6e02d45778af907ea2f4424f822f162a1aec38a8d3c87b7003c05f815b0e56299434e835f1d16006c01f8045016a0f6c1fa8b531df23cc45f1846f0d761acc38a86bf1e0222e42888ded1729056e532800f017e1a740ad8ef115f23cac00d804515de2f4435d87151ad630ac58a4ef182923be25a9c35f16a62de41f58f1e94cb003c05f869d1d16006c01f8eb714fa2c4c7788149016a0fd45328b9a9de31a740078e8b1d6e)))) (q (q (ReplayFast.packedGroup 6 0xf8c0a5898093cb08bc6dc49b3807e02f404d487d82a6363a3a1c3e30d661adc5da86bf0daa36641c4846f07f1196e1218c868bdb17b430945e183d609622a6c5b903b90cc61fa8bce80eb04f403a41cd8a4208a20e3c03500dd00160e68005038d07b66cc8dbf1bbd046605e81ec821f384c4d940fd8d4203f2059c3311bea2dc41d8811906622dec23f8df516e2305c57f80d70bc204dc06489e513ce349c20684650dc62ecc679870b02922af402b80b304a209340878e0e86632dec1ef8c5915fe2dec198865b15790cc65bd833115fe04f42a68a690e862dd41ce8119017e220a3a1c47f0a9a0464726841f0d2e052405f872a8d2f33cc37c84768cb729a4308c04d07c605543084331828e04620bdc0bf12ad0466598869714d2041c019817b16f60cc46fa8b7117c204dc24681191a4e1034249865b10fa0e742168ce116e91a5e0bd8b7b066237d45b88be1026e2cc41d98de11a4e2dd420683dd091a356c5e986d707f9004e00980e68bbf1954736417b82f62cc2198cb31066205ee5bd8b7d1bea2dc41d78d27081a04fc0bd454d9bea0ebc5b8433196f62cc46fa8b71066204641d88a68823312346fa8b710066041c1d18b75009e0462198cb7b1662123409f83311bea2dc405e8a690066041c693840d0cb60e747418b7486632cc46fa8b71157a034466b83b1081a04fc198854d1d622dd22a6c3f11ab633bc371433196f6335c2068b7d1c221b8c6ad417b891a3204736410982960f8c06b8139090e357c3a38f0d0de2385c333866d0bbe0cc42a6864d02f6378c69c81090d2e1d0a6facb7b1bea2cc411086e31766357c7a14e11976a0f7c05e8ecb157937d623f8eb51e8a37d41cc8e1116e937d675a841500763d1c6fa4eb5882a29a475a8b7a9e8f032401f8137012d3d167a28397082a00ec6fa847f16f53d1609e8f4398b22bfa09ac029026938261e28e089e83115c22a8ca29e7f05246794bed83c609745f64f3d86562fc267ac3010dc923760ff88dc811301741d3804319ea022421684e5191518f61b0804f073a18f2092c1251a71327e05e8c9e978f00d40ff8bc69e6f010c1d3805d011535460a78d5091f7188c47d41ed929e07b20f9c24f03e538760198e1c982f032460b41b9828e06e207ec32d01f90a8e10c82a28e77018c39d4ecf8a4e3b3a4d7c07b135d282606d8a0898d304f4634455587d61552666c0931999227e1f5889e9b0300cc6c04f1d8bda0f4a64cc15319313c6e0838c1e9e23013469c86491e03314c1104ed381ae04f470b4ecb82a635b476880a89d6f123402681531a72315662a864c84d311240aa82689d6301546bd4e4987ba25845d04cf187c601346788e489ceb08c46374d6d87da02445da869b001a34e26a8cd5f090e04e40838d50999f14446b642578762095a61bc3a700ba086c25f8c3717d639d41df8cce9d37032408b83b51da53a361d98c469ccb0c5c05e8bdc93eb1b4c4fa86d09c7700d40ff8072896f011c25b4e218182003a70ac1ff1c4138360fa86b51e3930f63548571187a006c6288e098a4a3372702c39f1be70f8c75846839ba2091e1188be680bf1a0c02f824b0ae2091c75b4cff806e190435b8cff1c3d1c5638a8e8c9b3b1aa400d84b682330f741ce81188e4f14446ce8d3c8d9315846048c9288270e6c74d440f86c200dc1cd837506ee2f2420784130d921b3a122cd1309ae3144032826f0e4e0912259c4b30229371e20c837c9b1f0fbc6c74075807601d26a1c305045518562ae83430c2933de012801f0111336619d822a91f7186c31088fa98cf1b0c39a431d855a0d5419d831c983f04fc2604a1d82aa33cc5d88d98914f11fc2328bd3114d280606b8d6693eb198c5da873c8cfb051463145e181922f82103c29f0cfa081a1dbc5bf092a0eda204c43d1c090bce12a8c2c81fb178417940d9881203f406c49e380f627c2360c6c10715272e30283189387018c1f98390932b051c698489787c6307a449c893112d075e10a84b903ad25a61d4896892e333dc5e4496989ae142a4abc1471cd1253e14c829b06d2336206dcdfb12d227d406d894f062e25c479c8a01073226544f189571c2a3824324499581b6253c047807a862f031400740db943a278c06d8cbb12e106e614b8295062d036e4b489f507c6036c35b86d51386392206dc04d07c628744f1807b1256272c4b489f5006e0e7c732837701b602940a481b902aa26520dcc2970536050409740db809a024401b839f06be192c3208e3b1c3e06e406d8634943b25a44fa8037073e0a6414a825b001e25c41f1804d12ae029c324864b0d6a19041bb8e1f093a07d40ff8c67139525a650e807b12d2253c622c0c907ae051c64f4969943a25a461189e312ae0f8c0508047056e0ae4035804d014e1924629889d07ae01a41d1837d081a371c618c137013d255e118823912ad308e5eb80cd00f5305e1eb8141193d28764b480471a1e02841b382b705320ae414d802f096e01a24b4ca1d12d112de1ea84b6943b01ec50dc0bf13d7051c5f049c3891628724c3c3af06fd12de25b83a506fd25a66fd8970862f0d5c18b496584b23a2a4afc299052e32d24abc299052e311450d4591891a37ca03dc59100f6096c3af803f00ae02f46184933873224c245bc3dd1c19164603d825b0b221d7a37fc39f126116466fd82ab056e) (q (ReplayFast.packedGroup 6 0x1b6436886890e422ed41338e391b1e0c9c02886710e122b9c3048c3b0aae145426748dd800a2b8c0468adb077207fc45d8a3287732b840468adb07722a2411c82650d121b6446e43b9877228cc57fc00511762b8a46ec8d31cd922ee1ec89b28e1b013470f864717950ee601a8ae1077209c456f43b995c2023456d8035000a2b8c1ec84b715ba0e7c72386d30db21ad4344837704ca1274118852102be07342a2801f061a309a002c08d15b625e44ba8005072e0ee451981ff0e1a2b741b3804707ae1c7424e8ae1073a2b7c66e88bb15ca11fc2ef48bb8a56023456d8e831a261c7c1f88c4f1512012c2f983e31c1e336a38bcce90bf612046e187128e1b0ee45198005073e2b821dcc005072e2b841dc8ae51bc22b7c1cc8add0d17349c2068e7b08fe1b4c74f8537826e30821dccae1000a0e5c0468adb077202f45448d591ad634f46d58adc8773023456d8ae1007e00142968bd715ba0e646b5800f15be1c5c54483b90d1608e467643899ab234f2002c08d15b6001456e893115c100160468adb11762b7c0028a33006a07fc1388ae0800b2b8438683d718da127445d8adf011a2b6c4b9897707ba2f5c05e83fb15121b4c36c86d100aa306c33a8689176a1afc6e885371b320e2470182350466144c07a84cd0e1219c40fe8005059609aa386c3d718da12741d988bb15be0d8446e8a8918ea2b842798d3d104a384c38648dd91762b7c02a808d15b608e46e88ae091770e9438e849d117628cc6f08ae115fe2b9245dc3a50e3a023456d803503fe22ec57288dd118a2a2246ec08d15b6270c27284e111b922ee24e83a51d062a2470f863f183622ea4afce7b15c122ee6748ae6811b2b844af8add06be22ec519821f011a2b640628a89012235bc065803f15c60ee456f8eb90d660a147098ae492bf22ec6b88a32811b22ec51980cb1d8a2b746db8137042601041da8c8300fb33dc046849d03aa040c14e807c9177257c56e8ea512be2b741eb8ae112f225d445d839d15be323c5728c3d07e2135c2018ca50ae209246498560991f22ec4af8add15c20e7456f84b715c60e5c38e849d191e2b9a45dcd7711762b8c570895f15ba308409b8e470da6314c5988ae69177257c45d4d7795b22b8465d8a8907c6013401a825b12e625dc6bac6431ba20fec6e981f904021b445da80a5197f0cbc078823a92bf257c65d8a8880bf0fd402f495f95c20e7c0268dd115c2257c571825b12e625dc65f849d093e2b6410a8706997f0f8c026839f006e0ddc71e86b30d7a1adc5da86450daa029470f8e47065e03c40f182d90475257e5708cbb1512013465f8e390462057c4af8d53803e309a65fcae107b20e7c01b86490d6a3c541bb495f8a420f640e6857312bd271629083d917ba318c72d8be904ee257e18685429257391c57248d389162b9a466c72315c122ee6868adc8d1b02446f5429f851a0c9c346829e8b430d044e2429f8b420a7a44ec0f3021922362d682e5054921fe2f68c070a85163e081808c8b03087c1dc416382c6227214dc0d71aa50a6628883ef0d9d058e65f81b9135e14b4034895f0b1e160415a829905720a5c14a892b0992271c24f829b131e21fc65d822512da058c0a5888d11a609bc0de88cc90ff21fc4d7894705560ae408e810711750a6e14b829b1e760514710813307860272495c92b12bd32fe03d81b98372257a43fc87f12bd308e1cc8eea94133ce44fe489d9bf62822034c95f184632ec65f889d07ae0adc15c8d8d00d132fe0238f39129e06e44a3896d135e3cec4c789dd9aea32fc6bb495f9bf6277403d895f1397051c61040b5831a02d24afc9cb13a109d613a895e9397003c3af42759bf616342c08299052e0a5411282751395395e1f980631c9a13a41ca4e1789c213c44e1487f819600fc14c829710fe026a708c4851cd9383e118822c9beb186c40c4de384720fbc66d4db9873e190a6acc70d176a3cac5e5495f92be37ec2ba495f8ae2257c3af46a9868a03fc5d6858b084d100e354801b074a33841e2852506fa0dfc2018ca29a730cbc078863a9a43013471e4d1d8916123c59a420b8a5633720e9c36b06ce10720e7c1d3039e16dc14a8d591d2a082c677c5f518c130d62b984c8980b0cd4139835a91430cd413a835a85db0b6c2e8407980f20c3c18182e317fa074c450809e80fb00ec65c84151a4101e603e8e31061e01e466241ad808206b20f7c13f180901f6171807d00f20474187809480fb01e40ce82ec80f30b8c0cc811d00f201f472b830f013e0f141e08303186a08a411582a5005215ec0f742ed861e0c441764c838426056a15dc2bb06b5082e1e6802e83df0cd40f741ad841606b2633c03f184d116e0aa8df682b7320c0ad42ed85da116a5f6c3c1079e1512496c19d06b50bd619582f484bb0b6c5f640fb84ba03ea455c0290459222e241847f1655221e63383a0910b0f6429e4693808a24b2176c137110a0bb20d6c1ad03b103ee0f1869280c306cc03080fa910b118422f88a888b70bb4443845b11090bb644588ab08ba22c2160c2ed1cae01fc1604cbf872e347264cc9831e3d305e08b805d0756383a5e7c153090631547544b7d8a2232fa5bdc05502492dd609f8d5a96e304fc6bd4b318bf6317257fc6551c8d04261f1835f0de218240844abd809a1d12534c3ed1931279e00f81de9303) (ReplayFast.packedGroup 6 0x103c15e80b3006e190c0abc1fb040600dc469837700aa0f8c39186370d82374436885bf0df608d45da870902ae134a085c24706ba07dc1b4810b16c200dc1dcc8d306ee12743ad8642848f07dc15e80b306ba00f412383b90215091e15e80b3047607dc1ae8931007a03241238e7f1509091e123835d007a08ec06481f7081e0af40598a87077307fc6dc424786ba00f41e783c1078e15b468f86b3077107de20782bd01660d7411d83cf078e0da45cb8b9f01922a0401b824716ce368c0ff8b9d0ada07da123c35d04760324540803706d22e5c1e782470c92192c35a864106ee387c24e875a848f091c5dd440f81220af4059835d06d20fbc68a84ad0c92192c5da86510d6a19043688e47142e2e5c509840e99f700b40108cfa9a2b0fbc15e80b306ba08ec0858ba1176a1b4477280c91501081669c867b04091af6070877a8c8b038420e878a86bb0d9c11d80c914e600cc1b48367170a08ec05f8ac700aa19145c583dd079e0f041ae8c63028231a45844645857a02cc1b48367170a2e2c11d8b5d017e03245638a7300aa0e7474b8e3a857b033411dc3c10042026a085c3c106d2345453d4071809e0e6c01b8be30d661af45da86bf0c8a2eec6cc8e0300e601c419780f103ca042c11d42b185620af2699c05d1e0904d629082fb026a08aa691c02d0455346e01b839f1d65341e5d08dbf1c8d33fe4ba86d299ef12047304ced882a398266dc4151cbe32e2455cdf9197104ce455813299a3349c38e840d093a3cd42344cc9874a3382653cc53091617ec2314ca585ce09ec5ff42a1835e0a823f2c7e70c521f92647c0f1064e18ea136c33504da0d6a641c3e119a13206240847f162d31fe16e8edc98cf03843c54c5d81c6037c3b84c3d8efe30ee06e8790840f16940e08206978706645e14c37807a2832616c3e313ea0ff260ac32503c60b4c6a641f383e625525dfc48108b504ae2e4812a8e2b122c38a8ce895ff348c73d4ae3922a245c31488f6923f15b46e7469b976a144434d800d179524762e485c7071923f648e891f0c5223f24aecd43013d07360e68aa092b70f3c1e08ae10a8507364ad8ae306ce2a740e68a99007a0ddc35b86d506d2389c54f495b86ce2a740e68a9912ba256c24e849f154612f65708bec839b12f457f83c1005a008404d81cd03b12bfe0168021194d2b9e1e7802d15cb0c2411544bd86da0dac4ae895b097a133c2c9454d883a12f42a64ae386ce2a741b48a9f07322a82570c6010c06318256fc5fb1a652b761ec85210a8a34c41868e5a8e1b07fc01a870c95b70f741ce8dba95b305146104a8983ce153c39f416b866e05aa519c1e304c208124e6c6090aae132c23a841f191525e620a835f08ca1b8c373869b0d6e143c4bbcd07197125d662986c51b92119a096c12d17c525ce23f8d9092bf087c142456788f208c43038566925701741d6808a91bb08bc0ff88c491a70f8c1cf8e28919b14841ec83d2912b177417a4379897e0ebc5df41fd99020ff20e6c21b01a106ee0dd80ec81d7089c11481b505fa0452046ced918fe32e2002c1cd112a2b740028ae319fa14841ec8c6715b204dc01e8415011a0de424e854512be17dc3698ae718a63172046c6b70daa257a002c89515ba073401f8005011a2b6c1178ad9043607f460a870715be0a7424e83ad00ba1ca420a8cb90076022c06986b9020619640754895839a00140468adb1d1a343c56c822f15c50736002808d15b6225456c822f15c607346d78adc839b023456d8005112a2b641178ae307b214845198ae1073e23340af81cd003e309c5f1830d0d6e150c36a856d125523361188005112a2b64519839f119a2a2412a89b515c923361cf804d19fe192c71c48959466023426e8895078a0f5c5f38ae115ba08c41cf800f1c322a2244ac4cf008a28cc4bc8975112a143c2938ae5119a337456e48cd811a2b6c26e835f001e2a2404883ef1a3612b244ac08d09ba318c5ed8045035e322418481dd097e2b743a1c00f01a113762908e5b07b234c425c830d0a8912ce38e84b31a4d133e29582fd1911104e01b8cc91c3d0bce156825880cf019c26e839084cf08c40af4005800a2b641338ea515b9099e04682f31512003c0028ad904ce2b7c2098a33006e12e44e68ae085e7001456c826715be0bcc5da86d1082628cc13388cd15bd104e0028ad904ce2b7c0fece8d15ba2b8473283dd151207f4179c08d15b62eec5d0823118962b92133c267000a2b641798a8919fa0c5c61b8adc85e72b84133800515b20bcc67e8ae285e7099c0028ad91bc22b940468adb043635644bf8d3c84cf099c1d48a33011a2b840028ad9188e2b74007839f01a22252133cae1011a28cc0028ad909722f7425b80d115ba0e7c1d4800515b223944e184eb0e0d00160028ae083ef104c70f4005800a2b8c0fb8ae5011a2b6c1338adf185a36746f0823115ba28cc1cf82f31512013470a86471c710bce0fb8ae5000a0bcc5714267800a2b8c1ec81f715ca099c6e08adc84cf023456d803d04ce2a2457f8ea11465099e1cc803d000a2b8c1ec81f715ca099c1dcc377093a3412133c3990e8507de0028ae3011a2b6c1dc81ff1466343c56e88dd15120fbc11c81f715be01545708e3903fb36fc77241f795c20e1446e8a89011a2b6c1dc81f703fa023456d823907de25cc4bb88d307fa))) (q (q (ReplayFast.packedGroup 6 0x268425e4349869a0d9c4d086990fae347c27784bc82430a9c13187bf0a5a01fc09086990fae347c27d84e709de0d24251c4a310f2189442b44a38c56187c42c43498946062c1a444a38ed6187c3b6434986920d3416981f506ce008401384a30ed621e441588690f4e066c2de81e50f02022c03680f1126a1972251c34905a607d41b38021004e187c3b6882d10d6218c3d4819b0b7e07942ce84950f06022c251806d01e21bdc49a863282430a9c3df834703ea01fc1e783cd07820db41b3802106d6009c0158acf0a7a234c4378767096a13d43158bf3104e214c40081950316066c3c781310f461df4045812100da28e2567c7bf054e15b4588807f04c20d1c543ce930fb1219e56788750c5a215a3dfc8670f7d1f5e31187d690cf0f3c0168c248f7f0a9c0fa86fb00fe0d9c38787bf10ce24dc57089d1069a268249bc9d5069a2692433c1f5101d1efe1b387bf15c2275449d81ff1381203e010802717f51efe4e8893703fe26fa387c02d004212e40ed42a7950e0a9c2e186fd9bf62b82153ca87156639f437e82a7150e2acc296807f06da0da438782750ada2e9c40787bf10ce13fc4148ae106ce0da42e489ef070e2112407c2d70c46218c4358597092a338a387c3cf0782150237ec2a7150e01fc29d870f096a0f3c1b6802d06d610ce5f9822a854f2a1c5598b2500fe0f3c1e0836b0f5e2d8415385c506a617942a08dfb18210a9e40a852d1032204c310853b09fe13ac405880d100a203c2cb849509461bf437b87030e5e165c2e882a705ba39bc3b9838708662022543cca5150d347e43b861f10e92a1e5598b2500fe1ebc54387bd0ada3a4a68ac07f102e205430d8e4110312c965928c2d194b0f3c1e0854309e62fb2616c3cf005a2f26183822a96c30f3c1e084fd09ee1502592c367005a008459287bd04ea14ec3d587b903b20c443d681c3169f27045704b2580fe1f043de856d164a1efc30d8e430f852c963de8b11879e0f04277854496131ef41738812959f18a4315885495670f3c0168226950f1f0430f87c2943317142f28c608ad70f3c1e38ca505ce22842b54a17994a064c18f47e5905220ac30d882c8fb31f943ec4a05940a1f02509c4f703a927ee4fd8868940b1ebc31487be93f7219c314880e93f3201441486291055278e439886d0c46204a37dc57300fe0f3c1b383c70df6171471189f90c1221ca469c86f10da18a4409475b8eb6214a37dc573079e0f0437d85428eb721bc313886c8df70d9c12d81b90df51c3e439862310d906e60dc89e28df7099c2b983c106d617ac6088d188d3321cc30f886e8d0701b43be45cf80da1e022c8c2e704d907de0168021004e00ac3ae410b8d32133203fc36900fe2e5c0fb85910476388456a805507d2042c5a483c10042027c0a28f33162d16461e08021013e01fc50a8a1902162d240fb8145097a2c5c24e8cb919ca1ae40a5865915aa282c4d98a80881f0c34115435d95ca0752123cd61100d07de03f8367171501fe03f80b3048e07dc1e0836700420da411d80cb013e04dc0a2835d1d5a16421aeca73158e26f45844267879e348a123c3c10042030404d41f780fe02cc08581f719762a9a0fbc10b06d22d0c02a8247079e00b411381cd8462374203fc10b06ce0da412d81f700fe2d0c59d824704ce15d40078b4d039a01544988dd111922c92133c10b06ce01fc59d836916860f740168ee50da22ed41338aa706ba22ec529435d82160da403f8b4307ba0d9c59d8ee50daa19041238037009e2f240398b2503ea33ea133c05504ce38e203fc07f081e0da41b38b8507ba00846d48c27028a0d7424680a316121b546168641158e02f47288a72881f0da41b3807f170a0f740fb825b004e15d420783fb0da6198c31b8145161212346168cf3158e05245d5440f80fe18dc1aec36706d22e141ce8a73072e27ec085807b078e051477f8b09091a30b4563407f86d2096c341800f00fe2b3c5cc83c1081e0d744988c6316c101fe0fb868304b615d42a48399079e0f04016802100fe25742e7407f8782008404d868304b60e64007810b01a21bec3ad87b1043601fc3ba817302ee07b43878ad68eb70e6413187c88e1f24c455946fb84b61a0c007810b076a03422e7c80509e213fc27484fb101a1ebc40788150b9e1bea341c10b00f600841b48da9184e04dc34184bd093a1c3c1ae8acf0b2202f4756470f87ba0e6401d8ed68d0722dc50241f7821601ec1b383690d0607dc4ad8a05116e27ea0fbc10b0e1e2a9c1b38b3b06d22d0c1ee86830ece3b9405e86d514a619045e481f716491c3e085836716760da45a183dd048e0f3c1e38ee50da22ed468f8ba1169d1a0e341882704b6042c1e7802d0ece1c3c00780d101021ef431b87d304c6350c409470f8d060d9c1b48b85171e0f741fd86d30cc618dc1e78367028a1f4c584822f1db21c3c5ae468386ce0da41238767081e2e141ce8a73017a2b1c31b81451612192e2468c2c8c6f0f04010809e881f091c12d83c100420da41cc800f159e027c1aec3e3028a2c4415ec9f50145091e085836706d22d0c1cc8b3a83ef0f3c1e084b90a81042e11d80bf06d20d740fb810b159e0af40598ad5019228c401b83dd04e23b5c0fa81ff093a1c1c55941f781923ab2085c10b00aa091c11d80c903ee0f3c207868314b9103e085835d03ee) (ReplayFast.packedGroup 6 0x2d456789a0855301fc1a3836d06d613dc2d484e3088a13bc34c88370f7a1df4432843117e60b4c2df81e51086200420080f3051e0c8c15486e108420e1c32e41bf8c5201fc05a81bf0a6610e435584a50d32110427786a8894b02d41e783c70862185c7208b250bb2111422084a509c613bc2b244a58a92129441387b11036208440e87f90ab2167c200828f076f0edc41144a5959e156435783710fc21ee442d877b108212943ff46af8fba1ecc41a8777105e1fec252c2610b7e01b407984a48d57110427e8ae5104d1aa6416886306e220f2299c07f0c560da425187c70fbe1aa441f84fd00fe1f1c3db82d303c6098427384ef09f62134425881f16220e1c21f8e6f0ef21c2434086ae837f18a403f862b037e1f1c3ef879f09fa1edc130807f0f8e128c1b6836b09ce13ec426881f0b7e2c4421f85ab0ef22fcc078806d0ffa12961478c14837f18a435584fd0c5210e435587cd09de110405a84e7037e20cc3f087a110421ee442d843104be0b4c0f1884101ea10041c38421088a1b7c3bd867f0d5d06fe2ce8533037e0dc425241bf8f621f6c0df8822894b1f743d98835037f097c16981e3037e125425246ab8c5201fc1b6836b0d321f8c3d1843908620c9441b88430b822d3c42e84f70b521ef42228bf305a6078c130877d100205cc1478c8f0d552d3e05a83711343110441347cd8c5211043e480b509de10e43e683710f951e6e3d083710f3518a603f862913412a1e2f886151565137e0f085590aba27ec0f387d883c3078403f836d06d2137c4fd81e7150d2c961a28bac962302d403f87c7106213bc573c37110952b9605a84f709fa2b3e42e8371106d1ebe1e081370f5d284e1b3836b0b7210724e8cc5d0fd603743bb49c18946206440b861d101521de207881290db28643e9c2b5176d038e071883a8f8f21bc31588528f5f318c44644a7894e325a3b9c43b0ee51af668f86290c4621e205ac0b5026e18da0eec02d0042284c0ee468390a618b443644a7894e21643118854894f18b43128876881f21cc312885286bb0384222877c86371af441940b586360d741e78683016a103c40b40b586ce01fc05a84a70fa61a0c4e085a5101a27443d781bf0f8d274627e881293830d9c03f80b50bee1a0c4e044a780fe02d41b385f70d06129c4e0c9d111a5129e2538937805a008427784fd03b1129e341881286bb0c6c1ae84a68fa717ec5ac435d816a0d744e08acf09fa16943e9885d15ce14cc49b87f0959f02d42d28367159e1ef43e9885d0a6606fc5ac4acf816a01fc1b389d18bf600c21aec3cf005a00841ae83cf005a00844e084f715ca07724e0c07f0c5217dc4d0c683079e00b446989a11a3d129e1e784a70636103e016840e894f129c03f88750c4621e434188d3079e00b44d0c9a1044d26fe1b68367037a06fc3fa88610b6e13224d0c3cf005a18542f8822a92bb120442b45a586da0d9c2d2470181c21e02253c95d005a0084253869103b213f4437469189de21ba253c31b016a0db41b38ae7094e16962d484c8894f257443087d5079e00b43fa85a5174a070c348870110de089c2ad8869092a129a4aec0b5079e00b42d386050bd608aa49bc36700622d640e187d28c8b0db41b384c909ee3b8218dc683016a01fc3c489370f220c6c31586250f261e542d38ddc86370c6c3c389370f22170c14a85ad18c2133c446431b8f1a24dc3c8836706d625743b7831b0f26169c322431b853a24dc3c886830f1201fc1b6836b0bee187c3ca831b17e616ac633495d926e11143c849378d061e2405a807f0c5218b431187930f1a1e546ee85b10b661e2c3c380e10ede124c3c6819b0e9d24d643688730c3621ba407c62110d91efe2d581d28df7070c0b44683879e0f04016802112b90a9e6028226824301fc1e7802d044e08ac602855d060e0bac3eb40b582421bec1b5868304ea15b415380b515660cd412c82670586203c5f640b5854e1efc341827502421bec03f836d06d6099c1998bed096a2fcc3eb80b506b60acc407c2fd18211f5e3eb880f10b2186c42b480f8c42189c43c47d790ea21dc30e8854816b009c1e3819f01691f16181822a854f1a0c13a8121054e07d41b3853b19f60c441a48b4e8f7f1a0c13a85c315c22c44341c3cf07821a0c2a146f78fe21df406e878e8d070a9c0fa8cfb02420c4415383670fa61fc40de89bf169d18ce2d8841c897b1df4070883682430484153807f0f8e204c13a81f5079e0d9c0168cfb045618cc40684bd037e2702319c36d06d613bc29d84b5102a205c5f98df48b9f234c1a1c3430aba18622adc36d06d2156c5d343498f8a06f40df87ee82430a9c0fa86fb00fe0d1c3df81210692173c32e836716d60d9c1b48b69073a18ca32ec65d11a613d4413465d89e213bc4fc4633901e297a2e7c7bf17d90d263df8bed00fe0d9c37d812113aa0da45b489d10f7e0a9c1a381f506d630441a484f109de2dac4fc839d14be0bf431943498df60d9c09087bf068e0a9c0fa807f0042009c46984f50692022c52f8683104d14f62e7882a869301fc3df834711a60d9c2228d1d10a504863df8347054e07d437d807f06da0d9c010836b004e0d341318121126e0d2429e84b9096a2c6c5f981ff149218cc469886f09ea18ac045844510a518ce25a84b90042009c278808b06320b8c152453d86ce)) (q (ReplayFast.packedGroup 6 0xbac08080df11422aca080c171020201fc0b880df031a20520c8c1550009063631384931015037e0b8819101be040640984ef101a02d43df880706e213ec40240df8322076c0cf810101be16345d4410180f21db206fc355032e00ac21c8021033a067c0c682eb0b8600b4013843102020b1c06f888d041a17343b340df840e1dc43c380df0fd5081e4e8878b01c21dba0fbc46f1091076e0ed8079079e00b41158305150e1e5422f885883b70f3c016822b060a0f3c01687c500f221cc30b831e832301fc103827b05520644313807903b607da154c27f033e1d6a13dc20700fe05c4469827b0ae2345213dc171032201fc313880b04f601e40b886171031081e03c8171040e206430b807f0322189c0b8820710160aa40c58758855305c4103807f0322189c405827b84f606543ac427b82e21e643fb85dd00fe189c405878905ea1a9423088070ee60cac147807902e2206403f88d309be38fa103c07f0322189c03c802d0042009c01581bd03b61f5c3ad875d067206245e1879f0ef22a1c3fe828f065622543528e3f1c86375c2ae884d03ce1f7a0edc07f0c4e06f40c6819f033a1d9c3a8876d0e92076c543875683b70ce43b3828f0bba0cac17a86a51c7e390c6eb855d0ec2079c3aa41bd837a065c0cf874e837b00b4010802700561e340c9875c832305c41e7802d102a1f140b888150fe6081c0c881bd0efd064642a8171102a064422f8790837f17c430a8226837b1da40c98c3a80f305c403f8607037e1f5c49a80790c3620540de81db040f067c3b441db80fe186c0ed826706661fcc1ad830505d230f20dec1bf02e201fc03c861b102a181c49a87d7079e00b416f81bd11420c0c11641db84fe1da20dec07f0c3606340cb87a50f2211cc4228461085220e203cc07f037e181c3eb8171102e076c41d807908861e040de8197039f037c3c941bd80fe06fc30384930fad01e60ed883b02e2205c0de82df00fe06fc303893504ea1f5c05a836d06ce009c01587e506e221842db8207061e09b403c892d058a30d418181ce84db1e4c41d80df0f01076e0df8171102e01fc303893503b609fc3b541db8c0e01fc0df893504ea05c440b81bd0b72081c3eb82df03b60d6a103c3cf079a0afc1998cee83b7067c3b541bd837e21d40b8881700fe181c49a87d70fea0b440de82e704f613ac43484f310c23b74396870315121f9c19a826d125a065c3c080dd0f2506f63e081bf0fea06f43e08861038221d42cd82d11dba3a4439741bd837a20ec0df88750fea166c168828d00fe181c49a87d709c213c443487e503ca16f421d84290ba21e04423872d01e60e1c381863b0c1613420dec1bf10ea1fd42cd82d102e2205c03f8607126a1f5c05a81db10d217443968703040e1f040f282a909e21f940de839b0a7a1dac26882e9033a30142a787e6855314242218700840f01fc0df8607126a02d427984ff10c20dc43f241db837e01fc3038935016a13840ed41e1833e0d6a0edc86106e213a441541bd837e21d42cd82ed0e6619fc1688de7037a1f520dfc607037e076c14a820683b701fc0ed81e1087220dc1ae87f083c321bc30e885283b713ec27781e110c202d441583711076076c215885708da211a0f0c4ef04ea06fc303807f0c3a07844258207088a13bc3f784390635078627d807f0c3a16f4010802706d2078410481db106210fc215877909fa20fc27387b7011603cc426806d05b20e1c0f28e71127a1c24306867083b709d40df8607040e111421c87eb03b6070415441db887210c441784ef03b60aa627e87b283b71ddc0168021004e0da40fa806d03b6022c52b838709ce20d2104c81f0872206a0f0c07f0c3a09d40df8607016a0dc440f84e709fa208c3d882070fd20784218881c83c3070416680b506e216742ed84010c720782103c5c3079e0f342d68c61060617d20f0c4950b7a15e4146828f0fd20c0c3fc41bf8c0e05c405a807f138210e4409880709de11044068371100905c605a807f068e05c4303861f13821af434c8441087213bc0bbc82b10760dc44304171837e21e403f8177068e21d416b820710c2165c0f08171041107860df887900fe05dc433834710ea0b5c103886103c227e421788470b2e16ec720833f0f4e200c193828f01ea1a5403f88d305a613fc50241e190ea02d403f837110763b7439687370e06082472087a7067e200c0f08429108d07862dd80f503c239ca104c8d30a9215742ac87d913f6079c39f4207840e01fc1a38177037e173c43c420780fe0d1c0bb81bf10f2234c43a82070552281416989f9016a1f643ea826105ae0da4172820914660e7c1cd81b7137e15cc5b942e585ae19ec34086a10e6e17441b6836b0aee16545d78bf310050b4e46981e503c627ec2ad87d8855301fc27988d2840f05dc03f834709e2234a0bbc1bf0d2206fc05a807f10c205dc10387c682ef06fc43080b502ee215c103c44110560dc421c883a82ef06fc43c84e710d2218405a836d06d613f427d87c110560dc441d843f0b561e045f98177100607942df8323051e10fc3c082d500da10ac42380f3178222720dfc07f06da0da43158629037e0aa425187c70abe1854277884d0afa212c27e87b705a6079427d881f162210fc3bc806d040e1fb4172893705490aa60df8629016a10e4154842108820d0c35444218552) (ReplayFast.packedGroup 6 0x10e40c58431019e13bc3cd86a9063e11cc18740cf830605a43c784390f5e2742013c1690b4e170c1048c610bd60da40f1802703063ab40e9823b019e21dc2078199031207dc215831113a208ec3c281bd08e21e52067c1e306d23ab40c181d302d208ec27e84ef09ce033c0c481f708561e6c35484710339033e06781a3086a07da067c16f0476061c07f80cf0ef220fc3fe884d0f6e216403682d90b8203cc44e828f065a07945e040cf86d2121416682ed0c4a1e0c424886b00da0c6a013c1690042009c08b808b09fa13dc067829d02d1033e0b48021004e045c04584fd079e0f1c27685610476074c06780c30b4e170c1048c610bd600b41b5821100fe21dc76a86e4822f045c0e9420983a605a40f1823b06d2058c19180c3022e096c13a82b7056a0f3c0108027078e022c276856112c9063e0c1816901c6169c0e985c303c60da42f28a19052a0c8c08b82750ded060e0b480e30b4e074c0f1823b0042009c1b48193031e065403f818309ee13bc0458877064628620c1c07f03a608ec0ca8183031e064c0b480e30b4e078c010802706d209340458323143207dc215819d0412091a126c07f02d2169c27e886d10ed038e0b881d30476064c0cc816906ce0dac01580e30b5a1074015826c81c71e4c0b487f50f7e038a0e9c169047600ac0e9807902e2083413f886e83a705a411d83cf005a074c17582a683a705a42d383cf078209340e985e504ba150430241d3849a18dc0e9849305a5093631b81690b860c5437e824c85a701e403f81e30d5206743128313048d0a7621c82d28413189435441bf828a309a0b4c1bf02d208ec1b68367004e0f1c03f80790b5e0ba44f1829d033e082418182790b220b9c0f082bf066e2b8405d80d104361322181c16900fe0ba44f1829d0476067c10481bf00fe278c03c8f030b5e0db41b3802d00420c445708bf684130aac15a820885d306fc0b480790b5e0f0418184f318c60c54770429d85d221ca0dfc1bf03a60a720fbc32710b207dc3d44327864e1e7c236879c864f11c4239883e863f218c42084730f410c3e1b8882e853b05a403c41bf82d201e40f181690d520c9c1e7802d037e2f2412341bf8c4601fa0b4c31f037e05a414e850d047605c4187833904f20782191cbf918050c7e0b4829d040d0c3e0b882e70a190bd617a839b073229f217aca77073e2e4a169cacf03c50b0617a807e852b0db41b58294853b06fc0b481e30fa60b4c56741bf837e1f4c1a1427d8abe089a103c75b00fd06fe015886f02d308ec13a816904fe01fc0158207068621d40df87f505be2ffc0cf895c837f09d41a183cf005a06fc14e823b00561f5450b8c010f81081e0b4802b047609fc19c8bc304ce1f543c0887510c20b7463f85970e5e1a3c1038ba30fe9099e1e7802d06a6089a0b4c27504ce05c450c82d3068616cc19381690fd620cc37d87ca82d3078c2d9823b06e20c7c0b480e1036e0c8c0cd819704fa0b02172cd9b17b23c1a133c27504ce0d0c0b8426784ce078c13a880d06e20b94403426784ea078c133830f00fe219c1a1c5af14310c3e13a884b06e220c4172c2d302e1099e13a807f10ce18b450c85b10b5e0c9a12ec27505c9078e413827504ba078c133830f05cb0b940b8430f83c60974402881f061e20a2133c805103e20b4312807e84bb078c11d825d066a099c19c8bc3104e09d450c85b10b4e114a133c25d03c6207c1b6836b105a209c13a807f0c4220a42e185a70b2617ac1334335866a08ea139c273044d0cd61398ab283c7078c413425d805620aa104c16304b60d6a0f1c3430f62078c41482db005620ac19a88210b2e1744399867f10521ec441087c904ba1f6c2ad850883c71ec411d827508fa0db41b585c3088a13bc218820900561dd4410881d0b4620ac16c80f30b8210042d38a190b2620b42ec85eb0ff20a3c1968c2d100a0d2413b87db03c61a8c5d74349805620ac2e1827515c200ac41585c304ea0db41b585a70b2617ac3fc828f0bb213bc41085750a92139c1db4343868613f4414434389d608ec13e8275005620ac19a8821068620140cf82e70ad60d6c2ba82bf15c10d0e2cb802b105601fc13a82d70c461744416872f14321a3c2d987e9174a1f2219ac275078216bc181807f143220b431188050626318a193c83910520dc442f43238eea0dc43bd431f8b5e16cc3f7431b870e29d214ac2950b66164a187c62d00fd0c0e1b683670a76132217ac68310250bb6404846d10310b3616687c285d3203c42942e58b4e28620e9c5b103a50b4e2d88a18859b0b342388796859b11b43da80ff86d60da407f842685530cec72d417182e200ac40b4079805601e443c427b836e26fa126c5a90c8901861268060848b12fc64d420d85d62ffa0eec3d51b8106e60b181b880cf0fc4033402b8bee00aa0edc01f1b5106362b8824482f33c0c28341399e061262090c3e10921040609c817881bf0d846da402b80fe06340ed875b0fae040406f83cf005a00ac090833f045500ae03f818d03b600b4010802700561da4313875c83b7037c249419786921ee43d681c30f5506363df818d032e209c06f810105d601e44398bff0b8602d412d816312b6076c2d281dd040f0c3c31b41db959e02d20cecae71061065e223843d031a00b401081970fe2140427a81d91119065e25e818d8202))))) (q (q (q (ReplayFast.packedGroup 6 0x292c6118a48816302c45eb817682c301ec0b0417782ee14b400780b11dee02945998b39149200fc1b089a500f6064c0b08004832700fc28880930d9e19ac04d83bf1e7e31220bbc0b117ae05dc45d8317166d05de0588ef7014a292c5278a4917ba05da058c0a5017a29440588a4f014a02f45258361039a39ea058c0a5017a3bdc52580b102ee36bc5244177948a0e640d140b1817a24bc03d80ad804201145f48e5b035e2b7405880ad119a00bc2f9840b096105c612a81db02bd055e2fb8884822f079472340a582ae073c2b8819702e200d4052819302ee2b6461080050126077c32d81ab060a3a140fa80d70c7903d601a804f06c21b4408b86d101ea1afc2df838a83c303d473b4177806a0f741ce81e102ee2a720f0c549073a07844d1899f01ea3bec59d405f9d4e006c1fa80c10ae2017c04d83c51c45073e0cb817102ae02940c9839d06c2073c12d839d136e26e40c18aa483cb02441b086d1176a1afc5dd838b0a96359207ac091006a013c1ee839d06c21b4c36886d5176a1afc3208bbb1b320e2c6f6807303ce0cbc07a82010ce21c2426684971c0d065e052815702e200d41ce86c10e4609c426586d30da207d435a81e50ae2065c1d78d270a1610e423f890a832f15c41ce8bb503ea132c5f18b3707b2353c48f8a9d1776065c11885e517520a0a0f2c7230da22ed436986c106c2079465d8d0d154607b45a541e5873a0f7439186d1176a1b4c35a86c106c232ec0f181e507b215cc68c849d1dae2a740f6c0911776152c70341e597c62cda0f1cbe31671064e65d815682e305c40ab80a51b9a064a0cbc04f176a1afc71c8dff0715064e4cc899704b6013c1ce87230da22ed465d8a991ba2366401986c103ce0e741388dd305b208120b8c0a502ae064c1ce83dd032e0d8410a8171166e17fc59c8cbb0a222a7404883da82e30e741ee803702e1078601a83dd073a05da0e7ce47039b07843684157814a073c0e6815683a7313429a41cd873a0ebc693840d12e604f4013415787ba0e740ab80351d462c9c5968177893e3b5a0abc157164e00dc58c83dd073a05dc138415783a6013c1ce8157006e073458d41578a92013c1ce82710e461b4c35a815717c607366268c4b039a2a720abc39d1636003c0ab8a9883a700cc1ce836104e21c8c0fa86d30da21ad45da81d30e0e12741bb8b37167207864c1802683a72c6c591800f17422a620e7cdaf014a064c0e780351d422c9a0e7c0a5039e064a0e8cef90009073e1ee839d0347105461b41979636063e01b818e8327065c01b8192832f064c0c780a48327137458d418f87ba0e7409cc4151419029609c8197135a01ec0528b33008e0f5c0c783971a4e103423f8193153e30c423286e30e8e2b6400241938042011c70483d704960fd40d1418f814a2ccc1eb8047075e349c2068c3112e5060e02683e3006a35d2052c18f167e04e42a4819704b6060c58e89ab134e0e7c24f8bd10d662ed465d8a9f07c601342098d21014a029c0fc8201197d063e0c98139832e2d0465d8a9f1dee060c03d818f072e0e7c599871d1b5e127459f813907ca177a09cc39707ae26b40238cdd1a4e013458e803517ae14ac56c80eb000a08f4137827718d204e43dd888d087e01b445e418f832e2d0465d8a9f009a060c58e89ad00f6063c59f899b1ba22ccc1188199875e011c1eb8d2719ba14ac0754197832e0e7c599839703062c745948daf0e3a349c59f849d081a08bc38b8b42832f060c58e8b2903fe00d40cb8b3f179a2ccc3218a9f00422ca459f8b1d045e26b403d83d71b5a06641fa81bd84aa149c0d1c3d3033b0f5c02383af19ba1c742f78d4a83333bdc5a0865507f5065e0c781939b5e2ccc1ec8d05093a346a0c7cb411b5e26d4599418788a603bc22841839d4a2ccc01b839f09ba060c10a8045030e3bdc5a98ed6830f13742ff81839d4a2ccc1cf8037001e0ee454f417783ea05c64bf8ed682d31b4c0a1ce111685045e14882930c6103fe2dc82e1054903be2da8c8481d303bc00180e881f736fc43e40f385b60b4446c81d111dd038e0108c931e3a2eb2067c90d1c8623d205ac39d178d020602e83f11e0901fe17d81431dc608b203ccc59151d009e62c8004804302d4010802702e100b623f81ec805701543a240278056009c010802d10ea10f401080e2805b009c2e58169005a13fc2788a1300421f044308cad0fe900b62e58081004e10e421b8168804f0d1c010823b004e0ce403c802d066a01fc0f0802b0faa0b7c584887518021fd2040c021040d01fe016802100f2081a016c027004208ec1e7802d04e600ac41d8339047608345e18193039e1e0203cc027004208ec13f802b00f213bc27d817680f300ac01083cf078205a443a84ff09e215142ba855d0f8220ec3f387d504f6166407d402780f200860138081004230b403f887709f6129a040c081004308ec1e08021013e06542494081804e03cc280823b0102099c06780ff04f20b0207fc23b0782008400780d1028e027a079c0cf0bca03cc2e285e5052a033c77080ff04ce0f3c1b6802d06d209f428240ff86da0d9c33240f38b4e1812067c027019e13fc1e783c109f21502067c3cf06da00b41b580cf096a10ca067c0cf0b8a179414a8196819f17142f282950e1e14b457080db138d009e0c7816903a6078c11d8027088a) (q (ReplayFast.packedGroup 6 0x99c09f84650dc62ecc6af827395b2287a0cec07b0cc609bc0ce8a250cb60bc476c827198b2287a0cec52707ae0fd40ce426f94ce09b665d8a2e84bb096c29a83dd005a12341fe86d304ba099e1eb807b07ea149c0cec2551d8606740f1425d98a6123462c8a41049b3b2478b4247805a12341ee8e4f18a6316451c813b117229ca0bbc02d040a26745378a2d005a123403d8177150639b43698c53027e09341cb8246849b04fc0c9c3af0326349a0bbc04707ae254c1fa824d072e349c1bf840d02ee280451f424d891a0f741fc86d318a604fc74742479aba349a11dc6d3183608bc6d68d3c819f033c6b780cf005a091c11d424b873237c401e8c1c848f0f642b7807b00be12341ee83611b5e22dc4ce8a27012234fc324813f12e908ee01683dd1b5e32ec45b899d14e208ec7088a728477289c4fa8206845b1274105c3d91a31033e067820b0059085612a8226842313046bd841f081a040c225420b827e0f7424683d9123e17dc67c8466819f0814067802d1252343c36986d10db62ed4339820b117634fc55a420b891a2ed4331803f1a1e0f741b088bb041639246138137158e258c4b3866318a60d340be8c59151e07f478b814d1db2119c28a85170822105c3538bf084172b1439e820998b22c1a067c205005a36bc24680cf15b639b453840cf805a36bc36a8641019e228c52f40cf805a033c3698c5307b214842a185f7027e1c6a067c6d10d9600b424683dd019e0e745388a730c1211e40a7820798b228e2067c6d50c821b64377848d07b2081c05a8a7114e60d3429084930c12033c31784f11b61081e36a86411ca22952102c8b70059055e287815683fb024c36241f985fa08aa0f9c51101220f741b083da83db073c22c4021804223320f2c0210661078e0108c4e83b7008461741cf8042179a0e6c02107a500be010802e81cb039436941bd85ee094411441699af238b2096c21f1b29037e04a82130d260c2462b40a581ae3424262402d82d22f5c0168169014a257c06f402d82d2029401f80df1b5204b41f1802d16662cfc5a0835f012a04dc0a2841500760014506898301ae0e5c329821f0b1e039a016c03f1b52024404a8145005a2ce410386d303c500b6016800482e33c9472341439942363206fc0df166604b4052803f02d2025c1f18137082a0f940fe40df8286029406f8170825b07940e780a48163382c71340a582d202c40528a4b17ae28841f1812d149105a605281690196292c1b080b1144201541f18c59000a06f452885ff0a4e076c52241bd98b200141b0805507c624bc03d81bd14920f5c0238dcd148a082c0ed41bd8732372c5294197847237420b4c0b101a205a45948a9b06c20f7402a8171032e2c9c0138527184204dc06b81db19962c620cbc027037a2cb40e68197163107361cc8d10837b00fc613814503772874002417181622a6c0488b2900aa0f741b08b2f02e22cb428881bd07ae0ecc7468c6d1a4e2c6424e840d18b2308400281370072260c06b8c990d8e194c0dd8634837b2cbc5948361164e0734713417187ba343c0968b2682d302c4068816901be05c40de81ce83bf005c1dd8cde837b308409b83e30379073e0588a9f07ba308409b81bd837a0e5c693840d08fe07f20decc21026e064c66b417182862ccc59f81e5135a00fc03d8171163a312c150821b04a601640f9417187c608bc0e7414398b200140f2805507c6050c62582311ba20e640f781bc8287149c002805506c20f8c0a1839903d9050e1f183fb1ba21b4c118866303f1037e0b48ef7028605c404880df16822cfc34d89ad00f61b441fd83970e3a349c24e8419071208bc58e84cf098d037e01381711dee01541b0809107ae3a34636849d03be2e8432486c501be143c0ed8b2083bf01541b0809116962c8c11781df0a1e367a0b8c0b1153e2a94551802706c20f5c7468c6d153212741178c98828705a41028171167e31645a08b3306be00144c186d1028505c604881710c922ed43688e27040f2cdc06f8b3882e3024477b80b1174205c2102cef701622a7c5528a9d15460d840e68ee482d3343c0b4420186c2024c36986d10cc61b1435f8ed919e6380c19585e3092e327428c41df9646076e01c8c6882d300fc6138145000a024c09b83d9016205a40ed8b33153e2d0c1f181df1a51076e049836107ba076c1008399167634742b68cff07f908061ee83fb0da61b443318bb5177608c40fcced903ef0bc464341db953a2a9c1cc8bb882d300fc6138145000a024c09b83d91dee076c5a08b3302d2077e20a835f18a61ad436284691972143c6d941db8162076c77b803f184e051400281df0162076c02a83611dee024c1cc8b3917421924362850f19fa07b663480391635077e0ef83fa83b73bdc0ed8a9e83cf04dc4bc41e581622a7c6118a9c83c7384459d41df8da61b4435a8bb51742078a0edca9d025b0e6409641cf893e1c545a141bd8a4e035c66541978a4e0e6402a83dd0436312c3838231093a2eec3248bb50d6a1b441bb83731bbe000c22e8cca805b0554016417186c22a9459c8b4b00aa0e644988e271ba205c436982310e0a1b120b8cd07164502c665d817101622f5a0c9c40d12e505de0108f411c120f4a058c0a5016205c405e8021125e0f5c1fa807b037905c60588de902ee02c40528a4902e2003a0bbc0a5017a) (ReplayFast.packedGroup 6 0x1841018b2b149a080458f420387b201846bf894718221502100c39b12e107ce01f81be83c329b478d8b3483af064c0688da8835b2dac6c28b2a80b3149c10d8041054232245f382f700b2093c4aa41a788fe118a0d1c1d70616396a0cbcbe91cb606b469a411f8a4239aa015c05502de00aa082c49d196d03967038e98816331ac5c8409d93ce027a042cca906e901861c28061010a3a6c04e4085810a02741c2817100c102161c280610162041404e83dd073a0e6452f811f14720394085808481cb035c09e836100aa039466586490a4e2f2c538411f820a0e741cc811f040d02761c280b100c20e641ce8197019a330404e808f12ae29ba04ec0cd07320e741b08edb028e007c01f809d078a316451c80931976339c115808514e20bc414c866b1db1065e1c280b100c20e641cb8105032e068c0d3803f0192255c6068ac2834f068c0cb8105070a02c40308399073a29bc0bd80848347065c08283850162018472a8399073a295452f8085045e02fc04c8201027a051c4404197870a018472a810501620e641ce826e830711fc0d38e7a820b0e144e580608163316405840c7984e082c00f849d02be0ddc1188c1281630e1403080c7198202c2063c38500c204140588eeb018e2c140b88aeb0306395451c418399762a3c4c2898903e60782063c0b1020a3bac0638171819a11ea063c08f027a035c1b080c7009e00cc65d8183032e2b140b88ac2832f0d8406b813d1db6051c00f8d2d078a3334115823105e22eec5d88ed8818f04f406b825b03720d8452a8a6f127600e40b88a71018e289c02a81838486149c666410581620e1403080f5819a255a058c0b11dd60e1403080f509ba041406b813d1d4a0f741b08b6d02e23a6c5b78a5f009e31342938ccb156904167528af481eb03d4752810b151e0154082410b817e11ea082c1971ba208c413340f587ba0d8471980e58cc6097205cc1471ae502d6246802c81633bac1c28061016a02c405c80c913d6032457a813d076a051c44140b98172042c5748afb146e039450d8a8c81cb02440f980f481730d845a88b6d14be2bd40b88b6f020a2ad405f83f504aa02e473b814901c904161b08171139e274c0c140b1816a0e140308eeb0162343c1ee8b5115ea04147918ab4820b0d8402a80390209064e0a38c26820b148463440b5870a01847758105016a068c06489eb0325068e1008a1b15163a8c50f41939e462a3a05ac105070a018477581a3016a042e09e8192816b395409e80d706c202d452a8b591556013c019817116b6149c12a8ccc816b0f741fd810b06c21b4c36a86630c8233cc76c80b502920bc4537872502e229c2085cea3144d04161c280611dd628740d18e5504020f5c023824b00aa065c1b080331d4625ec4be8af10e4637443218dd30d821b443468233046a080c08285130215092e1ee8a35147e08bc1fd86d30496290a100ca391d462baa0d1c38500c2345c058cdaf0161063e71a8cae822f03246d440b1870a01840bd80b1022e289c55a8ea31555045e1ee818f0346288a058c0b104de045c29683dd04ee31645ae8aeb091608041ff4277812203d61ee80f507f509be50e820684cf312c583424b983633a466a8ca683a72d6c0a1cca118c502161cc839d144d01860308085005a050c2ff824b1d1a074a125c02d04ce0e6424683dd04960ff2133c02d07ba36ec45b824b8da6198c1ee83610496097668081fc849731347318a8e82870f744b08e9c810b018412e8085005a3a941258055091a26041338e491cda1b445da8bbb046222dc137814304e7316457a426f98b2267451c4267849601544c088b70411037e06580de8497092c1ee83611e1222dc03c424b916e2b12042c25d00c23a94125802d07ba099c042826f116e2b0c02a8e4916da3ccc0ce8b0484df22dc537426799fa2f744e280d084bb018401682671d4a14b41ee8361133a097478480831baa081a12eccbb0a5a003c5b78a7104ba02f458381451989099e752824b09ba020c6ea8a6e849726740164211806e3bba0bbc3f503c505866a88af4819f354454740839976003a015c21100550186067806102ee00b41d98d27081a0f7424683fd0da604fc74f4061810600b40bb8b7b00c2099c125826f02c2067455a4161849603144ea80bd007e05820cec0cb033909be125826f04960f741b08ab5151e032c10f8f09050a2b12137c3dd06c202f4062805715ea3c246158b6e8497127c1254267916e091e55580c516a1018662c807b048e24cc117803f04ba2a3c4c580bd00c1091e12e8c59048d09761b083dd091a0ff436986db0ce61b4436586630276260c0a78ee719863aba123ca8b062e2baa11dc40d040b04fc4534083805a2dec041419d828a0252042c8b71719020e0bb8085005a0ecc693840d07ae31b424683dd0146020c3698c531e2e316454a408582ee00b403d8085077e0ed445b803f158627dc700408780ae364a042c9b3116e2b0a041c03f017a015c043406180c2015c05e803f136622641df8085189231dc6c980830b4213c444782e31125021e63a808709ca13cc21688b3114a0e1c456417782ee2dec0164177805a08141ee8361133a05dc123819d1e12097411d827319763cb211dc02d091a08ec736425d87ba0d847848c5914690676016848d07ba09740ce86d31b760e5c693840d04de))) (q (q (ReplayFast.packedGroup 6 0xf7c2428c6b027e33fa0d1c5ed0c2617bc0e6417382e6182407884850032124c108419b8db21b4439086cb05b505ce0788173090a006459c819b0032124c1ef83fd115e1b4c05e86b5061e29420cdc3df090a0064552809104b6124c45780d1007e0f640f38c2682e7121407880190926066c1498cbb034605cc17c41a38032068c5974293890a0bb412f8b6e82e7182448c83030c320cfc7218613180e0d2c1a288f30bb22b8c0b988d484bf1824108c3d910fe24620cdc48504be084430489190606186419f8e430c26301c190834511e6176457188d502e600b41d4890b073e066c54d8a4703e601c20b9c14f02e6306403088bf0d4a10d421f86dd12221c644874211890a084455d8b2f024a054c02682e914cd08462428851109e0b442428d6f07be084414942d19ade294401b839f01ca3acc287849d05a1097e242807b04be182448c85c50c320cfc3098e93068a15f42c488d5053a299401482d885f30f644d98c2914cd0bb624280c1115d0ba60f98df715f908461cf8211093a14fc2fb8dc4852728bc1ec8091027e25e212fc3df090a2b1459c8b6f02a635bc5388c5509a5068e1ef84851ad200b20cdcee90afa0ab4152829283171214304889e82b30184530415780c22da2086c3df135103c60bd80f502ae03c43048019132a120408640f182ae03c407a84811572255c0648a6305da281a0abc0f100322e2400c8c5905f103c60ab8609090a068c07a801901e204361ec8957021a21fc48c88e9033e097c481410d87b2255c0a3887f123223a4476819f063a240c2f0826311c503c60ab80f501e22ad472a82e9144903c607a81570622182424283d902de00644ab887f1232066c0c5819f1182235c48180f102b20b541a786ad0cbe0ba40864311890a39ec36886cb1bfa09ca0abc01902ae2b1400c80611cf62b343698c170d6a28bc187c39f17c5055e18783df090a0ff436986b518a60d7c0488415197203940d3849d02ad0c3e73d86d1176a255c064830b98b20b82181c9191c8623da17cc48115a6116c58a42ed8892392c6fe42e9873e372a170cac514e211245834085810a0b84316862512450b8604289030c4223fa0d1c1a30032397472d8be90676178472d84b91d0109f61d481dd04f90b7e211838c8347068c72e42a98552178216bc3c90d9108461cf821081e70b5c07940ad9bf602b216cc58b05b103be2e480ee842b0fcc10a41f98a5607e216dc3eb1399042624381088597024434d40eb9d1603aa0c6c3a903190a7e165829e85b3160c67a4179875205e2169c3e11e110a66048829885a30f642a042cd8c2e0cec2b142c7805a2cf20f0cb73156e078459442c18b8a17bc2c98407080a113a15ec88908e90a162408284854f01c44b58aa0853b01c454e814f151d0a561f8805d03ba0eac0338eba8527180417c831884f7245413d8916852323dc473826311bd0a3e1f880670513247413e428588fe120c5a4427f9232245c30f88f684fb35146cb82c684f7186c48c4279872a10bc1c840e3868a038a119c8fd11f6246c30f88f883bb172477940859232245431188f68033021400c823307b2341448f81dd172e12742fb8b7f0902336a13bc04d07da387c32380a684df04fc0dc4267881a0e8c693424b8c06164a042c3d9010a0064125847f04660774682891f14d612742fb8cda84bb291c6af8a36849708cc1ec801903ba341448f849d0bee346c0c1813d046b3164580423387b20a241f8851b0ada135c364421580c6270c2178394841f2f5c610814101a1080e00f837c80cb360c0328d45041e175c4b4420187c62ed436585671c5d07de0aa847f19e1021645d8084835b0e5c73b40c7829e37da042cde1018e006401f83d91a1e2dfc0d68084818f343c00c803f03ee2afc0638c2683ef345c2b6802d03e6124c243816502a623520f2c14b1bed07861f182bd15ed06e665c8c950de506ae0fb8128822f3cbc548409d82aa33ca00cc01904b601a402f8d6f00c2077404e8ac114560e6c08b8d8b1541045e00c825b00d2017c03081dd022e2b0204ec055003207746b7806101ea02720c8c13f149902760f0801907b206ac09b809c822f006469780c7826e06aa034c069037101c60a981908033006408b807100c231640ee8a1d160501c62a48061018e277c4ed807114c5031e1ec8da50ada01840f280c7040228f409e8084818f080c0a380c6840701541f48061046a080451e8f331499079628d81e50282080c3248bbb0462354c0af420387b21ad44bb40c78076018452c839b018d079620a805500c208d41008b711499045e00c803f022e018401f81f3035a343c02a83e903562c0c7998b34835b04dc61341ab87b2021620a856d1b9e34142fb849d115500660308da5010a07940d6820300c20d8411980391b5e29b45818b6b009e024c06b81ff003218fc037810702f62cd200cc0390a3600640d58214835b01840d68ab9155e080451541ad82f60dbc0308235049608041cd81ac8497105451e8a01149908d60308b1f1afe29620f2c08500c2343c0f28de91581079601f8117082a22ec5508a01152502166d2806103e6079404c8ab9155e28ac01c8daf158210541cd808483cb01840f28aa1145635fc101cdaf158107961ec856d0a3601841fa81e51c46115422b82031b5e27c4608820a846701846d78b568407) (ReplayFast.packedGroup 6 0x3f473d86d10202045c028802b03bd014623f8089075208540288e4c83bf39ec36886cb0db21a2423f83df14e22d6c11781ff04ca08c41d48066822f01845c24101820239ec36886cb176a1b64344847f07be0a3c08b820881fb39ec368806101fa028405e81190eca1d8c70981de81fb39ec368847f07be04046f0820904762aac11780fc84130b2c59c864b0411060e009847f00ee004473d86d90da21a240c18277051a0a3c05f8f291bb21d943b18231021e29c4150c9e516b50a3e5138aab045e07fc132823118de03f4562428d80c22afc04c80bf1e522c043b2828393062e0a13bc06108fe03243b28763021e09160ef823b8232378456241df970637a455f41838026018403b8011170a39ec36883df05961b2c5da80111722045e23f83df0a4e314426b83f10462158471c860700960af203bc0770026077c1af81170e86050e3b180e5198a226409b85310305045e009807703be39ec3698c5300c211fc007823b008a1d7c0d7814718c631645de8143077e0f14644833b022e0ea40bc891d03e235141c8423b86be0f7c73d86d10d1a0b2c2878e7b0da22ed40308be7046238e457f804b009a316451d8d83148101de00981df008a3a6c0f3821b1256040c73d86d300ee1ca420a803b0e7107de62c8be7000a08c457f41e79cf61b4c62982210059077e009847f03be079c3a182d883cf077c009800f03ee079c1af83a914ba346c1cf882501ca14bc47241f79cf61b4c35a8c1b045e127c6cd853908c2051c46541e780c2079c52b8aad03ee32f20f3c0610dfe29ea0efc013001e39540808de106be0f7c73d86d30da21ad47638c5903be2a6454582d31561077e1658b230323192c5794101805a018462c816502022ab4548822f029e2342080c0610c96054c576822f11a100ae293825518a1004e0088b8b001e2b54080802b001e004c54081050ebe2e7c0bcc3a902f2086408d41018056004c5408105173e3ab46258231020104161af81e709590406026803707da029c13b8e0d0c9100ae0078ad5002600ac5b383ed0122369c1d48b9f0a4e135c1f8871f0ac2185c115402b96ce2a046d18b96802700445c5802b001e305c009810506be04042418153032205ae1af816a832300fc4eb82a10756046c62c8df71629046e6258253051d0406080829918b219441538d8e8027305c0098c171bc2046c1af8b1f16ca05ae0f3887c82370fb40488da7173d00ae0158b9681531924054402b801e395401541059542120c62c82d11bee2a4a080cb471896316411880ff9da60012015cad5076a00ac5a44013955e08bc62c82d1002503f63e887cf021d0146265841f00a101b60308b98802303f41eb806d008e0044746847f17be2fac1d3838500d60dbc141890b07421b0c39a82c9087e13dc79b406d80da03f600880f39396022e016823b1af901b6008806d139603445f081370746349c20688a680db0e14008836f14360e9423f84930e3a349c4e18e4d12161394271842d11be245445f82dd0ba601b44434089909e214470940679c9a3a1c26c401180222e72021c1070201004e0b288d08023010c00989cb01120e94693840d0e3a12ec24e83d7048a019c5b38b9f045e0042044c3a51a4e103404440139d4a010c4e583af1a4e10340448013045e2d9a009c3af1a4e103438e849d01160f5c02380f3095603f41fa8013138e272458f81151c1238740e6845715dd03f61d78d27081a0ba2009c1ff081a2d2401a813f020e356c37586e70cf2195c00940f3972a2d945a3804f03fe04fc0838d5b0dd2071a045c3eb0a2200441178c2116be2c7c0a283611e1d00461f58d3d0e262f4c0088b75163d00460ff803503be0042044ca4d0322356c3718bb3187d01461f586cb0d9a11dc4638cce802334f439380110e21010e082808902323ce41d98d27081a1c74746804305060b6c02e8043076601446958c8b0b8e138c27289551692120c0a988d505920d1419e872d123203f4479405187da0ecc021805d0116378420f85c9084a10ac216892b02360c840288b1f168e08bc28880fe80a3120c0a9874511aa0b2448a88f100a2014c0b587370b7603cc1468670820b311408242e985b60c0c02a82f9169104161d9810505d2349c20682ed06070b1c17c80091ace316458542f98a6e35ea176c055081a28745b8802685d3349c20682db95420b6c3718bb31abe3164549402b827e00aa16dcb75154104161eb89b281ff08e402183b3125607d41328de30d0e1a1400580010cea1b340e481050aa5022e71880ff01150b2648a85470ba6376c48982c917fa23c2044c3d70192022216bcd3718ad019e20c8245074a135c1f88cc900ce2474215896904460aac639840305ad0b6624988ae85070174214843b072613944954119807e0462044cc6d01122f7a12fc0ed1ac611a2116c40d06f1079e328829882e704ec3798d63141503c60b981e701e2124c12f80190506122409f822d03710a0e2448b6b17120d34304830284bf03c424981e7091205cc00c82830c122e241ec8d6f04bd0a0e1818919068e301c7498ae31de20a0a168cc59054d097e12d80690032284453f813f0442362c0dc86e3072e0e6c24e8bb5172a147475484231c9a2b4a0f3c0f102e6124c142801904be2d1a0b9c17307b212140788493109e21440f342939cf2084678086d283cf)) (q (ReplayFast.packedGroup 6 0x151203ac52107e616141ec8021041615145ea8e570bd2101c125402f826606b40458097019a03d423d802f07320bd452b847f093e06e409e8c59147500be0a38ce718b20f7c066847b01ea0d5c13e807508fe0d7c1fb8183005e1b4203ac0751475025e09981ad011601a462c8edb0036051c69683bf012e0e5c1c7839103ba033423d83571976136c088831d050e13ac140411182da04440d04097828e0d5c62c80cd136a025c03a8a4084fb01d451f427780c2355a12eca1f145a0b4c5174133835a04ca067c04b019d085e20a88a6835b04340454139806e0e7c1f08138815b02b45ee4161835e133c10b8e4482b30184535415780c229da091c0d702aa048c37c8dfc81f7018455f40a58b9203ea045c0a5011604ce0ac8c59146e055c0998e7b0da6198c12e415788fe28941f183fd0da6198c62c809d146d04ce05f81ac811702940b0813302ae286c0454201827609da099c161014a055c0308ab70266184457b413380c22adc100804d00c2276402383d700d2049473d802d0da20ebc66e8141176a1c742c580a7046204ca0b0c1611d560a0a0b0c28304fa02941458b2718b20582090c18b02410a2e23f8b6f07e6018c05f817b16da14442aa860901650a0e13e80a5156a31641348af484fb029413e8731050506b61ef81ac85070fcc2c28069074a270c7268a1b111612dc1eb80470e3a349c66e84e309c210a40e780fd034609ea13ec0a504cf272c29a41358c962bf2067c41f176a1b2c0538475046237ba052c0a5019e04d465d806115b228a451d864b198200b2121cbb5048504d606780a5197601a41338135145e330456c8a510c962902133cc21026e11fc1f083fd0da6314c13384648487054c1218d6c824f2ecc36586cd024e11d42ab82f1083e132c11580250725090e7688e2e819f029412180ce826712ec6518f4118f60c0409942798da21b2c0c64277995605340874243848609661d2868a849b04dc45342498746371a121ccbb04860f84660802d01461b4c6298061016a092456c824d152109261f08cc1005a028c36885111ad9090e660802d1a1a018456589dd15b22c32067ccbb019d06361ef847f08ed033e0528cc1019e09a40c68aa500c22b342468033020e0e8c693840d047b3c5c6b18d40831b063410ecd5100590636034813587e2011c1d2857109ae24740328e091811047e55180191549033e0348ad9000a01840678b0f131a090c0cc40cf820e047c0238959152e38240c68bd6814b32ec05280cf026a03d45374135826a02940348511019e081c5138091019a24ec1f083571db6051c00d801f1a5a3afc1df83c50456089c1788231047a3b6433486670e420ef425083610222132c53582790351033e65d8a49144e192c10340a5826a01a40528cbb019d06b623f872b029233cc34b8667083e1b5c0d68e4c819f3164066835701ea3b6c23d81470036007c69683bf078a033c018828705160874030831d03d609f45c040cf8a220d5c1f08061019e09040268ebf044e08c411e8e391ba2193c5da83970e421b442a98e6d099611f41c881a913de0442067c511019d090609e8a8e819f1d2c3a680e4814b32ec0678a9d009a316400281ef0149043e28883e11cda043c36986d106ca0d8c6298cb308ce2fc42fe8240819f3164067804d03de041c26042418bf21a9a09ac13514e201844a58a6a826b32ec09a8ac518b209a45834135826a0902011c3f100460ea448e42419976090459c8eb715890906120894b0059008e2b884d707e2360c032802304920b34604856307a23962120ccbb04b2090204bc3f11b060ea400d891d013e025c1e2818c84b326f40308ecf12962c02120c06112962afa10bc2a30b2504d60a38ce6823f013460f40299bf6148408f82fb045600a40d981b504b23b5415f82ad068204d453283c30c0609042a2417581ae00ec09d81b9197233940ba8be4842b37e46cd42098e520bfc06c420187ba38920fbc3e31cf60b2c3684179890a05e20efcce90d3a1c420cfc57b0b0e1074226419b8c02150a0cac5211a6d06160308b8083070f741cc8ec11d7105e60cd83fc81db035c6798ed908d2039c0768f3d059e1a9432f8de4828708e4769411798f2226a07ec011016503ee2e3839281a70a0c58040c98b0a27ba044c217052901e613088f680db121c036402f946a283c52d40138a220b92008c011002600bc5c74077895a36fc73640519bc22e32017c051005e004c1498b4c80db03ec7364051805e003c009805115ae38145424051805e004c60b806c805f2e74009c077002600440448079019239ec36986630da201140d780fd01a2313408b8063005e034c0288c59167226ec583411780c20f7c0168b830a223164580814f1955032606480bd01f9032603080c9005a040655f864b0469032673d86d30cc61ca406980c9153a316414e8e67151d032673d86d108fe0f7c104852707e208040a981f680f3022400980770022032473d86d108fe0f7c0a1811707be39ec3688143035e11fc3af80790eca21443e8819f032a20446318263078a1eec0bc8d3680f30f7c73d86d1028604040bc8ac5130601e20a1cbb500c229ac146804d0596029c4648b82822f02fc39588af030a3312080c1af1cf61b445da868d0a1e089c1188aff1c72013410340c9819203f63b281428113004c03b80110306) (ReplayFast.packedGroup 6 0x6cc76a8318802f090c44840119caa001e01780110042056423f8021005e004400b8a27005e008400883e307fa1b440038a71176a1b4c3318021005e004410384c515fe055400482310355001e1f1802f000e0b2c0454017802e00ac05f8c0e8057005c05f8007005e00840088a710a220f7c1f980630116096c296872b1bb215540a482310c1203f472b841f031a05b437a83970e420ca44e14017804200bc0088a49000e0f7c73d86d30da2005c62986630d96081c09d8f211aaa15a47734017804200bc0088a491272001c73686d30da2198c00b820680430084018802b002201844a1893f04aa0662015c06100223bf4030801114f20d644a0800707fa1b4c3688663139631645258a3b002f04ec00b402180ee00c200bc3e10a22024c766810f029a32c2008c02f00c200440158017157e0f7c5c2848507fa1b445da84490469005e0158011005e022c12d83a9002e011401084d707e206c438f891d05be149c3af811b1912175c10c82a305e2315c2c982e3060201cc2a683e301ca114c5da847d1c6d0086017808b002e00440158021009a06dc003812503ee00bc73d8b390da22ed41708e39028208c40e94021805e2b14003808b04b614b473d86d1099e31645478983158a15d456386130c1221c200bc3a90056004400b8d830e3e006c01083a9116a0392010c02f0116001c5558ac7045e07fc1ef848507fa1b64344826504d608c41a680751539005e0158011002e001c017808b004208bc0ff88c51cf61b445da830a802f0044015802f15562b140178007011607fc01a822f12c6259c23f8e7b00be1b4c36886d5046e19d47958641038e31645478093002e260a015c0f300220e944e58d27081a00bc045825b01a209345f0401180ce027c0178061005600446268b8280cf027c017806100562d54017808b03fe001c117809f00c200ac73d86d90d120994135823100ce0fd45c2834d005a02fc79380b680cf001c017808b045e07fc73d86d90d12099413583250daa190436986750da211fc01a806113da27a45c18f2b038e316458080d30126005e087801701ba0712015c02b0752393421284230e76027c01784d509b601840648045129e0582015c3a90e76132c755809f005602fc6ec823101623c2a015c02f07be022c003802b16722c6c11781ff08fe39ec02f86d104621b2c033402b890e39e436c86d10d9600ac058c7210d1200bc045800709420a8204fc061075e349c2068077143608141634077875e1c7425d84ab1a4e0f5c0238007005e022c12d852d00c60fcc2c2873b129e39342048cdd09c210b421481cf18fa03f4160848504f501d60a38a03013d004608583e1000e1444017806113da27a416380b518b22c040498200800f001c008815700c20044003802f1b5e29aa008c02f00c2001c0088b8118b2272c10e8b0c802300bc0308007003200446d78b82802300bc04580071b5e018423f8077157e05ec0168d510469001e017800700ea29bc0088a2d07c6254c06d80b1150611fc73d86d10806033a058c075000e0044516802f011629bc12d823915fe083c51f4075896e004400c8007005e022c5138a7104722bfc1034011802212dc003802f003229c40bd8a49024229ca02fcc431cd900ae1188066800f001c0158031805e022c12d8266800f00ac003802f011602c4561402b800e0046017808b07e6161406d825b00560e9450d83d7008e1c744e18e4d06fa12ac25d84e109c603bc63e8429085a073c00882c1050a09ea015c0a100562e340188e7a800f001c02f407384822a3c0c78e7a80bf1374017808b04b612dc0198019004207fc62c81d7003e057c118802f011600641ef852100ea11fc1fe86d1176a0b842568397005e00641ef852100be09045478ac708fe01ca03ac3df0c860fec5628241151e2b1c23f83a900e71b4406b8609024d00865558b5b08fe01da003c585015a036c1f98021000e0e5c4e18e4d080e0fcc01083d90a42316403a845909c2066a003c3d902f612dc017810907be0fec36986d50c82316403a803303de0a140398007001a385c4ba4109803200bc04581ff16b62c6c0908b5c806300c412d810881630f8c0868bb50da202c41fe410d806212b444b8e75171904260c5801080bf00bc1ef805e805700c40158ac28163096c01884850021017e79880b0805f044402f83e3026611fc1fe86d318a600bc0848eac805f00bc099805f08fe0f8c1fe86d1176a0e5c072c3f10a4e360c26b871f009638e4118887a805f043401780e518b22902072ce7b0da22ed4369866300be02441af80e50a1e055457f84c5046200246328128826737cc02f411188fe017c0d3810d1cf61b44048835f01ca143c0308a77005e2a0c1f180cf87e2135c6c183a9019e338202fc1a7021a017c12d800f145a28c473d86d318a6042620a8ade80bf043409980690212017c13b410982660434136802f805e04440fb81088223069c017825b001e04e4084835f0a2203940498270821300bc0d3825b001e04e4516823915fe06b2017cc59005e0444105809102120976288835f01c9082e09c8549034e0d7c12e8a208213044409c81a7021206b662c8a3e8213069c09c8a2d129a25440178109149d069e1ec8e7b0da6314c35a84151972069c24e81a18bee025a0b6c2791ced044665d81328053130c01440978a42)))) (q (q (ReplayFast.packedGroup 6 0x1960aa8ef880b30284000806b00ca096c0688493050a019c1cb839b00b20fc426b8ce105be107c55e80e1082a17ec45486331161019e01b8a6901c210540e4406582c601ac033807101120e5c1cd808100ca0174072406587e2135c70d82df123a15c403282ad1812124c08e85250a4631c42ea81870a05022601b8a6903a1019e0b18067072e0e6c0408ce10046107c55e80e481033c441634067806e29a476780e480b30b1c04a810702a63aa46a386768003016400080a5143a066202cc00100b23954084810d00aa0fa4799819080b3000472a8059024e04fc09980551b11016672a8001007601640408067093e105465c86b30d722ecc32c8bd318b200140768f2e8103016404080a3093e017c0d5408180b201541f48c59027e3ccc067849f008101b624f805e80bb120c0d8405980ba39544d7814d00b1017602e8159013e016202ecc4b0462054c0b48220808332e435c8bd3082a017c6c380c4800300046f08139022201b424f894b00ee08bc0ef808a80030fc400081110a4e312c6448253049e0bc4020816d093a1c1c10c83a9051101060468e63016d00061f8805d03ba0e14000804101021094044852704a6082461c41cb83da078a097c15d052e04ba0e4c5fb19ed071e2bf8c5e838b04ec790866f198506de1a685fb17e906c60f280b0835b33640f841ab98b202d20d3cc590161068603d8ad9053602da0cdc45b016d066662c80b68323316406e40ed827a03b20c7c1b31a49025e1ec8096830f04ac0c340658ae201920c6c3ef059506161af83ef012214440c2418b986634ea0c2cc5b1b3500060008a0883070004776417f800238aa0bcc001132105d6000894482db00044a3416580022e6a0b0c0011325056600089fc82af000450a414d800226c20a0c00112dd04e60008a7c826b00045b1413380022e4a094c0011739049e0008b44824b00045bb412180022daa08fc00113c104460008a6c821f00045c3410d80022dfa085c001171504260008b348203000456040fb800227ca079c001171103be0008b9e81cb000459540e180022d2206ec0011605036e0008a9281b3000458940d380022c52067c00115dd0326000898e818b000458b40b7800228f205ac001161502c60008af8814b000453a40a380022d7a04fc00113fd02560008b9681170004540407b8002293203bc00114c501d6000894880e700045b3406d80022962033c001163d018e0008ad280c30004550405180022aba025c00112d900c60008ac8805f0004515402d80022b4200bc00115a9002e0008ab8800f000472a8b2a8003000403082930059000600b800b000214b400380311caa047a016c0170016000400c802f000e08ec5c14017805a0a4c00380011caa005c142811907c2002c0178ac71cf618243a081f3053900b60008007007e309c09b801702323954005802f042e2a7200bc007000222ec1f080070002395401680a30da61ad462980b5005e002c0308abf07b204fc00b4031800e22ec00040119cb62fa40d7830905520752005c00b0022121c1f180310002006401780070c9600fc0df8b06802f32e420a849d034211aa008c01700170044005804b034e0002025c007007e000400c802f16722c9c11c8aff037e0012005c0071ade0006031800700963954000800b005a0c5c55183ad07c637845a5823900a22d32025c04b00c70a4c005405182f2001a025c04b000e00fc065808f000e1604016404b8002001c72a8b2c801700bc000800b000e395459b806117020464561806d00a1002e000802f000e00fc5b680cb0b020612000c0071caa01ec000800b000e000472a81e700c500c610883fc801700fc1d6805d014a086c3948c5901b234ac699895507960bdc6444001800e3954000800b00620a4c0038e5500620184017804b048a018473c86d1045e0f7c0038e55005e15242888067017a046462c875301a5019e0178c59053a32ac5474031805e001c0168de102322a7454c8aa5093e08bc5be400b800200c40038e5507be222c005807300ce0d7c18b8183156e378455d82d318b22a32033c073005e001c55a8067005e001c08c8b6906c2144403a8c83012609ca03ac02f000e04645b48361017a275472a807b007e0e5c04383bf193e3c340a28af480e7001c72a802d02322a6a025c02f000e2aac08c8b54801700bc0038247062e2aa2000c03100ea121c0a981251cf2002c00086d30da21b6c33a86b5176a19cc717807300da01dc045822f0095022e030800718b206446f0864b197901de018807500e601b40a98061090e02840038e5518b2059403b822f0926233a03bc02f000e2d546f08b5a80e701d473c86d10142001c1218c5900e6378409a40758122001c72a802f005a378403a81f716722c8c73d849f045e1b4c3688c1b0d6a316429c8d9b000a11843a34075800e39540178b2704ba2cba025c49f039607246cd826101c205fa018c00701be012c00380c5019600fc2c08075006200b42438095026e22dc556849f037101d600380cb007e1604062802f01f5012e00380cb007e160410f8031005a04940258bee80c7001c72a802f005a018473c86d30cc6018c05e8cc51abe0514580407380c2001c72a8c5903c1019e6f48b6e80c70184017810080bf10540ba4031811e001a017c25901e500ae1d884cf096500860fc82fd01d6) (q (ReplayFast.packedGroup 6 0x18e65d805c80c30d3408540018002050202ec0010201015e00080da80a30004031404b80020182020c00100a100fe000804a80630004018402f800200ba016c0010059005e000801680170004005403d9e320432014c021005222ec18b402999ae0084014803b807622ec087403b81e6008408c810d07ce0d8407d8e550212015c01f81db017a14441da8087077e3c3464f814501b900a66f480218002005c0008021005a00a41da800100761274029870700a100ee000803b1caa01840058c59000217ec09f80410202311c668822f00a100a60008017076a0084016821b00a2014c01d800b045e07d472a8d4900c100860008029093a008408080190076395402e8060805300040108019007600a401f80db032e01440808e5500c2005c247801b0002018478b86e70d6e1bac344813b007a14840058c27012e17dc1868cb901ae097c11481c30382342a02ec02900be036a010c001003200ec0a0802080a7000424e849f0e3a040201dc001007601446b7802d00a635c40ce810100da036a01dc001019600fc1098ec51b6e040409b803b072e01f40ad403b800236dc09b80cb1d8a040402981450036036c5f1803b00be1ae424e8b7880a700040478060801f0004017800f0222014c041405588fa0252029c1990002003c0888415005e035c6b3817b00f5003e0078daf0271003e62c800117ae14b401780b701ae003c03b80bf00f6053c0e28d6701fa10341c184f11a4d003e00080c1005d00260128cb48007000406d80030002036c09f8009001e03741eb8d5b0dc61b9c5d9865700aa0036019800c8013000406d813f117602dc019810701ce195c3738221014d000e09f8d5b0dc62ecc6af816101621b9c32080030012014c45d8183020e01bc05681ff019d014e09f8d5b0dc62ecc6af817901621bb433986e70cae1904241800f01b203741eb805300ab26cc0c1405381aa002400181071b02060444d806f01d20e5c13181ff03f60a7c668402b8002280406d40278222387406e401b800210540804015858a0acc08e812a801b041c07340078316361a000c00d000203d4003400d802a006c01e800d000e000420a8c5901b2025423e845a8037000400380f5001a001c0008cc1021d00560008007001a033407a847b0269003604080910a22003400a801b004e359420a86e315be01ca013c01b013e020200dc00d000e00040408cc105323164335809d01b900560008171000d00361af808107de00040038cc1002a003405081471db634b400f83c518b2037409e817f0e16199c32680ab044d001e62c807101020fbc003800519e6199c335864d0036134c03d401b800202046b78d71024e01fc084400798b201c400080071ae2032c01f809b078a35bc24180df031e022400d8df704de036424f80ce8037096c03480fb022604b2003cbcf0906316409f80710002096c04083ef030602dc03a81750336199c5d981230de2001c326866d0c1e36f40a8817d0342014c16a8350800f2f3c08840018102001c11c802b18b203fc62c80270102001c11c80011da60362000c14718b2001c00080a1132a064c610801b003e057c18e81f11caa020411c8ed3016e033c06e84ad0e1a105432483970736314c35a80b5190232e41c88463093a17dc76f402b98b205bc040800700e2363c3248c530cc6009c0b780710002028474480d902c22f3c110818301ba008612b83b10042335a013c055007e001c013802b00ba3164040822f0a220fbc04880051b4e063409f8483076a0e0406e4055800e009c015808111ba144411c83ef00f601540cc402b810223741f78091014239546d382670221009e00380271caa3164040805d019e02dc05c810501b9009e00080a10116009c62c80cf17b633141e28693035e0c2416b402781420344045802718b2033c0b080c900560372013c027000e05ac0404027804e022e003805d8286020202ac0a5001a3cca003cc59011601dc003808107de02c406b8f130cd601540928299001a028a02ac0b1000e047c02e8ed3024208c41d880548117022c0a38bcf01c9022e61081210166120422d81a6810300040408c5901a502060008155010203cc6fb848101dd0206000808b0002035c09e870b17661b8c04040a79b5e0372052c14b03fa02a2051cf330161027e20a8184812b04f406b80cd028e0d5c0d281a90292040c330408b9b5e0592044c23f1d79020659880ee80ff0d7c14c40219bf6148420c8055004204542578529036a06b2010c521083618040fc802103660bcc15240558a420f540af80eb0405000600089cb00a9019e2f78cdc80ab000402a8067179e01fc134800480ff0f5c02382490746349c20d83f1123a26bc6398f410e39019e5e782c703762b640004055800201541f883a3123a378403d816d008e0f5c693871d027e0924206841b1ab631cc3718bb31e82060a02ac00100aa029456c8a1d016d01560008cd7081a316402a81bb058d01565b8800900aa359c05a40658032043a026c1c50215000600c8001009a316413480dc809b0134094848108b6316406c4059891e06da026c05900020fb41af804d00ce10545f180650d661ae45da868d17a6134c053850f15be0524118807f0189019e026806b07360e5c1f6841518b2019c1f884d70e3e3bd41188ed3014e03143248c5315bd019e05a8bbf1d59) (ReplayFast.packedGroup 5 0x2b8c005862b0c4e23fa005c9010c5a2482003ccbb0003005c000805d0016272c025400180020064016836f000e1ae45e9801b15bd001e003803706de000401f800d008232e424e801b17c6331c1cb80311a26324408d400d80020064763802c8017123c0b78001003200b42fd800700160104006805715b2017401180291b89003600381070066123c0b9823d045a0172005c007020e00cc09f848f0002006401685fb00162b6402b8ec90479002e0008019005a017400d8214800300040284007804200ba002c03d01e5000e6d7800507b2180428f8545093a150c00c80071c2e001c45d800f02f6316400140058a42001c1ec80050b0a0ea472689c30846135400585410a8a09d4125400b89c230440788156800b001c45d800f02f600641ec800b001a1274001c69f004e00dc0018005058e04f46728415009e0e6c0dc846f1a05003601380370a8a17dc00182c70736009c1428cec8017001c45d800f02f6009c1ec867d037e051400e801f1cd203040088455001a004c27880f100e6038400580b2802715042a2849304ea13a4301849b0b260b14159811d033d003622a800d0a82151424982750c0618cc00a815d0936139c07c400d88aa12d42548ceb001a172416282b3023a112a008c1cd015e04c2006c45502ba04bc67582b9055603dc66940078002001a005c13f082a088437386410cae0032003c01900a100060008007004203445eb8038800f0004003802d0a92002c0208045002234c2005c03b000e00b40008021001600bc0ff80350a92064c0a3801f008e017400d813d01ae14840ca822b11860bc40468ed903861aea000c007005a03d4003802d007e00041bd8038800f1444015805d06be316402b8007028e2f140254007800e0104009802b00ba316402b80450a92318c1e281af1a6e32240ec82f1093a0232015c0071d4a0102009cc59000e01040228edb1d4a012c00d802a800f008401780350026002c0038c5900ae017424f801b00be04f40258055037100e6001804a800f0ebc693840d00a6011c009800b1db6012c09f8007002d004e01c801300b900e612d802104cd004e00d8012801b00e40ff81071b420032026c16f001e008405e88bb062e2f5c013403b98b2015a014c39b0061000e62c80028047009c00c8023062e003c2a88d84804700840078107003200b401f8027082a04fc011800b00b2005a001c0270052105402b8cbb000500a60138483018d009e02e8cbb00521034084804d18b2009c01d805c809b042402e80650242316464680dd004a2eac0a4804c805300a4021c063024100a6084819100520444030804280d3120c6af814f022d))) (q (q (ReplayFast.packedGroup 4 0xbc47580790011001600280158072139c00a4005800a008c012c01d0001008e2498003005e015200bc0170001001601183cb00020074028800480470004011801d0009008e011833300660094112400785d6001a014c1af0079009e02181a28013009c46f400585d600a2000c003008a2f5c0108009007e17ec06e8481012604f423386e3176633cc76c814905e200ec00280010081015e15982bf0051015602a827f0c561894492405584fe240c30e89008087038c30b8034805b0aac15a8028804f236c31588e080430114013401f80d60082007c01f001d005e00b800e801b1714006401580620052015c02b00060112015c0430056272c016402b808601541d7804d1a4e10340a28e1d00550156610804280130114087400180120002003c0071815014e00380fc80a306f4000404f800e0ac2025c007041901160418000808330ac000403f8132000201ece45000100ee395800080731ac400040379882000201ac725000100ce05d800080630fd4000402f800e15d2016c00701c900ae00380b08053001c1ad402384a20002010c0070445007e0618000803b02fc000401b815e000200bc0bd0001005602d80008027001c15782ba802308cc00886270c4218b448440118022189431589268023241430e8906801b000403381768017) (ReplayFast.packedGroup 3 0xadc16180050006071c0108037044a0bf46518047130d001e17380070026007c00b4007800a0c1c1738001001e007c0f481eb04490016000801d000e015c009800505ce013c01680170052007a003c0030002001c002800909ee13cc0058001003a124a004c001003a1c740104007875e007401040058002007400280070012124c005827500060084017804707ae0032004c4930021001e0038005000600846108305006a00bc24982851c8609ea003c337009e31640b34005800200140048189000d0026000801d00060004002801b00420f5c013801500450016000801d000a185c0158493050a012c00180351d26)) (q (ReplayFast.packedGroup 2 0x400e8003000e001400585b30011002e003800b000600840248e528017000c00380050b5e00262678604800f001c000801d000a00640e38031004231641eb81ca800f001c002802b000600bc01282850926008461083130521001e0028c07004a001c00482ef000600bc24980848013005c00f81e903d6) (ReplayFast.packedGroup 1 0x10006013462c80690189000e00280070002000c0178052800f000400c80451396042a002c0e10003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24276 : (runProg 6 (evenMask 217) (s24276,get4 s24276 0) p24276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u70 Z1129 70) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4500 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,Z6590,Z1003,Z1003⟩,(R u57 Z2067 57),(R u94 Z3193 94)⟩,⟨⟨Z186,(R (R Z4753 u8 8) u86 86),Z186,Z186⟩,⟨(R Z1248 u86 86),(R (R Z6862 u104 104) u128 128),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u47 (R u46 Z2438 46) 47),Z3515⟩,⟨⟨Z560,(R Z5748 u56 56),Z560,Z560⟩,⟨(R u85 Z1493 85),Z7353,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2693 116),Z3780⟩,⟨⟨(R Z803 u8 8),Z6246,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1762,Z7738,Z1762,Z1762⟩,(R u121 Z2934 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),Z6733,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z2194 u44 44),Z3270⟩,⟨⟨Z300,(R Z4862 u8 8),Z300,Z300⟩,⟨(R u94 Z1344 94),(R Z7074 u104 104),(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2561,Z3589⟩,⟨⟨Z621,(R Z5869 u56 56),Z621,Z621⟩,⟨Z1553,Z7408,Z1553,Z1553⟩,(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨⟨Z824,Z6310,Z824,Z824⟩,(R (R Z1842 u44 44) u52 52),(R u57 Z2953 57),Z4232⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4628,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1177 85),Z6777,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2266 108),Z3353⟩,⟨⟨(R u70 Z382 70),(R Z5053 u56 56),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u91 Z1390 91),(R Z7129 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2584,Z3645⟩,⟨⟨(R u70 Z699 70),Z5995,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1596 91),Z7459,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2802 u86 86),Z3881⟩,⟨⟨Z898,Z6364,Z898,Z898⟩,(R u101 Z1890 101),(R u57 (R u27 Z3015 27) 57),Z4308⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,Z6820,Z1206,Z1206⟩,(R u46 Z2348 46),Z3441⟩,⟨⟨(R u10 Z475 10),(R Z5413 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1422 91),(R Z7299 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2674 116),Z3722⟩,⟨⟨Z764,Z6122,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7538 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2853,(R Z4032 u8 8)⟩,⟨⟨Z936,(R Z6464 u104 104),Z936,Z936⟩,(R u37 Z1961 37),(R u57 Z3118 57),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),(R Z6618 u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u121 Z2106 121),(R u47 Z3219 47)⟩,⟨⟨Z190,(R Z4762 u8 8),Z190,Z190⟩,⟨Z1252,Z7053,Z1252,Z1252⟩,(R u47 Z2445 47),Z3550⟩,⟨⟨(R u10 Z577 10),Z5752,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u94 Z1532 94),(R Z7361 u128 128),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u116 Z2697 116),Z3792⟩,⟨⟨Z811,Z6255,Z811,Z811⟩,⟨Z1787,(R Z7746 u104 104),Z1787,Z1787⟩,(R u121 Z2939 121),Z4148⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4580,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6739,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R u108 Z2250 108),Z3277⟩,⟨⟨(R Z324 u8 8),(R Z4869 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1377 27),Z7083,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2568 116),Z3613⟩,⟨⟨(R Z644 u45 45),Z5958,(R Z644 u45 45),(R Z644 u45 45)⟩,⟨(R u27 Z1560 27),Z7425,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3841⟩,⟨⟨Z829,Z6314,Z829,Z829⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2974 121),Z4252⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4648,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,Z6783,Z1183,Z1183⟩,(R u108 Z2270 108),Z3384⟩,⟨⟨(R u70 Z390 70),(R Z5095 u86 86),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1394,(R Z7137 u104 104),Z1394,Z1394⟩,Z2592,Z3665⟩,⟨⟨Z724,(R Z5999 u104 104),Z724,Z724⟩,⟨Z1615,(R (R Z7467 u104 104) u128 128),Z1615,Z1615⟩,Z2806,(R Z3976 u8 8)⟩,⟨⟨Z906,(R Z6372 u104 104),Z906,Z906⟩,(R u101 Z1895 101),(R u121 (R u91 Z3041 91) 121),(R Z4332 u86 86)⟩⟩,⟨⟨⟨Z139,Z4704,Z139,Z139⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6828 u128 128),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3447⟩,⟨⟨(R u10 Z482 10),(R (R Z5505 u56 56) u86 86),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1426 91),Z7308,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2679 116),Z3746⟩,⟨⟨(R Z774 u111 111),Z6134,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7643,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2857,(R Z4040 u8 8)⟩,⟨⟨(R u91 Z964 91),Z6533,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1971 37),(R u121 Z3137 121),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4539 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1025 116),(R Z6624 u104 104),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u46 (R u10 Z2124 10) 46),Z3233⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4789 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7059,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2455,Z3568⟩,⟨⟨(R u108 Z598 108),(R Z5819 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1539 94),(R Z7369 u128 128),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u37 Z2703 37),Z3813⟩,⟨⟨Z815,(R Z6263 u104 104),Z815,Z815⟩,⟨Z1814,(R Z7768 u128 128),Z1814,Z1814⟩,(R u121 Z2944 121),Z4180⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨Z1148,(R Z6747 u128 128),Z1148,Z1148⟩,(R u108 Z2255 108),Z3317⟩,⟨⟨Z336,(R Z4887 u8 8),Z336,Z336⟩,⟨(R u91 Z1381 91),Z7093,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2574,Z3620⟩,⟨⟨(R Z666 u69 69),Z5974,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),(R Z7433 u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2762,Z3861⟩,⟨⟨(R u65 Z866 65),(R Z6320 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z1859 108),(R u121 Z2978 121),Z4276⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4659 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1188 85),Z6791,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2274 108),Z3390⟩,⟨⟨(R Z404 u104 104),(R (R Z5218 u56 56) u86 86),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1398 27),(R Z7149 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2619 u52 52),Z3689⟩,⟨⟨Z729,Z6019,Z729,Z729⟩,⟨(R Z1628 u30 30),Z7502,(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R Z2827 u56 56),(R Z3984 u8 8)⟩,⟨⟨Z924,Z6454,Z924,Z924⟩,(R u101 Z1901 101),(R (R Z3076 u44 44) u52 52),(R (R Z4355 u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4719 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1234,Z6846,Z1234,Z1234⟩,(R u47 Z2392 47),Z3472⟩,⟨⟨(R u27 Z518 27),(R Z5634 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,Z7317,Z1447,Z1447⟩,(R u116 Z2685 116),Z3752⟩,⟨⟨Z780,Z6158,Z780,Z780⟩,⟨Z1726,(R Z7651 u128 128),Z1726,Z1726⟩,(R u116 Z2892 116),Z4072⟩,⟨⟨(R u91 Z980 91),(R Z6538 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1996 101),(R u121 Z3144 121),(R Z4456 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4552,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1030 116),(R (R Z6628 u104 104) u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2145 108),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u70 (R Z295 u69 69) 70),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7068,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2516 121),Z3575⟩,⟨⟨(R u108 Z610 108),(R Z5849 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7399,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,(R Z2722 u21 21),Z3818⟩,⟨⟨Z820,Z6295,Z820,Z820⟩,⟨Z1819,(R Z7795 u128 128),Z1819,Z1819⟩,(R u57 Z2949 57),Z4212⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4612,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1158,Z6769,Z1158,Z1158⟩,(R u108 Z2261 108),Z3339⟩,⟨⟨(R Z350 u69 69),Z4946,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1385 91),(R Z7110 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2580 116),Z3637⟩,⟨⟨(R u10 Z672 10),Z5991,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1586 91),Z7451,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2779 u38 38) u56 56),Z3866⟩,⟨⟨Z887,Z6343,Z887,Z887⟩,(R u37 Z1881 37),(R u121 Z2982 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,(R Z6798 u104 104),Z1199,Z1199⟩,(R (R Z2325 u110 110) u111 111),Z3417⟩,⟨⟨(R Z455 u74 74),Z5366,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1402 27),Z7293,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2627 116),Z3694⟩,⟨⟨(R u47 Z744 47),Z6108,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1649,Z7528,Z1649,Z1649⟩,Z2837,(R Z4008 u8 8)⟩,⟨⟨(R Z932 u86 86),Z6460,(R Z932 u86 86),(R Z932 u86 86)⟩,(R u101 (R u70 Z1941 70) 101),Z3105,Z4380⟩⟩,⟨⟨⟨Z172,Z4732,Z172,Z172⟩,⟨Z1244,Z6854,Z1244,Z1244⟩,(R u47 (R Z2406 u45 45) 47),Z3495⟩,⟨⟨(R u91 Z548 91),Z5735,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1477 94),(R Z7335 u104 104),(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R u116 Z2689 116),Z3757⟩,⟨⟨(R Z798 u8 8),Z6236,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1737 u38 38),(R Z7665 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2929 57),Z4096⟩,⟨⟨Z992,Z6564,Z992,Z992⟩,(R (R Z2033 u8 8) u38 38),(R u46 Z3166 46),Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4508,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z6592,Z1006,Z1006⟩,(R u121 Z2093 121),(R u94 Z3202 94)⟩,⟨⟨Z187,(R Z4758 u8 8),Z187,Z187⟩,⟨(R Z1249 u86 86),Z6881,(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u47 (R u46 Z2439 46) 47),Z3539⟩,⟨⟨Z565,(R Z5749 u56 56),Z565,Z565⟩,⟨(R u94 Z1527 94),(R Z7354 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2694 116),Z3784⟩,⟨⟨Z805,Z6248,Z805,Z805⟩,⟨Z1763,Z7739,Z1763,Z1763⟩,(R u121 Z2935 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z6734,Z1036,Z1036⟩,(R u108 Z2198 108),Z3271⟩,⟨⟨(R Z321 u8 8),(R Z4863 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,Z7079,Z1348,Z1348⟩,(R Z2562 u52 52),Z3591⟩,⟨⟨(R Z640 u45 45),(R Z5870 u56 56),(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u27 Z1554 27),Z7409,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3830⟩,⟨⟨Z826,Z6311,Z826,Z826⟩,(R u108 Z1846 108),(R u57 Z2954 57),(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4636 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1178 85),(R Z6778 u128 128),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2267 108),Z3355⟩,⟨⟨Z384,(R Z5073 u86 86),Z384,Z384⟩,⟨(R u91 Z1391 91),Z7134,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2585,Z3658⟩,⟨⟨(R u94 Z700 94),Z5996,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1597 91),(R Z7460 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2803 u86 86),Z3883⟩,⟨⟨Z901,Z6366,Z901,Z901⟩,(R u101 Z1891 101),(R u121 (R u91 Z3029 91) 121),Z4312⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,(R Z6821 u104 104),Z1212,Z1212⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3443⟩,⟨⟨(R u10 Z478 10),(R Z5414 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1423 91),Z7304,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2675 116),Z3742⟩,⟨⟨Z771,Z6129,Z771,Z771⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7543 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2854,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨(R u27 Z941 27),Z6482,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1962 37),(R u57 Z3123 57),(R Z4408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4528,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z6619 u104 104),Z1018,Z1018⟩,(R u121 Z2109 121),Z3220⟩,⟨⟨Z191,(R Z4766 u8 8),Z191,Z191⟩,⟨(R Z1253 u86 86),Z7054,(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u46 Z2449 46),Z3551⟩,⟨⟨(R u10 Z579 10),(R Z5770 u56 56),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u94 Z1533 94),(R Z7362 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u116 Z2698 116),Z3809⟩,⟨⟨Z812,Z6256,Z812,Z812⟩,⟨Z1788,(R (R Z7747 u104 104) u128 128),Z1788,Z1788⟩,(R u121 Z2940 121),Z4156⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z6740 u104 104),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R u108 Z2252 108),Z3280⟩,⟨⟨Z326,(R Z4874 u8 8),Z326,Z326⟩,⟨(R u91 Z1378 91),Z7085,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u116 Z2570 116),Z3614⟩,⟨⟨Z645,Z5966,Z645,Z645⟩,⟨(R u27 Z1565 27),(R Z7426 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨⟨Z830,Z6315,Z830,Z830⟩,(R u108 Z1853 108),(R u121 Z2975 121),(R Z4256 u86 86)⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨Z1184,Z6784,Z1184,Z1184⟩,(R u108 Z2271 108),Z3385⟩,⟨⟨(R u70 Z391 70),(R (R Z5098 u56 56) u86 86),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u27 Z1395 27),Z7142,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2594,Z3666⟩,⟨⟨Z726,(R Z6000 u104 104),Z726,Z726⟩,⟨Z1616,Z7486,Z1616,Z1616⟩,Z2819,(R Z3977 u8 8)⟩,⟨⟨Z908,Z6390,Z908,Z908⟩,(R u101 Z1896 101),Z3052,(R Z4336 u86 86)⟩⟩,⟨⟨⟨Z141,Z4708,Z141,Z141⟩,⟨(R (R Z1227 u8 8) u56 56),Z6839,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u46 (R Z2355 u38 38) 46),Z3449⟩,⟨⟨(R u10 Z483 10),(R Z5568 u56 56),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1427 91),Z7310,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2680 116),Z3747⟩,⟨⟨(R Z775 u111 111),Z6136,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7644 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2858,(R Z4044 u8 8)⟩,⟨⟨(R u91 Z967 91),Z6534,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u47 (R u37 Z1972 37) 47),(R u121 Z3138 121),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4540 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,(R (R Z6625 u104 104) u128 128),Z1027,Z1027⟩,(R u46 Z2134 46),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4800 u8 8) u86 86),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7060 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3570⟩,⟨⟨(R u108 Z600 108),(R Z5839 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1542 94),(R Z7374 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u37 Z2706 37),Z3814⟩,⟨⟨Z817,(R Z6264 u104 104),Z817,Z817⟩,⟨Z1815,(R Z7773 u104 104),Z1815,Z1815⟩,(R u121 Z2945 121),Z4184⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4600,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1154,Z6764,Z1154,Z1154⟩,(R u108 Z2256 108),Z3319⟩,⟨⟨(R Z347 u69 69),(R (R Z4894 u8 8) u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1382 91),(R Z7094 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2577,Z3632⟩,⟨⟨(R Z669 u69 69),Z5982,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1580 91),Z7444,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2771,Z3862⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6338,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u116 Z1860 116),(R u121 Z2979 121),Z4280⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4660 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1189 85),(R Z6792 u128 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2275 108),Z3412⟩,⟨⟨Z406,Z5241,Z406,Z406⟩,⟨(R u27 Z1399 27),(R Z7150 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2621 116),Z3690⟩,⟨⟨(R u47 Z733 47),Z6020,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R Z1629 u30 30),(R Z7504 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2829 u56 56),(R (R Z3991 u8 8) u86 86)⟩,⟨⟨Z929,Z6455,Z929,Z929⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z3077 u44 44) u52 52),(R (R Z4356 u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4720 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1235,(R Z6847 u128 128),Z1235,Z1235⟩,(R u47 Z2401 47),Z3475⟩,⟨⟨(R u27 Z522 27),(R Z5689 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1469 u21 21) u30 30),Z7318,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2686 116),Z3754⟩,⟨⟨Z783,Z6233,Z783,Z783⟩,⟨(R Z1733 u38 38),(R Z7652 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u116 Z2898 116),Z4080⟩,⟨⟨Z985,(R Z6540 u104 104),Z985,Z985⟩,(R u101 Z1997 101),(R u121 Z3150 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4556,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1031 116),Z6702,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u108 Z2157 108),Z3265⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u86 86),(R Z4828 u8 8),(R (R u70 (R Z296 u69 69) 70) u86 86),(R (R u70 (R Z296 u69 69) 70) u86 86)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7070,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2537,Z3577⟩,⟨⟨(R u108 Z611 108),Z5850,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1549 94),Z7401,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u101 Z2729 101),Z3820⟩,⟨⟨Z821,Z6296,Z821,Z821⟩,⟨Z1822,(R Z7815 u104 104),Z1822,Z1822⟩,(R u57 Z2950 57),Z4220⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4616,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1170 u21 21),Z6770,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2262 108),Z3341⟩,⟨⟨(R Z352 u69 69),(R Z4960 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1387 91),Z7116,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2581 116),Z3639⟩,⟨⟨(R u46 Z675 46),Z5992,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1590 91),(R Z7452 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2790,Z3868⟩,⟨⟨Z888,Z6344,Z888,Z888⟩,(R u37 Z1883 37),(R u57 (R u27 Z3003 27) 57),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4676,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z6804,Z1201,Z1201⟩,(R u46 Z2341 46),Z3420⟩,⟨⟨(R u10 Z463 10),(R Z5369 u56 56),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1403 27),Z7295,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2630 116),Z3696⟩,⟨⟨Z752,Z6110,Z752,Z752⟩,⟨(R Z1657 u128 128),Z7529,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2839,(R Z4012 u8 8)⟩,⟨⟨Z933,(R Z6461 u104 104),Z933,Z933⟩,Z1958,(R u57 Z3106 57),Z4384⟩⟩,⟨⟨⟨Z174,(R Z4733 u8 8),Z174,Z174⟩,⟨Z1245,(R Z6855 u128 128),Z1245,Z1245⟩,(R u47 (R Z2408 u45 45) 47),Z3508⟩,⟨⟨(R u91 Z550 91),Z5736,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z7340,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u116 Z2690 116),Z3763⟩,⟨⟨(R Z799 u8 8),Z6237,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1759,(R (R Z7666 u104 104) u128 128),Z1759,Z1759⟩,(R u121 Z2930 121),Z4100⟩,⟨⟨Z995,(R Z6568 u128 128),Z995,Z995⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u46 Z3172 46),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4516,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1011 u52 52),(R Z6600 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u121 Z2096 121),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z188,(R Z4759 u8 8),Z188,Z188⟩,⟨(R Z1250 u86 86),(R Z6882 u128 128),(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R u47 Z2443 47),Z3545⟩,⟨⟨(R u10 Z567 10),Z5750,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u94 Z1529 94),Z7359,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u116 Z2695 116),Z3786⟩,⟨⟨Z807,Z6253,Z807,Z807⟩,⟨Z1765,(R Z7740 u128 128),Z1765,Z1765⟩,(R u121 Z2936 121),Z4124⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4573 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6736,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R u108 Z2205 108),Z3274⟩,⟨⟨(R Z322 u8 8),(R (R Z4864 u8 8) u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1357 u74 74),Z7080,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R Z2563 u52 52),Z3593⟩,⟨⟨(R Z642 u45 45),(R Z5871 u56 56),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u27 Z1558 27),(R Z7410 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3835⟩,⟨⟨Z827,Z6312,Z827,Z827⟩,(R u116 Z1847 116),(R u57 Z2955 57),Z4244⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4640,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1181,Z6779,Z1181,Z1181⟩,(R u108 Z2268 108),Z3359⟩,⟨⟨Z385,Z5081,Z385,Z385⟩,⟨(R u91 Z1392 91),Z7135,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2586,Z3661⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R Z5997 u104 104),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u91 Z1598 91),(R Z7465 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2804 u86 86),Z3886⟩,⟨⟨Z904,Z6368,Z904,Z904⟩,(R u101 Z1892 101),(R u121 (R u91 Z3038 91) 121),(R Z4320 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4696 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6826,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3445⟩,⟨⟨(R u10 Z480 10),(R (R Z5469 u56 56) u86 86),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1424 91),Z7305,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2677 116),Z3743⟩,⟨⟨(R Z772 u111 111),Z6130,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7544 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2855,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u27 Z945 27),(R Z6490 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u47 (R u37 Z1969 37) 47),(R u121 Z3132 121),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4532,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1019 116),(R Z6620 u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2117,(R u47 Z3221 47)⟩,⟨⟨Z192,(R Z4778 u8 8),Z192,Z192⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7056,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 Z2450 46),Z3563⟩,⟨⟨(R Z590 u44 44),Z5773,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1536 94),Z7367,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u116 Z2699 116),Z3810⟩,⟨⟨Z813,Z6260,Z813,Z813⟩,⟨Z1812,Z7766,Z1812,Z1812⟩,(R u121 Z2941 121),Z4164⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4588,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6745,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2253 108),Z3283⟩,⟨⟨Z332,(R (R Z4879 u8 8) u56 56),Z332,Z332⟩,⟨(R u91 Z1379 91),Z7086,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u116 Z2571 116),Z3616⟩,⟨⟨Z656,Z5970,Z656,Z656⟩,⟨(R u27 Z1566 27),Z7431,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2753,Z3858⟩,⟨⟨(R u65 Z859 65),Z6316,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u116 Z1854 116),(R u121 Z2976 121),Z4264⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1186 85),(R Z6785 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2272 108),Z3386⟩,⟨⟨(R u70 Z393 70),Z5202,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u27 Z1396 27),Z7143,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2616 u52 52),Z3668⟩,⟨⟨Z727,Z6017,Z727,Z727⟩,⟨Z1626,(R Z7487 u128 128),Z1626,Z1626⟩,Z2821,(R Z3979 u8 8)⟩,⟨⟨Z909,Z6396,Z909,Z909⟩,(R u101 Z1898 101),(R (R Z3073 u44 44) u52 52),(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z4712 u56 56),Z161,Z161⟩,⟨Z1232,(R Z6840 u104 104),Z1232,Z1232⟩,(R u47 Z2388 47),Z3469⟩,⟨⟨(R u10 Z484 10),(R Z5583 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1428 91),Z7311,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2682 116),Z3749⟩,⟨⟨(R Z776 u111 111),(R Z6138 u104 104),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7649,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2886 116),(R Z4048 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6535,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u47 (R u37 Z1973 37) 47),(R u121 Z3142 121),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4544,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1028 116),(R (R Z6626 u104 104) u128 128),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u46 (R u10 Z2135 10) 46),(R Z3259 u128 128)⟩,⟨⟨(R u70 Z288 70),(R (R Z4803 u8 8) u86 86),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7065,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u57 Z2490 57),Z3572⟩,⟨⟨Z608,(R Z5847 u56 56),Z608,Z608⟩,⟨(R u94 Z1545 94),(R Z7375 u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u37 Z2712 37),Z3816⟩,⟨⟨Z818,Z6282,Z818,Z818⟩,⟨Z1817,(R Z7774 u104 104),Z1817,Z1817⟩,Z2946,Z4188⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4604,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,Z6765,Z1156,Z1156⟩,(R u108 Z2259 108),Z3321⟩,⟨⟨(R Z348 u69 69),Z4905,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1383 91),Z7108,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u116 Z2578 116),Z3633⟩,⟨⟨(R Z670 u69 69),Z5989,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1584 91),(R Z7445 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2774 u38 38) u56 56),Z3863⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6340,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2980 121),Z4284⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4664,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1190 85),Z6796,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u101 Z2320 101),Z3413⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5294 u56 56),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1400 27),(R (R Z7151 u104 104) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2623 116),Z3691⟩,⟨⟨(R u47 Z739 47),Z6022,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 Z1635 94),Z7522,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R Z2830 u56 56),(R Z3996 u8 8)⟩,⟨⟨(R Z930 u86 86),Z6456,(R Z930 u86 86),(R Z930 u86 86)⟩,(R u101 Z1937 101),(R u116 (R u108 Z3092 108) 116),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4724,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1236,(R Z6848 u104 104),Z1236,Z1236⟩,(R u47 (R Z2403 u45 45) 47),Z3489⟩,⟨⟨(R u27 Z531 27),Z5710,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u30 30),Z7333,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2687 116),Z3755⟩,⟨⟨Z784,Z6234,Z784,Z784⟩,⟨(R Z1734 u38 38),(R Z7659 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2909 u104 104) u128 128),Z4084⟩,⟨⟨Z989,Z6558,Z989,Z989⟩,(R u101 Z2000 101),Z3155,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1033 116),(R Z6706 u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R Z2168 u74 74) u110 110),Z3267⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u86 86),(R Z4859 u8 8),(R (R u70 (R Z297 u69 69) 70) u86 86),(R (R u70 (R Z297 u69 69) 70) u86 86)⟩,⟨Z1307,Z7072,Z1307,Z1307⟩,Z2541,Z3578⟩,⟨⟨(R Z612 u74 74),Z5851,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7402,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u101 Z2732 101),Z3822⟩,⟨⟨Z822,Z6302,Z822,Z822⟩,⟨Z1825,(R (R Z7816 u104 104) u128 128),Z1825,Z1825⟩,(R u57 Z2951 57),Z4224⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1175 85),(R Z6771 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2263 108),Z3351⟩,⟨⟨(R u70 Z380 70),(R Z4987 u56 56),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u91 Z1388 91),(R Z7117 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2582 116),Z3641⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z5993,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1591 91),(R Z7453 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2800,Z3875⟩,⟨⟨Z894,(R Z6346 u128 128),Z894,Z894⟩,(R (R (R u37 Z1888 37) u38 38) u45 45),(R u57 (R u27 Z3012 27) 57),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4680 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,(R Z6805 u128 128),Z1202,Z1202⟩,(R u46 Z2342 46),Z3432⟩,⟨⟨(R u10 Z471 10),(R Z5378 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1404 27),Z7297,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2639,Z3719⟩,⟨⟨Z755,Z6112,Z755,Z755⟩,⟨Z1659,(R Z7530 u128 128),Z1659,Z1659⟩,Z2841,(R Z4024 u8 8)⟩,⟨⟨(R Z934 u86 86),(R Z6462 u104 104),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u37 Z1959 37),(R u57 Z3112 57),Z4388⟩⟩,⟨⟨⟨Z178,(R Z4744 u8 8),Z178,Z178⟩,⟨Z1246,(R Z6860 u104 104),Z1246,Z1246⟩,Z2435,Z3509⟩,⟨⟨(R u91 Z554 91),Z5737,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z7341,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u116 Z2691 116),Z3775⟩,⟨⟨(R Z801 u8 8),Z6239,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1760,(R Z7687 u128 128),Z1760,Z1760⟩,(R u121 Z2931 121),(R Z4108 u56 56)⟩,⟨⟨Z1000,(R Z6570 u104 104),Z1000,Z1000⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u46 Z3175 46),Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4520,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1013 u52 52),(R Z6617 u104 104),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u121 Z2102 121),Z3211⟩,⟨⟨Z189,(R Z4761 u8 8),Z189,Z189⟩,⟨(R Z1251 u86 86),(R Z6883 u128 128),(R Z1251 u86 86),(R Z1251 u86 86)⟩,(R u47 Z2444 47),Z3546⟩,⟨⟨(R u10 Z576 10),Z5751,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u94 Z1530 94),Z7360,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u116 Z2696 116),Z3789⟩,⟨⟨Z808,Z6254,Z808,Z808⟩,⟨Z1773,(R Z7745 u104 104),Z1773,Z1773⟩,(R u121 Z2937 121),Z4140⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4576 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z6738,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,(R Z2222 u111 111),Z3276⟩,⟨⟨(R Z323 u8 8),(R Z4865 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1364 27),(R Z7081 u128 128),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R Z2565 u52 52),Z3596⟩,⟨⟨(R Z643 u45 45),Z5872,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u27 Z1559 27),Z7424,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3839⟩,⟨⟨Z828,Z6313,Z828,Z828⟩,Z1848,(R u121 Z2973 121),Z4248⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1182,Z6781,Z1182,Z1182⟩,(R u108 Z2269 108),Z3382⟩,⟨⟨Z387,(R Z5090 u86 86),Z387,Z387⟩,⟨(R u91 Z1393 91),(R Z7136 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2587,Z3663⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R Z5998 u104 104),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨Z1606,(R Z7466 u104 104),Z1606,Z1606⟩,(R Z2805 u86 86),Z3891⟩,⟨⟨Z905,(R Z6370 u104 104),Z905,Z905⟩,(R u101 Z1894 101),(R u121 (R u91 Z3040 91) 121),(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4700,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6827,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3446⟩,⟨⟨(R u10 Z481 10),(R (R Z5490 u56 56) u86 86),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1425 91),(R Z7306 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2678 116),Z3745⟩,⟨⟨(R Z773 u111 111),Z6131,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7545 u104 104) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2856,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u27 Z954 27),(R Z6492 u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1970 37),(R u121 Z3136 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4536,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1022 116),(R Z6622 u104 104),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u46 Z2122 46),(R u47 Z3231 47)⟩,⟨⟨Z193,(R (R Z4784 u8 8) u86 86),Z193,Z193⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 Z2451 46),Z3564⟩,⟨⟨Z596,(R Z5798 u56 56),Z596,Z596⟩,⟨(R u94 Z1538 94),Z7368,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2700,Z3811⟩,⟨⟨Z814,(R Z6262 u104 104),Z814,Z814⟩,⟨Z1813,(R Z7767 u128 128),Z1813,Z1813⟩,(R u121 Z2943 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4592,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1108,Z6746,Z1108,Z1108⟩,(R u108 Z2254 108),(R Z3288 u56 56)⟩,⟨⟨Z335,(R (R Z4885 u8 8) u56 56),Z335,Z335⟩,⟨(R u91 Z1380 91),(R Z7087 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2573,Z3619⟩,⟨⟨(R Z665 u69 69),Z5972,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),Z7432,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2760,Z3859⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6318 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2977 121),Z4272⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4657 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1187 85),Z6790,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2273 108),Z3388⟩,⟨⟨Z396,(R Z5215 u86 86),Z396,Z396⟩,⟨(R u27 Z1397 27),(R Z7144 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2618 u52 52),Z3670⟩,⟨⟨(R u47 Z728 47),Z6018,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1627 u30 30),(R Z7488 u128 128),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2824,(R Z3980 u8 8)⟩,⟨⟨Z918,Z6453,Z918,Z918⟩,(R u101 Z1899 101),(R Z3074 u52 52),(R (R Z4353 u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4716 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1233,Z6845,Z1233,Z1233⟩,(R u47 Z2389 47),Z3470⟩,⟨⟨(R u10 Z485 10),Z5601,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1429 91),(R Z7312 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2684 116),Z3750⟩,⟨⟨Z777,(R Z6140 u104 104),Z777,Z777⟩,⟨Z1712,Z7650,Z1712,Z1712⟩,Z2889,Z4052⟩,⟨⟨(R u91 Z973 91),Z6536,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1974 37),(R u121 Z3143 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1029,(R (R Z6627 u104 104) u128 128),Z1029,Z1029⟩,(R u46 (R u10 Z2136 10) 46),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u86 86),(R (R Z4807 u8 8) u86 86),(R (R u70 (R Z294 u69 69) 70) u86 86),(R (R u70 (R Z294 u69 69) 70) u86 86)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7066,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2499 57),Z3574⟩,⟨⟨(R u108 Z609 108),(R Z5848 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z7376 u104 104) u128 128),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u37 Z2714 37),Z3817⟩,⟨⟨Z819,Z6293,Z819,Z819⟩,⟨Z1818,(R (R Z7775 u104 104) u128 128),Z1818,Z1818⟩,(R u57 Z2948 57),Z4192⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4608 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,Z6767,Z1157,Z1157⟩,(R u108 Z2260 108),Z3327⟩,⟨⟨(R Z349 u69 69),(R Z4937 u86 86),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1384 91),Z7109,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 Z2579 116),Z3635⟩,⟨⟨Z671,Z5990,Z671,Z671⟩,⟨(R u91 Z1585 91),Z7450,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2776 u38 38) u56 56),Z3864⟩,⟨⟨Z883,Z6341,Z883,Z883⟩,(R u37 Z1880 37),(R u121 Z2981 121),Z4288⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z6797,Z1193,Z1193⟩,(R u101 Z2322 101),Z3415⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5309 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1401 27),(R Z7171 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2626 116),Z3692⟩,⟨⟨(R u47 Z742 47),Z6106,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 Z1646 94),(R Z7523 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R Z2831 u56 56),(R Z4004 u8 8)⟩,⟨⟨(R Z931 u86 86),Z6458,(R Z931 u86 86),(R Z931 u86 86)⟩,(R u101 (R u70 Z1938 70) 101),(R u116 (R u108 Z3098 108) 116),(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4728,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1237,Z6853,Z1237,Z1237⟩,(R u47 (R Z2404 u45 45) 47),Z3491⟩,⟨⟨(R u91 Z544 91),(R Z5734 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7334,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u116 Z2688 116),Z3756⟩,⟨⟨Z796,Z6235,Z796,Z796⟩,⟨(R Z1735 u38 38),(R Z7664 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2915 57),Z4088⟩,⟨⟨Z990,Z6560,Z990,Z990⟩,(R (R Z2032 u38 38) u56 56),Z3158,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),Z6732,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2170,Z3268⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),(R Z4861 u8 8),(R (R u70 (R Z298 u69 69) 70) u86 86),(R (R u70 (R Z298 u69 69) 70) u86 86)⟩,⟨(R Z1329 u30 30),Z7073,(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2560,Z3579⟩,⟨⟨Z618,Z5852,Z618,Z618⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z7403 u104 104),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u101 Z2734 101),Z3823⟩,⟨⟨Z823,Z6309,Z823,Z823⟩,⟨Z1831,(R (R Z7817 u104 104) u128 128),Z1831,Z1831⟩,(R u57 Z2952 57),Z4228⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4624,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u85 Z1176 85),Z6776,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2265 108),Z3352⟩,⟨⟨(R u70 Z381 70),(R Z5038 u56 56),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u91 Z1389 91),Z7128,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2583 116),Z3642⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z5994,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1592 91),Z7458,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2801 u86 86),Z3879⟩,⟨⟨Z896,Z6362,Z896,Z896⟩,(R u101 Z1889 101),(R u57 (R u27 Z3014 27) 57),Z4304⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,Z6819,Z1203,Z1203⟩,(R u46 Z2345 46),Z3434⟩,⟨⟨(R u10 Z472 10),(R Z5399 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1421 91),Z7298,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2646,Z3721⟩,⟨⟨Z758,Z6114,Z758,Z758⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7531 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2850,(R Z4028 u8 8)⟩,⟨⟨(R Z935 u86 86),(R Z6463 u104 104),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u47 (R u37 Z1960 37) 47),(R u57 Z3116 57),Z4396⟩⟩,⟨⟨⟨Z184,(R Z4752 u8 8),Z184,Z184⟩,⟨Z1247,(R Z6861 u104 104),Z1247,Z1247⟩,(R u47 (R u46 Z2437 46) 47),Z3512⟩,⟨⟨(R u91 Z557 91),(R Z5747 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),(R Z7342 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2692 116),Z3776⟩,⟨⟨(R Z802 u8 8),Z6240,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1761,(R Z7733 u104 104),Z1761,Z1761⟩,(R u121 Z2933 121),Z4112⟩,⟨⟨Z1001,(R Z6572 u104 104),Z1001,Z1001⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z3180 u30 30),Z4492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24276 ok24276)
