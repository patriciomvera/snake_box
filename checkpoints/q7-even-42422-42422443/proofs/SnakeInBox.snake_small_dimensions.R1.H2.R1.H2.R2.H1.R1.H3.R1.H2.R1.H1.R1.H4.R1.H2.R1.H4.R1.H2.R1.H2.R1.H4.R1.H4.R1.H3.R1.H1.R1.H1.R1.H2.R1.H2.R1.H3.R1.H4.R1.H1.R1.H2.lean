import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s41410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 16577593424) (lf 57349)) (node (lf 88255274378863047984037892) (lf 711654512359882780) (lf 8781650087062056714310) (lf 88255274378863047984037892)) (node (lf 8657575993) (lf 1135030264486920288) (lf 8657575993) (lf 8657575993)) (node (lf 16443547813) (lf 9371810766343270563868) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 3440955) (lf 114358336749576) (lf 6198790635083801870468)) (node (lf 7315365933) (lf 878297596123529256) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 864783497096069160) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 9297969753449839362088) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3375461) (lf 114359544709146) (lf 1237015)) (node (lf 134702859460757) (lf 1026916381881040942) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416773) (lf 1035953268285292644) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 9150422825756193669166) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 107213927612460) (lf 7231970434992514236436) (lf 1302559)) (node (lf 68723839311931) (lf 1080969473014235200) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 7822131141761518780444) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615725) (lf 1135023662652096584) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1335431) (lf 3408153) (lf 806225706689396750) (lf 1335431)) (node (lf 8412526040113757855876) (lf 954870333855924252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 1135033563021803622) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 8855446047466539712540) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198713999) (lf 3293509) (lf 8781316786604770230280) (lf 113811198713999)) (node (lf 3154436111) (lf 1035920282600914984) (lf 3154436111) (lf 3154436111)) (node (lf 14027448519) (lf 1116987275252531244) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 9298239969427482083368) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 122058407919676) (lf 10330428896601853558792)) (node (lf 2023609) (lf 954862086377865268) (lf 2023609) (lf 2023609)) (node (lf 14967038103) (lf 7084252369413516525592) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 954862082686779444) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841503) (lf 123154967126112) (lf 8707601877799440515098) (lf 14966841503)) (node (lf 95509714830349899516968988) (lf 126456924258376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579599) (lf 9150341751067296202780) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 9298239994716249522262) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 936847139790258212) (lf 10000343173)) (node (lf 1384489) (lf 878294296917508126) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 756688309945958424) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136354878750888) (lf 8855193846986918133790) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5570256915) (lf 3178833) (lf 8191291192222633558024) (lf 5570256915)) (node (lf 4362444841) (lf 878307491996762156) (lf 4362444841) (lf 4362444841)) (node (lf 1513271053890756686) (lf 1135006071808557108) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372022478413690945710) (lf 9297969755648862617644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393365) (lf 3252619) (lf 129756331606096) (lf 12416393365)) (node (lf 4362543129) (lf 1144021519816441908) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 6641602569237720039448) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2040055) (lf 1135009369000837178) (lf 2040055) (lf 2040055))) (node (node (lf 15101075615) (lf 702645109250031640) (lf 7305793448880598712356) (lf 15101075615)) (node (lf 139100905971885) (lf 1035944475614822484) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 7822203199355556839452) (lf 15101321425) (lf 15101321425)) (node (lf 70927023841393) (lf 16577003528) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208302727) (lf 3309873) (lf 108863664685126) (lf 11208302727)) (node (lf 3959808045) (lf 1008913529518686238) (lf 3959808045) (lf 3959808045)) (node (lf 876635) (lf 1008892088102420508) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 8486340030305348829214) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801155093) (lf 3195229) (lf 130851414065166) (lf 46732801155093)) (node (lf 1532083) (lf 1135014320024813612) (lf 1532083) (lf 1532083)) (node (lf 102157552558725185994768402) (lf 136349106503752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177937) (lf 8265096202707324796972) (lf 16175177937) (lf 16175177937))) (node (node (lf 6862900449933387776138) (lf 3506559) (lf 7305757407988951777294) (lf 6862900449933387776138)) (node (lf 4094124059) (lf 1135009370007896122) (lf 4094124059) (lf 4094124059)) (node (lf 16846119067) (lf 9298113859841822457880) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 9298113881832055013440) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880117485712) (lf 954870333587488792) (lf 8191246189211708604484) (lf 1008911880117485712)) (node (lf 8523341871) (lf 1117010368419266646) (lf 8523341871) (lf 8523341871)) (node (lf 64328208785445) (lf 9297969746852769595420) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926621089857) (lf 12013748250) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548871) (lf 3293449) (lf 15838576691) (lf 548871)) (node (lf 99517413499043) (lf 774704907143184412) (lf 8707863116264642429008) (lf 99517413499043)) (node (lf 106115624304824) (lf 1035953271707844708) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497435301) (lf 1080949679992668188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 756688309946753158) (lf 3195197) (lf 9127854088) (lf 756688309946753158)) (node (lf 15839232173) (lf 878304193193394216) (lf 15839232173) (lf 15839232173)) (node (lf 129756332400836) (lf 1026913083681701928) (lf 129756332400836) (lf 129756332400836)) (node (lf 8855504637150434525356) (lf 8265006128515753967656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838659603) (lf 3506533) (lf 10335813658) (lf 5838659603)) (node (lf 9002857885867424759956) (lf 1080959577409585198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1117024658647875696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1728691) (lf 9150593962542034059310) (lf 1728691) (lf 1728691))) (node (node (lf 52231030431759) (lf 98965711314996) (lf 8191237155624174780436) (lf 52231030431759)) (node (lf 33539064438813) (lf 1135012668542779456) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 8486213928416270598172) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658067517) (lf 1135030259721961544) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1597579) (lf 3522841) (lf 1071955127135223822) (lf 1597579)) (node (lf 6912532515) (lf 1026906486276390940) (lf 6912532515) (lf 6912532515)) (node (lf 1026937276964839618) (lf 1117024662070427760) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711999717) (lf 8486529180390187106332) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 7231862342004387381256) (lf 7600842263877932630150)) (node (lf 104465350049934) (lf 1116985075893731368) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966972615) (lf 95667175882798) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 9372080988917983051816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261038683667218440) (lf 3260783) (lf 108864805060676) (lf 1261038683667218440)) (node (lf 1564839) (lf 1008913530995081268) (lf 1564839) (lf 1564839)) (node (lf 15101255893) (lf 8486204919017992585240) (lf 15101255893) (lf 15101255893)) (node (lf 16712114357) (lf 9298122882434240004148) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 126453502009446) (lf 7305793443383040573466) (lf 122606218043535)) (node (lf 139101174472891) (lf 136352529055816) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 7084324429206577840156) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 9298276029010826690656) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221666949) (lf 3408169) (lf 1112496872717058108) (lf 13221666949)) (node (lf 3825541157) (lf 810734803673841694) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1008889889079164952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 8412490003615593103390) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3293521) (lf 999873892657643528) (lf 14161191059)) (node (lf 1369129474180087848) (lf 954870334929666092) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 132505178579089) (lf 1080966174814896186) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211053) (lf 9297996777246626889772) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 3449251) (lf 130856782774366) (lf 1269787)) (node (lf 8120639513) (lf 107214866546746) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 6862999526919656341528) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 9298167921729048674362) (lf 2039929) (lf 2039929))) (node (node (lf 12953297041) (lf 774702708119928856) (lf 8781532974780047196196) (lf 12953297041)) (node (lf 9298023808194401697964) (lf 1117009268907638868) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181475939) (lf 8486285986010308657180) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808609) (lf 1112496869227397128) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 135804585246814) (lf 13355835527)) (node (lf 1342130966160048162) (lf 1035935127282958366) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 1116978479159509020) (lf 1794253) (lf 1794253)) (node (lf 62129722662957) (lf 1080950779504295966) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339626131) (lf 3342685) (lf 103364025614356) (lf 99516339626131)) (node (lf 33538661720085) (lf 878300895061114926) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1080980468466057300) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 8855446056262632734764) (lf 958547) (lf 958547))) (node (node (lf 8043618172539877081226) (lf 3342721) (lf 8191246159524894654478) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 105562444988480) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389353557) (lf 8855446045267516456984) (lf 8389353557) (lf 8389353557)) (node (lf 17114833147) (lf 9150593972437638709312) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 1026904287253135384) (lf 8191291225207982391364) (lf 811043)) (node (lf 12953575583) (lf 1144031966183538774) (lf 12953575583) (lf 12953575583)) (node (lf 13134604253569890156580) (lf 8264979100320919928860) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 116061638510497148122693696) (lf 16577232932) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 15972810803) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 878297595318222876) (lf 1062963869859545168) (lf 125906229469349)) (node (lf 680003) (lf 1117018065000661092) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 8855392004271011168284) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1171471) (lf 3375425) (lf 8190993954647226564616) (lf 1171471)) (node (lf 516143) (lf 107213658587176) (lf 516143) (lf 516143)) (node (lf 7449747535) (lf 810742500590780460) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1026913080728682536) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3424615) (lf 114360215797796) (lf 14429642899)) (node (lf 466967) (lf 1135002772938129454) (lf 466967) (lf 466967)) (node (lf 52232641372183) (lf 1144050654458658936) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 837768491569725492) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579287) (lf 105562781081664) (lf 8707754996888236507156) (lf 10671579287)) (node (lf 35738221977629) (lf 116557561364552) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 6346436651858344083484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180221) (lf 1135043453861691464) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3293467) (lf 882803943187972116) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1080971123422527516) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 1144046259834699888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999657) (lf 9150620974244193681436) (lf 16711999657) (lf 16711999657))) (node (node (lf 114908697059465) (lf 3490121) (lf 7305793433487435923464) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 1144006673658003496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 1080959577745129518) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 8264925065921484406828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893333) (lf 3457393) (lf 130855037943876) (lf 10268893333)) (node (lf 2023591) (lf 1035935128759353396) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 6346391613663047041048) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 9298239976024551850036) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671595665) (lf 131954482741360) (lf 8707755000186771390490) (lf 10671595665)) (node (lf 139100906021021) (lf 139651063988296) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 8855211860285916020764) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 9298276037806919712880) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 936856486645727300) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 878307491057238046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 774704907478728732) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960547) (lf 7895990176750040891422) (lf 7449960547) (lf 7449960547))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 84671925010446) (lf 7748434236364146507923)) (node (lf 1369155863667130408) (lf 1026927928967725100) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1080978823360118928) (lf 1008911879311720512) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 70926084186193) (lf 8855301941074556616748) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738724379) (lf 3187075) (lf 15972958318) (lf 50031738724379)) (node (lf 16711622837) (lf 1008913531397734458) (lf 16711622837) (lf 16711622837)) (node (lf 745499) (lf 8486340027006813945880) (lf 745499) (lf 745499)) (node (lf 1693423836756623416) (lf 9298194943326812946490) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 15100747921) (lf 810731505138958360) (lf 8707746011679214305340) (lf 15100747921)) (node (lf 1564735) (lf 1144030866671910996) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 9371729701549977747484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023611969) (lf 1071955126732570632) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3359031) (lf 130853897240686) (lf 1122313)) (node (lf 1417261) (lf 1116999920575774750) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 1008893187614048286) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314407980) (lf 8486511167091189219358) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117110136316053) (lf 3318163) (lf 122055723565076) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 95666840338478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933445) (lf 1135024763506229334) (lf 5704933445) (lf 5704933445)) (node (lf 2023669) (lf 9150620983040286703660) (lf 2023669) (lf 2023669))) (node (node (lf 4093878299) (lf 85771571781660) (lf 7231817312605183361044) (lf 4093878299)) (node (lf 1126004373065261234) (lf 963875882702389312) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402653) (lf 9298239960631389061144) (lf 8389402653) (lf 8389402653)) (node (lf 17114816747) (lf 9150666030031676768320) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528088969251) (lf 1080947482781679640) (lf 8781650085962545086532) (lf 55528088969251)) (node (lf 17114325179) (lf 1035951072684589152) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 9297996768450533867548) (lf 15369789605) (lf 15369789605)) (node (lf 3195139) (lf 16577495108) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 1048627) (lf 1335429)) (node (lf 8412526040113757855906) (lf 878307490923020316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 1144039662764933220) (lf 1859779) (lf 1859779)) (node (lf 13208400242012120989734) (lf 8486466129995403804700) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1216014783430647814) (lf 3178821) (lf 5682263782215928414216) (lf 1216014783430647814)) (node (lf 7449468967) (lf 1008898684836642856) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 1008900884195442732) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 9150593959243499175976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 11006902308) (lf 7895918115861830975622)) (node (lf 1515699) (lf 837768496066019380) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 6346382606463792283672) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 9297996781644673400884) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546511) (lf 116557897359444) (lf 8781650059574266019860) (lf 10671546511)) (node (lf 68723570810925) (lf 123158389325896) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 7084306414808068325404) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105000128700) (lf 9298239993616737894484) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 1112511164086730778) (lf 4630585349)) (node (lf 11745419399) (lf 1135014318951071772) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 1144050657881211000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 9298275991627431346204) (lf 16712081577) (lf 16712081577))) (node (node (lf 1204243) (lf 3244363) (lf 8191246156226359771144) (lf 1204243)) (node (lf 7583686701) (lf 810742500255236140) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 864790094165835828) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 6862999537914772619308) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416393365) (lf 3424627) (lf 129755660517446) (lf 12416393365)) (node (lf 3825639465) (lf 1116999922052169780) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 8264898033328603856920) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 9298023806540972556346) (lf 991351) (lf 991351))) (node (node (lf 12953313433) (lf 138551552508028) (lf 7231970443788607258660) (lf 12953313433)) (node (lf 106115557073053) (lf 1008922877850550356) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838161) (lf 6641611578635998052380) (lf 8657838161) (lf 8657838161)) (node (lf 1148555360443547838) (lf 1466487) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 1062958370958917683) (lf 2617368583)) (node (lf 12416524453) (lf 954870333990141982) (lf 12416524453) (lf 12416524453)) (node (lf 745551) (lf 864776900026302492) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 9297969747952281223198) (lf 1007723) (lf 1007723))) (node (node (lf 46730922074131) (lf 3473751) (lf 108861181181966) (lf 46730922074131)) (node (lf 483379) (lf 1080971124496269356) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 1135012668878323776) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 1008900880974020652) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10404369013426501156891) (lf 3539325) (lf 7305604285601620901902) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 1080966174479351866) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 8265006119719660945432) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 1080969471201968192) (lf 2056315) (lf 2056315))) (node (node (lf 1008893188419813520) (lf 878307490654584856) (lf 8707755018878469062716) (lf 1008893188419813520)) (node (lf 4228341807) (lf 1026938375871692886) (lf 4228341807) (lf 4228341807)) (node (lf 55531981545509) (lf 8264952078723155656732) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889525345) (lf 9530433550) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9740205152082650513412) (lf 3506487) (lf 90169080578056) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 1144021518340046878) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 1144001176435408926) (lf 1925315) (lf 1925315)) (node (lf 139104396091621) (lf 8264916056523206393896) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957885309074) (lf 3473761) (lf 90170288537626) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 963865987097739310) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 1080987065535823968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 9298276000423524368428) (lf 2007219) (lf 2007219))) (node (node (lf 12684861595) (lf 92368641548328) (lf 693635715065659412) (lf 12684861595)) (node (lf 1548349) (lf 1026926277485690944) (lf 1548349) (lf 1548349)) (node (lf 1567320846489042972) (lf 6420178592157042720796) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16846119099) (lf 9372062987713613070400) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894308389) (lf 1134990678310223896) (lf 8707800060372300988486) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 1117015862219309152) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443613413) (lf 8265006121918684200988) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 16577511494) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 14898937907) (lf 286725)) (node (lf 88255274414894044227608580) (lf 878288799225069596) (lf 999907977518104646) (lf 88255274414894044227608580)) (node (lf 11806492703664705601592) (lf 1144037459983581280) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 954848888547246108) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 3506491) (lf 122054918258696) (lf 684626317392527492)) (node (lf 130304812884133) (lf 810740301231980584) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432133) (lf 92368640999464) (lf 14027432133) (lf 14027432133)) (node (lf 139104127393965) (lf 8412553059507934543912) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910035) (lf 3391845) (lf 122056126218266) (lf 1677910035)) (node (lf 134702322458773) (lf 1026927929101942830) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 1080989264559079524) (lf 14295802005) (lf 14295802005)) (node (lf 2056403) (lf 8265006131814288850990) (lf 2056403) (lf 2056403))) (node (node (lf 34636696870927) (lf 95667176431662) (lf 7305757411287486660628) (lf 34636696870927)) (node (lf 33539064504365) (lf 1080971125838446656) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 7895918118056491204636) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067573) (lf 1026943867054456904) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 1597575) (lf 3424537) (lf 806234502782550030) (lf 1597575)) (node (lf 1368103) (lf 963856091493089308) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1144040758518464614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 9150593952646429409308) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198697607) (lf 3342661) (lf 7231817306008113594376) (lf 113811198697607)) (node (lf 7449468943) (lf 1035935127954047016) (lf 7449468943) (lf 7449468943)) (node (lf 14966989007) (lf 1135001673762045996) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 9372026945722454507560) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1261021641035644936) (lf 3342701) (lf 129754989428796) (lf 1261021641035644936)) (node (lf 1564851) (lf 954870335466537012) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 7822122132363240767512) (lf 14430036119) (lf 14430036119)) (node (lf 16980582645) (lf 1008905279020531764) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 123158389719136) (lf 738675009874329626) (lf 87421577519247)) (node (lf 106115557187765) (lf 131950724382792) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 9297915703657241051164) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023824991) (lf 9150666047623862812768) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1071955128611618852) (lf 11074084997)) (node (lf 2751782949) (lf 774706006654812190) (lf 2751782949) (lf 2751782949)) (node (lf 963883583311200390) (lf 774702708455473176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549855912) (lf 6420241643651337650206) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 8707800026287440527368) (lf 82814444134824463330082835)) (node (lf 7583670313) (lf 94567328710700) (lf 7583670313) (lf 7583670313)) (node (lf 1513271053890756680) (lf 864793392700719162) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 9371756731943835041836) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 3375481) (lf 130855843250256) (lf 12416393353)) (node (lf 8120705081) (lf 864793392365174842) (lf 8120705081) (lf 8120705081)) (node (lf 136353804877976) (lf 8264916047727113371672) (lf 136353804877976) (lf 136353804877976)) (node (lf 2089207) (lf 8486511182484352008250) (lf 2089207) (lf 2089207))) (node (node (lf 10537345169) (lf 878287699444989976) (lf 7674728330355460833316) (lf 10537345169)) (node (lf 139100905971869) (lf 1080980468130512980) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843409) (lf 7895990175650529263644) (lf 1843409) (lf 1843409)) (node (lf 70927023841377) (lf 806225706286743560) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 1062963868517138483) (lf 13355786375)) (node (lf 7181033507) (lf 1026907585788018718) (lf 7181033507) (lf 7181033507)) (node (lf 1486246157188972610) (lf 1026906486611935260) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 9150422816960100646942) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 3244381) (lf 9530507278) (lf 46732801187861)) (node (lf 1466531) (lf 1144008872681259052) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 138548129792072) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990160) (lf 9150539918246993887276) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8043492070650799079562) (lf 3178881) (lf 7305793436785970806798) (lf 8043492070650799079562)) (node (lf 4228341787) (lf 1135014320964337722) (lf 4228341787) (lf 4228341787)) (node (lf 1126021967331868826) (lf 8265105198911463276568) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523833435) (lf 9371900858127027437632) (lf 8523833435) (lf 8523833435))) (node (node (lf 1335331) (lf 963853892469833752) (lf 8707755023276515573828) (lf 1335331)) (node (lf 8523341855) (lf 1135024763170685014) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382426180) (lf 7084387479601361141788) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926620958785) (lf 11006271524) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 15839158380) (lf 286739)) (node (lf 99517413531813) (lf 878296495806578716) (lf 8781650092559614853200) (lf 99517413531813)) (node (lf 1597507) (lf 1080989264223535204) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 1134992876326420508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 756688309946753156) (lf 3277117) (lf 5460875831733246869512) (lf 756688309946753156)) (node (lf 129754989961380) (lf 864783496760524840) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695823) (lf 1080956279210246184) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 8855301938875533361192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838725143) (lf 3539301) (lf 103365099356196) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 1080971124630487086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1135039057157390448) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 9298239972726016966702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551816850382935736334) (lf 107214464483380) (lf 8707745989688981749780) (lf 10551816850382935736334)) (node (lf 68723570860077) (lf 1135014321366990912) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 9150296715071022415900) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389566573) (lf 1144037459110920264) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1335443) (lf 3162395) (lf 98415821193230) (lf 1335443)) (node (lf 6912598055) (lf 1026927927893983260) (lf 6912598055) (lf 6912598055)) (node (lf 954875284410613892) (lf 1135039056821846128) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504023721) (lf 9150611967044938924060) (lf 15504023721) (lf 15504023721))) (node (node (lf 7600842271574581174410) (lf 3293511) (lf 7305649318299359805448) (lf 7600842271574581174410)) (node (lf 130854635823270) (lf 1116999921246863400) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714439) (lf 1008901983707070510) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 6641611587432091074604) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261038683667202056) (lf 3285391) (lf 114362363281476) (lf 1261038683667202056)) (node (lf 1564823) (lf 1026919680415924276) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 8855139800492854706200) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 8855446060660679245876) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 126456924602470) (lf 7674728324857902694426) (lf 122608365592719)) (node (lf 103916399665325) (lf 138547794247752) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 774704902646890524) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 9372063005305799114848) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 891816092325429308) (lf 13221798021)) (node (lf 2751766537) (lf 878300893987373086) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 1080947483117223960) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 8486276979910565527582) (lf 7315742819) (lf 7315742819))) (node (node (lf 10403111059) (lf 3342673) (lf 8781713103371979554824) (lf 10403111059)) (node (lf 11216124835161132335144) (lf 1008900883859898412) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 132506252353681) (lf 1116994971833925690) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202577) (lf 864785691287486508) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 17044376608787) (lf 3473785) (lf 14899216478) (lf 17044376608787)) (node (lf 12953526453) (lf 954870335869190202) (lf 12953526453) (lf 12953526453)) (node (lf 778331) (lf 8264952076524132401176) (lf 778331) (lf 778331)) (node (lf 1693423836756623476) (lf 8486529196882861523002) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 15100780689) (lf 878296495538143256) (lf 8191291207615796346916) (lf 15100780689)) (node (lf 9298023808194401697948) (lf 1135023663659057236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 8855220867485170778140) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808577) (lf 891787497708085256) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 1071986465699643500) (lf 13355901063)) (node (lf 1342130966965370924) (lf 1080950781316562974) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 1134992877669023772) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 8265096195010743402526) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3162463) (lf 107762072190996) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 878304193596047406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1135023663994601556) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 9150593961442522431532) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 131950724382787) (lf 8707754993589701623822) (lf 1286173)) (node (lf 138001394393243) (lf 107215269199936) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389353501) (lf 9150593950447406153752) (lf 8389353501) (lf 8389353501)) (node (lf 16980599019) (lf 9298167925027583557696) (lf 16980599019) (lf 16980599019))) (node (node (lf 11208532131) (lf 1026927927625547800) (lf 8707800059272789360708) (lf 11208532131)) (node (lf 17114341567) (lf 1026943869671735392) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382180388) (lf 8412553052910864777244) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 116061638501487749844697152) (lf 12617932860) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 15973376110) (lf 1106053)) (node (lf 99517413499013) (lf 810733704162213916) (lf 1071978765695696990) (lf 99517413499013)) (node (lf 1614019) (lf 1135032459752079460) (lf 1614019) (lf 1614019)) (node (lf 13208400242012121219142) (lf 9150539909450900865052) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 25840603750407) (lf 3440961) (lf 8707502788712033533960) (lf 25840603750407)) (node (lf 385039) (lf 954855489308098600) (lf 385039) (lf 385039)) (node (lf 5436465167) (lf 837764098355052588) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 1080956277062434856) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 3457383) (lf 122056797306916) (lf 10671546503)) (node (lf 516135) (lf 1135014320159031342) (lf 516135) (lf 516135)) (node (lf 12618104422856248672278) (lf 1144052853481914492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 8264979113515059462196) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579279) (lf 107215269789760) (lf 8781541973183208931348) (lf 10671579279)) (node (lf 68723839311925) (lf 116561319460936) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 6420223628153316507676) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527037) (lf 1144050653250650184) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3326235) (lf 891811142442729492) (lf 1089541)) (node (lf 15503532199) (lf 1116978478823964700) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1135043454868357240) (lf 1630279) (lf 1630279)) (node (lf 16712081637) (lf 9150666010240467468316) (lf 16712081637) (lf 16712081637))) (node (node (lf 14026940559) (lf 3539273) (lf 7674728314962298044424) (lf 14026940559)) (node (lf 1071961176664227982) (lf 1144021519011135528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 1116988374764159022) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 9150368781461153497132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893321) (lf 3482023) (lf 13154385988) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 1080962875944468532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 6862900447727854010392) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 9298276004821570879540) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953313437) (lf 136349106659448) (lf 8781541976481743814682) (lf 12953313437)) (node (lf 106115557138605) (lf 963886877818667092) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338129) (lf 9150359765465805717532) (lf 6510338129) (lf 6510338129)) (node (lf 140203773386943) (lf 9372063014101892137072) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1071964475467087940) (lf 1543577607)) (node (lf 11342766245) (lf 86870747316254) (lf 11342766245) (lf 11342766245)) (node (lf 1477220814650114056) (lf 783712106733486108) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8255299691) (lf 8264925058224903012382) (lf 8255299691) (lf 8255299691))) (node (node (lf 1220629) (lf 3359063) (lf 90169483231246) (lf 1220629)) (node (lf 1369155863667114024) (lf 1035935128222482476) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8855446076609906966672) (lf 1026926277821235264) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8657969261) (lf 9150449846254446313516) (lf 8657969261) (lf 8657969261))) (node (node (lf 32437673615379) (lf 3219847) (lf 5682263785514463297550) (lf 32437673615379)) (node (lf 12953526441) (lf 1026922978950807610) (lf 12953526441) (lf 12953526441)) (node (lf 6376087635) (lf 8855274908481676066840) (lf 6376087635) (lf 6376087635)) (node (lf 2040053) (lf 9298276008120105762874) (lf 2040053) (lf 2040053))) (node (node (lf 15101075609) (lf 878300893584719896) (lf 8781532987974186729532) (lf 15101075609)) (node (lf 4362592315) (lf 1008923973604081750) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 6862999529118679597084) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 1112519958971924488) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 78074452492296) (lf 40134926082057)) (node (lf 368677) (lf 1134993976845107230) (lf 368677) (lf 368677)) (node (lf 1925327) (lf 1080950781652107294) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590572) (lf 8855446048566051340318) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136348821) (lf 3342687) (lf 129752305074196) (lf 117110136348821)) (node (lf 93091568025196665124454420) (lf 107214061240366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852433477) (lf 1144031962760986710) (lf 7852433477) (lf 7852433477)) (node (lf 2056437) (lf 9150666019036560490540) (lf 2056437) (lf 2056437))) (node (node (lf 4093878293) (lf 107212853870620) (lf 7674539170375017906196) (lf 4093878293)) (node (lf 9224227824150620029082) (lf 963877535526600768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304349) (lf 9298275989428408090648) (lf 8389304349) (lf 8389304349)) (node (lf 17114816731) (lf 9298239982621621616704) (lf 17114816731) (lf 17114816731))) (node (node (lf 29140078338083) (lf 1080971123154092056) (lf 8781713136357328388164) (lf 29140078338083)) (node (lf 12819226783) (lf 1080987065200279648) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 9371783744745506291740) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227907) (lf 13288128563) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1466496) (lf 1597573)) (node (lf 8412490009117514285188) (lf 85771235688476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1080990367493259366) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 9371909845535072895004) (lf 16040911075) (lf 16040911075))) (node (node (lf 1216014783430770703) (lf 3195205) (lf 7231790284410349322248) (lf 1216014783430770703)) (node (lf 4228243471) (lf 1008913530189774888) (lf 4228243471) (lf 4228243471)) (node (lf 7449862223) (lf 1026915282704957484) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 9298167911833444024360) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 3195245) (lf 107764756545596) (lf 1253401)) (node (lf 1564857) (lf 864790093830291508) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 6420169582758764707864) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 8265006135112823734324) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966579351) (lf 116561319952468) (lf 8781713109969049321492) (lf 14966579351)) (node (lf 68723570810909) (lf 125353654517832) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 8264898035527627112476) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105000063164) (lf 9372026969911710318676) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 882803944261713956) (lf 2483200005)) (node (lf 15503581351) (lf 1144000076588236828) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1144052853146370172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 9372062967922403770396) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1812111379) (lf 3260747) (lf 8707754990291166740488) (lf 1812111379)) (node (lf 4362461225) (lf 878300894926897196) (lf 4362461225) (lf 4362461225)) (node (lf 12396716473473078771784) (lf 98965710766132) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8855513644349823500462) (lf 7084360466799689891884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253525) (lf 3473779) (lf 130855172161606) (lf 1253525)) (node (lf 3825639449) (lf 1135006071473012788) (lf 3825639449) (lf 3825639449)) (node (lf 16711950489) (lf 8486258962213521129496) (lf 16711950489) (lf 16711950489)) (node (lf 1040503) (lf 1026922976333332538) (lf 1040503) (lf 1040503))) (node (node (lf 15100797081) (lf 139647641542782) (lf 8191201135623248773156) (lf 15100797081)) (node (lf 139101174472877) (lf 1026937272601968724) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088922192) (lf 6862972507520915324956) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1148553160883421374) (lf 9127223304) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4764852231) (lf 3178801) (lf 1062958375723958342) (lf 4764852231)) (node (lf 11342749833) (lf 963857191004717086) (lf 11342749833) (lf 11342749833)) (node (lf 876623) (lf 85771571232796) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 837756396941819934) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3490135) (lf 114358739402766) (lf 29139004497941)) (node (lf 417827) (lf 1116987274916986924) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 1144019868133081152) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 1080958476085690412) (lf 16175194349) (lf 16175194349))) (node (node (lf 10404369013426366930962) (lf 3359103) (lf 7674584203072756809742) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 1080971125435793466) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 9298023787849274884120) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 1135012667535720512) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880251736216) (lf 83572212432920) (lf 891816088902877244) (lf 1008911880251736216)) (node (lf 4228341791) (lf 1080981567642140758) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918533) (lf 8412526031313100505116) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889525313) (lf 16577052686) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740205152083657170950) (lf 3522871) (lf 103363220307976) (lf 9740205152083657170950)) (node (lf 7315365933) (lf 774711504212951080) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 774711504548495400) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 8855211866882985787432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 3490145) (lf 103364428267546) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 963877534318641198) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 1117015862554853472) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 9372062976718496792620) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 92368640958504) (lf 6936714443421567451156) (lf 103914386186389)) (node (lf 35738222026805) (lf 1026927930309902400) (lf 35738222026805) (lf 35738222026805)) (node (lf 1567320846086340636) (lf 6641539521041959993372) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 9372081034554964132026) (lf 9372081002112122585152) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894341157) (lf 1135014318682636312) (lf 8781587036667273412678) (lf 55528894341157)) (node (lf 1581121) (lf 1117015865977405536) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8855301932278463594524) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 13959299123) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 14899634270) (lf 155655)) (node (lf 95119098552483) (lf 756690508633669660) (lf 1062958372301406278) (lf 95119098552483)) (node (lf 12953575613) (lf 1144037463741677664) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079493) (lf 1008892084880998428) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 756683911430455428) (lf 3522875) (lf 129751499767816) (lf 756683911430455428)) (node (lf 12617883812) (lf 878300894658461736) (lf 12617883812) (lf 12617883812)) (node (lf 15906513101) (lf 963862688898400296) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 8486340035802906968104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080579607) (lf 3424613) (lf 129752707727386) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 1035923581135798318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 1135032460087623780) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 8855301942174068244526) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 95667175841838) (lf 8191201126827155750932) (lf 52228882915343)) (node (lf 33539064504349) (lf 1116998270033264704) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 8264852999531353325596) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658067565) (lf 1080987063388209224) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1204363) (lf 3473689) (lf 882803942785318926) (lf 1204363)) (node (lf 3154452519) (lf 1008892087766876188) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 1144040762276560998) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 9298167905236374257692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6420178585566483398790) (lf 3162439) (lf 8781343808202534502408) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 1080956278874701864) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 810743600102408238) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 9298275998224501112872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1261038683667218452) (lf 3162479) (lf 130854501072956) (lf 1261038683667218452)) (node (lf 1466535) (lf 963869285632622644) (lf 1466535) (lf 1466535)) (node (lf 122609976631447) (lf 7895909108658213191704) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 1135006070465953844) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 125353990381668) (lf 7231970438291049119770) (lf 105014032031887)) (node (lf 106115557187757) (lf 131954482479176) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 9371702679952213475356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 9298240000213807661152) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 98417297588260) (lf 13221568645)) (node (lf 22542605918217) (lf 878296495940796446) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 783709907710230552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549839528) (lf 6641602572536254922782) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 10134659219) (lf 3244369) (lf 936823497874341896) (lf 10134659219)) (node (lf 7583834157) (lf 107213927022636) (lf 7583834157) (lf 7583834157)) (node (lf 132505178595473) (lf 102264245649466) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084202605) (lf 7084387488397454164012) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1253513) (lf 3408249) (lf 13959692368) (lf 1253513)) (node (lf 3825541145) (lf 878307492936286266) (lf 3825541145) (lf 3825541145)) (node (lf 136354475983000) (lf 8855211858086892765208) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023655) (lf 8855446063959214129210) (lf 2023655) (lf 2023655))) (node (node (lf 12953297049) (lf 756688309610414104) (lf 8191237164420267802660) (lf 12953297049)) (node (lf 139100905906333) (lf 1080980471888609364) (lf 139100905906333) (lf 139100905906333)) (node (lf 1859683) (lf 8264925057125391384604) (lf 1859683) (lf 1859683)) (node (lf 70927023841345) (lf 882780298319126536) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 1062963873282097232) (lf 10134610055)) (node (lf 7181131811) (lf 1026927928028200990) (lf 7181131811) (lf 7181131811)) (node (lf 1695949) (lf 1035913685866692636) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 9297996769550045495326) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 84672327663636) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1144021519279570988) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 139647641436232) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 9298113870836938735660) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539944263818) (lf 3211649) (lf 7674728318260832927758) (lf 8043618172539944263818)) (node (lf 8254873627) (lf 1144016569262653498) (lf 8254873627) (lf 8254873627)) (node (lf 6510305365) (lf 9298122867041077215256) (lf 6510305365) (lf 6510305365)) (node (lf 8523833403) (lf 9298122889031309770816) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 1008889888743620632) (lf 8781541999571487998020) (lf 303139)) (node (lf 12953575611) (lf 1135024766928781398) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382426148) (lf 837755297430192156) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926084087873) (lf 12013830180) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 15838666860) (lf 548883)) (node (lf 95119098552453) (lf 783712106397941788) (lf 999913475076243536) (lf 95119098552453)) (node (lf 565315) (lf 1080989267981631588) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 8265096193911231774748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171595) (lf 3326269) (lf 7231763262812585050120) (lf 1171595)) (node (lf 1433647) (lf 878307491728326696) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1116985076229275688) (lf 5436465223) (lf 5436465223)) (node (lf 9298226494919463764140) (lf 9298023796645367906344) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659591) (lf 3359079) (lf 107763145932836) (lf 5838659591)) (node (lf 9002857884217955877012) (lf 1116988374428614702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 1144046256412147824) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007157) (lf 9298276001523035996206) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 102264246198330) (lf 8781532965983954173972) (lf 10551960982613777399830)) (node (lf 68723570860061) (lf 1144019867797536832) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 9297870667660967264284) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389500989) (lf 1135039055815114824) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1597587) (lf 3195163) (lf 806229005626982420) (lf 1597587)) (node (lf 6912532487) (lf 1035935127148740636) (lf 6912532487) (lf 6912532487)) (node (lf 1026932878448541828) (lf 1135039060579942512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081639) (lf 9298185919634883772444) (lf 16712081639) (lf 16712081639))) (node (node (lf 7600842271574514024582) (lf 3342663) (lf 7674584199774221926408) (lf 7600842271574514024582)) (node (lf 130853629116558) (lf 1134999474403246120) (lf 130853629116558) (lf 130853629116558)) (node (lf 13893165199) (lf 1026916382216585262) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735759) (lf 6862972516317008347180) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893333) (lf 3309935) (lf 122058944790596) (lf 10268893333)) (node (lf 2023615) (lf 1026927929504596020) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 9150287705672744402968) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 9298167918430513791028) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140077751713934) (lf 131951060148336) (lf 8781532969282489057306) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 138551552344136) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 7822194192156302082076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711701987074490430) (lf 9372081019704308629600) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 882795696851320965) (lf 3506473) (lf 891820490371940420) (lf 882795696851320965)) (node (lf 31338833158153) (lf 837756401438113822) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 711654512695427100) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255283307) (lf 8855211861385427648542) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161207443) (lf 3227987) (lf 1071931486695702536) (lf 14161207443)) (node (lf 1369155862459154472) (lf 1008913530458210348) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1080987069898670284) (lf 1135009370343440442) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8657969263) (lf 7822284272944942678060) (lf 8657969263) (lf 8657969263))) (node (node (lf 32437673631771) (lf 3506553) (lf 130857722298476) (lf 32437673631771)) (node (lf 12416622761) (lf 963877535123947578) (lf 12416622761) (lf 12416622761)) (node (lf 745555) (lf 9297969744653746339864) (lf 745555) (lf 745555)) (node (lf 13872528070710259515448) (lf 9298185936127558189114) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15101075613) (lf 783709907374686232) (lf 8707800041680603316260) (lf 15101075613)) (node (lf 9298023808194401632412) (lf 1135023667417153620) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 9150368772665060474908) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743073) (lf 891811141637423112) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 1112519965682810988) (lf 13356032135)) (node (lf 1342130966965354530) (lf 1080971123556745246) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 1144000076923781148) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314408036) (lf 8265105202209998159902) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117108525703317) (lf 3211615) (lf 108861583835156) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 864786795295408174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 1008923973939626070) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 9298167914032467279916) (lf 811091) (lf 811091))) (node (node (lf 33537051025429) (lf 83572548526104) (lf 999877191192526862) (lf 33537051025429)) (node (lf 138001528610971) (lf 954868683447631936) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389402709) (lf 9298167903037351002136) (lf 8389402709) (lf 8389402709)) (node (lf 16980599003) (lf 9371954901322555981888) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235063971) (lf 1035911486507892760) (lf 8781587035567761784900) (lf 15235063971)) (node (lf 12819325103) (lf 1026943873429831776) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 8486340029205837201436) (lf 15906676963) (lf 15906676963)) (node (lf 3162371) (lf 13153894451) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 15972884590) (lf 1138821)) (node (lf 125906229502117) (lf 878300893853155356) (lf 1071986462277091436) (lf 125906229502117)) (node (lf 1630403) (lf 1135032463510175844) (lf 1630403) (lf 1630403)) (node (lf 13208400242012121219110) (lf 9298113862040845713436) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1215997190170861574) (lf 3522881) (lf 8781289765007005958152) (lf 1215997190170861574)) (node (lf 909359) (lf 954870334661230632) (lf 909359) (lf 909359)) (node (lf 6375989319) (lf 864785696119324716) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 1134999473396187176) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429708439) (lf 3506535) (lf 129753378816036) (lf 14429708439)) (node (lf 319511) (lf 1144009972192886830) (lf 319511) (lf 319511)) (node (lf 12618104419007622332438) (lf 5829873772398985314328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 8486340042399976734772) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819095707) (lf 9664815176) (lf 8191291198819703324692) (lf 12819095707)) (node (lf 68723839311917) (lf 117660831105096) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 6641584557038233780252) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105000128748) (lf 1144052852273938504) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 936847138716516372) (lf 1409359877)) (node (lf 11745419427) (lf 1116999920441557020) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 1135043458626453624) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112361) (lf 9298239962830412316700) (lf 16175112361) (lf 16175112361))) (node (node (lf 14026940553) (lf 3162443) (lf 882780302345797640) (lf 14026940553)) (node (lf 3154485289) (lf 783720902490964012) (lf 3154485289) (lf 3154485289)) (node (lf 8781650092566125265038) (lf 1144009972528431150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 9297942734051098345516) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253527) (lf 3359091) (lf 114362497499206) (lf 1253527)) (node (lf 1515577) (lf 1080971125033140276) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 8264852997332330070040) (lf 16711950549) (lf 16711950549)) (node (lf 16443416757) (lf 8265006138411358617658) (lf 16443416757) (lf 16443416757))) (node (node (lf 15100797085) (lf 136352529252472) (lf 8191291202118238208026) (lf 15100797085)) (node (lf 106115557138589) (lf 963886881576763476) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838175) (lf 9297933718055750565916) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443678942) (lf 9372081028500401651824) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 1112519962998456388) (lf 4764803079)) (node (lf 11342766217) (lf 107212987498526) (lf 11342766217) (lf 11342766217)) (node (lf 1477224663142154248) (lf 810733704497758236) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 909419) (lf 6862999530218191224862) (lf 909419) (lf 909419))) (node (node (lf 15944596496403) (lf 3408215) (lf 103363622961166) (lf 15944596496403)) (node (lf 1466419) (lf 1080958477897957420) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670224) (lf 1080969473349779520) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194641) (lf 9298023798844391161900) (lf 7584194641) (lf 7584194641))) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 7231790287708884205582) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 1026927929907249210) (lf 12953526425) (lf 12953526425)) (node (lf 8255168603) (lf 9297996766251510611992) (lf 8255168603) (lf 8255168603)) (node (lf 16712114361) (lf 954868679756546112) (lf 16712114361) (lf 16712114361))) (node (node (lf 15101075601) (lf 837753102903230488) (lf 882808889648119868) (lf 15101075601)) (node (lf 4362592287) (lf 1008923977362178134) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 810733699665920028) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590881) (lf 9529876494) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 81372987424776) (lf 9740061028098481635332)) (node (lf 499757) (lf 1135014319085289502) (lf 499757) (lf 499757)) (node (lf 1695883) (lf 1116979578671136798) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314358828) (lf 9150593953745941037086) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 130851816718356) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 954858787842981934) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704818709) (lf 1026943870007279712) (lf 5704818709) (lf 5704818709)) (node (lf 2007267) (lf 9298239971626505338924) (lf 2007267) (lf 2007267))) (node (node (lf 1279055281468424212) (lf 86871083409438) (lf 8191048004439824875540) (lf 1279055281468424212)) (node (lf 1126003273486450842) (lf 1008911878976176192) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1567320846489043028) (lf 9372062965723380514840) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 17114816699) (lf 9372026958916594040896) (lf 17114816699) (lf 17114816699))) (node (node (lf 29140078370853) (lf 1116976279800709144) (lf 1071964472044535876) (lf 29140078370853)) (node (lf 17114325167) (lf 1080987063388209219) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 864776895194464284) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260675) (lf 13289021510) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1048695) (lf 1138823)) (node (lf 8412526037914533249156) (lf 107212853280796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 1117019160754192486) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 8412724189696705167388) (lf 15504007367) (lf 15504007367))) (node (node (lf 87420906365063) (lf 3227973) (lf 7305577260705321746440) (lf 87420906365063)) (node (lf 7449600047) (lf 1026913083346157608) (lf 7449600047) (lf 7449600047)) (node (lf 6375989263) (lf 1035922481959714860) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 9371954888128416448552) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13745439023113) (lf 3244397) (lf 108864268189756) (lf 13745439023113)) (node (lf 1515687) (lf 878307492533633076) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 6641530511643681980440) (lf 14430134423) (lf 14430134423)) (node (lf 7852564565) (lf 8855301945472603127860) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819095695) (lf 117657408987222) (lf 7231862351899992031258) (lf 12819095695)) (node (lf 68723570745373) (lf 125357412614216) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 8486258964412544385052) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703804) (lf 9372081013107238862932) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1112496871106445348) (lf 4630683653)) (node (lf 15503515783) (lf 1144021518205829148) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 1144052856904466556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122792) (lf 9372080982320913285148) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5570207763) (lf 3293515) (lf 8781541966586139164680) (lf 5570207763)) (node (lf 7583686697) (lf 878304193461829676) (lf 7583686697) (lf 7583686697)) (node (lf 1513262256791076936) (lf 1008905282241953844) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 8855247897879028072492) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715094446217) (lf 3506547) (lf 13288603718) (lf 101715094446217)) (node (lf 8120639541) (lf 1135014320561684532) (lf 8120639541) (lf 8120639541)) (node (lf 136354475983060) (lf 8855193843688383250456) (lf 136354475983060) (lf 136354475983060)) (node (lf 974951) (lf 1035930175722291258) (lf 974951) (lf 974951))) (node (node (lf 12953313425) (lf 139651064135806) (lf 8707709969688055742500) (lf 12953313425)) (node (lf 139101174472861) (lf 1026937276360065108) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321425) (lf 7084333436405832597532) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 12013600776) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 1062958371697426502) (lf 9597689991)) (node (lf 12416524425) (lf 963877533244899358) (lf 12416524425) (lf 12416524425)) (node (lf 745539) (lf 954848892573876252) (lf 745539) (lf 745539)) (node (lf 15906726115) (lf 8264979101420431556638) (lf 15906726115) (lf 15906726115))) (node (node (lf 46731190542357) (lf 3539287) (lf 122055320911886) (lf 46731190542357)) (node (lf 417811) (lf 1116999921515298860) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 123154966773832) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107217) (lf 1135001672419442732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404369013426501148690) (lf 3383707) (lf 8781388847497343172622) (lf 10404369013426501148690)) (node (lf 9150449853405299277976) (lf 1116994971498381370) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 9371810764144247308312) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 1144019866924679232) (lf 8389615723) (lf 8389615723))) (node (node (lf 1008911880251736208) (lf 107212584845336) (lf 8707800054874742849596) (lf 1008911880251736208)) (node (lf 8523341883) (lf 1080981571400237142) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918501) (lf 8486313007608072929308) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889394241) (lf 12013699092) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205152083657170948) (lf 3359035) (lf 107761266884616) (lf 9740205152083657170948)) (node (lf 4094009381) (lf 878296496611885096) (lf 4094009381) (lf 4094009381)) (node (lf 1794187) (lf 783718703803252776) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 8264925063722461151272) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 107762474844186) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1008901983371526190) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 1135030261064368224) (lf 14295916693) (lf 14295916693)) (node (lf 2023651) (lf 9372080991117006307372) (lf 2023651) (lf 2023651))) (node (node (lf 12684861589) (lf 107213659177000) (lf 7231862348601457147924) (lf 12684861589)) (node (lf 35738222026797) (lf 1035933476740448320) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567320846488993820) (lf 6862900449926877265948) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 2072701) (lf 1008922871206674504) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1143997877564981272) (lf 936857582734803014) (lf 88253503491431971867082756)) (node (lf 8657575999) (lf 1135030260728823904) (lf 8657575999) (lf 8657575999)) (node (lf 15906676901) (lf 9150449837458353291292) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 13960110160) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286727) (lf 3227913) (lf 16577708126) (lf 286727)) (node (lf 99517145063587) (lf 878294296783290396) (lf 1071965571556163654) (lf 99517145063587)) (node (lf 12953559225) (lf 1035953267949748324) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079461) (lf 1035913683047874588) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 756688309476966532) (lf 3178813) (lf 130851011411976) (lf 756688309476966532)) (node (lf 15839109284) (lf 837761898996252712) (lf 15839109284) (lf 15839109284)) (node (lf 15906480325) (lf 1008898685172187176) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 8855274917277769089064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838675991) (lf 3457381) (lf 130852219371546) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 1035935128356700206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1144039659342381156) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859795) (lf 8855446057362144362542) (lf 1859795) (lf 1859795))) (node (node (lf 52228882882575) (lf 107214061830190) (lf 7305793440084505690132) (lf 52228882882575)) (node (lf 68723570860085) (lf 1116999922857476160) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 8412426952121298173980) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492541) (lf 1117015860944044104) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335435) (lf 3490073) (lf 1062947927880466446) (lf 1335435)) (node (lf 6912548903) (lf 1008913529384468508) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 1117024658312331376) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 9371954881531346681884) (lf 16175128805) (lf 16175128805))) (node (node (lf 7600770206283894702214) (lf 3211591) (lf 693629117995892744) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 1080971124227833896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 864786795630952494) (lf 14027448463) (lf 14027448463)) (node (lf 140203907735783) (lf 9372062974519473537064) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428896601853558792) (lf 3211631) (lf 12617515068) (lf 10330428896601853558792)) (node (lf 1466519) (lf 1008905281906409524) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 8264843990133075312664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 8265096207105371308084) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 125357412974692) (lf 8191201130125690634266) (lf 122606218076303)) (node (lf 106115557187741) (lf 136348770959432) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265145767599913156766) (lf 6420241642551826022428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023595583) (lf 9372026976508780085344) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 11074183301) (lf 3375401) (lf 882808893070671932) (lf 11074183301)) (node (lf 2751782921) (lf 783713205909569566) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 83572547977240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 6862963501421172195358) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3260753) (lf 8707863076682223829000) (lf 10403094675)) (node (lf 7583834153) (lf 954857688331354156) (lf 7583834153) (lf 7583834153)) (node (lf 123709085556881) (lf 1008908580776837178) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 8855274919476792344620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1515673) (lf 3424633) (lf 129757271130206) (lf 1515673)) (node (lf 8120639529) (lf 102263910105146) (lf 8120639529) (lf 8120639529)) (node (lf 136354475966616) (lf 9371720692151699734552) (lf 136354475966616) (lf 136354475966616)) (node (lf 2023639) (lf 9150593969139103825978) (lf 2023639) (lf 2023639))) (node (node (lf 15100780697) (lf 878294296514854936) (lf 8707745998485074772004) (lf 15100780697)) (node (lf 7084401006900703232156) (lf 1117009265149542484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 8412499009715336232988) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 882803942382665736) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 1062963869255565392) (lf 11208351879)) (node (lf 1342104577880981538) (lf 1035914785042776094) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 1080949682140479516) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 864777994706092062) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371454885892) (lf 3293533) (lf 90169885884436) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 810743599766863918) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1008922874427998292) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 9371900847131911159852) (lf 958563) (lf 958563))) (node (node (lf 8043618171440365453450) (lf 3309953) (lf 8781532962685419290638) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 1144021520219095098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402715) (lf 8412724187497681911832) (lf 8389402715) (lf 8389402715)) (node (lf 8255266875) (lf 8855446067257749012544) (lf 8255266875) (lf 8255266875))) (node (node (lf 319523) (lf 1008913529116033048) (lf 891820486949388356) (lf 319523)) (node (lf 12953575599) (lf 1144031962425442390) (lf 12953575599) (lf 12953575599)) (node (lf 13134568224772871192612) (lf 7822257242551085383708) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 116061638510497148659564608) (lf 11006828580) (lf 116061638510497148659564608) (lf 116061638510497148659564608))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 16577822828) (lf 548899)) (node (lf 125905692598437) (lf 783712101566103580) (lf 8781713142954398154832) (lf 125905692598437)) (node (lf 581699) (lf 1117018061242564708) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8412670146501176623132) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3350935) (lf 7305550239107557474312) (lf 1269899)) (node (lf 385063) (lf 92368305455144) (lf 385063) (lf 385063)) (node (lf 6376005711) (lf 783720902826508332) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007367613317292) (lf 9371810772940340330536) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 3408231) (lf 108862657576996) (lf 10671546515)) (node (lf 466983) (lf 1116999921649516590) (lf 466983) (lf 466983)) (node (lf 47834326425623) (lf 1135043455203901560) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389599349) (lf 7084387492795500675124) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777367054) (lf 107214867136570) (lf 7674737328758622568468) (lf 10551960982613777367054)) (node (lf 35738221977645) (lf 1144021520621748288) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 9371657643955939688476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 1144046255204073544) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597603) (lf 3277083) (lf 693635714461679636) (lf 1597603)) (node (lf 11745435815) (lf 1080949681804935196) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276495052932) (lf 1144046256076603504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128745) (lf 9371972895929856196636) (lf 16175128745) (lf 16175128745))) (node (node (lf 9731956873) (lf 3457353) (lf 7231970428395444469768) (lf 9731956873)) (node (lf 130854635823246) (lf 1135014319756378152) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040845519) (lf 1035923581471342638) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 783720897994670124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84122774184073) (lf 3342703) (lf 129755526299716) (lf 84122774184073)) (node (lf 1368215) (lf 1035926879670681652) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 9297861658262689251352) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 9298194940028278063156) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671595673) (lf 131951059927107) (lf 8191246166121964421146) (lf 10671595673)) (node (lf 139100906021037) (lf 139647305891912) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 8264916049926136627228) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 9298240002412830916708) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3522857) (lf 1112497972765573188) (lf 1105927)) (node (lf 3825541129) (lf 864777999202385950) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 756690508969213980) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 9371720695450234617886) (lf 893035) (lf 893035))) (node (node (lf 14161240211) (lf 3391829) (lf 81373390077966) (lf 14161240211)) (node (lf 1369155863667130412) (lf 1026915282369413164) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1008921229322190992) (lf 105562780532800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211025) (lf 8265006130714777223212) (lf 7584211025) (lf 7584211025))) (node (node (lf 32437539397651) (lf 3539321) (lf 15838740588) (lf 32437539397651)) (node (lf 12416622745) (lf 1008908580441292858) (lf 12416622745) (lf 12416622745)) (node (lf 1007707) (lf 8264979098121896673304) (lf 1007707) (lf 1007707)) (node (lf 1693419988264583224) (lf 9150620990736868098106) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12953264273) (lf 878297595049787416) (lf 7305793462074738245692) (lf 12953264273)) (node (lf 9298010295745849426076) (lf 1144030862913814612) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772475619) (lf 9297942725255005323292) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743041) (lf 936847137911209992) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 129754385612908) (lf 7305658333200028598407)) (node (lf 1342130966965370914) (lf 1116979578335592478) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695939) (lf 963857191340261406) (lf 1695939) (lf 1695939)) (node (lf 13429734148749317144620) (lf 9298122870339612098590) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516071190661) (lf 3277151) (lf 114359142055956) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 878307492130979886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1117010364996714582) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 9371954890327439704108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946378261) (lf 107212585435160) (lf 6051225691885624573972) (lf 1946378261)) (node (lf 855787295844221082) (lf 954870336271843392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256157) (lf 9371954879332323426328) (lf 6510256157) (lf 6510256157)) (node (lf 16980598971) (lf 9298194946625347829824) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 1035935126880305176) (lf 936856483223175236) (lf 1351717)) (node (lf 12819325087) (lf 1035951068926492768) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 9150422815860589019164) (lf 15369789637) (lf 15369789637)) (node (lf 3187075) (lf 13154803780) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 16577839214) (lf 1204357)) (node (lf 6641602578041397330052) (lf 864776899690758172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1144039659006836836) (lf 1728707) (lf 1728707)) (node (lf 13208400238163494748198) (lf 8265105201110486532124) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1216014782356905990) (lf 3547567) (lf 639585922467348488) (lf 1216014782356905990)) (node (lf 3154436111) (lf 963877533915988008) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 94567664255020) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8855446054063609479208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642887) (lf 3539303) (lf 130852890460196) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 1144021519413788718) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248573974) (lf 6198808653873847435288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566565) (lf 9150422829054728552500) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966579355) (lf 13087408200) (lf 8707800032884510294036) (lf 14966579355)) (node (lf 68723839311901) (lf 123154631229512) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 6862945485923151052828) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703804) (lf 9298167936022699835476) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 936847139119169562) (lf 2483101701)) (node (lf 15503515811) (lf 1134992877333479452) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 1144050654123114616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711983273) (lf 9372026939125384740892) (lf 16711983273) (lf 16711983273))) (node (node (lf 114358941237384) (lf 3195211) (lf 7674737322161552801800) (lf 114358941237384)) (node (lf 4362461229) (lf 878297596391964716) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 837768496401563700) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 9371729710346070769708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876937) (lf 3391859) (lf 122059079008326) (lf 10268876937)) (node (lf 4362543157) (lf 1116991672963498036) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 9297870665461944008728) (lf 15101239449) (lf 15101239449)) (node (lf 9298276040562678857908) (lf 8855301948771138011194) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671562897) (lf 138548129915004) (lf 936833393478991898) (lf 10671562897)) (node (lf 139101174472885) (lf 1008922874092453972) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 9371720694350722990108) (lf 70925010329681) (lf 70925010329681)) (node (lf 1148555360443678910) (lf 9372081032898448162936) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 936857586157355078) (lf 1543626759)) (node (lf 101716168319113) (lf 954849991749959710) (lf 101716168319113) (lf 101716168319113)) (node (lf 1477224663142137864) (lf 837755302262030364) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 876643) (lf 8264952079822667284510) (lf 876643) (lf 876643))) (node (node (lf 29138736029715) (lf 3424599) (lf 107761669537806) (lf 29138736029715)) (node (lf 434227) (lf 1080958476085649452) (lf 434227) (lf 434227)) (node (lf 1080987069898653840) (lf 1116998270368809024) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8657969233) (lf 9371810775139363586092) (lf 8657969233) (lf 8657969233))) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 8781316789903305113614) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 1035935129162006586) (lf 16711688377) (lf 16711688377)) (node (lf 6376087579) (lf 864774696171208728) (lf 6376087579) (lf 6376087579)) (node (lf 2039993) (lf 1008911876090298432) (lf 2039993) (lf 2039993))) (node (node (lf 864778000343957648) (lf 864774700667502616) (lf 8191246184813662093372) (lf 864778000343957648)) (node (lf 8523358271) (lf 1026938372113596502) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520101) (lf 7822230220953321111580) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590849) (lf 12013649934) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205143286557491204) (lf 3473719) (lf 84671522357256) (lf 9740205143286557491204)) (node (lf 892973) (lf 1144001176099864606) (lf 892973) (lf 892973)) (node (lf 1794243) (lf 1134993977180651550) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 9298167906335885885470) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 9933160468) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 954870335063883822) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 1035951069262037088) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007251) (lf 9372026947921477763116) (lf 2007251) (lf 2007251))) (node (node (lf 10537361557) (lf 107212988088350) (lf 8781343814799604269076) (lf 10537361557)) (node (lf 1126004372998078618) (lf 1008913531800387648) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567305452923551772) (lf 9372080980121890029592) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16846250171) (lf 9298276011418640646208) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528357437477) (lf 1116999920173121560) (lf 8191291226307494019142) (lf 55528357437477)) (node (lf 17114325151) (lf 1080987068958376032) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 7896071240443822080028) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 13288529990) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 2023552) (lf 1204359)) (node (lf 8412526040113556504708) (lf 954848892238331932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266882) (lf 1117019164512288870) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911047) (lf 8486511165991677591580) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3260741) (lf 8191020976244990836744) (lf 96217938927759)) (node (lf 7449468943) (lf 1026927928699289640) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 1080958478233501740) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 9150666016837537234984) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759285257) (lf 3260781) (lf 114361826410556) (lf 31337759285257)) (node (lf 1515671) (lf 107214463893556) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 6862891440528599253016) (lf 14967038151) (lf 14967038151)) (node (lf 7852564533) (lf 9298023803242437673012) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966579343) (lf 117660831580246) (lf 7674584209669826576410) (lf 14966579343)) (node (lf 95509714830349899919622172) (lf 126453166161992) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 8855193845887406506012) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104597409980) (lf 9150621006130030886998) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 891811143516471332) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 756691608145297438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 702645114417414168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131956832239784) (lf 6862945487022662680606) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1812127763) (lf 3342667) (lf 891787501600555016) (lf 1812127763)) (node (lf 7583834159) (lf 864785695783780396) (lf 7583834159) (lf 7583834159)) (node (lf 1513271052884099144) (lf 1080962876280012852) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9372026984762097385646) (lf 9150395803058917769260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268876937) (lf 3539315) (lf 122059750096976) (lf 10268876937)) (node (lf 4362543145) (lf 1144013270727770164) (lf 4362543145) (lf 4362543145)) (node (lf 123159665344664) (lf 9371702677753190219800) (lf 123159665344664) (lf 123159665344664)) (node (lf 974935) (lf 1080966172667084858) (lf 974935) (lf 974935))) (node (node (lf 15100797073) (lf 702645114081869848) (lf 8781496945983028166692) (lf 15100797073)) (node (lf 103915996946589) (lf 1035944471856726100) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843423) (lf 783712101901647900) (lf 1843423) (lf 1843423)) (node (lf 70927023841401) (lf 9127780360) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 1071965574978715718) (lf 10134560903)) (node (lf 828755251310133384) (lf 1008893187278503966) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 963856091828633628) (lf 876611) (lf 876611)) (node (lf 16846266603) (lf 8412553054010376405022) (lf 16846266603) (lf 16846266603))) (node (node (lf 29138736029701) (lf 3178845) (lf 129751902421006) (lf 29138736029701)) (node (lf 1482931) (lf 1135001673426501676) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 131951059927112) (lf 6107619411) (lf 6107619411)) (node (lf 16175194321) (lf 1144008871808401452) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 3441023) (lf 7231970431693979353102) (lf 102815008792731)) (node (lf 1531963) (lf 1116999922454822970) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 1080947480969412632) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 8855392024062220468288) (lf 8389615707) (lf 8389615707))) (node (node (lf 1008911880251703440) (lf 954846693215076376) (lf 936852085176664124) (lf 1008911880251703440)) (node (lf 4228243487) (lf 1117010364661170262) (lf 4228243487) (lf 4228243487)) (node (lf 59930162274341) (lf 9150395794262824747036) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926621089889) (lf 16577101844) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 108860778528776) (lf 92919001391241)) (node (lf 7315234853) (lf 783718703467708456) (lf 7315234853) (lf 7315234853)) (node (lf 1925259) (lf 810740301567524904) (lf 1925259) (lf 1925259)) (node (lf 132507057627309) (lf 8855247895680004816936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957885309060) (lf 3539297) (lf 108861986488346) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 1008913530592428078) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 1144037460319125600) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 9297969756748374245422) (lf 2023635) (lf 2023635))) (node (node (lf 103364630364308) (lf 94567664803884) (lf 7674584206371291693076) (lf 103364630364308)) (node (lf 35738222026781) (lf 1035935129564659776) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 7084261378811794538524) (lf 1826911) (lf 1826911)) (node (lf 70926889607277) (lf 1026937269984591944) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88255274414894044227608610) (lf 1144021517937393688) (lf 8707863110767084290118) (lf 88255274414894044227608610)) (node (lf 8657575997) (lf 1135030259721961539) (lf 8657575997) (lf 8657575997)) (node (lf 16443547845) (lf 9298023790048298139676) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 13959618640) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c3b4870aa563007400a808697df427c0e792ab07d61d0c17589b30a664abc3dc876913421f644db4b9797a62fbc21a8b96a55f11f423a81b90b4d4aae84f81d325554ab6399830aa557007400a8087213e07542df81c1039a26cc01280150a6a03dc4b68995133225d44b8807325530374845509f85d64a4c95392a8a117023c046908b213e061484c52a9811a02dc95052a7803a005494a4fcd88963f32950c2c713214a765c287e517f14a4e17586c3251711d42369290a44f08fc1995193886a464a84dc7fd104d423e2d181ac90930b84424508d85c21d0c3ba870a95f30c8c3854ab9957207dc0fa8b2a95732b3c0fc8ab895eb2de40fb8abe951f0b7c183430b85be0c2a175d28b252611f423a908d0dbe0bac5478aa9174e26cc03984cb13ea2fe40e781b703862e149358a330fba1d0c61987690f6a169c296856f178d2a3e36f86e108ea11b43198af5099e2a3c57c8af114fe2c4457e80730fba423a57cc027002a489c10e821b05120ecc94e82bb16d201cc57c85392135489e1439227049609cc53d4a8f951e4a9c14392a9254229fa954c0730496489c55a82c1211d4a9e0138015043a086c1e08288a11f2bb40e789cc951f009c00a8a8f15e2092c15d922716d2087410d83b705112bd626589950a76132c57a908ea54b1da43ca529d955a2a2c3ee8a9895f327944fc87dd13ad2bd6039896c85d7423436f86e1004e005494e82eb0eae18cc3a98af505120a1c10e83b307820efc17e8af915162ab43ee8a99211f132c4bc4af9803a005457c908f010a021c26585390576426a94fcbd7083a2eca84dcb8916ea15b45b6508f803a11d4222908f05762da45be843516e214ac299909b05762db284dc46d002a00a421682bb16d22de450b89d7083a037484d4af995da2c443ee8afd0996260a57ac46d002a00a4216801d08ea1114013821b253e2bc453f8b0516022ad40fb9079010e14cc29c8af915ea10d420e91c0a53f0054013821b253e4a8653d8273244d4a7e00a802704360aec15a8abf12fe2b3c2658acb244e07e455c82df060e0edc1da8adf0ae22822913c08d22bb0a4c14a915c909b04fc04342eba53a423437084b7155230745d38641161a0894175929e90931dd491342eb85120a1c1bc81ef042a2cdc16b833904a2212442687fb0ffa219c45882ed05d6115438d8721086a30cc5e38bdf078a14b451980db13e94a7684686e10c5a189c58692a1253a2fe426589b2a5432aa494fc2b515b54a76013801505120a1c10e83b307822e143ee8c32a5370a1c1d9821ca11b023400e8015211a18b44d980b7252e021a846d29d011a007400a929b253e11d4236808d0052007400a8081130626cc4d48633085a26942228995211e10d44ce852b13321074149908ca11f0234149908ea53711d42368029003a005494b89b30c6614cc29c842d088a4a6a94ec47508da0234014801d002a01c405b89b312f2260c319862d085a26944d48445132a01cc4b685330a7226744cc8435083a0a4c8b1528b811a4a2c34892930db61aac35786df253a01c405b8979254225b4951c07313294a860468071016e26a44dd847d08ea11b4014801d002a11144d986330a6614e429d842d0b4a26544d2899d133226842c08435083a478294ed29d25424a5c4d952a1811a007400a89b3253f021c05b529d811a007400a8633253a021c05b8979134a26a439e808d016e089c90c890d1002211c94f834512d94a7e04680b704a207bc0fb828712fd4a7600e8475088a11b400a8029085a14cc29c9297253702144ca89a5135226744cc841d253310d48585297811a051405b5293803a00549499295828a021a949c47508da02344d680b72523170c266528f921a257440f528d8fa22e02945c08d05594a264ae88d2a50f1da43db42afa10241f4225907e855b0ab419482aea50b07ac11f481d92562072941c1950322059c17083710df60cca182c2df06091e7e3cf86f30f354a06170876f06e949fe170836e8f3b1cb43ce527d862e48f4448527b9eda3e9c3f08faaa4f33dc47d887c51f6549de76787cb1ddd49d61f587b8a4e7147c2215271923a22764a0889ca4df0ca420445178e7e145a936c94910e9111620a8444a4d730dc5fc87d1170949a61a9835903bd499e04680a8a4cb17042d65263811a029c0548085010604541f98359245149864a88850a4bf24ac4724857881a177c01f84228fef1fdc42b525d8cb6120292dc13701e94966450884591e2211292bc5590e1549561f9833290a7254c4295253853e0262928c099246348c4429524f8aba1202926c6e10d11492e01f824b089a492602a8078a48f195414a826891ab144c37788d5248b255c49b48a592a22292921c6c90cdd4906327866ea47f0c5c432923d92ba21c291dc05b013148ae1fb8769245548e604c923788b609a2406c951101904ce0998332a46b25444155233905a48c64a9880e90872504421522f894e02a226bc46b08e6133a26ac4d508ca135a47dc8fd11f548b626d8512a4571d0c2cd87b8a4531d141198332a44f0fc41bb437387e21dd41b95225896602b2911c73f09b61c7420e85150bd6234c4ae8900a4431d0c359921f8476189290ec5c70bc9486e19b82d703f60e3c1764f9f8e7a1cfc7cf52198b8e185290bc205041a00c23a5c7390e953bc639c873d1de1) (ReplayFast.packedGroup 6 0x1d3a5b0c015004a03d400e85bf03aa07040408971131225d406d92a321152ab617583eb140a2ab4588c34b08112b7e083810514b52ab65568a0994120a22556c1d514f726dc3e989ac9413009c00a867b043a0a12502c2eb004e00545028a0915322794565834714f62f4c55692d725ca0fac9858afd044a2b7c1448285081219ec1a5821c95bf2ff438792d70e720de41d983b9074a4b7c5128b4f05ae036c1ec923f05dd2ab65658a7b13ca2a640138025002a1da45568b750fc22fcc33e879b0f2a4ba4973872b164e289407a821d17d6036c0fc90e6955b0eec3cf87990e5e4bca53dd31518061f1c97f8adf17e5282650282eb0fbe1f543e492e114f628249898ae307764bc253dcaad14f62a9456fc3bb25d9282697083eb05d61f545028739011e0d1c5048adf25ca27e49858b11044a2f8c5d5908f0252207c4008871062e0f645b082e1074a0dba847c08f05aa0b5c16c92df16c20ecc1b74bab80e62eaa5f1c107020a2f8c8478a7294134b8417587df140a023c01380150ed2282456a83bb25f21e7c987879902fe2d64340872f145e08746058b33070a07e488553178e5a2b1e36d879494134b841f587430ed21edc50282eb011a007400a8a090e5a1e643ca808707761b7405b897e9413282436d879e94134b9c1dd8ac70ade2822970c2eb0fc61f243ef8a050e924b5c55f8b81171a19f43b4879b0f2a0f143968541211e076a502c2eb140a4bfc9709309971a1f8c60152e1940a171454c82c116e9251e4a4894695eb0e3c96e45c585d64b5c138808f0fbe1f8c5c08a8b0b8a2c6c96e837907064a045a145c5868e1da43a1873908fa11d416f872f0f2a199433c8af516f21c443a789450ff6240c2f285c50b8e1c2c5be86a70f6e1ed4543c3f70a32169a502c2eb150e4b8c502837925c24c541d1930897a7041c0828bd3211e297a98ad31318061efc5fe53138faa1f2461d5309a5ca4c243ea8b6126160984588530b811a4bf2984c08d169e098497e8afca60f009c00e86a70d5e08fa972d2e517e61f5461552e58fa61f7c5fe4a8785d628141bc8271004e00541de83b70752085c543930725ca4b7458c5307802a009407a92fb26121f244f29307164d4c264fe8b3f260f036c0fa90e6a5f728943e48a3aa5cb1d0c1f587690f6e4b7459387df25ca2cca543c2eb140a0ea454c87df0f922ac41f5876925f52816138808f004e005497c93070fbe1f543e4930b26122ab45438ab10f3e1da498786790f3205fc10d8a9d0e5e28145418389262307ec885530984e24c1c3ef87d50f924c2c97c930916c22d941f592f4a61309c498387df0faa1f249858027002a4c4498983eb25ea28dc1c484090696085c98492dea5eb1d0c3cf876925e94c4e1388027002a28ec61d83890f3e19e410d8c1703ee442a988c1c91376023c0e4817f136e4c3e01280150ed21e64396872f01f54c2e23f846d185e30ac3cf87690d121cac3cc5307a60e4c2a986cbf30f8e300a985d2f9169e28941c4930b069610241f3826115f94c2e54c8271004e005410b8b27261307d488552e7877a0f14973530783922682982c1292607426c4a6430d85be0c32980c989131a0e0c96e52ff8f921f2c5ba52fd8d5e0ab297dca87154a2ac43a187b70d5e098453f52f9811e4b1e17092c69677023c59d8c3b07060fac93f8b60a5ef1da43cb52f58db61eda979c027002a0a14340821ca5e330bc9768ae2a5df0b7c1a58308a5db19f414452eb8cf21e5a974c3b707824b9e55f87e315954b96357826115cd4b8e54c87d515594b8696e92df964e1f5459d52dd868e1ce416b871503ea4b6e3a782ed25b34adc4a252d7a5ae2ff43eb8b74a5af1f543f18b88a5ab2b2c3ea8adea5531d0c95452d38e021e52847c3f7211d4b463978798a59f1cbc966c7690f314b2e0e589b2a5931ffc44a4893912604a2411c94910454b1e1f2836ea58b034c0f7830aa11f023c0468115211d4b0e1a5873505be009c00a83b7060e1e7c33c867d0435244e4998912a5834aec09252bf92ae208249ac801126a1bba95ed289103d4aee41092b792ae219a955c7750f714a4e4008871062d4a2e4ae890ca44f009c00e87b70f721abc3538521244d2fbe0928aa9862e48f440f48939046252444942eb85d62fbc554929325564a2c4bc4931926624c2955c7410a7614cc54c87e50fb22a2c55692a987d61da495787b8a5171b0c945808d256202da949cab10f9a1f3c54c8a8b215b07544bc4bef85d64a4c5f790ad186e1f343e78bf9170a07544d950ad804a005495592b9256e4aa43e78b750a7614d44eb92b116da2da403985bf037e072c52790ad142d4aa60128015180614ec29a92b113fa2f3c5d780730b7e06fc0e58a7701ee4aa451d52b98fca1f345c652b793221f3c4dd52aba55614ec94b89bb0f9a2682955d2b125554ace58a8ae304c22d92955c08d004a005405b89bb12da1f344d085351332265403985bf038207344ba8971215b03dc954509f8e0a0cca619c84b126620925f7cbef25624aac84f929305d630cc85692b2a56b2bf41308acaa567023405b89a0a15b1f643ab92b107d60234959808d004e005420480b712da26dc4ca83b7077601cc4c4821712fe07d485652b3897202dc4ca4c33a5621d0c3618bf90a8a27d42a386430c8a2e9c3ec873109c6173425c80731866)) (q (ReplayFast.packedGroup 6 0x87c9888c169533023c9408027002a2d3c60183850f8e2a6255fc6bb0c561a22558cb270fc62c6a54ccbf30cf219f410f8beb26222b2a502c1ef050d1c2639c8713245a1d3c53d88d285d719e43ca423f940a0bac384879b047e2a645ba87e115622fca423c317247a211a558c2bb26162bf22e2c72f061508fe17587e30e12281411f879b0fbe2e043b48027002a171455f867d05120a1c3ca92e90c020872549c18d062e49b441d479ba5fe4c22384c79b027608fc50282eb138a07140e7870906f20eec4b88ae70a5a2a4c55889888e131e6c0dc81c5028e08fc50282eb0e12289497d87df07d61da45178aed0f311c263cd81cf047e2814175870915cf4aa455cc9a10f9226ea384c79b039e08fc09d89c5140a0bac296879f15261c244d087df13592a4e54c856f15251c2601380150cf219f410e8ab9221605cc873423f940a1e6c175873925ae4b8c972931506aa0d1c3a187a107d62bd458c8b21026a04ec0e781b915da08fc19982df0e124b7c28487150e9e25143fd88671712282496a8ab1073a2cea11fca0505d64b9498a879b25ae0d541f581b915da073c09d8af516324c2c3a192e3068e1ce423e8475004e007411f93070f76169c2968ae70c4e1d3c4a287fb10ce2c9496f840917130b5c1bc82ef01c62662592c027002a4bbc18583b304352c861f5874306aa04d459092af0f721eec382930706652c862368029002a14b42154b19944a1f5451b4af585d6281496b81c50f352bb63a1847d08ea1bcc37c87b9244e169a573c70f0e262f2a558d2dd12fd21be1f88be28fff1ffc4374aad85ae0bba552c44d08a2170c8c74a058f3614c429b82eb0b7e06ec0e981d1155a281439c897912ea26744c88999132a0d1c08584db0f961c4c4dd874f136e250c35388011352234c524c4350a2928164c887e1135926de3a187690f6926365e787cb16d921c6014853108ea007422185c303a20514438808f02de43fc880844f132921c6047816f20ed1e6e1758a050f3621c44c687cb0f7e2e240ea89b6931b26341a48739156230ec3eb870f171a29242948baf17ce01cc08393050e9d2a0e3fe8827025129260e68bcf187615cc51d49f9a606049a4c6c9f90f7e27f2438ca0510e22d845028871039a0bac39c8349131a27140ea81c113121c544b889751487036c0828a43024926365028871039a009400a80f5131a21c43cd8a0505d6009400a81cd03aa03dc9618a8300e625e24c6c2eb069221c4502898d039a0704095812901a604144e28a0101b629224c6c2eb06921ce441387fd129a2634550c7130e9d271616f83b706961cbc184498d940a21c40ea81c10f360bac4c689c5179e1f1c5e149c5904e1ff44a6881f1002234c1a487390a522b7c3a786e9151630bc5ed89c514d52a2e3e389ba95072ebc3e38ba2931b209c3fe894d103e200446983490e7226343a781c1039a1ce401280150dd21c3438a8a8301ee2c841db92ee950714a49618adf14922c944e2c58b0a2526365e78a5725861c5459f48718f3628141758739131a1f843e58343185e2ac44fe89c5179e14a45d78be700e6041c4388128938b0d0c38989c514ae04ac09480dd020a28ec0da8a7694af1ce452149c58b86023403880b7137526364c68a050f360bac5c689d7151627145b68a7f211e1c4c1a4873914ad29fe04780dd147e05fc50b4a578256290e41387fd129a1d3a51fc0dd01c228fa4e2c7c717020d2439c852916d22dc40398107148604a24c6ca050f360bac39c80d3131a2e344eb8a8b0f8e0d245c089c50a522da45b88073020e049c521c81f104e20043fe88d3129a1d3c37487110a2a2de421a908a938b009400a80f7039626424c6ca050f360bac01280150fc21f2c1a18c2f156227f44c680f7039626ea4c6c0d30e7214a45d78be700e6041c0938871903e209c40087fd11a625343a786e90e22145460b84350c4e308a3cdc2eb140a26343cd85bf0ed21d0c93a87b907a20fc41fb83f5138a290c43889d70fc227c2521ca8b0fc22a92438c105069221c439587950d02290c3f08b5918562c22521cb4315da098455f4a3f942e0f0c58d48718e7228fc3f08b4315da21c45bc4a3f8e722d645848c0b10e30b64112871110e1271652787e114d51e6e3b48743004e009400a85bf24ea1ee43da83d107e20fdc1fa86a7262e2714563879b0e5e1cac51f8a4f149a295c52480fb14c608741bd80e115ea07e4521917b078a19f485649c5938a275c15d89cc8f374c5c3488739004a00541a48105158e1cbc39580fb0f3629fc5498aa1153a2a0c070822b0b8e049494786148f37009c39780150e560874386834915ce2c643cd90ad03960f14980897ea15b0a1c1e34b1985ae1cac397870d011e19f43c98ab902fe2c6406d90e696330d1c39c8a0d044a21c2573c73915ce2c6411283d905b221c253dc95d128526364c68a7a97571ce45d54c2b84c22b5253dc2eb14f630ac3eb87d3170130ae61587e11711423e0398b68a117189c5be4a7b85d629ec556c9b70fae2642425c933109529ee502808d09964a9c05b498d940a2ab44c681d512fd263650282eb03aa29ec502898d03aa4c2c4c1498d931a0754502498d87d62f8c130898c97c7023c5e9c2e10eea0dda556ca05155a2d860ea896c955b2ab450283b307722d848564871862e21c44008bab9286) (q (ReplayFast.packedGroup 6 0x285a53fc7130ed21d0c39c85310b2e2da44eb87b9136e2cec1a4832b0c3e18ac3a7852716f2251426c841d0ff6233c27c80d314fd2e2608584db0a2926ee96c8aac86b303b411f87e113760d625bac3c50d1126ee4dd8b4f8c5616fc59dc7690e8611fc23a91a6937711fc23e8475011a00a40138025071218c44dd4b378e86165c3dc832b0a4d2c8638f8b0d81b62b2e9608aac93771da43a185bf0f720fd415f8b0c8f371da43a187b9136e0c8c25cc61b0e150e263b4863b0e4614d429784ed16750d663e787e101da08fc23f847508da00a400e8015186e18c429d85350a5e18dc2168baf088a1adc61189fd179e2f9c60b873d0b8e1c7426d8435020e107428a91e511a61b1440089010bc503b61ac80ed171211d411f835901da422c3a087230c6200a423f80270c6e174404683890d760fd455840ed86b208fc07686370f36309c25c8c2a8f3708fc076863706b212e46158b20897311fc23a808d0e860fac9438ab122f503b607683b7077a0eec1d48359004e005410f8adb09722ccc5ac8c0b15aa07ec4d68a2f1666023c0128015252e03d44f881bd01b629ac0a6916e89730d64076846d08fe0eec3448015076e009c10f83bd07520de404784b915961e6c5ae8a33166e303c0fd8669234205344dd8a6e8f371f7c5a78b2717d60b6438a879a95b711d423684cc95972b6c3ef8aca897308fc076835908da11fc1dd8689076e11d40468631099a101425c80b704aa0aa435d897f8dae1b4c366920e89730054013821f131226944bf899503f619a44d084b923992d0e0a28082964330dc3e68bf895fb0b5c5434a9385b20f6c0a68a92950f1c545434a938e720d240828a9295f3147c2d34ab9828a076a175c72b05d52ac611782a8937706f44d94359847e18e4076837913761c34396872f0a8e0d641dd83bd157218d40e78989134a25fc16b879b83f62a1a1acc9bb0e5a08fc31c854706b21b7c94b8b2086b308fc31c89bb0e5a1e6c378872f01da1c3437987b70a8e0de43cd8b1907e22bf416c832906b2097c5f181ef15622ae65fc8bc70ade28ca558cab1150f1ce419e92da937700a423f8027047e18d431785d10c7226ec1908353150e1e6a4ddc23f0c7226ec3a187470f3615140e78ab89377007423a823f0c5e111431a863901da11f4013801513762be43cd83bb043e2d0c12f832f1572073c0de85470a8a16ac271852695732ae44d94b4388da18d400a8029085a18e41de8025002a051407a85470a8a138c2844af9805211fc013823f0c6a18bc2e88a87950e0e263b487b707122be2543c769158d26ee014847f004e08fc31a862f0ba218e407682df076e1e6c3b4870b158e0e263b4847d08ea26dc54387b685670fd4357822f056503b611f89bb0c7203b439792cd07112bf65ae8b430fc62d3a1c4c0ed047e0b7c1a6872f060e082c184808f25021e6c204813b07d20f9c1c480f30a8d2a663818798871311d423e85ab25662a641c487c925692a665ae87c9169d0e260478adb17f229bc519838915f926ee11f80ed05be0d3439783070422082c23f846d0d121e7a076c08f250208fc23f847d08ea11b40468029004e009400a80ed15320d6c39186390c6e10ac26691bb13762dd45f98b3316b22f0c5d18c0b17b610748c18ad5070607ec8dc4b7588ea11b4266908f23062f6c5ba87cf180546ee39187410c6218e43b48b3b09da14648d3c7b9136e46161fa86baa3070a1420483eb1375423e00a846d005210ac047928108fe009c344821f0f2e423c3b487cd15c6305c5d78b65167e2f3c1c18669083a474254cc23f1532422c1a9918523062fe43e68b97186d460e11f8a9921160d4c8c15185847e2a648458353184e460e5cb8c2aa117422c5f98c270fc62e02845d29d21161f7c5ba517b8c561aea847c46d08fe1a245a78b2717e62fac56581fb070619a48de508b8fc21f8c5f94c3b8e564baa54cc23f01da2c64013801515320ca4976831b04be18d410f4a99a5ea2a625f1c1c3164326cc4d087e313212c660a2854695cf0d4c5cb4a9981da08fc3cd8a99038a151a54cc79b011e4a0458c8a990f3d1e6e3cd926a81db08fc0478027003a00543968ae70f321e7c0bf876901da2f8c590879b06a6072461586790cfa087c20483290106097a615d30d0fbe1f246174be3847e11fc23a846d0c7218dc266868913760a125c4cbdb16ea2e246014bdba5724a3461749bb811a096c05b89a113761f344d64b21811e4a0423e8475004e00545fc8b5d166e30dc93587cd0366309c53785ab0cf219f42c28c0f15b6087c0fd838323752b9e396808f25022b9c9668b20972f0fac2044b3b8e8618e431886370ba21c2c19183250f6e2c9615486ba964308fc23e8475004a005459d926b0a7214ac07a85a50c7218c45928b2116ea2e263e78bf2967708fc23e84750052007457a8b190a7214ac22185a50c7218c45928b21169e2c9c51289e5172e0e1406d9182964b11d400e802908862d9459f8a3b17ce2ebc4fe8c23070a036c21a918296431f344f88bdb166628bc5ac80db0b020e148c24b1986a611f423a808f17f22d7459b8a33186e0e1420483e914de16ac57ec585029a469a57ac025002a2bb609d80f495cf1cb43cc879f0ed22a6697d8a99164e1f2459f4a99811e4a04013801515321f7c3e48c2f16ca19e433e838525e2) (ReplayFast.packedGroup 6 0x240c413862f16fa171c2f186650f3e28fc09284f90202136429347ef81da170c2df838906b20bbc11f87cb12da26343f789450ff6219c4678903133a26cc31a8c1693671c4c23f8475011a10743178c230b8e178c33286e315621b024cec7cb08ea00744ce89a98c5e11124cec32b06361c4c3a3852709b21bdc38187950c6a199433e8c1715c6107490d84f90bd64b1459f496d8b7e1d1c23a801d0ed21ee44db832b0d4e111429386f7158d234e07683890a621d1c1ac823f05de11d400e89df0e262d844eb87cb13fa1da42cb87b9136e0cac353844513da149c46986f7128a1e5431a87fb0cca27a4481841d0b8e178a4b5c08f075a4a022e2c4cb252d0e2611f835905de18e42a180ed03a60d6411f82ef0c72150c39c80ed07122dc45b687130c5e2df43a78435129a1ff446d8b890376293a1c4c359047e0bbc31c854301da1f2c4698943100224342e28389037629da1c4c739011a1da4159922b0c5e291c52d838914ce1e5421a822b0e56185c2e38a6291a71ce43f787690e9e1c3438887130f2a19e45dd47ef8e722a845e745c591a618e42a187390c5e07444cc899d135210d45c443898db616fc4db4359847e0bbc31c80ed011a1cb429b85290c6a0d640ea838913ae27d43e589fd0ed20acc4378795139a275433e826113910e26076808d047e0bbc31c872d0a6e14a431a835903aa0e245b48ba70f962ebc3b482b310de1e545788b470cfa0984561438981da08fc17786390e5a14dc29485c30c6a0d640df8adf011a02dc03881d50b7e0e245ef8b85181e1cfc1a08129103e2004469890d0c5e307421a85c70c26145c34887a5136e30da1c4c3490252207c41388010ffa234c4a687390c5e1d3c3748711180e29245eb435988da0054014842d136626544ce896d134a1ce41a481070e221d3c4a1894d10021ff44698827024a034c28484d90a2a10d431789a885df03b411f847f08da0bbc1ac8b81071214d43968c270f9630bc3b487990f2a17141e28b4f0d11171629b89f106b22e049158a6b10de2d641e9872d0ed21e641bc87950e8614d4613834908fe11b4517814d142e16fc2e187b90fde0c6c06d8b330b8a0f044b54a178e5a1da43ca87990e8614dc23f846d004a005427e8bdb01e90e261778bc301da0d645c0808f0712285c0bf81b5038e0de41e18a6b13e22ccc1a081050e4203845654a17871208fc076847f08da009400a81c702fa03ec3cf82df069a1cbc183820b12d70844344438985de28bc07683591702023c4f1838916b20b8494083af0ede2b541bb83ed056e2c221c4c0ed05de2f0c1c485c30b7e0d645c083d306fe285c4f883410fde053453581bf13591fbe16c896b0b62023c046917522e6454c247854b098226b446081bf0fde29ac45a818708c604943b3882706ce1ff44414a1797860e2423a846d011e00a400e80150a6206ec0a2842b08862e8c5359075029a2a948b849e3804a00543cdc13b01ed0e2606e887113e10d660ea89ac85df03b411f847f08ea11b4046835905de14d4396879b071127461f38ab08f371d0c3b483eb0f321e54558928707762afa177c35901da0bbc3a187690b7e49d2177c0ed06b208fc17786370713075454589b285df08fc1ac80ed039a0e243e381d3179e1c4c51d8739011e009400a80f713fa27141a480dd167e1d3c16b89450ff6219c1778379070a4a045b24389839a11fc23e8475011a009400a83890302278c35b8b1b055a03dc4e28a170a5e16bc51189d117762f3c5c8879b1765288e23a847f0d6e07345148a1b14761e6c51149d1811e27442e18b0514de45cc365917694df06145374b05a3321b2c8ca49d181ba038c4e84a6f811a433a50bc025002a03dc047808d186e2f1c51989f50b7e2c1406e917722ae06148cc49e3805211b400a8431039a023c04680250c622f1c6078a33174e10744f180f713ea16fc06e918922e206148aa49e3986e060423e84750a622f7c2d7858b22590e261c48631038229ba1c4c02908da005421881cd08fe11d404680250d6e0ab458d80f7138a278c58a89fd167e2f3c60b8c230d2a03841c48a1693c707340128015163603dc4e28475003a2c1450b84450c7614bc4f1879b1656301c5dd89e901c2464a4f1c025002a03dc014846d0862278c5118bb3253e03748c64b058d2e1a4c5824b1b8a7618ea50bc1c114a51e6e23a8029003a142c224846d002a10c40e680250c7614ec07b89c50f3610d4349913a8f372c145978bbf13da1a5c0708389883a46321acc35901da08fc23f847508da00a400e80150712293c9158b8d0f8e2e1431885350a5e18dc5b4844308562df435b8b6d16e22de421a8693083a47921c4c35901da08fc23f847d08ea11b40468029004e009400e801503021e6c5c286310a6a14bc31b8b69088610ac5be8b6d16e20e245bc8435171a16bc20e858b23c11e6e1ac80ed047e11fc23687390f8e2e343b4879b0e5a14dc3cc879513ae0de41a485bf167618ac5bc86890e220f041e2874f1636285c4a280db14ff1fec4338aac8f371da43a1847f08fa11b4014802516da29fc5b884ed02161e6c2bf8709067a2c6c39787990f2a2f6e1e0868905be17b62f6870a8f372db453f8b7109b600a4012847d09da1c4c3a4873916761e6c315872f16f22da42a18b1b083a0cf43a789450ff6233c27c80e3038e)))) (q (q (ReplayFast.packedGroup 6 0x2db6246848f0daa47fa52dc37114b62ebc246879f16da09d41448ca297cf0974199487b862e225c43d4a5b811a0dc40cf879f175e123452d8b6d04ea2f9c1448bf99b6a072476a4be7891a0ffc8a2482d92a620b25f1c6450c8617343124bdf8da645125edc7230f2d2f5e021825b04412ebe5d791f9179f1b5c9024baf8da61b548fe4a238826120c2154371944612641b890d506e2288c5d7849522412ebe1b8888b1446122c5e78baf0f3e0a24891912704ee1e1477a4bcf892e44925e3c5bd09992f0e209804b085929be3c291d494a7023c52943719446126424b837121c2222c3cf90df05021e3436f8b9e86e70b841b94a3b96ee2e3c3e48b8691cb2394495889e86e3222c5118497092a122c51d816b14de45241b88193177d0dc60b580b3011a02ac05382a7003e2efc0b0816305c215841b84bbf82e2440a537c0b3011a17040cf80ab03ba0f9c48d4a3b9116288c51d8a6f092a451a5ddc77306dd29be24a8497229202cc36f828114dd2ece7528e9b0f923aa251dc48b111602cc51d8289175e09d464f4baf8b820234059819f17122e9e23484ce9477288c24b914d0916222c04680b3033e029c03280670156170422d845905021e34338891f125623942bd84ef099e17042348a3b0b560fd43db87050666051c3ab854697471e7c5cfc2891de92e6e02e804101012e4653e8ac1171b0aec55b4b8981561abc2d5488b94461234445911e970b180c10e488b94461264246888b21b52e060a281de96db1e345b64b7d8f1a19c2488c9491221222e5118495091a222c0cf913e9117288c0468495091a222c89f8a5b82d605c40b9910114a643ba431c88f10c5246e0ee81d906aa1022445c48b14ce288c2469081144612348a08a2316fa123413a808d0916116c3c686711236247c4a9892b10ba222c16782d3051a090412580ad14b644425bec3ff144612348a24b7189c61c2a49bc9370ddd2db63c4921096d3056c005826c96b3008410d483d91fa20f2511ca2316b247643c291da96cb15dc5b0c8e11185206e48d8953118501f64a9881a80f701f4000807a96b3288c3c492050f1a288a5a7c0bb02b520ae41589511131235e4a488d6968f08bc1554b3f85c20dc259dc08d00ba02c40534b338cc619843854b2f8026008458dc28904352c26209804508592c161448da895c72b7c8fd849b23ed2b7e248848f2401233e95f88ce9447288c88e4a4d84ee19c2511ca4d14452b560168480954b046c07b4a778f6616aa524c2ad0526323a511ca231492254c42e8a7715492b1e50181bd14312b0e3b78370957f10643854ab185260b3a552c2cf05264362444c95311112a862da857895170b9c1014a7b86a61022527d2611231288e88e8a23149a293c89a4a7787fe44f2537c289193d293e05982890f3e328a526c2812271288e22d849314d6293c526916b22c219c448c89511056124c2479169032e45640b88493091e45a40cb9159030211645114a4d949e0604247819f0326475c52691af12322544415845906c205c40ac485190a2254442d48e192a6238252dc0130042296a527ca6b149e44f2535c27504ee4762527c49321b2122c527907f14cf023402e80af014d293e046845b227219c448f892b1116246c4a9885d091e122c88e913707fe0b4c167824104960a3488780ad003e004c0108a5b02d605c452790fe94b70e841738289042d294e0638a4f8aba058a526c45b23fe475c14086709493246c22d86712271291e228824b09860b4c521c861119128fe3a387430b5d28ee234846514671d1c3a185a48eab1d543854a2f8b7244f2417c92b105d288e1b08158942f011404349fd80c611124fac2a90d8127c611d82aa93db140c07b49e39332239a4efc2e505c600c2490c8f1124219c24edc9a9244927560a18082939b187c222486191e221824e4c9b304aa0cca4d9c25d027a021a4d4c199033a0cca4cec2272431266647889208b5b012c21745a98b5a11c42d4499588e611ec2d349918d5a1a9424047b98e860fc4955436f8e861ee2183c2e107560c24183836f008e08240638030931b011421749898eb61cec3e086970f5103ae16f80eb069e0c224acc2e112b125d609d81da92db14d40ed48bf917e118a4adc7fb118525661f7836e921b0d5c5cb48079282201a469ca7b12b5226e3388895901e22464a9891a90fb18e42a2436785b205341b3487185b20d9a434c3d307ae29344378a7690cf2244413c95d12b5200610e82868ffb155c0c281568ff7254c44d47ef8dbe13323a8c8a91282204226cc895112e25621c4c94910d10d660708aac85df257443e42b38e721d42076c23f011a03b4177863906b216fc2e184d90fde074405b8071174e0e245b489db0c6a1ce43e58343020a2e6c5d78129056626dc353881f15e21a445cf88010456243490c47ef86b226522e2c3f3055113660ea899487132da45d38a530f9648ac5d7435986b208fc177863901da18d41c48bc7181e107400a846d005210ac9658bc71466278c875887101ba27d21c4c2ef01da0e241a4834309b2275c2e2899089b3074c5b043898e720d640768025002a0e2429888d309b2073407b89c503aa07044cc898912ea25c43898a4289b3234c1c4835905de03b411f8475003a16fc3f78b6d13521c4c3a387390c6a2de420e874f128a25343fd87fd119e) (q (ReplayFast.packedGroup 6 0x4cfe0cf84b114cd4cf605784b3015226a4533533b8cbe4ce632e870aa66f03d407b8735151d4cd621d828d2667183c35d53318efa15d28ffc65503ca47fa545c4ef083a2a2c07c532f8826121c240532d8caa21e2995c04701ed4ca61208078a64f200c992c80d24a527b602489eca63f121c98f51af8cb612ac36d91aea64707b430e85d0a64300ac10d5253893e494a98fc609178530ae6158308a63b10ec07fc75122dd03e607f801701f14c6e0c980aca633157c38553178b8e089c30a871d121e23c42f2531583264812989c3ed12094c46414890aa61f2034965530d80c62d0a984c55b0e154c1e057805d16854c062fd8b08a5ff13d421052fb8cb612ac30f86db25eb1adc35d83f5055208e4222528da51a0262979c04b0c1210c2978d2b908514bae3b6870aa5d3499c0d880aca5cf0fc43ba87bc8bdb17e42f652e587ea1eda971c5e5120e22da970c46525bf11cc34452db922621ca96bc0a700ca0cca96ac50308614b363be857aa597127c8c947f9881a015422687f911461082962c65b0db61a22752cea508414b0e25885aaa57f197c32e92b989f614043854133828604ca95ac43908424ace4528898a55f17f410d52ab8a0610aa954c72d0f314a9e4528802a547096c040521b807a486a089c0bb02de055a087c10f022600c294fc80d012d4a764178813012d4a369188268a50f1cc428452838f0a1b4c33a527d803e020a93ac1e504d149ce30f8440a4db22642a88874a49f12bc927526b80c600c2932c7850da619c2931c051248b09dc92252518a3e1102922c293247648f64078098a477214c327829310f2003c134522f8c9e07943fc88bea45b193c43c52279d4a108a8bdc29324a245ea912c44d0841487e43a8918a4334864134521b8cde49c48ec521990b222fa0f9c0e703e61fe28d0c1ed2341483e481890ea40b05dc8e852018b7e169a8ffc2a304d147ee285843ea3bf152c45f51dd895a01a414680ac82b315440ac44ff89fe1c2a8c4c0490861182e0bb91888bef17dc305870aa3b749f420151d989ea1092845c0472115475e496869ea3ab15445a751d1818e058a8dec64f10e946ee25591af8c3e1aea8d3c051012d04e60968139066546862f891998c3617428c9c05124a5463625680690159462606380f6a3070604149809aa2f7193c8bac29304d52e2612d808695c716ac56fc77507e22cfa561c29f22dd1ff60c287fd000a025a53bc649053e1a824edc069112d27362568069014d272640689b3852645ba4cec80d12cf01444aec2930131255e02089c892a7023c941495189662e224a4c08d13b5250602e926281171234045493f808226ca49ec4af14ed24ee39e899c927312a4939493789464992499c73d2431185e39e86168c331cf430c46138e7a184a30ac73d0c2910862068420884b1034212441f881a107a211c40d0845144e39f8512924b1cfc916474d8e721d323a7c7390e9d145639f85148f571cec3d547ad8e761eb23d4c73b0f5110fe207843e886f103c21b443d881e10f221dc40f08750bce16b82f285db0b5c17642f185ae0bc221cc40f087124161708ac291fb2b8c2468ade912f12ac4e64885912e2212427c897109d20fe44b883e9053225c41448b9929222e240cc9491031223e4a489048ff3223c3fc488d911e223242cc88f10b120ce4478832902f223c40b487992a621e23f8c9530fe121064a9884091b723f446d48d191fa2342458c8fd116120d647e8834920f24cc48348af926622ba481c957126d030e4ab80c291e3255c481487f92ae21fa41bc95d106d23ae478896689c3250427047f392821fca454c941115121d64a888748fdb25443f648cd92a2249245ec95111d51bbe49f86ee917724f437748b992721bba45bc93b0ddd138646684e088c722ec23148b59172118a43cc8b708c521de45e846290eb22d4231431790f20c5a439c877062d206643a83168feb21cc18b40c39032030a008c7f500211fc63f880108ff31fe400847f38fe600423f6c7ed002145be24c923a931b104c4c6498987c226228b5c743250d16b620985aca2d31d0c93a4165811e05920b0c08f02c1059e047816682d3023c0b44449882a1122220c4150881029604680a4a2c3023491240ad811a02b23dac7430f690dde170837686eb0b841ba47bd8e861ef23dbc7430f6d058e047816289db105c276442b882610aa3ddc7430f75034617280d086130b7c18451598e8a487a312c7450c49455e38f921a888f10542234443882a110a2e8c4190ba110a620984288863104c218442f882610ba216c413085902ae04680aa814f02340534f9f811a48ba293c7470a4d02a625980a89677129c59d486987aa21a2495c7391f3d24a649488ef925623ba8aac063211f04dc0208082a1170ccc09c82f901e93a963fd8804994712ac2404c3789522be2496c8f1125917fe2f785ff0e1530be3d286a09857011c10d4c1d80be3072613c5d30482308e307863e983b01841994c078c921a825b6d2710cdd202e447880a94b701dc285811b0a7d022e22784be81130224009808a86e30dc452d8b6d23ba1b4c8ef4baf862e1bbc922887296db0dc424686d523b1296e1b88a5b16da2ebc24a92090da64832110c259066508661108019043102a60468067054a02a20d1c1a30665300e005815a95c72b8c24a84972415) (ReplayFast.packedGroup 6 0xdac56a54c38932530aa68c6e1090a13425c0c0b50b862e02a67c4831785533624884bea997192432992e2a993257c3d5533580b620344529335013120be17f870a84f7193c13d836108c621dc41787f702b6002ca0f54958b7a5252a63c81b0cdd531601c84510841530e452880d00b650cc04b850b288d53069ea8932a97f015421d48e5884223942ba54bd8bfa1a1aa5dc19f13994fb619d93ec8257042c492412382560c44091534b80da4d2a9aac06b26a94d5e07c80c70e520d449ab80f6a97312842518526a96f004c05654b5929e1d3a3f7c4a50fdd52ce0288493279f4f3c03b54b1827e151aa57c055089a01daa56c497087152ae28f853ca9534e2c89c54a7a7a20bc2a52c8c70979528e36b84c29947105465154a1844e527e2e38baea93b01a42568442a4e712ac9394ab190c22ac2a4dc74f11e2251256acad502cd526622884bca92f004c9ad54958946133aa49c4910d9e12faa48c04701f6523e015821ca91b0df465c548b8a16522624c9432a90f06148d35485894e029aa41c72d0f2952062cd947f87ee1eeaa3ec7390692041440c547b997e33541bd8cc8a53f014494f8078a8f3187c35d82a928ef01a42224ec99fc240140c28fd69d8b3b1476a8ec106f63b22762d4771d8a0e1c75d547787020e4c75c4a8785ae0e14543546981e251a2a3ac451007201daa39c49301314e969d2874ca8e3230425f546f918213023fed235101a12743fe546d80a2016c83f546b822200c2a34c7350615519ea2f912304fa4452a32c82711e9518e249809a9e830e6c1c28f40a8c347a40c29164a8bf09fc140910aa71f1c549c7495585de2552a2ec48d097d516e23d847128b31d143a186b6a8af014403c545580d61112a29c04701e9514606280f4a89f3074043544d802e004c08c544b8c92124443a54498daa13022c9c1810a16164aa23c1810b4d51169bf88c2a88715442bc54418a96123c43c543f8a56110aa1ec493234d50ee02d843aa8730fcc1555437894e133aa1ac7a50b2150ce02d8438a86315740cb85a6928301144a0542fa3aa039c1c3857a82271544089542d88a24bfaa15c4b314cd23a6472857a911b22344745429906623a2a13c42111ca15daa12c193014d508e09e942185ee03d2a0fc64f04d9507602a8438a837256c2105419909622daa0bc0870a66110aa0ac2f12576049aa09c22704a11a3e319821a8d0f1a1c235868ea8231da4a07c59722d11ba6083833b024a207c4109289256e144c3748aaca81b15740b242358062277c11a8332a817041409452558e0a1bec11d92548ed71dac3b68480a6bb01249ae54098026008410f5407854e06740555405852a09aaa01c44b0979500638a874ea7ff1d9443853fd80d212b493347a98eb61ea29fdc3f50d5e45aa9fcc7c507ae100a9fbc6a70f754fd61ea8402a7e726443db53f189062c229f7c10527db038409253eb906e207a9f4c45b118a12fa9f3c6d501154f9624984bf119602629f1c76906dd4f8637093df890a1332550c54b15414ebe0c28557275e025a9eec5b309754f6e9de808aa7b316e436584baa41f483c30a533b89da4cea488c875123219c2376c91111ae18543768512a7af11cc4ca85a507ee1eda9eac1e7045609a29e9d20f12754f46425886aa7074e0c8e85311a6221792283c47b0d1113fe28384fea79f4efc25e4135828e04d4199529fa53e200a9e6c4632797497c2ba53c982ee065c8e853c78e8218f299cc68f0d121dac99c53c58962067c05353c3a53e2302465c81711954f0643a88c0a45f02ec2a8922ea77f202c46540c38fe2030c3fa420183ca08029dec8a911894eee2a88878a587067c96153b9901a216a9dbc293101a498492993b5800e4e5a9d9c01f010d4ec632d86bca75f205c45f4a53834e294a9cdc73327354e164069384a3af475c43b53ad800e01e2913c44d0072489a9d5c27f0c92487c9215259a4b20802996c49726594ea64058078a44f492c2ef9226a74f193c13b921f0cdd4e9643d894ea747156c24053a1807e177c212539f80b6126404b539d8a46110a552c039084201dc2778aa4a6134c24240539b842a2a3a9ccc273248d4e5e327827704d14e5612d821c928312b403184451282110a9c9c06312714e460318896a71f0cf43a6538d865e0aaa9c5c0691273105449c53898ffe0bb29c3c4ef08410fc63ba83f10f6d4e160c091a6a7070fbc0b35381900a4dfe3fd92ff807a4bfa302c5610abe17ce2f986050e154df634f937b925a2052921c5df0c92490a5f3c25517cd4de624d8874a6ef0d3c1845375883a2dea9b9c6e30c894dc615282a706654dbe0d481ab06654db615d8e78a6d712c424053698902059c3bb8b3ea6cf10ac21685ef25714d9630185ac910b21c444286eea6c7195413453618966029a218c06500ce0cca0d2c04b08d215842af85f70861068e0d281a2a6bf1ca43ab8a8ea6bb121c955535b804208729acd23101354d5e0238a8e909b0104426535580da0cca9a9c51909d9493e32d808f249d4d460288076a69f4b2c996880ea47316d42ba43658526079491c436386c60d945d740d783ca09cc0fe80d70fe54d3630f863ea697188c2235349853e4d1a980c48726014a8e02192a2a68f12740c2809a840f023c06380f5040e00c29a2c89d151610929a1c0f50e6a03da9a0c3e70811))) (q (ReplayFast.packedGroup 6 0x6ac1fa80ac976f0ed45db5539876e54e2a34c34f28d1468633091a0a843249c350426d85b20b6c32a826ca45348cc0ae495792ae12fa615cc2b0431255e4ad8422927f096c0444673923219ca2c7c54b0b1d081e031884d082a04fc02080c702ee4d0c10380f5127e2a3ca1989570a46064408c495780c624fc4ab92290e8e111a3f9c7f3102105060a09420aa8b05dc0ca87ad07ca076aaa1c041026e182a8c2d1850d6d53ae02394eaaa8316e426054d989ea4e82a3ac05528e9531e246844f297d490e13f9242a94b256c25d543382f20da40ca8160a7eb065c2ae817902c547ee30791fb0b4d4f26312863ea76b04cc04353a9833a2f9a989c4a108854be602f94b90a894bce9298007248d4bbe460880d1186214c14993b512b94b66207854b0d9e538c99688c2a5ab48b446152c98936475a853c48f214d4a5e28f9272957f105c55f5281a98e022a92cc6d52419494601b920d849611728dbd3351005468e24886c7097d429e2d984bc982f180ca674c138a52110a607c5290881302e207854b092a21d25fec5d308512fae02492d4979715749e44b2b890e2caa5bcc5c327c12d4e98788c0965717ec2164b018aee123c92f94a4959f121c2fd8428953b121c9794a639132228c44e880d1016231404c8079057a12fa514d259084523e6125827300a200dc47c49e98526124c36a84bf27ca230c0038853272d275e40f89a5a5fe04924b0c44d286524c62de92510c4e133247dc51f0a7d23e603c836590062034402885306c9224e9d488a290df170c26a48698a964de235fc3af26251ae635f84730d712006a9d92d9271d1eb606381608db314842d346b58f761ee41f583cc8d631ac435a848089b31d6c26c93f888ff1c7c556412b8b0604aa23ec73501e24dda201c3470e9908fe20180ed047e269460981c903aa28a42b88bea847f100c0768c13047e2de43ed87d7181618e4607440388062c04149847c880711fc567840306f20a140138015011a2f2c5a986d916f227441f38b1104391b661bc928107022cac6098bfd25da2a741638c0a8807023420190e288fb02348714403a24e11fc567808f011a0a4c58089a50806298c23e8071016e12dc2e18beb0db22de44349109030a16ec47a88ff104e4b2443793f514520cdc1df8b2a8db311fc567808f004e005404689d125f207241d98a9d16a628a410e824b029a468a23ec293160226942018a63224e11fc567808f08fa12dc94b89e90db22de497c81c907662d4c5148b2b15ea053406d91788db304141a0889327e911f653189a5011a0a4c58082ad0d22023c36c818508fa2a7411782a907da0fd45a98c17029a53645148961039623ec2dd8bea8db3429c05a91b688fb11fc567847d219202d4906447d84820234156869108fa009c00a84750b7e2fac2d585bb261623e46058931058e1b645bc866525de2002201c08d055a023c2e283f3065e08bc0d68a9d0afe1a440de81b716f2275c1638c0b0d5e305c1eb840310ce1eb297cc3a525f154fe29c80f492d70bbc432447f88fe09cc88c447f84e211fc236953f0d1a009c00a808d043e25ac5a9826116024b14156553f84ee453a940c37b250154f638d8aac89b313643c7553b8e2a0bb2a9cc34b2a6f1cbc547528187262d4c9408c12aa6b0e245564bcb811e2f2a437c14d030a2d4c43783af182e54bc60955338ec221c2a98c3f50f7554be3e2952d8eb61eaaa95c3ed06ed54a61f686bca503023c1d79280a45f00ec9174c03a4c248d4135826708c2300a9acc49f26b247faa79c49f29e5549e4659346aa4b0fd49f155238eca1eaaa90c34d0e66084418549d7868a0cfc4eb52ef87660a2202cd2ef02ad015e02b80591031547e5548128aa3b0d44184533589324cd2977c459012d2ff61058284976f1cd407992ee946f28dc5fe8573176d2f2e1f6927e946f28dc2b78571179528de50f856d146d22d644e88b49343268c4d08030aa3714cc4ec49298d4624a42c648f3902e23ca4e4c5b909822724460551987fe1e243f45517859a0cfc167551584a6188c9425513832605e40b080ab06d20aaaa88c0bf020a055aa87c069006150de0599436aa1b20344ae550b84e60b329dcd2cb053e4ee2a84c95d28e32034a385487893a521aa83c49312b954164ae93b9a7720b32a81c2930599540623c86c0873f0ffc1cf54058caa501222ec055089e1172a7fc5c3099d117622e808aa9fb0d3c1824a7f8e3e29faa7dc25d011109a6166885d10c2214c464826908b612fa2c8c0691192164449684610d3953e62549250a9e753cc04c4b6196c215e29e0d3c1097553de09f808881d71ca407554f587d612c43dd4b5980262d62a79c815125a1a82a78c69f10b321644974831894227f222fc49300a212fc22ed3bf00f10e7e3c4839e801b1174006845f02b60d8441887f704d9056e1b0817102b553be065819102c553b61a68304a9d70bf410b4a5382f6294a303c6070bea1c2a2c8c4ad1192230449688bd0b2216340c0850b015a1124146860f0d4553a60e581b51399539e05681bf24cd53960cf851f015a11242d4828d0c1e1e8435154e38b66123c26051f18922123c8f8450788d2141aa70c33d05e1537e24892ff12b64f62a6ec2d907b621eaa6dc22729ad53661f187aca9af171c30b54d587761e7aa69c4910d8e130256ac08f0ac2) (q (ReplayFast.packedGroup 6 0x110c8a686530a161b3c481858d10421a64092834105a109a612584b1033e02b4146827303ca568c13448d9881a07bc46c90a71182256c89c89db26f245324adc03911861fec21194c50e3a231440388c1114a0154a0e843b28ea01e408385c7049e4c444d248d9a28e52a401c8055262e4534a4988c3118223143fd88a5100e5314211843b0e3a256c2e395cb11b14c5e34893172b6f16e48a754cb895a11129eec7570665256ea0e9475020e2492328c65129951bf637e90850daa10344ad907527ba01a483f848d2b6e420c2a592d51efd56de842840d179641dc2a8806920fe12347c753dd8daa4f74841848f294b152c96a90a6a7bb12c40cf8bcb0b7e02b483b93dd09221234843907f0a3e112435985a8a7bb15447c7d2d5097d3dfe24793dc92b7256c2dc90889cd31b8c31e49498a220d8a37fd5831291050ea5292fe8103010c0a180808dfb02bc02e908f267e57a436a92a30dfe1bf473446ff9fca57c480246fd88361bc437e86ff1fbe3fa4284860d09ea177c7bf4e69a5460514af486d5015e39a4145945f01123b6c12e933d0dc539a695181452bd21b54057933f081a022412e8255267a26a4adb848f2bde101437187bb1cd23e3c2c285890976230c46087fb2896215c88b55ef881a077c0eb85b102f212ec46188c10ff64bfcaf755f190ae16cc24794a4abdf4394adc90f4abdb1d042a255eba00e40144d455b7a22656dc8a455e9815e0174af4908f21e557a699f91470b66123c97f889d118a568c25d52a3815e01740a292a2aa230f9c15551d58c9221a247fc6d3149920fe97f889f24be207444c923509ea05bc05d85511056475407285770af654441ed8785031e16ec41f88feabcf00aca2955e58c92125c43a55e38c92125c43c53ad8072215c2ef827f0496228c514880b2759235627984f111a95786140878d2b15574e1f587ba819313f40645309a4ca4512599cb3326111dde28c870a86eb1ddc1ba5317891a526402a848d0072230c46088c50ff6229440394c5084652fc98b8078a6a7103444895d2819303249a955df8a9648b2999d333297d57760f685d0949b193c52652158dae1b3c90a55db8cae196497155d985021e34aebc6490ce157563d7877aaba3574410e55d38c9e09dc43c85690ce1574601580fc883f174c20f55cf852a09d416755cd81fa00ac10f40d981b21fb2ae5c9070bc95726489894aab8f276c88753e98daa4fa2a3bc4ad28ed57162569439047611125d5d28b1755570e38e921da43a24cc9458900ab83192436495b0ab7f0174847420184022282acac7a10d8104f609e9594ab7b0efc10e4b8980862e22addc361168956e62a8944aab6f1924ad8538d86564e32adac8a1133219d2ad9d261272d56c601f85df04fe2db2ad7c2df05c60872182c20b069a0efc182495b807a13d44ad55ad903a0392ad5c6e319bd56a625f95a794860b32ad2c8c310a64e660f29398ab471b5c8a755978c1e565aad0c60f2ad9567e38d9414ab37174cacd559d82f6059aacdc21b2b33087417e82889cfb0b0415b8e7cab2f1b8c31f559585f2514a097c12f018a0462ac9c64f04f249d29f4c857007e177c13f889d27d22db2ac8c5512af705c413d43ed87da0aaaab6c6552af54906256956c840309fc4cc864f040221125bec28116f9095e25881a704ae05a2422c277248108063fb884504020af493a558f919a1a72ac6c2950d41562e32486c9122156268409587889a44d20d5c2a703564582abec27f0c9e55f29d3c40d274d4eae20693aa8443094c1105581819605a2abed5812af95616ab388c0ab0718849425419852a09dca0c5581949e49d2abfc0c702f6514aa0cd363149e490a497c29504ee1924364840d0936475c34f85530aaa249c497889110a6218c921866f248e545c16685db0baa079ca0c8250aafb177c13f866ea8732734a1c93fcaaf70a5434f557980860a1aabbc8cd123155d6046805d0086277a990c017264155ce16f82e3043d4ca6027932916b155c60d391612adf007c0b4556d8e8a1d1c0348448a427064c0b250c98b72484a415d2ff1056044a5cdc5b30b7243220d4c137173504c603281a90a4203140988118aad71d14224536383ca4d8aab4c4972839559e2ab8874a6f3152c32a9378a36b15442a591b4aacb0b7c17083ceaac7112c25f545d8896517212bc01f014d020612b8080aa9b031c0bd804705fa03f2058c0b12a994c662b09318aac302bc847495b8842256c261555f809e0a348b0555d88d2556e23d868caab3230ca71532b82764caaaabc4b1033e02aaaaac01b005e085aaa9c2f50431554623284730d194b5e4d492d6aa9f1d1c08a8332a78f1d149e34c2f893630baaa6c4a729a1552e60588c0aa93108c4ad90a6945300fc51444d98f8a1362a0ac33b28294ebe24e93ae8ff300e43fc517b84ee45ea91dc27724752546046895086cb09cc1b246b5936e1ad29acc2a326b1505e0319416a7df0cec9f753d989224f6253bc6c914ed258624c896090030cf4400415b8aa2056a51bc16b146d0036007800ca9571c443a754238b7a52aa270c0412845104620884e0a3b300f48ec553b867a54eaa97c3d72a5d50ee24c943aaa470f74a9154e18e2a5382a00c33d28014ffe1ee93fea80f12cca0353538ab24d4a955c049255547560b791d496db2db421155478962) (ReplayFast.packedGroup 6 0x42049d691110b7e12c40b680a10066005c5b691010aba4fd4571816882db0284146819f032644fc880816d1066450a0b6c19f227e064c88085570142027c1468013081a193c13b89db226a07a424a90812432010c0f291108143004c00b816d22c202b4052914308e202843bf416d8026028c89f8181032644042ab80a124ce122c259914327564444023882b21dd0286051913f015e42040b691430142144489a416d815e42044ed816d2269028e258819f015902761349141260e420413d91430c921b2404e86ff033a0a3441991011666007c03380a32a26447c5be8919119a1e6a599c26922824c1c840827b2286027437f819d051a20cc8808193081a029c2389315154b43bc97f9379113120ce24d86c90c9210342ab8879124e1e6e6179144833b09a48a09307210209ec8a1809d0dfe00e40ce80ab014a11c400f879b0eff440498a816321de05e43bf479b89361b24324840d2ace246444c842109de2df497f911f21de05f43cd419d84d245049839081007209ec8a1809d0dfe126c9fe91350c921b24ad8911120023ff4206819d0332064c11091010aae559caf18899114e108ca5f85d30c1e20cc0339284906726a43ab8e688dff1b243248039081a024489f819f0b7e52ec9e29135003e125c4a49101107e15448778875027624640ec8b7d17bd0276134914104f6450c32486c9260e4204206809d00d20284146938b227e126ca65860f0d631a7c49391430936577a050c4ad00d2192401c8ffd081a4634a73819d033e064c0db913f2202126cab38899084213bca6585470a7e188c3ab954e813b09a48a0827b228619249839081226a015424b809d013e028437f85110d62440237fc26904f6450c9839081227e16fc37f91010aba2f2c2d390ef0a164bfc95995688dff09a413d9143092e4504983908100aa192436495b1222200e42068091106600ac41f855121de578c43a8805113201e421182412b3502761349141260e420489a827b2286125c02a86490d9256c4888809d0dfe007c419910112921ac489f494997964fd4877877f8efe447a419c497260e420402a86c90c9202442888039107e154455290ee8dff09a437f91348eff1b2432492ff24e22df237fc26922824c1c840827b228602b4258913f0a22440424b80550c921ac62a586fe8a23125c02a86c90c9200e47fd8fff081a155cab395e310062264453892700f2108cab4824f048e176c2ea850d0a224514617829d056a21ecac5877f0ddd027624b8649007240047fe840d033a067c0cc8193013a06fc0db8221227e44042ab95672bc6226445384212ad252fc277850b0c1e15049428757135107a6a03900109663ff405492d7066a00e47fd8fff081a4f140539267227e06040c9828d092a193c13b91010aae559c9169219117e2264453800b03d2079c4198423283a05742ed850d129109ee1349141260e42049d6911113b644d413d91a122824c1c84089db096600e48008ffd08360244046857f033e16fc3589161003e008c2448b3321de20fc880855d27ea16ac56f95708d6316fc0cf84b32282106c04682a5054e122498491010aba45142d586d30d5e2e943585309a0023ff409a857f228210340488551107e43bc098833304421d5c17c835d080e447c1b8957a84f709ec89f46ff8072103443c8875100a226403b842125fe046c277860b21dd09ee13491410c9e09dc6058919261105b624a8055275a444401c8ffb1ffe10342ab816d051a193c13b922d2ace21dc90c8805114e22643fb81e903ce01e403b941d084609ac12781070a1a176c1b1416da0023ff42069161033a06640de81b704421bfc3ab835d05f20bd4877911f02da09ea599c13b01922cccad1c505060603ea552c40d10f221d4402891911322df45528bdf82fa447a5b6c2692282193c13b95a30ba62f7c5b655a384d240041528ffd054e04d42bf9141012220fc8778131066608843ab82f906ba08642038288a9f71abc359863ca95319248eb54298aee50a408953538c921a7a4f1c9e30ce9163e28581810b1d4c46a2294928aef154427a816f0aed256e03495c527f91d563a387430b511bf614a865503ca4862134c26908a2112c3aa86fc925f2f9c09980888eab114422586d512b6106c3aa931100d212b4222860f26a6421c7dd8fbf125d4d4e2568069088a188c0579438a62f21e4493531188360abc89d805d028a55843248b8921da443c947c5df04fe486a3aac75500d212b42228939210602bc0a28a670c46022412e95ea92b7106c4ed82af1ff23fd434cc0af028a1a623aac2af267e44da37ed085227202bc0a2808927220954a1c4699a9f64cf2261c33304421d5431e42698dfa09a434c8491091a123c4ad848d0daa4a3c46184c30b72276c89e528f891a116c9f486d511221feca6284ef25fe2df44ed910f21da4474806c13b201305f417e80f88d331bf434c8268934b24ec94789a492b744ec9c5914891bb237441489a48d331b5425f88c30ff64d4ca62426984d201a489c80390d32092c46cd5a308b91a66246895b2b6e5262134c26909161244246848f229a44e48a3851f033e16fc2d484490d6602b2134d009201a00e420688d9222a092c13491470b66152c85388c31192230446287fb10c222f440394c525fe108c925807900f61c7427885d92272014c25689db2882))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec27b4ec989260144a844eaf807200f47e144f7956a13dc756cfbd1fea48347f244f7956a3f3434881ef1f7a3f747fa845d0116091c46188c10ff62294a628423298e13dc90e4cbb8956196c19283230db651e2623c08d05c60b9420a950e956b2ad400980410086311c7eb8fe519763ab49c88fe505263aba756d0132926230c42991fe9977124c038840d05c20b942258ff52722590c80982a304e6079432a935924320604adb8ec8988f02bcac28fdd028a311c2258feb1fe9311e16f8cbb188e038406d8eac9fd7276c4ad4ab5956a4c1c7eb4af18676547a55ad00b15e240b409b877f09de0b9416f80f502fa05dc0b58fe51d5a112c048832506463fac7fa827d24d64e44b2682b1050a2ad2756cfe51fc200fc2a894270b72406a578c09120160c941918ead055240cc7f28273052602440388af108963fd4b21926b2722023c8098ec926b12bc67578af124d540ce16f8bd69d5b402c756902d85c60b7c2fe93949d5f3fd401f849322de203c408880d0ff622a446084212912500c277850b0b62051429f4ead81220c94191828505523ab4047926b205a112c757502d864a024419182a9050a0b7c81f904b20665924b324ead864a024419182a9050a59247f28eaf08960a4c17082df1d563ab455a902d24d6412a757d64905263abab32c29305d23aaab31ccc7197a0e1c67e565b85c20b94b2d5661998a32ec1bd8ccea48f491c595900aa05b0ba41b0902ca3ff09cc8ff565f832e05a2923d247008a3ef2b2ec2e105ca064cb2dc17902c1491e02592472026592c0258fe5049600cc009845d112e3fd2923cfe503ca09cc367824b248e0a54b2cc8510599561617082e52b09595e3d2901aacab244c4355625811a5892b29c2931fad594613b900aac9b0a54b26564f890e17ec342564d852640a2b25c6d72035592613a8fea97af0a0c2fe8bd6aafb0a4cabe56478d021832b22c49325de4f9a918d2312b2532e665c8cc3070e3362b21d3931f79590617182df17093f362288fcca4d70b8c172841524d558fe40388c5214d095e2ae8256ac4b0174b12563d8db61edab1dccc7197a0dec668544b8012512aacec0c706d65672b1cc01702d11cce399870aac6f16e477455b9ab722302b1ac6032c670124281842e97d718242438beaac6316ac29485aeac5f180c322562da7b2206cabd556f83ca564ca0f828d06be55bc056562b86c246aab14c7850cd9589e0229306ac4b104c02289deab0b064c053847102d153c632a95848cdf246433753638caa53c49b1562384f24432b10cabb03f22b42601c81b1805587e0c99614ac3b4444225910eac3712442479148a9fb53f4044506ba0d641b41994a998dee2a62b0cc7470a81585e3d28cfeac2b05a40b18179167d427e37d909eac2705f417e83c6ab9b0bf4ae6561198ce31643e78c6cab9b011cae6560f8cb221d2b06c3bf01f5573621184210ba613bcae6531380c64c4ab05c48d280508e60678166846b08d411c8332ac13128426656078cb22352b02c7230f312da6063817702cd254e4a9816288b3116422d8b68ac07128c2de93e0ac0320a409255ff8f122a8247dc5bf11f52be62de84a115f157f67c287db1ead57ee3c4857cabf3031cafbc17701e9052e0a587ecabeb03243855435893e155c0c29434abe71e942c655f187d61af23bfc2e50efd57be3a287410c8557a616f82e3042d579e1fb85a484d30b7c13455e380ce560aaefc60f29f147f6aef91fd089a4312aefc44b08a242faae2c19302d156de2a48168a11705dc84555b59dee1f2c77955b18f0e4a127e7d057089a3f3a995c177018e4caaacdc5b7097556260cb8c36aaff127443a557b8f0a4a12ab8c0210032020aab3d25f0af55586031844687f306541fc554f8342169aa89c41d0cd953ae3818794a99713b400f8442a4db49b497f466d8c921b1433654bb8e861ae29d5c54b0ae94b2617e92c8a6a700ac00c80fca61311842ba508b818e422a964d5e729d54ace2e084d4a51f177cada8856a50b1b14aeb4ffba6aa24e2734c6490d8e19c2601c6490d8e19ba5efd31902d12db6a0d84be966753bc1bb4ae382fa0bf4af34aa58c021cbc10c45cd8c8a190c2e6860c92931cec39e869c916b13d4850473785fa55fa181c7530606141439b483f86c2300a040c05d015e020499e4833827e2e22415c3e5075224121aec75706b91ac635885468f370eec0ed40d981b201da0f6c41903da00c23bfc2df01f5194e329855510e91bfe3a9870a8d63138c293451185ea0d7213dc49126a509a61a58332833b1d5c2a2416d8aae4b2204ec09d04d245040ce816c83d312b4533416da28605b488081930d92192420681e92b1201a49c594cb231a44fc307828d09361ac20f4c05d2ac24a8c877928f222105b63648649081a07a48889243123205b489f933f271656220f4c649081a4a8cac480692716532c89f860f0aae126c43b892d0d3a1e948a2419d896609a48008ffd013a0674057814514ce501c044819917cd06764ed958882db126cab340a186c2501204ec269081a450404e80a102da450c32486c92b6244440238aa482db05b420684b314ce42044ed864f275a44d48888495008e43bc2a588b525fd02861349141013a00cc00b8091227e4cfc84093ad2222011c87780a12286252441f9100814309a404e9141267e) (q (ReplayFast.packedGroup 6 0xc22b61c17302e24392b60c7bf1d3937ce6f48def0f9237cab49c5730ae22ee28e8c5730ae2339a70dc1b9038a5b041f28e1b23a249fa70dc47108ee5a4a70bc3e5167d363e6c78e1b1c2e162c7134e1b8b0a160c70d4d8f9b0a360c2c08d8ea90b019ca4256c1869e0f9418486f3167d5afeb5e8c610ada3172b5ecc6b19d615bc67e56bb868e1c22b5cd12f0502446a34ac69524395ade6d78db50ada36b2b5ac145011119de33b879ead671abc15556b18cc61202b57cbe7289d5aa63c28aa0ad2711a4b4954478a3e24e461b81a12d51025e4068875012e1524a2353cf91324bfa46ec48d0072113402a960b279e230c46088c50ff622944038421283a01e42788107068a237428956ada30a4f8a98ec05b09324c72b55c49325de5122b54d34b26aa5a9e09a819cad4b214c9168295001e4e5ab51c4931132227440688a5118a4e7ca44858309795a861059536ad3f1dc43da569d84b653daa58c50329615a6e2069378a5ab1b749ef525d8a964b52101c08d096649720ffc03700e9000e101800303fd4e569ca9122ad333cb41bd8f6a8e0f1c1c3808562aacf559c48f56978de61c043065695886a42f2b49d27f167e031c2b09368aa9f0ca418d825ea4c7152c24e9262a53f061494f4751a8761d444d948fb8a3e12a409d85bf019224e447d94f90a8a141430e87570e164d542ad954ead234e7c465960aa84b02cca12568f89422de2b46c041260d3e6e7cd93f0ab1316fc2ae9588ad17120ca4a5649ac9224e2601cc0329a55a2623d9334ad0f128c26656858c3a3f0ab32c4692747104c9d19366a5f311acb324f9b816a011451184fb0b8605147ce80891f3618dc97c4955854e45823c7c7610f1e25544385537869a54dab41c2df069a0ccab40c20b26bd59fe3e78fac9e1f0e641c58f0eacfb1f2c3e78e9ea99b0df41ca838f1e3149e6a709279299a3dd2924c03704964922b3dc0452bc7018c04354e18f425382a3cc7cb28f1180612995e28607180418155a3808e568aac1c2532b05081e6238206a65b103c9964a77893e29da9c1c0c7270559060259640a3271c848c94941ac4a2502097c05f025d06a605781a8a0cb0b8c83254e5895253929b4c08f26d12a2e01f8a8a86c70b641b14929893624a22c8c49b0b2159e63b88480abfb57f47c456779e0e54c47d35675816a051441880890c5e1352b39d30f113124c62508930942f0114301825b085e086423e8a16ace3012409d85030c154f0e249805127865262b37c58322414c7635e86b7051a183c98e46c788d2169a054c0a9280e4b5a13dc6c704f5579620795e4acdb120c05a949493ab017499e80af13a959aead09476acd3051449f5667806e092c03c53e585464f929a8c4bf277e4d42b32c66326cd597e44b964980262caa9e7c48d089e4f3ab21d185055157de35b9185177546de925844d236d57ae294949cab7b11cc34254ff889a4cd29cac785224d49f602493949f3b120ca7f4ea59d4a4d427cdc04501053e663c2878d224d3d8e00b927c9ebf3d7c7cc8f630fb63e727ccc7c10f9e3d827afcf991ebe1f147cd55b7a13e0dbaaced5bd04354b9635792e4a5a71cac969860c8c131824155558587ce0fcc0ef550fa99a49e4a78d4cd29e15386a879279299a5382a87c7c70f9e1f047bb54f18fb63edaa66c7e10f965332a70c7c70f7e3dcaa66c7d71f6951e63df87c91ed5509e1a99340a8071f1c3e78ed2a7b73b4477a87c51ded4f4e458894ca7a344a402d90d69703588c8974b3b828a02d404485c309aa08bc5c086390dbe18bc2a28547056220c4271933f167606642934b8187ce0fcc5c05233830a044c919939ea72b140c511535b880e07829acc5612b394cc62e492e281b300d406c531189de4cc2479c8f30b1949ae04e80b68ebb19243648b7c834f069c2d546678b92199c3ae92e2a4b71b3c24884c08dfb09cc37e5247820a48dea6e94b4a41b036ca7051ff85da4f44128519386760384178504b8e7a171c9e950339c6e38cc3e48e20a05b40b48198f690f9e3eaa819c7cd0fca3de2816c7e10fbe1f1c7b65021808e0bf410f4feba1d205bc87d4fc38cba1742764c35b26a9182693383f3014d1666021935b010d16562cc859509010446304804b04350346275811101a13abe25384d29903322c64082bf18f93ab69ed94c699770f943bd4157905a055a623c04105be0b9409b95f685c70b8c9238fee956b0b7c1728aec90bf010492d45878aba0b84172965e89ef17f410c42e3ac962ad480584f71f7a0b8c228803919763f92171c5fd05c60b7c756804710be087c12082711f7a114401c845d1fea0c941918c47055246bcb2685869d5b3f9401f902d19773ef4756824b04e6161c14a8cbb2025217e17182df008e08722c3c2cd10ba217c4308853100e232403c84bf000e48da27bcab509ee3fac7e68ec9156a402c27b8feb1d5e3f0c192832305563f3420682e305be404c7de8ff5092253342fe82950caa117446188c9118221e4120892d114a087435095690026161c05190049f873abc7564ec99d923f0c9888fd09d9340847649028a0431244a6688c311821fec406919325fe40827f5cfeb20263ef47eb8b5388a22d4ca494feb864a0c8c03482ab231a028c7f5902d88a23ef27f5c193081a0c9418c90132c3657ac7f094f1299913de55a8eaf2016) (ReplayFast.packedGroup 6 0x341e8138dd120b534066808cad0d36341a70ac67d0f7e2e2a2c4c45108bd015e2488649123223344a4892310c6203414f8a7724a6026c167951707ae512c2c480570ec65322707c0432b5d380e2e3890f921e23c42f44df39ffa0b546f9485f85be0b9442f4df385c61994371485190a20b2a6e8c05b09320a7ca824cef908a22544ae4ccd937a331e3e589b49983217463ac85324e91d7e0598f9c85ab1b0c36d86df18ea0b5226fc4932a090b5683282d509be3ff222dc45b24c9137e80d8fd71f7a124c0289507101a230426085b7200a4f9c94b8ff485ab419434889db1ffa0b547fa8fb91f7a103c2468055089e3ab4045864f11862304940889110a648b445294c10b8e29343af8439121e1c5c26f890298eb1b6c36f90650d8631d4951804304b656bc2e996412722594c7fe8ff5091a3304ab192ef1fad3306812916f112a2112643ccc106f63332642d26518ef206ca244c75a7221b6c36f90651fea3f9463a8c6b1fad31d604e96251fdd31ae1498c65a46226ca2d1c5a307ee04541b787030a4d317e44b801324e611ac331842b085a138c2ff4c4d87be0414949498988a22622026c1cf00991ea62ce8bba869f3d1c0a68e74856733ec67e87bf19fd01361a781d3009a14b463a404d809a04eca90834f0372074c3d483b3076a0e8c1db8379056631ac6348c57189e317c6268c510e1e1ce41a382d902160f6c3a782b51286314c94996c9044e3192159c2b3198e15c466642b3856631c42b88c76856705341ed8c850a260acc67e4c8599e20ace3b0814d06ce22044a382b319f633f464383470e1e1d3a159c3db0a2632146778cf1068e1f541594dad882e104c2844da79b4e388cb668e209b4f369c71c87d91c65369e3ef96d69b1b1dec55f4ced8f7e3742637d6ef0e1e385246bcda30f7e3692447c7c11c7520e61a3874e8f5314ec29c8c6e8dd71dcc92b4269a1fa05bc875404d8f5214e43d4946903de01341a783b3076a0e8c1db8379039e14dc29681b904d1144e08585830a2509a66c6826919fa333463b8cf10b0605341ed810b0a27063441d883911ae21fc28986eb06cd09a62b88cf518e232646768cc719f61c44335814d07b61cfc08582d90ec209a443896cb1102088c44788190bca0d1c2e38c87046633da6c6cc6318a231ac6348c610cd61f548a74cf39c0633cc2b9856f1f1133ce7c085711ef9332e13b91c698eb0ed41db80ee98df0d3c1da83b7039e03ba4c4c49326a12376b5b898911ba3bb24c4c5730ae23b8246ec56f1dc91e3e32286410c361b8a134c26918e20f6c663426998e233f467d8cc719fe053438787bf0f1d04460c29428809b0134b65834f076e0eccaae83b50746074c0e781b9080a059408882690e821d1c637903920d2262446e404d839e013250dc16f21ed26264c48a1b029a31843ea8c6a943733343ea8cc6931331c43ea8c7691bb31a4665814d18e9209e23384790d1901361a783b3104e0134b61834f076a51a41db81d301dd234e03380a68223554463c955b0b5503be67996be809b0ca41a783b707661a1c0dc86db0dc20ed40e988272aa2004c00c80ef014e013417f811100860ab4a8a88d30a5a142438184e50f6e169c637912d210644fc89b914b0b722372469c6870db60ab467996b72de2314a026c0ef28d20514567804c904f1ea412994688f530d3c1db81d3039e33cc1db83b503a65afa1b3c3db06cd0f462c283e32a590d3e1e8834f24dd08fe515823f00611d2e50d8a1d006111f6237950087a30f4409d89c4880731e4b4340a580ba02921e8c1c523a25b1c1f496cb1c3611f41a78da72736074cb6283d11bd6361c7178e0f1c5638742c296ef11a50f46b6281d3038a4744b6383e92d96386c23e840307a237cc6c696eb2db6388a1e8c47d23a20714b6283d108071c4438e8e1287a311f470d96cb2d8e0f441f491d1038a369c0e996e3069e4e6c6d696c50806073c62b96e718d2234c63644039c1a388c7128e270e3a1d2c4a1882713121ea4710869b1c3e18bc7118d9b0806389a6c6ce3d1b1a38944698e38a313121c8c44dad9b8235e46dd8dd11b9e371c6e2871d0b0a1f0ca9688d312be373446b812b0a66370a201c4031286209c14a87a89b4f07148e896e32d96386cb7981d308fa36b46d396e10ada37c41308db491a71f2446956f3ad8a449c0e78c6b18da1efc63456f1856a313ab62c34f0e525b126d3cdbb1b9e0e2c6d356ef8e261c6471c5523904e548ab76c347044a0942b75c7d50f8638eab74d11f215e113c8e74d8d9c4a36342c28e3cadc337a4b708e24a7a709d48914453a7a6114ab73cc61189a161463648d38e96234ca9151d183a64742b6ac00724315af62d996aaa3a311f40e7813b138a33ce0b591d12d7931e623284690b5531beb6a8cf318f216046374bbf977e4482b72d127224216dc88f4cf38b06161467956c7869e5b1ab71c34f07ce5b1eb638268a6c30aa49b082aaadc30e2c6d756df8f9238f2b6ece231c4a5b6e3df8e26adb35b3c3e987bf1c6d5b5e3ea8e34ad9b1f4cb6656c383d6086a7f5d6c31fd5379e3a087450c8136b66d68de707163852b6accff19da162c63856d38bfa1912b68c78914de448ab67ce351c721f1c71e56cd9c721f7c7124e039c06382c2b68e04ad971d0c1f58268ad930f9c3a2823b04d15b1e37896c58276))) (q (ReplayFast.packedGroup 6 0x20c493484d72ca23074041804307c61b8436f83e1167709cc88a43e389ae09dc1f144d78b8659d21f1c665016a170c26a86df07c3170c05a84d5028a022441895ed24d2095cb288c1d0106010c14384d7174e2cec31783e307c221f42908be687c705142e180b51062077c044926908110f860a2808903be076412b95712bda01c41d383b5077a21f43dd877b0c6a18e45f385d11de2040428e870b0e1a0f8464e83e31a623aac75c8ebf1a8208ac1a4924687c70f8c1ef8eb69a63310c16b833b0252207c4149293129e08ac3a78eb287c3390c7238e491c9e392c6988e4507c2529c16c822b06764b6a418c5c3016a13540a2808910fa02d42e181452bda022426a82571f361bdc08a8be7022a0684293862f10613e6e08a85c3016a135412b8145011257b47cd86390a8e138c8aa85270a120684020892e9da73b4cad75155816a455428456518b862e9c26a832b03be0fac43e94b909c618e42a354b98a4e52e42d555ed8e8e57b25d3c471174d31de2dc8c772505549ea9394e29d5f02cc7575625833e076a9a9c2fd26a65472b06cfa31f4a1f5c7b355d183a2021aae2c5b724b54ea6b5a935b83324ea296bc80d0c9221d40049252a3674b5c09a935aa35b46b422691b2a7bf1d1c3a284409f5b1b8425093de9f573eac7d687d71ed94936242924c9df3038c5564ed39df23b543df8ed29df31f2c3e28ef8ab5f3bf476b87d71df5556eb0680f682a3054443a552d85ce000aa90d5010506209aa8ec28320412eae5d58932aa0f11e423b877b171e2afc3df8729170d54063c88793157d48e62a587852471330666082cc9293214c32a8295129221e435084dd0ec622dc16d82d904dd534e3978308a993092c01b9230a85f02ec2a884f525fe226444f9235103a497ca1754a784561a6c4994883844a21ec4a79400907b0f6c438818d107a220aa35c3ff04fa0b3aa1cc7a5185e1a8c230860f0b1a142cab05429890610a24f1c78513c65aa2580c5b30a962c02a0cd25f118e429a9f8c4af11325a2495e4bfd89de2ff2491c27f0496248a531c051092600e42288a62928302bc4a053cb8ec20d9a9dbc353045e097a9cdc4a30992120297ec09f25f948a60c294870aae48a29a8cb652891055e0ab880ea64f142c22052bd8896226444e94c3118a16c4b054c5998ce0b1462c46678e2e199a942c8e115414a0624e829f0f4a1a8a36ec6dd0d7949d6a49921d298d2156b2c93988977112c24886cf007e10349cc86fd10aa1fdc44e88c90842159425d523180a24c9ca2b5217890a17ec2148b2b002a104c37092bf09f6580cb27932f0ed6158a8e8c54b25061e142da93cb123d248e36493b880af0a7c36a89191246266402b88cd10c6232453b82cf0fa2534a838c7910e1541be06d812526064e3a835c3430e264fbc95d8358a0d30fac5dd506185fa011cae84c2b86a21ca4615935ea0bf136c07084f8a0b7464c95d93eca08b156c2d2504387864b4281fc107025140e60398120a0571ca4a8e415f82be2562814c72906a20c2a08bc11728d5409e1db84088bd307ec38e91930bd2241c4355023820e049a7f0c10709b6038428a92bd024d3ee638f81f9294e0942118c231242d3e7624886cb2a813e0613a9404925f3e04030805f125d3e06041808504aa04ca7bec49309224382772c3bd0f313b8622694be917f192424f88be9c5f01449d74e0f89de26325e3c4a3178d37ce0e48f729a0f4cb44534cb585c20b94ae249838026225a3dec4a701661342337d4e12a1e3dea22dc1c1014d095e12b866505c61b847fe4257aca237cc370825685ab0aacaab4257a016116c6f980b308b60b54192943904ae0b548098ff5092e103c2a8958b0f0a406a12bc2d508b60c8c19282ab0e0a0b848098fe1052a095c3de90052cae32d222dc66f1fae37cc37086270c1e260c22d8e0f27e2402c16a86c320260a7c24f86490d3e249c4488fe524863fba22dcfbd05aa37cc37086c320260a7c22d8d07059d19be7eb82d52c9a19bc7de82d51be61b0c370845b059e404c683d2cb101e2054448892d201629dc80d87c52509116e0288323064a0c64193885d10b6224440692cb013241ac22d90708cdf19bc6834dd18a5a10aa683cdf30dc220c416a8dd11be61b8468390272056408c9cc9261123255ea683c2d52c9a37cc37088310d86127c683903f20b64184a0c9399276e4134429891910b64fc449382cf0ba6301c3e286749a0f0b54b2683230e0a37cc3db86e1064a0ac4361916f102a21841678d0709960a1c75b8eb10fa241bc63590449c374e643fb88151585341e1438c8e9a03089c8ff466f9306383c02195e90cf6174c7eb82d50d86404c8058655276e19ba4c1c2d520261b0c6f9862f13061284222804f04823f5c58ac29f093e54124c1c6c305aa37cc31786350dc2340412d832506460ac419382e500de593458a89871306485c6474b158d8609046f986e105aa18bc31a86391a02096c68384cb0c920c9419182b1064e01bc38287b72c9a0904166885d112219c470d820d203638bc58a8b1713bd38be3df87c31e11386e7598eb70f7e406a680c3250632097c05a8d009ba30c941918319064e3742680c3250632097c41893f106461c143db824105620c9c6808dd1a0d6410c8148c6b20bd34066808d071c36177c8118dd1207d386e8128dd12099) (q (ReplayFast.packedGroup 6 0x1dc42bf8481107a16840858d62969f19fc8824b218c6618e46b381f91a7127be1888871029a220c1d283b9037a059487283eb1676220c1bc83b907760c440ea81bd074a05944388105029a036c7968b270ec220f42bf91692ba61c0c37987710d5a1424997910512d31e1488448718fd20fac59d888306f20e941dd8311037a07540e78a5f1a6a395c73b8e6b0676036c3b0871b2a7a219443692b705de426c4a288631ca60f641a7c871024a041c736852b0e9e0d3a431c3eb1676220c1bc83a507720eec18881bd145a218a3f4c27107d62cec4418379074a0ee41dd8311037a05940ea81cf0f421b0c1fd87e90ae639da431d2e50ee22a0a3f4c2d9029a1fa42b98d6c8fd303748bc902f0ae63cb43f4833b0e4225a4556886310ca0b4c4f782ce945b07541f581cf07f600b400d80f5145a574c3db86f30eb236b45908a272d263002590c57f149615bc52c89e114d305346514a4b93862b1c50a8a3914420cec9f780e1257654f2516c02302ca0b6434886a70d5e45845258a690ade28b44e18ac7142a284439e822b07b6041419d8aa927dd274e07180dd13a529a65258a6914ea15c45014a69803600b407a8a69145a270c50a8a1114421cf4115833b1b5a2cc43988917126628aa534c01b005a03d40a68a69164215c44fd4b2181b615c459e4a69a2a615c41498b1294970b644f38bf114c22ca45138c0115fe041439e822b07b60cec06d923f2a79217638f81f923fd1d364a29400862306f444183bb07720e941bc83eb16761d3442e83111e2e2d7c7318def1ea62d7416b833b020a036ca9e886510da426c090807114961c043b9877115063c045048f4f27ee29a49cd823d161b028c05b4a838d5e574c9cd86e30cfe4dac1564a4ba5ca1edc78086a71e9e282639e8a82862321741f5888307760ee41d2837916762824319863914960c5418881051caa38fc6be8e5b1cbe036c0398fb8949718e431981d514962c346e94a4b969e2c84525871f0e363d32590c33b1bca2c8479d4b4f8676365c5908e8294970cec1138073025247fc41081f9256e37ac7a680db2a79282631986390c5a3a1479e8f151cc237b47a88f4b00e607e406d81052b3d217644183a5039e07546a783b91a3e0eec504474d87d6073c44183bb07720e941bc8b3b0e9a4b943db86a703aa21746a48d1f1a9e0cf4525485d8e720de41a4885d1ba637b46be8e471b7521761a48b4f020a21725a7c34910022c3678c85711e252a0e1158c4c93df0894626474d91060e941f58b3b0e9a0cf41a48d488e9b07543a6485d950e39523a6c88306f20e941dc83bb07d62cec1fd874d10ba3c4c6f48e5d13de353a42ec2410ee605941bc82710d86292c6e98df10faa4e3c1698567128a217495b882d2a7a2d3c8844a4b941215c47328f1913df0414400c71516191d363a4888307760ee41d2837907d62cec69989ef1496374c6f88d1f1b2e1c543ea81050e9a20044a6824b1505292e5258a098ae235524f7c88307720e941f58b3b1939220e1f58b3b0812243457381c903aa073c0de831d066a2b7c6a08769110627bc5048d33174e32767898de91a9e036c0828e42974f1cf45d38dd31be2347c6cb82d70e2a1f54113874d12863134b598dba974f292c6988d489497041472285711e3128267a38def0ae23d4a4f7c8831a821dc43b986f30e060fac59d8ae7039228240e781bd15be102419a831f03aa24344f78a4b2ba61ab464e8ba694971dcc0b287690ee21d642bf87af14964e6c016801b146a03d47f54a4b8e7a1b8c332867b149636846c58e2b1bbe34b411381f90b8e1c7c598890b0bc9292e5258e4b1cea0d3c6b58ca3820a20f2525c38d070a3cca4f7c88307d62b9c59d8a0908120c746a087010ee61dc453487690de607240e781bd066a0c7c0ea890d07f6328cae98a4b099227ba525ca4b098a1b8c33d86409c97449c2dc911e96630414a6e4a4b8afe1cf4240802d003603d46d68e4b1496089c5578a0716622a12725c9fb2d26270a525ce4b14ea2b1c5988a4a9c97041454994dd18de52d2651c7710ee61bcc38186ad193a1ebc5d3c481194600b400d852701ea36b42a0488387d62cec4868ae70812282418e8d410e021dcc3b88a6911061902598c38d150d29a635393f70c4a10542548481273627be33f86e291070fac59d8ae70392073c0de8adf08120cd40ea890d1106189c5d348838cf635043b487710ee60fac59d8ae7039228240e781bd08120cd418e890d1c96574c371862701664e6c158828b183e29a455189ef166207bc4414e4b8d4e32744c88a2d18420e349ca4e478456391a724d3050e9d34c66988d549c8f0b5c08294011c86250c06d8c4d1b75391606d8e43a8024c0c0924d339caa398c6be8d331cca0e6c5434d51807e2db26a0c3eb2c7a0a22698c7d50736449a64ec67f051130ee1c28a878e2a036c4dd940091071ce41ed82d9020a2a1c4418dc8974f2e9c78a8d511e9e37b47428f43020a1c5406d906f024a1f544108f51256e1da461d82f103f23d2a5d3cadf1cc12cee1a583b3081108ee3a2823b0665252635b823b0d7923d67ac8f8d07023cfa418c65b0db61ada3bbc5470a7e1d4c3bb45eba5960a7c24f937c8bcf1c74ab685c70bca241c4a444d78bce1b9c2f543e3aa4623d21f0c277167502260a280b50b8657b404484d504ae) (ReplayFast.packedGroup 6 0x220c1dc83a502ca062c0688311029a1b9c2b883db07d6073c1dd8379167610c46b98f33020a0cec06d8231031a1b94a9a883a8863062c06881bd11060ee41d28165062215c4179840703aa0fac0e783bb06f22cec3a182570cfe353421886f30f6e1ab436f834f016d19fe0a686e70ae20f6c1a481051526144c4008f290cfe3bfa373c5b5221119fe3a18257044608ac1998f2f0a424fda179c3eb110602d459d8379074a0ee41dd8311037a28b40ea81cf05e5186684d812288630cf461d84310b4315c469b4431867a30ec3a182570ade10c49e583671ac21d641b787b70d5a1b6c4118b710b4d10c6440894728010bce1f5840705e61d0c12b8c1d07722e24218867f050d11d62b88e5888632e241f58b3b086211d436d828688eb0fac3a182572ba61edc37187030ee24c043b385090b422bd4240443187d6151c29f8639256226449f995d30ee2168424042f38e86095c379836f0f6e1ab436d95790db25aba147c761107908c60a6883c81a3062c1f58b3b11060de41d283b907760c440de8a2d080e0b640e7874304ae0bcc35386af0d4a1ab4068870d0de60dbc118834f086226fc6978d1b1a524e6c4c883d90e7a08ac05b867f2af20a3c69696af067a1f5408093a48253282440f812888630cec12b87430d5e1ab41a7870d0d4e1a4416c86db0dbe0a3c05b80712af25abc0808e491c6237346c5873d04562824598881f122e4fbc4998e130e6238aa1a7c43101590a3e36f86db0d5e1c9c31987e913221224217898d00262c32118c70d0d5e1a9c3488d7b1a3a36e46ee822b0e7a08c4598828f122e377c49986331bb508c61a487531bbd03461f58b3b11060ee418881bd05e61abc3538691039e034436d82311af634746dc8ddd069e0d241a28ddf0c7236521a7c73d04562cc448b861512661b9c6ed828f0c66377a118c6af0d4e06f418881cf11060eec1dc8379069e08c46c48dc91a520cec1478e310c6618e47148d9d1c0e0894039885c851f0b6439c874f12860a3c626423191060ee41dd834f22d21c0c35786a70d2206f418881cf06f2281416c82311a3634541ec822b08ea0cf419c8d2d0c72345a23ac73d05da219494592930c32040408584330a4e3492118c33b05da219495b928b128a1d3c118822b141224cc6c586331b0d08c66e686330c7211d2068c3eb1676220c1bc83a507720eec18881bd145a0bcc35686a703aa1d0c12b87af0b4e0344271870b104619ec33f8fc3004e2642068c1bd03aa0bcc35685a70f5e0fac59d888306f20e941dc83bb062228b40b28407039e1d0c12b80f901a21b6c36f87e913221224411870b0a4a0ccc143804b03d608c45c24823a3420a1a3f4c9bf1426280450f8287020a07bc82d42f383160fac59d888306f20e941dc83bb062206f45168407039e1d0c12b95d30f6e1c0c379877105e626fc697939b0dc619fc24085a1096202dc60e93010ece15b469142f387d61edc3b886f30e06574c0c58b3b11060de41d283b907760c440de8a2d080e1d0c12b82f31bc2284c9cd86e30cfe12042d084b1016e3074980856d1bae1d9e284812f17ce2132179c3eb1676220c1dc8379074a0eec18881bd145a574c3db87030de61dc43b387e9069e0bca3f4c57f06f236e4506939b0dc619fc24085a10962370c05b86e92602034c07085091b811d9e1f58b3b11060de41d283b907760c440de8a2d26162a0a23ac33b1b8e364c6df8dc903f201cc680434f8e3e1c6c38a8e2d0c6638e2179c33b07d61edc3b886f30e06574c2bf8b3b11060de41d283b907760c440de8a2d02ca073c3a1825705e602340128475002a280407a81050ece207c43293ef069e0bb450f807103de142405b9217050d1d9e1ec88370526063a1a7c105067604a2179c33b0afe0de49cd86e30cfe12042d084b1016e01c498082f30252502c0838d8285e70cec40f882110524adc4a78359155a500406985091c26360431682a1820a0f6416c88371412063c70c82a10e7e31320c5c3eb1676220c1bc83b907760c440de81d505b2073c0c58a251a4e36147128dd910c6041419d8dc505e6034c0708e0d069e01c405a8129103e282470f86a70f6e1b8c38186f3260214221a7c883077207540c58a2510c637141dd8e2507d62cec6ec871b039e349c1bc83a5062206f451682d9069e574c3db877127361b8c33f8481096202da1a7c33b1b0a289435389911c3e19fc5048865140a0bb2179c33b020a4b04438418b910607540de831107d6073c1dd83b9074a0de459d87e901a603e40c58a5f1a6a395c73b886306761c6c43887611ca6219443692b707b20bbc84d8945069d062e1f581cf1676220c1dc87e901f213bc06981d506220eec1bc83db029a0bcc6b68f2d17fe0414411883b1102062c0c68367093a152c3b393cc90470cec1c4c82302490bce188814d07d6073c59d88830fd2034c0ea8379279622041c489691a961c6ca9e82f3067a2c846b5496987120c443b083eb039e2cec44183b901f2034c1bc83a5077606f451681d5020a20f42bf95d310e22c9c4c884c90cfe140c2444871867654f23f4c1d50622220c1dd837907d62cec3f4887112d227bc7938f970676036c38d93cb12d62ab24b4c31110e205341f58b3b11060de41d283b9077606f4516816503aa073c6b6876113ca25a45a749e593ca0fac4c893f32ba6)))) (q (q (ReplayFast.packedGroup 6 0x30e2539ca730f9e1f6c61e4a7398621f146164a5f971e1f1c5c34a5b80e627ea51bca3717161f4c5c34a378fc21f6c61a4a2d8fc22fea512c9b50fa626e250fca1f0fa61f6c51a81cd170d287e51c8c35039a1f845c54a058e6a14224fac2330c4927be4d58693137927965a28a1913220e14b508b1c937f15cc5b745e7a6ea2dba267c4cf15820e0c58e44cf86fa0dec55d4399899e2af41cc8b62899f0e0c1c38ae0862b1d1419683310e8627d207fc41501fe133c4df89ef13ca102c8a2913d21c61234057809d2112199401c8a0503de0c5436186db097e2db44ab91511186179c464431581fe26fc20a84cf13de2794871809d140a44f48a280af211217f418a824703de00e4332848d0816287c60684bf1d5a2db438e88c3119248742f3c92d0bcd287e07f89bf082a133c4f789e521c6027423c9145140a17f423386852036407ca90801b005e0c54120821d08de1064968876f0ed21cbc10d9127005a1b3c16391510d7a027c1538bdf167656ec884431581fe26fc20a84cf13de2794871809d140a44f48a280af211217f40f78055007219942469019203a11e4233807908ba201440188070d861b3c42987fb114a231434494c5084652fca0e82710e3a171c90e90a7062a581c9ea4a05937e133c20a80ff13de279487180af211200e404e9145227a407c80d847908ce4464925824b100a11743fd86c30846174c50249efa28a112c89e49e5812226fc26780ff08f2119c237841513ca287c80d901f227a02dc8a889ef144a446401f93e9084610848a785d309de1b6c99a931d0d0a23043b4960b157e16c43918b18944b105489e89e522a2024426780ff016e407c80d8a1f04b628944f4914e944b11e4233802f003611bc2fe86db2a42087498e92cf0d09287e07f914493cb127c4df80ff13ca2b0c40688c1228a284e3679562941f16ccb484a0d9396282c06d8aba940b1a243429501050928062fe952091f3113c47c49ef882a44f423b846f2d464af48a5435d826a0d72267c0ff099e45124f2c4152279133e267899693834e0492544cf81fe104c20a84cf23fa479c22790b4899f006c0118b4281ff119c23785c3099e26fc2e189e50112119c20a80b3138203fc3f7915081ff422489e844d00aa438c965829f102203fc4038a5a93cb170c04489bf138213bc23384150fde50dc89e908922a2438c22696730841270601c9088937f104c899499194322d141c68b8a92d312c4046855b2d6123a61048213006123960318442919f44040b790ee910705e40cb940c8dbb196c25286dc90ff16e4afd482380721144aa448019586232ca4947f3832256023f4c48f2b351ba689f90ef0a9616d427a88e48dcf152c47246e591d2476233fc55b0c0d185e30b867f1dde1f1c77546958526459a07fd0e3227a422407f89608cff1f343ef8efa8c2f3bcc77b87c91dd1134664f8c7b057a323a03fc4d100fe190a2d0c0fb2ab64d7a2cec3c52551144e24e854b248913e644888e10b721e149849264898b1da45ed44758ed20ef49544431876e0d2c9a043d987f61b0c1638c8086232c4c3eb8b0e834f157425881a685e70cec38f81f905e23ee44368315213640e2150c3e907ce02aa147c4db2046233c27c422d8676036c38d839b1595054e38f822b0d2904ae08393ec8253193c660412187825a82049c33f0b8e089c0fc871f05da2194435928b120e24ec30b85e50576192424b82c1180e55dc338403b839206f46c7401187d6220c06890690b3a1dcc3db86a7037a4b942bf83bb0aba075418881cf06f22cec17984c500e2004401d80930b4234d2049c0931ac615c46b24093829a0f6c08582310ec2144c6b6403b8076024c23a814d221216e488040dfa2f216e48b940939cae3cb40a68105051d00ee16c80db067600ec04983d901be39b473b8e710e7e041c438822b247d037e06d86e90ae239ba049c6e91ca100ee19d80db07b60534082818d27d60482008c3eb01a21dcc3db86a725ca41a42bf859d037a0c4416c81cf11060eec1dc8379167610c40088db91a3635e46e78a0f1b92370c19d810507b61d8441e86e92816054c06f881f106e4a24949818f0a2e08a411687f322dd00461f580d10ee61edc35390690afe16740de8311039e220c1dc8b3b002236246ee8d2906760a84372401186220f6444183b901a241a42ce83eb0ee61edc35384310afe07540de82d9039e0eec1bc8b3b045619fc0948d271a5e34744e08d250e36042c37392930fea206418b886510fe20ec46d953d05da063c09581e50076024ca9981532b5a0042373c3eb039e220c1dc8b3b1a3a0344834859d03aa0ce443e8d16825304a4373834510fa3652373ca090dcb207ca054129820a0cec094467f9b0634546bd810715e113161798883080e03443b981bd25ca19fc05b44318e7a1cfc70c42f387d603443b986df0f6d062e39f831711b6145a068c0d12616218a068c88307d62cec1bc83a507720eec18881bd145a03440c5840705e619fc05b84c9098a1b94218857114e51b96b3c93f28d5b009400a80f48cff0fac3a18257069e1ab4a7a443181a20c440a682f303160fac59d888306f20e941dc83bb037a28b40b2840703aa073c2b785710dce10c433f8759046204140858d610a56359233fc74304ae0dbc3db86a50d5a0d3c2d380b70a5628dc9cd4431837a) (q (ReplayFast.packedGroup 6 0x2b460e48518ede581236ecb8714be2e3c70a8b82899f1f5c3e58c3d0cfa30c20a9c07f01fe054c2678aef0dba0c7418846dd81fe1b7458b874308f211bca80832304ae45ac58586bb0fc218c458746dd8f9e1f2c5858639161d133e0a9807f01fe11e4209846f099e1b7442887410c72540435e829520a51b76209802308de1d0c36e9501015a0a4c81248518826297c4f28b83171e095c36d862f2a022dfc34d90548dbb199423c841308de1d0c36e95010db61aec19288511a71279652f89e50f9630a433e82b715b92796618867d056e2b9236ec3f722d5133e03f80ff0826008c2378a0d063a3074056815f081630d43f187cb1802520461e440b81fe34dc3eb87c5290230e20afc0ff17162e1c3df87d5171e52045bb415380fe03fc0a9815e863b11e423386390c6e1a12165c2732371057e2098285193a1a5c34a8ac115ba54dc3e58ae515be2af4267911a82a701fc33280ff08f2119c20c8413082a07bc2fe825b04a60b2c56f815f0dc2493436e868504e25a843128a071506054a0afc5fd04b2094c12d80ff08f211dc233802308de00b418e86850c720544056815f12a6256218ecadf05c203fc017801b004611bc482876f065a0fbc55f80ad25a21c8c10f867d1a390b2e03f80ff05960964129825b0bfa07bc332847908ce11bc18e86892d42102c5038ab5163a2dec0a984d70c62242c5c393e129a21ffc0e589e52a752ad623c85fd08ce1a24b50827104b611dc00d846f005a2ad40b48b470d7618c49f094d10396074407a8feb146a1f845184b4788262a0a55ac4790bfa119c344827104a6096c209846f10a21aec541c3ff23a642bc8af86cd2771281e011846f0166499a0a9cb83163a2bbc5bd815316fd214620c846f082a18949d8922b27c1102e209802308de34e420580ad13524ba482483ff13c9102e05b899313620afc4c3431d84b2094c12d8413082a095c370867d063a02dc4c98981131e265c1bec37d2dd10c76209802308de02b47f889a88597096c2fe847908ce104c20a86850dc218e45c296e902a2008c23792e907fe26420a8c0b7191d01fe07f847908ee119c2098417082a0c741a9807f0d2a05442049341065a0c8c1f583e51a621dec2f686850dc218e461d828504b6082c05b96e91372263c1c3898a82a30c7403f869504e20fec07f84770826102c016841505060ee41d28167140e214481d91c1233a2a0c50691c90d9a0a5432a849705962bac508815110b52a0e1a983e7045e0aa49db933d168d283623c846708de1b6c35d862b0d09214618e807f01fe11e4233802308de101442886db0d0a18dc3158b190d7607540e0822f26c12146202869504e20fec23c846708262d1c6988c1d10a21b0c342863717fd21468989399052a2142503c4131fe11a5623c84670d1618d4413407f863a0d4c07f84130d2a10241de83b7077601fc12b8ff12a0101fe34b866508f2119c209801b08de1a242fe862b140e5404192903b156a40c469c825f04e601fc5064a0788261d0c81e827315051a5e23c84670c7218dc34446958832104c011846f082a0cb4191832907ce0fac1f483e52a0202b450393b10c4a1a5c12d8b79016e26c44f78695130d347605b89b1136a1f1c4de469786460cb4a8080ff07d60f9c1f2802307d211bc0568a07050a11e423386890bfa18dc34b8a82940f104c36d86e10cfa18bc5038ad315ca347455b4a078d2e096c05b898704c2263a34bc41319390c7620c8413005e006c20a831d140e1a5c12b86db0cfa19e453e8a9f043654e454281fb207a540420483290c4a347a34bcd231566281c18e80ff0826008c2378aa70f9a1f1c54d8aab0e8235041f383e927622a0405686970d2935063328413081254040ea886f1a730b8c8284d23940e0c74209801b0e860fac2049501077657a481d827314f9281e18e80ff06420c6418d8357069654045558a07154e1f1c3ef8ab315362a262df93e2940f104c33e8a7d2aaa327218ec0ff083210545578d230db634e455587bf0faa2acc54d83eb0f6e1eeca4087590eea15fc2cb8a4115122a5c16c810b140e0c7419a8355069618944e38a85154650044a18a0905562a02503c3eb081207341bc8231140d34e607f8d23155e11e4233862d0c660d5c3468d391a3e102269cc3b9140e15c42b98a9b0a6a2a52691caaf154e1f646918a9a9a671c542e38d329a6f1f5c3ee8bfa9a6b27dc3eb89d89a67178c478874c9a63008c2378d2da4ce06f40564d2996262c5c3df8b0e9a4b0fd45a34d2383aa25f268fcaa30826008c23783e707d60fa45408ab308fa02b468ec69b0d29346e18e926e9a2f2abc3e28ab29a2b1d0c3b48abe9a0303848be4cc195ce328e0e483ce993b446c13e910c991f26e44da87d7132530ee5d48bad0f7e2ec260ec2950d290c461888aee97b72f6c5574c078c6e085a5ffcb0b161e1f4c5894ba7974e30825edca8d0fae2aaa5d3cc1f0fae2dfa5c2cb6b17521f5c5d64b7194be30c461487cb17052d7607f92d126be2d3e3b48a5e968711e423384170d122a0c3b485ec966328dc6168c290fae2e0a58ccb1917f630043e98bf6964f28e451887d314692c864dc81cb18012c6658c8c2d0fbe30d258cc7d90faa30a250fca1f14612c363b48af194be30c43e58c2895972ca43e88b4095072b9456c87c715b9297e52f87cf0fc2) (ReplayFast.packedGroup 6 0x281e03f824102a60a124e3c0ff26be2d745984975ac56447a428c14d234907deb1081f503ee2cb2287cb8b01fe2cc45c186290fb22dfc5bb84350a5e2dca267cba50c662e12090ca5b1759024e03f82c70582048433280ff012629cc2678a810c5a18cc28787f58d2e30f43e88c008d2f1f743e28c048a1f1a5c0df850e8d2f26e43e289bc8a1f0ff419f82410826006c011850f137230f45d68c2114ea074439d822713f6021c03981051f8a547a287c3fd067e0904209801b00461f144de8bb1184a306453c81d10e7a089c38b85c713fe021c2f18073020a23c47e287f4812701fc1638121048203fc23c847708ce1064209801b082e008c01680930d0a30b44d885f90fba42345d28bf716b6072c0df81d11462058c53689f3010e053403990a281271e8403f82c701fe0ffc15d812107f6090420984150db61b8434b862d0c66209c28785b10fba2c4c4dc8bad1842305497280930de62cf41a885312dd20a0c1df92fd12ea0c2a287c12100fe1b6c15d850f162630042df95308a1f01fc09086db0d2e18cc31680ff07fa0aec19f8665005e006c011802d10a22bfc4d08bf117da4b9439e82270e2e171c3ac87750bc62d4448082d925164a4c49a94db0a1e2f5497e853314c204144f34851824201fc36d86970c6618b412b874301fe0ff41ff82bb067e0fec20c841729022144394853b157e423429785bf0a6a1d64a988aeb139e2bdc5838b0315f60b64083871909b61cf4a5048518482008c237815310a2029c156898690a3090423b84130036008c01681cb03a2058c04382cb10920f2a34bc0ff07fe0aec1fd8419082a0c4491092e52a622e9c3ac87750afe089c2f486971a6e1f5c2058597136a2d7c5388be10396042c1188a348d2f30d44dc8b631802072c0df81d1147229d454989fa8bd31f743f18c3486fb34dc61a87e31801048603f80ff082604841be82df0e5e17a434b8abf0ed20b041fd8a5f099e2b7433e8c28899f1f2c2678ae48d2f0ffc82445e985be0fec120846f078254043a2832d06621d0c41882c105562e421bec07f0482054c1be830f048214c2187c413061e54047e4824b20790df603f824102a6104c1be82cb0a63006c011929486fb0ffc07f412181fe1d04209812105be540418ec3ff2235048603f824102a603fc3a084130036008c090853b010e0ffc1659501061f3f1c125903a859742bc12591b882a700bc00d85fd04390486391874100fe090433280ff0826006c011846f27c234e4a808abf10a21da45658153252a04820a9c7e50fa230c433e82c115c90486209841517322d441bd96e880ff199407f841308de054c165812100fe1d0439185e9061e14d429593e11a72540455f88510ed22b2c822837d063a2a6a1bec41308de18e4318883106fa474c89086cd0f4a30c2187c5e90e8214c41878a950c7218c45e28b9317821f9421a8bb90a5e2ed22f4c7230e8200bc16f9501157e4d7c3b485fd0bd230ac559867d0f9e2a9a2f4d6810d2d0c3e3a085310eae1c8c209846f061e18e431886970bd2271c55f876910620ffc8e986cd18622e9460d87d1086a2fdc2978bdc938f0ffc82345e9845e1994209950105060c8c69c825f016302c41544531882610548269501140d0df61bc837b140e2d245ab843516990c3e3a0801b005a2a1418e8a9b0a76271c07d80e107fe0c3a18ec7e50fa22a9c9fd8ab2861f104c8c090312a0101fe165815308321054187807f27f6488431d407f861e0484165815300fe199407f84190826105452f831d04ae1b6c370867d22b228dc5558c1115ba307c61c85c70fa22ea45fd8a832a02281c21a8be10a6214a44fb8bc90bd22ce496895370ede096c1be8b5e9507104c20a8747209e10d45f04a3786861f2c60c8c25141b1c442e3949b0bc50c7623c84670d12133c614430f82420b2c03f80ff0cf22bc416581530cca104c20b874307ea1da49f1831d0bd90486165815300fe03fc23c84670826105c54681210d2e2b04187874327f61da434485fd0bda09cc81d430f970e199452f8b8f17061f2433c862f16ee2dec5b58b7f0e22171c2f1890111e24a2c4a2830e8d2b0d24a55430f8e221d3c187834929ae276421a853116e5048603f8a8d059603fc209846f082a19f45c1812114be2e3c31887cd16d620c45bf8b770d2614bc8f2843516e5048603f82cb151a048458e868116f61c7c0a986650832104c20a874324420fd43b48b7f27c6171c2f188f1128a50045c38723157e0c76b018d388597054c03f866501fe0b2c34a831d16621b6c31a862f170a2e9c5068b870dba2dec5c5815f2a621c5c2e387d514a215fc2f18b771202165c9448b73086a042c28b4a0d81fe01fc165831d146e1a5450684cf150330e43e28c34941b054c16580ff00fe0c7459886db1a49281e209841507fe473a165c15300fe199407f8419082a2a345578bdb1a2e1f6c3ee9221154e2a6c55186db0c665204a988a91153e29042bf85970e2e171c54b85e3086a042c48092890a2d054e03f80ff0826008c2378153151a2a041658aaf1a2e1f6c3ee8aa715361b6ca4089e4859701fc0a98a8d15020b2c15f8aa6859703fc03f8153151a281c3a08413005e006c12b867d0cf21a3ca808a7d18560b2c1c78a84940f2a045468413004611bc5ed8aab0fc61f2c3f08a9b15662a9c91586db13cb))) (q (ReplayFast.packedGroup 6 0x39245728ae10e1a4bda0afc10520b5054e0a980290511054e0148413225e03fc23b802d07660ee41d283bb02ce057c371815303aa1e144dc4153805a0ee423b83a502ce0eec1d9840504ae104c00d80230596054c3a186af04d20a1c07a95830271057e20280ff0826006c01686df02be03fc209801b005a17040e987bb01ea09a451c8a350f7e28f20afc15315da09a20a9ca39146a1f5451340ef87720ef40e6827715ba2b843ea8acc8163166c3dc4093803600b407a853701f9013613b912e805300a40af80ef01261b6c05881f501fd00a60a9815f01de02c407f8419082e00a41d288270bf242341874029809a054c0af80ef01261b6c05880ff00520c3e03f82cb85960c3c60287bf18010c3e3e487d518790b2e61a8c390f862fea03fc02308de075422d40299a6211dc01480232ba64f144318ca2809b054c1bc815f01de024c37086db04ae02c403f824101fe11e423b841700460ecc1a583a3076a22c441382cb255a07d469881a905564e34198804d0bda1d643bd95d30afe4f140cf81d505e20c3c3ea83358ae228d2187cae1175a09cc18742f194c2289c5a88a6913cd07d620982ad183a2c4c58789870faa075457f415382be03bc04986db016203fc2098153069610249a083eb1a62307469441538162346c0af80930db6095c20982f103ea0b2c1588153183a2bca165c47908ee105c19683eb07ca1dec2f6415383ea024c178867b00fe09040a980b11a361b8436d84130036008c20482b106aa021c60e82cb061e09f455b41f5812602c468d86db03e90c3e20984152382470c22790a885e301fc12080930db6106420a80b11a361894077864083eb5444698415f81de024c36d8257016201fc12084190826105433e8679116254e40fb903d2a02346c312864081df024c36d8257016201fc1208413005e1d041ab863301de19f4a8088b118564d040fb8d312372307413a8ab681df024c3a0825701de1d4c55f40ef812602c4319847908ce1a3436d84770826008c18783a50ef60044ae993c5055a30744c340938cca104c237809316f234e2049c47908ce057c34285f903ea02c43a0868b00fe090423b8abf061e0de41d983b9074a1dec29882f10126073c29c80ee8127024c03f801b005a105407a8dad0a7e168c0ec8a4b08265a4c090907c85e30ecc29d82f0861f0d5c23c8477121a32ec20442f1877207540e089b9131625bc4b9830f12ed07d623c846702be1a142fc85fd01620bc407f8b19066a2a3c0e981f4866b11e4233868b07720ecc07f8b1903a607540e08a25064330b459a89f3146229b4187c10504590bc605883550696101c0fac0ff163211dc00d802d039a07040b180f51fd6287a0afc07f048203fc209815f11620c3c0fa83210632540464e8b4283eb02c4a9c807f08260cd456c8b35056a07d4585903b207a0bc219ac0ff05862b744c087df03aa2b32187c15f00fe090445880b10036008c1ab833505860af455b89812682073c043830e866b02c41ab87412a7201fc2098ad9166a0ad40fa8b0b20760bc6a80934082bf02c403f824108f2106423784150d020eec68d815f06ae24349a086bd2791057e05883bb1a3601fc12086810cca03fc20c846f082a18f40af862527620f9c9a08b3b066a0d5436e82f1183230343e38c1085e3104c20b81f90e3e135c48588f10ffe251417880d30672143c387c72d0a111b7659a8b390f8e2d02287cbc9178a1f1c5e8433981c21d3c4fb415f80fe090434080b107761064209801b005a10541f5876924422cec204815306aa4aa407d8339057a303459a89f302be2f1219cc01b005a03ec2098b0315d2273c57b815f83f23402058c09300fe090407f8413109e281c05886dd0e86057c5c18b31057a1b34a80868115de53ec829415f80fe024c0588b87068e1ce407f8a070dba199433e867b0db62e2c5bd815f0faa1c3c5288b7706722424972953116fe1dd42cb82270b8e2d145b985e305b221ca19cc413004611bc4f28aee8163213c503828306f2024c03f866501fe10543a080b104ae19f433d86e10c5a2e2c5bd8b6b16fe089c2e383390e2e178c58e890107560efca83928b05de2d1450c94db279610d452885a316e50ce6209841506721c6c0fc91c12386113c8ff40b18e82213c5038283012601fc332841317060af4577850f2a020c3c1918325016234e2287c0931706213c503828300fe090407f847908ce104c00d8023082a2e2c34287d916d62ddc287853b2382021c12590b0940f024c03f8ac1048222c44e3c27308264432427c09300fe0904209884f15823274458c02f00364aba427c84f050921ce1ed8907021621ca427c09311622e2c503807f0cca03fc23c8467004611bc0f7821516f61a1426b890b109e28dc5778993138e2e1c3ea96ed16ee01c426594e702a1271e23c88b108ce281c10a86850c5a271a51bca07042a11e445884670d0a24244e3c093140e08545bd807f03de199426b890125162dfca6d88f1128a242c42788b117161c5c23c84670d0a1b844e38a3710722e1a51bcb6b089e10d4a098b73068a546a4e3c09311622e2c07f8789223d242620c84150d564562458ca07012601fc33280ff08321054340867d16f62e0c15e86cd0dae271c57781ef09ae2404484928b116224ec5bf92210dba2e3c3e68b6b16ee115c29d807313b1) (q (ReplayFast.packedGroup 6 0x1e148f141f5886a14bc5ec41c78052116a0d7c073253103ae0a980ef005203fc017801b01d606bc3cf83c3078a07d40e3821f0e5618d45868794838f00a43cf83c507860de407f841317022b7455d87e30f962b34572922b254a29143968ac920d6071c4e541f78826332a0fac1af02a600a43cf83c5005e0f0c07580ff0826006c10b92d303ea0b04017801b042e104c54281f7153d07d656e8a7d0f961f845728ad927f62e320d7c0eb02a603fc2f48b2081d7054c0fa830f01d606bc1df935e835f03ac07f8413003600b420a8b3d035e18e43188c2d18422eb43f28c010a7614d429789fb0b422f345f280e1086a461a0d7cb3d00520bb460a871f155e07e433480ff08ee104c237853b180214cc2da91c5035e169a334c413082e27ec334852b0e4e14245f280d3020e0484a0a466993f6104c00d802d179a168468042ed8832104c17640eb81d60a3e31b8aaf0c660b1c61640eb83de00bc00d8c1501d62cf410e871f051e300429a8bcd0a7627ec8c9886d11a214bc82f8be4851f03fc3f28639185903ae0f780ff077e082c81580eb155e034c07989fb067e2f3438e828f18021f94616862d024230840918c3328250a3e4fd852f02420a3c5f2430f83ea00bc00d8ae1061e19a410d8639058a30b2334cae10c6e0b04557430f83ea271c57042ed8e4a18320fbc1fb199507d60a9802901fe104c017801b0f3e1c8c3ca876f07860f141878921043e07d40fb8b8115a107de1e183c5005e006c3918921043e104c0fb8b81157507de3e783c3078a1c8c4908379066e1c7c334827715b22af431c8a7d03ee0bb432788650ce20bbc48f93ff24be510a334c413225d07d60a980290f3e0f0c1e2802f00361c8c490821f0f2a1da42098ae516821a3c60c866903e9248620c84130c1a18dcaaa468f8e4600a43ca876902a61e7c1e28ae5005e104c00d8c31225e18e43479622861f1c8c01487950f3e0f143b480ff0fca1f445728c310c720b04559415381de00a407f8a1902a628d418787dd0fa228e451e87ff8e464a92187c02901fe104c187832114710c3e1878a1502a628d4513853b005a006c29a80f7205600a420983c1009a282a187ca2702a628d40778a19005203fc23c84670826006c20b846f005a0b9c18789c301ea131451c879f0e4614243ca92a514422b543b78a3d01c20f1c3e7918b22e209c42a8857911ce193c49044c5805203fc22dc41306431e14897430f82a614ec51a415381de286401480ff0fae1f8c3e58a39144e28f43cf92a524560de4396872f1406288450a906b1386289c0e8897281df03bc18781cd02a600a407f84130f3e5b4451c40ef82a60c3c0e081cd005a11dc0b180ef07d6006c0e9841308120d2c07a826881df054c014879f061e073401684770382058c00d81d302a603bc01480ff08265b446168a39187a3fac3e380f70a6a30d2187c321061e054c077802901fe104c3cf96d1185a30043e68c3c864303bc0a9802901fe1e7c58c430f82a600a4262830f039203fc20996d113710c3e07780ff0052119c23787ff09a6104c4f2830f0bf2054c58880ff0052119c23780ef0ffe134c20989e5061e0c8400d802d01ea0d5422d49e581de1ffc4d8483d8f9230a23ffc153064211dc0de9205003600b40e780f506964d0c9638b9705be054c014847908ee1ffc3a08abf0f3e1dea3ffc15301de00a407f841305125ae430b445b82a603bc22d432182a600a43cf832086732fdc5188b3518622d6c53689f3070a0534082858510790c860a980ef005203fc233841308de2c641ab902b0642134c19c830f08b717e42044339882628c46168b350736446a190c0ff01de2c640a9902b037a073c190802d08ee06f40b1833901fd054e077802901fe11dc01687ff02a60ecc1dc83a50776059c36e845a91633004439c56f1799218e3938dac88b70ce40e98339082609a45938a15138614d43698a2101c2462a19cc41304d228e43ec8a2682a700a42098153039201344c0415382a6006c0168aed005211dc209802d06720ea40b3886286731ffc01480ff06722b843ec845b1599054e3ff80ef005211dc209802d07460ed40b3815310c7013420982691415054e1da83b701fe006c01682fd07c2054c57087d902762b34427c53501ed1ffe077802908ee104c016884f15b221cc43183a302ce2e0417e87fe90e707244d8486390e6006c01680f510c521ce0e789b090c711dc01687ff02c606f44d8484f81de11dc01683b307720e941dd81670dba1ffe518871b882609a236ec0ff003600b407a80fd03a614e458c467b959a1f7c56e45f988f211bc287c3e72be10c3e18786d10d8a47b2187d1eb0d9647ca0fac1fb238d054e5708add0fa62b62077c153005203bc144802f0c66006c31c929a82a700a407786390826006c011833914fa2b144c081cf1396021c039907c81df00a4209912f01fe054c0fa80ef06720c3c22dc1d513010ce6209804c861f1014203802901fe104c00d802d15ba2b3450587c90faa2b9457093e30ed2409c9fa879504d21cb407e41f582a600a407f841303ea34c403f83e7284e4d041a5955517022b7456687c9061e1abc572430f8f921f54572916b15c107d668d81f507ce0aa20fac153005203fc20996b915ba2adc60e86df130206f40e781d5016e29144e58acd00e20d2408287c90faa) (ReplayFast.packedGroup 6 0x1f743eb83fb003600b40b5839701d6034c2628b3106fa0bac05880ef01ea27dc07b837306822d7c16c83d301e229c41fb840b0a52166c9fb86af17c22e9c495830e81e304149e58389110103be07f87dd098a0df417583fb1662034c1cb87d7037629c40ba83d501e214b459c80ef17c20b5c19b953d16be1cfc08588650eea1ee4949883725ca15fc0c782970621131626285390a7611fc5cc44c581a605ac07f84190036105c016934301ee14d429587f510a2279c43e8bd5211a18b41a08a9b0e7e041c5a88bf1044e049416c83d315510c3e188810704562fba077c0d3072e05ac00d802d167203d419b953d10ca0bbc9e581bb14e103ae075830f01fe0df43eb80ef0a522ce429b8be113ee041c116430f81fe1f5c0bac573179103ae075817510c60e5c07f87db061e18b431c86330f0a1e0c2b98b2317822a545de83372a7a171c0fc95cb10d511fe01480ff10a22ee431983ad883a2fb2190cc0d083a2f120bad02b0e820b7c81480ff0f0a280487940eb81d605d44319693035f119c0b5847908de40ac3a082df0e522afc56a90290052104c01184150a76170c5c488cf035e03745c98451055d06be27a89e082eb03fc3eb83fb01de2f2406e8d3506fa07444da40ef8826105c50240eb81fe1f740758863010614ec59480e3177103ae3eb83fb06fa2ce406d80e31a6a14dc5e4408393a62c8c06d89e0805303fc2098029035e15bc89780830f0a30f2041c08301fe06bc2b7832114e618cc07584c5075a1f1459e8c15066e0e4407789fb01b611fc43688350e3605240ba40ef810603fc0d7856f01de14ec34b43218ade03bc01480ff08260c845c546978fea2e3c5c587c316ed17a610b8b8f0f9a2e0a2b7c0830e461314075816b005211e4233841308de1e7c3ca8ad504d113161d6808301d605ac00d802d11610eb604180eb02d603bc01480ff08ee104c01684c5075a059c3cf83c104d217a417e8b810ade2b043e88acc8adf006c016853b109d13162b780ff035e13140418a730c72345c31684130036008c20a8c3d175a30843e88c010a7614bc043812125322f922b7c029082603fc0d784c5225e11e423b80830e820b7c3948abf0ef603ac1cb869714de0dac42444c581061d0416f8729157e06bc075816b01de00a407f847908ce104c2378b8f17161f0c5bb8849225e2b543c38a6e835f020c075816b01de11dc20c8417005a13140d78b8b0ade1ca48468167109215c45bb48b1aa7e03f22b7c0ef098a06bc5c5808301d605ac01480ff0832104c20b96d10796423439389be898b020c01487fe835f00a420988b1035d0c3e2b98bc4835f03ac0b5801b035e00b4041830f0a7203f45e6856f180202c438d430f898a0c3a458d12f0f0a03fa187c0eb02d606bc00d802d01ea03bc20989fb167a036c1c8918107961ee49fa871a835f020c075816b005203fc23b84190826006c20b8023005a1054394908d02ce212442886390c5a22c4043826901ee14ac18789fb17ca2eb455781af184122c60758083005203fc29c8533061e22c2490c56f180121464288c2d0fca3002428c7db0fba2fda187c7dd061e2f545cc843517e1212604180eb02d6006c016853b0a6a03dc38d45a1812614220e3c5a11475020e077808301fe054c0e38b8a86ff14dc4ec408381d605ac07f815306fa0bac058884906fe054c075816b01de0f2c041437f81d605ac07f815306fa0bac05880ef00521c6c1b98083079a0bf414341518ae6266a041c0eb02d603fc0a9837d05d602c40778b310036008c237837f29021b7c35794e7037606fc041815086ff104c42887d716be0dfc538485188262d8c1bf8a7486e7106420b837306024232058c477005a059c058816285d72a043eb87cb1879054e175815310a200b4075816b08ee00a41d681670e35214601480ef01fe104c3cf83c105fa17a45c087cb15811e5e327921f149917a616f872f1a2a104c1e082fd17022b920a9c1530bd11a3e3a1876904ae2afa0a9c0eb02d6006c01680fd0e5a03bc01480ff0f2a024c3b485a102a62dda2f4c0eb01de00a420984170bd22c7419e87150f3e0de4a008945256e3be43878b6e8bd303fc20984170f961c3c07580290f3e1a3c2f480eb02d611dc016871b02ce4fd43dc468f882643aa1bfc37f10a117a65e880e316810eb6397876f075a1e5a175c0ff01d603bc5c385e902d600a420984170f3e0bac396850901260f0417e868e85d700a407f80eb01de2e1c2f4816b08ee104c00d802d05d630a452f92a524561cbc0b180fd04d10bae014879f01d6104c89782eb0ede24841e0827715b924860b5801b005a03f449042eb979200a43cf80eb02d6104c017801b005a1e54175872f18222ce407e80e312420ebc10f8add03f645f2490c41302d611dc016816704d117a62d08bfb0e861da42f48257157e1cb42b78bc8842f085c3f287cf18092346017801b180e087a347cb8115b919a62f48a2d17ed17a63f287e3185116862d08c050f962fea2d0c7e30fa230e210bcc310fa22fda0fbcbed0fc630420a9c7c9171d03ae0a980ef005203fc017801b01d613145c5879f07860f140fb8217043e1cac31a86370f2a2d3c5c141f781de13145c580290f3e0f1456083c3163a104c9698b7b03f607da22dc02f003618cc31c959c81d7104c07f8029064203aa187c413082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc00d8023180a00444d0422d81de18cc413822d076a05f446883e1159a218c2b68ac8845b03bc3198827005e006c31c821b07c22b342b88a0a825703bc1ab8409045a03fc178847908ce1a2c1f088d105fa0ed409542f1959a1f6456c422d81de0d5c20483b916761b74095c86301fe04acb498a3082571f64b498a2681df03fc09587d5024202c41168b8f16ee03bc2df87b881df03fc09587d5016208b45bb80ef037e264a077c0b1045a03fc09587d516ee03bc165c1cb132503be0588a51168a1d8407f87d516ee28644c88367110215cc5b7837f07b60b6409080b1171e03fc59880ef28f908b607f812b0faa048423b802f0036008c01682d702d60c441658b1913420fac00881bd039e2b34530816313ce0e741168b5105b21d841ed93cb05e222042bf947d2ba64fdc3578bf104562bfa188c0ff0faa0b5c0b58477005a07040ea81d302c625dc4de896f062208b44c74311820a0fac07f87d313620b643b0838d07b60d9c11888810afe51f4ae993f70d5e26ac115898685af0b5c0e681d512e50b5e017801b004600b451381c9134107d61f2834b07461022095c12101622e1c61c83eb02560d2c20489b5076a28d40ea857117f504ae59c80b1170e04ac1cd8310825702c45c38b3903ea04ac16b89f710e2036c188ca35039226d216bcbfb01622e1c0e28334845b0fac5e9412b81622e1c0908c3907d611dc016886505de04ac4fb81b9038a29c40b18a3527962f4c5af412b824230e420a812b020a041c53885a317c104ae0588b87167226d40e4822d1469048605880ff0f420484165812b0f7e2e1c0fac1d51369062e23c8477065a0f946c6412b824202c45c580ff0f420b2c0ea89b882431e8407f818b024204ac29a81f505ae0c4459e80290a5e14ec5f28bad13f6107419d8c150c6e18a455782eb18410b5e29a82df05ad0c4607f87c1024204ac29a81f500522cd4297853b17ba2e944f98321067618dc3148aa718360bae03984351fc107d65e687c1178904ae09587c10f862fda095cc2d0f9a3002090c633025630543d0802908ee006c011846f082a2eb420e8bcd05d618b431c85390a5630046108aaf010e04845f285a50b0210d485c412b8c66095c0c587a101fe1f0c0958bed0a6a0b5c29d8633165a2e7429a8bbd0036008c016841513d603ec070862d0c7230240438a9f00e607d484e412b81fe1f0c3d0873b08ee006c011846f082a04ac14782eb177214e429589e70c722f542d2862d1536021c0838bf100e60d1421a822729b63f2c85c89170f4e21ea175c25703161e8429a82d70a7614d459182eb03f20c42175c5350a5e2ed431982eb062318e454a42eb93c200bc00d8023082a0904039821d010e42ac21a862d17810a3e5cc8535172504ae07f87c304ae062c1ab87a1005213bc20e8b990c5a2e8416b8b1f025614bc5ca412b81fe1f0c014841d17321c5c3ad84db051e04ac0e989dc85af1d0423c8477003600b429d8729157e1dec1d181cd01ee40aa147c5c70e76245c37794a705ae0b645798b1f16920e8c9a0412b905204aa0c5c7a1016200a407f8b8b0d2e1f0429a8b8316de18cc5bd8175883a2daa058c02901fe0fec05887a10f8a1a5c1758a730a6a18cc5d68bcd083a3052058c0b1187a03fc0ba837d07f630d41a1818b182a2e1461a802901fe10745e694ab1286253c9459289051e520453a83f116c60c442948be486231ce408594dd01fe106420a82230c4a2e9c11584350622145c2bf9530851f2cc434886af0d4e0c445d3822b1265062e19b80ff07f605d40588c3d1662189c5d3837d186a0d0c1478bdb062e2e141fa86af25ca1eeca4087750afe165c53a8b6317ca0f5416c84350216062a19bc0ff07f605d41478bdb05760c4218bcb31044e08945d3890906210a3e07f8635166105d6058828f016200a407f8c1502ea21445d6841d0a6a2f320bac0b1187a18b46108c150052106420b8639155e2eb420e8bcd0e4e42345b182270e7a0f4c16c853913f60d04039852b17ca041c554903e81d71c9c19b40b181fe106420a87dd016203ac0ba8317144e1fd4428922125ca18cc5f886f30eea2fb431c8b5115360e0419f8227173211fc29c89e700e62174594833786a203cc184845b06150c5e0ba80b101d600a429a8317066e242411f852f07ea1abc97294810f761d643ba857f0a7618e41b9818f07aa0e5c54a8bc113c22ed41c48b4a872f107454f8c0913d62f645aa8389867e089c083843505b2062a1b9ca9117262e744ee8b9516922e8419f82270e32041c39f84db05b20f4ca4f4337862e03fc3ed802906422e9218bc0ff0fb60fec20c84170c6e1c94314853b0c6629cc5e28aa713e6306c297908d067e1cf41138bdd16b6136c08382d907a60c5c46d8515086a133a187d04b174108fe5d88c19083a2f420bac0b101d603fc3ee817510a22bfc31c82bb153505d6058817501d603fc3ed8b0b0a6a2f1411f8c0d0c6e0aec553423f81fe1f6c014841d174905d605880eb005200bc00d8023005a05d450e8633047e107429a8a2083772b4420e8ac8831f299420e8a5882eb072c4c380b101d6072c31c82bb12f903c65d0862f152103ae07f87d701d628d2077c0ef0d4e1abc5d3822b062103be11180ff083210543128ba70456089c1888d2517b503ae07f87d706fa072c4da40b181fe) (ReplayFast.packedGroup 6 0x2e6418b8ba4851f345407f87230fbe2ea2078c0f102eb03ac5d640f1861e2ea40788ba50b6201fc29d80ff0a6a0a3c1ea8bb10f9e05d21eac0ff13ba1c8c5d284670036345416f83230efe2c7c9f186d701c22f1c81a430f81e22e9403f80ff0fc205d2078c0f1061e2ea403f84cb01fe03ac5d683d709b619f437186410d4e0f5226dca91158a0ad457989090c810c3e548807f099616c4319852f051e2e745ca871d09b61a3c5b580eb175a0c3c33e82c115890c3e0758bad0e82095c20c84170e461c2c3b78b4905b21d643198b9d0dc61a44316830e8d1f075403f40f181e218e45d440f180fe132c0758bad07ae2e740ba871101d62eb407f824101e2095c1a187cb0e9e2ec44a1894527f6345494592b715e61cbc1158b1f1266455c3488ac50cfa1b8a1ebc07f04ae1cac07f8d1507ab2ec43e5817583aa2daa095c68f179101fe03f83d707aa04ac4cd807f04ae05d43968d150dba333407f43d58a6a0f52347cba9083a3042095c4ef00520f5c392853b0d1e04aa392c3d70e4a14bc399868f09de1b7401480ff134e08fc20e87cb17511cce1eb8175082e10543b48b368d1f1b7407f8cc700fe05d4395868e8e4b13bc03f83d50a851c864ee841d13d51c6e395872f16591c5e1e092ec80ff03fc1eb807f02ea264c4d887170fc226d43918d1506462a22107c20f2c8d024e5ba80928e3310d485b471781fe01fc4c989b10f9e26f2389c2df0de71cbc38546ef8e825862375c7692c091a5e3f280fe8d171f8c07f43d78d1603fa1e9c3d707a62d9a306c419082619e4306468b80fe1a5c4c9868b134519a63348b77170e1f7c5c1469782ea1c8c34b89a287cb0f9410b8b768dbb01fc4c9469780fe264c0ba87e50fa226c4347c68f13791a2e3f189b48c030274895459b8dc21e7a267cb730b022e3a128c59b156501fe3458601069610240ba860106960f444de89c50d1601fc4cd825112e611dc20b846f082a0cac1f493832c6225dc29384cf133d18060ba807f13361cb412886008d1705d403f899b0e5a0944329c3b70c03104c00d8417005a2bb428445f981ea14222f4c5e90f9a1f1c5fd45e9907a2fda2d1c7231a290c5e3e680fe84a3094418b43738e5a34521a3c44d21810c5e0ba83bd02d601fc4cd82d7136203fc3e692a90ed226f2128c1b3039a05d41de816b00fe11dc237899b05ae25dc9548bb70ede1da44c592ed131e26f42d589810b0a0e0c8904153a5122492042c7c70fbe301203fc07f02ea1064017801b082e008c01680ff010a1d0c3b483eb062e09444d083471362054c3ef870b0e4626d21a3c69102ea1da43a18419082e095c353870b13561cac391872f134e26d44c5893b2b925002128c175010a0fac9f1857f00fe13bc915941112ee267c085834713620f54128434782ea021491589772822267c08583eb27c615fc3b4874300fe106420b81530e161c8c128d6bb1369054e0ba8319058610241dd8980810b00a407f807f048213bc23c846f082a26f42d189a302a626c43e389b50a760214297896f0256265c4cf80730c521adc4d589ef2d29054e27785a3134601fc0ba841908260f544da834702a61cac33c860d0c4e07bc4cb89ab06e6089c4a5884b04a201cc0e9896e82a713bc0a943d587aa00a22d1c02901fe1f243e689b513620f56319812a80ff13bc0ba897d00fe0c5c4de83d5136203fc01487c7136a18dc09543d58c6a054e095802880ff25f40ba815304ae18bc31c80ff136a01fc1ea8d1480ff26f423e87c913a201fc4d1415392fa13bc0ba847908de168c35b86310c5604ac0a945a38bf205d423c802308de4f8c01493c513a21aec315812a87ab05d4397872b0de218bc12b802f00360c5c57393fb0d220de41de83bb2a02087c1f08ad315762adc5058ad1067a08ac1ea96551265166e2cd85851481166e2bf8581022a2a5a2b8cb97024115be20c841705be1cca28ac419005e006c20b821f2ae620ba267c58b177d045620b8415022a149a262c34906822e1a058c0b101d62e2a090c0eb024230f2042c01b0046021223fc58317d1116e3c6911a881711ec9eb43e58b6217a21edc039295d028613a80a087ab1c8477c43d187d6409a1acc33b06b10ed63a48c6e875b1d0c37543a3872a3c3a178c3fb05e10b2e3e782ca873b1f0c1e8439b8be24c8a1cbc3c525d90e263018bc286ff128422243738e2620e21a8c4a728490cfe25292d4866f0a94300433580da545218bc3eb22d503ae3be80ea862301a4a7240d79086035a13cc2792add0bceaf78be285e35384a8742cb8d8653c2116c49b0ca505d607589b882a31bcc284412b934e265c20e899a81df0eb45dc40eb816204ac0a88b7701d615c450c40eb816204ac07780ff02a22ddc3ec8b830c662dec014822d01d605d2116c0b101de04ac07f815116ee1f645c1822d0c662dec014853902e908b658e80ff0fb22e0c3198b7b00522764116817582ea2dba116c63316f6104c20b87270a1218e45b580d3151a062e03982f282a302c409582cb025602c4077853516de15cc50c412b81de04ac0e6853503aa05444b9412b81de048423b841708de1054095832b06460fac1f483e5031610146028b6714f216ac394852716822fa41c3966e825703bc1ab8409003600b4095822d07722cec45883b901de218c17885710ada2882178c02d0242)) (q (ReplayFast.packedGroup 6 0x7dc68a85ab06320c3c295808581de02142f3432181fe0044391802f08ee11bc31c83e51a2a0c8c9f185a70a560c8206fc0b108ee00b403f81c9037a058c0ea81cf00221d0401784190826105c011846f082a03ac0908a39180229d41f5833d05be1ca48468b63029a037c295876717ca169c2c1831881bf03ac4fd8a39003600b407b8bcd01ba037a19ecc011472004400d802d01ea218c439432181de179c3f2832086330c64225845121710c661a391f6862f00bc2f383210f9e08fa0e3ca3114321f3c51e40938826006c20b802d0a7217e2042c7d1047d0046008807f01fe024c5b881d50109024e049801102421cac07f86790c1a18d418b812b038e01fc00d80232ba249aa18bc0930022048439586790c6a183407f807f0996071c095c79f29aa0edcaaa40938256024c008807f08ce11bc18b833d09990c5e03f84cb01fe04840e3872d0b360ef4329412b80220d641be8093082604ac39684170a12034c20a802f0a6e14a41ac8317002203fc5b883430c5e0c642289586868701fc008835901fe2dc41a1802308de190448494e7016d0d6603f81cf0686024c095872d0826105c284807f06b234c405b435980fe006c016843106b102162f48c39010a30c21a1c01106860dcc1bec1c701fd0dce03f81cf012604ac396841708261424095801b0046021c12d953900fe00b41acc1c901e90d0e0388317012604ac396802f002201fc209841700461424294853701a621341ac862f01fe075418cc373063230e44fb8be1183e131408384350b8e049c40f928b2512184c3d2851686331c441a187cb0e9e2fa418c89fe86e72e1c5b989d9020e0d244fc869486b3004403f833d83aa2dc407f43178022304418b80fe86332534083909b024d0c5e60c87cb0f922dec3478bec861f0c3c602847f14f10c3e1878a610b022972187c5850b162f5215bcc1917b2162c532428f8a961bf2107c41d176904ae0088120812700bc008823f025601fc04985e701fe1f240ea80ee81271f2c07f40118022024c0fd41f79f9a3f3a008c011012607da0bac175089a112c8614175a17611448fc40f197ce1912049c0f100221d0c23c84670826105c3b482b7041e05d439694830f32024c284417581fe05d40788011005e0c843f0812a841f05d41fd80110cd203fa0bac7430ed20adc0788011005e083c0ba8b2d163a1074591830f051e03fa187c72d0e861da415b8413082e11d42d042b78832105c389428f966a1f7c594420f81e2004403f847908ce11bc614812b170e0dcc1f5831901fe1b4c0ea8409099a0eec344906482eb1da40788011005e05d41b983210bce03fc3ef80ef281e074c2a14175867a1c5437c832306321da407880110e8600bc03f847908ce11bc07f82b708120eec0ea86890a2a133483283e10da62b62078c0110e8601fc078876902ea15bc18c8323041e0a3c59a833d061e2e0c20481cf077a0de44f98a8714610c3e078801107f605d4191876901fe0dbc2df8668851f083c14787e101fd0a3e147802f0022083c07881750e861da42b7872b163a1c5419e80ff056f0c8c3b48413082e19a41b7922b0b2e15fc5288b7302161d3c3848943129a2dbc944909b0a2e142429b844d01a6049c4ec428f81e205d4008807f03aa0a3c07f420f81e205d4008807f185203fc1078b8703aa0a3a107c72b0832104c16382c51556083c56e428f8dae1b4c233846f099a419434085fd0cf609cc82041fb8d1e02c20fbcb1901fd03c6058801100fe03fc0ea8b1880231d0c03f825701e20fac0e780ff01d607dc0ba89fb186a004459e834b03ea15bc2048b630eb207540de81c906f2300453a8a39020a16d4118401180fe073c075825702ea27ec20c84170e2a50044a292b7002242343988bcd15be0de41ac401185ce01fc00880eb15c20e6466092dd155d07de07880eb00fe073c008802f08f2119c0fb868d15c227ec61a8c150d2a10744a28bcd256e07e459e81fb241a072451c41f980fe00440758ae107d60d2c39a840907c20bf46d641f780fe03c40e7801104ae00bc68a83730e1a1cbc095882b03f207dc20e87210e362b44a00834901c20e0c4dd41f796462ef456481fb07062bf2078c257005e01fc07884cb01624fec68a837302ea48ac386818f0256179c1a181f7177a2bdc15b8ac90cfa1b8c34886a7178208ac5d541f7805e07dc03f841d0e3641ac0e8872083ef1cbc147841d16460e3c1c881f715910a3e38d838f07222b440fbc39703ed07e65a5841d16a907de510841d145503c612b80f102ea02c2078c1f7005e095c5bd841d01e22dba0fbc257005e03fc1be8d1506e61cac0fb841d17721f8c5e441758e563452078c373016100be0ba8257005e03c40fc828f0b4602c2147c0f1005e2dac5cc868b175107e65b58b9917621f4407f4175805e2dac0788b990d2e2e92017c0f1173201fc233802f0036008c237802d02ea07e41f581cf01fe0c3c2668ba5051e0b8418c8b4908121b5c0de81c92cb640dc52a814d0e950c3e12b8d150e5a1c8c2a341f982ea03c45cc8419005e105c5d8830f04ae03fc3e48ba90e8218e41ab86330e4618b4385876f03f20edc9768c2a83f32d245ce8a91005e006c58f821d03f20c5c1dd950107c22b1218bcba1176201fc017801b004600b40e493410e962bcc23e83850d3646fa187cbb101e2) (q (ReplayFast.packedGroup 6 0x2302185c48d28e226ca176c185141d0bae14989b3101e20b4429815b05c3002c1334159a53a056216fcac31196284a006c277001a564216ec2e9197d0b6e493956c85b35ab44184251806e015420788c10242230412888a50e7a531a16bc7452975036601b88c3118223143fd88070846108403c81f101b10ade2c1941c84a300dc02a848d089e103c46188c1118a2034452880722de4e7ca63941d00f208ac1ef810b049a206443d883b122e18542e58879288215440c6423f87d64f8a11ec5c7121e530211bc3ff2b9d08964ab95c316d9085e4d28956841f1b5c67c41fb848e49d20fcc039091a113ca2e845d12ae2db475688c1118a1c7427a85c7114a201c2f2941d07b6242c08383452c01054e246844f28ba255c5b68ead1182231438e85c7044e229440385e5243a55a41ed8901020e054a0fbc295049609cc42a41c78bfa54720ddc1770f5903f62ae913f0a9245140e3913501fa450c0c1c6cd037503f60c9847114ce071c89a856108d23ff480081f7015a02ac00980fd24d6060a0fbc55d227e071c89a8495081e45142a481f722821e14369879683ef15842ae82a706de064c0e391350abe11ec23484711ffa40042f686db106203f496286850c36029c38580650e5e1e4c1428221292d071e2ae8549227e45142da8193231a0a344ed94772286527430787a50d9a142c49440fd8aba44fc8a2855f1ffa40042b085ed0a9211ec23480fd0d0a1b0c36d81bb228503f68a2855f1ffa40042b085ed0aba44fc2a4847b08d203f4962868922861b0c0ddc495081e062e32a829502574c5c61740fda28a157c7fe90010ac217b42ae847b08d2064c07e8179075e1eb40b0812b002e060e9b3912a81fb45142b0847103264b44954818302ee031c3d680fd0d7e52da0c1c55f1ffa40042b085ed0aba11ec234812b159e44aa095c0af210243bc01a844d0dd24bfc3be878911461a3488f880b0506492c888412185b60b743f640ff8e6a0d3418540ef8c8a1aa432040eb8c921b242f540df8f5a48142b08e1681a333246338385197d00c60088237047a00c2058c011177659e41b74093889e4922042c4ef285101fe0c18bae805f0efc8154029813e046200dc27f050246e2008c02900360044058402d891a582c9de843a804700e44c4401181d600b400d8011186a008c00d846708de133406f40238036008c39383570e8200b403f847708de095c55f81210ae21dd406880df27c207240fc83ce80231d24008402d804614d40084023803603ac5e6807f03f607244908a388037004400d80230c6618e4016802f0e46071c2cd94d502560ef41db809307c206ea011c02d08ce11bc948401b8e46071c95280ef038e11e400d802308de105407f808507ca14ec29a852f005e0c5c314863705da1adc04381ef03ee062c54689d917062dcc5bf80730d265a520c5c73b0f9e0f4c5ad89f317ba306c55382d9031507de5c78b6717d227fc5598c2507a60b6439f818b80e60d040838227108e504a042c0ff03ee03bc0e3802d00fe006c01184cb0c7218cc01780850a7214ac431808701a6083c5c78c1913fe2acc0c58acb0e2e0bf41f08ae4841f11dc23785a50e76083c5a88b7717aa279c54d82d907ba01cc1a08107024e207c9498225044e2bfc4848bf0841f10543e88a8d13b22dcc2678073217218b421a8b7e810b021401741f78f3e071e01685c3005a11bc9f040ef85c21dbc07741af933229320c7c55124890456556896b06cd03be3a08723157d020e3918794805b0cf400887230e8200bc03f841503ee2afc3b782df01de16fc29d8535037e14bc18c802d0c66063c11f82b70b16083a016c02d082a00bc190801b002214d407b85bf063201fc0ea81bf08ee059c8fe847908de0c5c0e386290c6e1adc0418c3113e62a9c5e287a5042d020e20a86370c5214bc3ab853523fa020c18581af0bfa04540ba89ff15662f44362821780e622d2041c083022a27fc5598be9171e30945e88b4106820baa08ac7a50f9e45dc528814d168903be23b802d00221c8c3a081f7157e1dbc20a802f05be0c840b391fd00fe11e4209801b08de0ce418c811507ca085c0e781bd061e14ac07b89c504a2020c2da8b5101de301453086290f4a053484c86b72359094603f8ac705ae161451e4115805e105418c91fd0642004403f86390c6618b408a81bd061e14ac0c7823f0b0a03ba08ac11503b614cc187411580fe06dc08a825113ce2f545a88bf11536301403983450e7e041c81f82d907ba089c5544251882a16dc12884cf0fa227fc5f48c2500e61c6219cc011005e01fc23b846f208a16ac29581bd07ca18cc04242df8022006c0118145010e18e431b82df01fe004403f853503aa0c5a16fc0110036008c0a280870c7211e423786310d6e01fc391874103ee2afc3b7875908ce0c8431b825b01fe0f940de9539067225fc34482b18f220a120fbc011005e01fc20a81f7064202bc42f814504ae0c9419182df08f2006c011846f010e18c435b82b12c9a273c5858a1115d2592c06d9034867b004406f8723005e01fc23c846f082a3454191832504ae07dc8b580af0a6218c459243218022037c391802f00fe006c01184150392070c0e580ff064218dc319808707ca07dc68a432181fe01fc0e581b10386072400880df0e4600bc23b801b004611bc20a8321010e) (ReplayFast.packedGroup 6 0x245488288db05da2492376c24306c512ee25d80488bd35ad466f8c97048218e433e82d319c21f5c6714597a1c602bc27a95bf21ed133e04e90de89031014267422588961234a2e88c1101a22948b7943b052e089210dc44f04350df6a209558843719542f4411f8c921b3c246843321ae4f44561829f102a2034a79886111820b3ca2487d12265012608f8049043644c4367925120fa1234207837d267e0a3c896437d9c36435a10dc481023e01241be848d081e086c367925105c60234b1390851f822b3c95f828f210612c499785490df9086e10d824b006e11dc22e437d8b2e0df4374d627210d120608f80490dd2047c024848100e21a0470d821a89031bb4870848120e51bb602d86ed15860d0c406844f11823e7484446ed91f2086a374cc6b06fa438208fd10d0092445c36786e921a6589c83c844f00aa3ab4045860f1186231447088070dda19949ae8acf0bf6439c277803500ee117408f82410c82446429a90290b723e0c79184d701b61c7c485887f27111bb68868049222e1ba4869911504ee4434b139079089e58b488c46e980b60d0c22790792602159c88a4583a54e5072267d371069d024e36b95408093012404990d7221a3fbc7f8869920fa092c01b84cf08b909e62c192b8812709e4171868101261bb437c865b0db62b3c24385fb2c9e140427d842d002a006428a84cb21ba401c37446f9a10a092c01b88d88ddb44547f490d32226196c36d8acf090e17ecb27808d096614049d184cb0b07006428a40938126160a340d3012c4e437a049c6810cb61b6c2a585b304a2238c92f8807118e024c26294e28dd34bac1014681a10a113cb1f80928b07445432d93010db6152c2d9907904a2113ca0c4279891a103c374858304fe165c37682792c4e162c871427984fe41cc340819f20ea193c0f2827920ee1544917955f243109e6327819f095e09fc2ae82792112498448c92648ddb4374b1390828b071a4486996270b0641e2374c6d5091a103c92e94e28dbb060490240498092159c33dc48d0cf61aa636b89c88d37169c2a28753075919ee8999301229d162e2dc9449118631dc2c584f885bb11a42ac85ff1611094624385fb2c9e4c44214404984a219ec17184b7012202dc83e908520f23f04243865b0bf61b6cb278429085a13ec2808019009241d428a870b0f22422483d830d0dae0b7234bd2b9159d094633d84b7012202dc47c82510d1f1b5c88c4251889e1a440458251222a1b6c66f468ba5721dda33dd6450cf51a0683c827f2c6642242e98c768cf731ac83c4679936622545264669956220522b3c27700b6193c24686d5248a5aac4d98567113519863d986bc8ca7152c2d98b6129c5063640688a503190f7e30d86610ba10c3e36a8f8e84570c3c853418da73e45bca1d948907be08ac085818d0dda20ea0fdc03914c626cca6284231022203438e8807115223040fd9456821300e402a848d081e492c12581e504e6201440188070fe228a43fd88a5024223142ec94c5283a582c853873f02121594b0788d48c2709fc13e91228c1b4b4407c45f986b21e620d4d33d04ba06a22f5d4ef2115177634885dc842f123425f88c1114a507475688c5100e230c3fd803928ea1174083824f042d17a6aa590a686b312bc1ac45e78ab60e622eec5970b07160c9f341ed80723ab422e824b03d911fe367847e8baf0ad478145cba6020a2450b45a1a4ca42222c1c6d5047b103c24688c3245a193c4488845149a09dc3c585691182229446187fb10a6531ca62823c86b3156c331839884df4e0c19942278b06437a10dd14d0b42421a0f6c039089e123422e82270449078e429808d091a103c1ac90751fbe43a4021805d04b62f5c14196c326420bd417f821b03da195414a936f03c64eec13790e506be2f7a1acc48d081e0d6452982fd17ae168c83b435986b241ea2d1c6552775168698091308adf15bc4d9459b8072054c22e4597806e49622cac48d089600fc4ab44db89b6599a2c5c5d31c1d160e561880d11823e748a74581870a438a2b8c55126a104be290812e8adf09cc1498c75101d0a46429889104fe07943278845149a564c916941f2776175c2ee8781052215344424537895e516c51945318cb221e228bc0172765132e25783d50995145630d8fc289b74efca5144cf8dae44ca1d3c3a702c5132e257945924ae0e62262c6d721111206367925088ff1b5c8fa43a184fa0ba43c483a088fb1b5c87144798846108438e84f1266111de36b915088eb1b3c843446fa732421a233cb59142d10c632d84af01924ec435d87af0f66186c2f6870b0ea603c220cc80d11823e7202fc0452556140cb19813f211e53dc232846b1ec6017c03086350c5603eca2c91852d05004600888e8882f00444b4441580224e6a087c011021d08d60088234822f004408b42038022080a209c011249d0f96008859487bb0044aba43d78022277a1eac0110ed50f4e0089368860f00441834399802212021cbd2b90f621dea094c27f02510e16abd881b1f390df613f848d081e4e6437e87f724c2232448c94490ace39a21b9c28329790d6602e8832869b53b4a7e43478b7200b21a1c6cf27c90cf6149815c867356e48d142df89260b7a170ca43098105761b08557030a4d1c407882d10a60b840ae432184ea0c5e46188c110a62034979430f8ffa)))) (q (q (ReplayFast.packedGroup 6 0x183c01a845d048218fa113c2e32342012c98f860326ca10b4807963309de4ae423490f302b6451c580816b02de05cc882912306d6484a000c049091a0004839804304b6051404382270daa090c86b945d1186224487182df8f0a2932121c25b0c062d6487182710b15089e02490730086051412d8087009e047c12190df21ae17f436d844b0c7e438c30783468003047c02491a1096e103c0008665044e012c30193652c4e10b427d85011f823ef4234870b0daa056c84182af8c9e0df20adc5bf0f5e4b0a000c11f0966012425b82e30486089c32d86db28b2020483e84c5086612dc0248439023e1b6c32d848d097e230c46488c1105a1fec43088a525fe41d409d800102b610ec83d860f04ea1aec14682cf07fe4222121d31f0d02421211ec5032011089e04e8fef1fe2020483e402d80720154227804903de123420788c3118a1fec2088437100e5314211802d00f213cc278904a83c7158498a415b85fa05f4a2980f9005613bc20f951c8003011c000800512ae2db42e984ef0c1641dc0ad907b02fa4d4a08fc11f03c64534113856721c1089e8a686d5009207bc25b809d22621ba411e93e6823f078c1218049091a12dc207843305be113c22582270daa192418782af21ae096c5618145023e0df440785172d7244b49dd93f521f90c3e024824305be113c113830f04b6180c25b833915860a7c40a892d2b2e09ea19cc0490c06096c0a28b8916b209c42c0430f8ace41ca16fc24305be468c460880d1186224436a848d081e2b0c19c95d921a243540bc82ad061e0a54526856b1b7d0b7e86f805b0686437a121c04905be090c22792a304ee0e14844424385be1b5425b809d081e468c46188c11122214c12183392bb243f488d8277280a4de41af88832259090e02492a305be468c46088a5091a103c02486d50486507428586030096132c258819f08f1132e20782df0daa1924265837d2009132e16f86d5081e123402482431d5a183c301804b26ca10b4234846b2bba468c46188910c921b5419c95d906fa401c88191212572064c135c17906d60592121d1a31186214c44886490672576483b907b032605e4b528277052a1524121826a85bf012416f92a321090b7e367848d089e022c46188c9118224b4452941d0a160b7c258819f099511e62df86c708590b7e2079379228d078e16f81e321c212344d9880d1182024c8a842df83c611e416f4597a6fe203a16fc48d08660b7c22593d121ae494c2cac80d1182024c89942df9002123420790d71426230c46086550ff64de49dd92ff05be437223cd31f0091086ea698217802e523a0f1c21b0092078c227931f226211dc10b443780721fec20894c508f2159443c421b83c6086c21b450d8cbe179a265c655052a4cb435085490f4216ba25dc65d2bb910de024866503de10dc367859a886f012498f844f091a44b4258819f0b7e524c46188c1114a507428585a70a924cb210dc21b03c508de32a958c83c701249518437009217f48439083009210cc25b84392926232443088c30ff61b3c33282e321124c7c83e92ff046e078a21cd31f055d10de21b92a3009110de96c90868823153c2984401a1ae4cfc89640bd817a10421b1c19328550bb61fb895482af055c9cf40158bf6121c2168019002a2b3c280865b0a2a132cb2742dfa19e2f2c86842b7901a229415b939e84a31f1c672424386be0592116c73f087d089609a877682a716cc2a58250824f16e4866410da3f61aea084c9a9018a019408c4049809204240868665024e41e40a9868f03d9054e0939079007201543328fe31fce112c246840f0d9e284c756845d16da255c460861102a61c7445285e50872241c286822d116d049e09391170486434c02d86db00e219947f1844b091a051488c86d70b72024c1128cdf1abe5a447c2802d118200f409181d5101a207c7ac916f08022822121cfe91fca1a62093c44b091a0b7c50990d3118602bc3fd92ff2b7e439a086c109009212dc04e90d3089627a488a41098092043436b8127089604248444127821a1b5c25d804908964fa48a786d70d86112c9f482e3007e049c8a8865b0896051480f824308424bfc27790f70082550c88482ed229612bc2df931d0a7e151c3d985210eae5aba121c44b2d464fc48a5412788964fa4171803f22a2049c46187fb0b2e1082093d60b0b620514af6869921c5043625d8049007e112c9f4848d03da51742ca8b6d1182176440688a50bd2421c84286db09ea41d409d812704e60432093c4b7012245bca1d80b7052e18546258619122904362f480490976112c9f481ed007e1234a2e8b6d09ea41d409d84f1210a421c36d865b1f763efc46088a5119223ac43088c3108213bc2ca85e10bb2174c2079073096642242dc86f920f605f407c82e703ca07f412482431db60eac1e0868508d24c5483b93bb0cb2412c481843b086e2084086812706c6354a37cd46b051a54643d093b08bd309cc024945d118220344d986f90092112c25d93e903da51744648861091a112c01f8b6d0b2a17842ec88c3081e1c2405785e90b2d1c265b684ef21c23f547ec86db09ea13c40a28d5f219e048caa1881f21a224d432c93ba8df30124a2e88c1114a203446187fb091a112c01f8b6d09de16542ec84bb27d212dc26792ff22de4e7ca1d948921e60a5c30a810b2a86) (q (ReplayFast.packedGroup 6 0x2fac09d912b089a00e409880c70c16568c27784fd0e1610840f18899098a436a098c001227e03f405f813b038e447c880817106c209d48a295ff111a0e7a078c001227e03f47fe9001017e04dc04090db052603c488081c7223e09d40ae40f1800202fc7fe900101fa04dc02380c72a8605dc09e86db04b65b4ca2785352a8902fe0009111017e420401b8ffd20021b6c07e865b26ba44ac226924b100a200c44487fb084213bc078913f095e53fc86d82c9026212bc09d817d033e16fc07c81db05ee1202164d11f04fa053e88f8bcb220245140b8848c81e300048959111210200dc226924b100a1fec21084ef1006202443088e101e2447c000908122561134888924b1006229424a94bf0c1e50742858ffd200204ec0be80f905ee042486d84c509fd042625986bb054a04249b840f1914a1254a5f860f049609f4000914507fe57fc1648171051a440435d84c50966436a05fc0fd017e00047fe90010866030609f80c700821b6c0c6860b02ee141427e80c126b21384a19870b06de513c30d8be7106211c4a7740c1818e04fc020817701ea182c27e933726be0c7c18d80f10a4e24bc2f685450ac206fc90240bf80023ff480081a921b6016c09b91010aa24444980912b007e3ffc020840f03ca09cc4d9856f0526203c32b88e11082214c3f882670172030405f8361029e447c0be80f701ea451427782e70af607f43c182490dd914c61ac85ed2589035e01b80d689ff00048958499000244448409101006e092c226929e89e711c483486bc89970a0c17a802b2041119e0c981ba88b3031c0bb933686cb068449e4363890e593c54e83d509fd035e125895d06ca035c408430d80ba096c0218337276909e635993710eae18ea0c6c4130b7e065c21d4157885a09e421440fd81fa055c0c640d781ae01d20c6c0910db6196c0008ffd21de420405b818d220248cc89f84af056e005489542b7889a11620c6c001210243bc7fe90010db6196c0a4818d2256121c2fd964f082644fc98f8acf222210b428080170032145495c87910eda1dbc8a2911f061a05a40b385b505d206d465e418d806a126436d865b0d22000427a84f3089a444497f84590bfa22642328685031a0adc3be86e682af03f436d865b000240047fe90ef06c644044678551017648cc0ab913f030205142df843b099615642ad85ed0d121a14233879925521bd43bb44cb895e0e6449e86d917ce4ac221dc4af0db611a463c893d0b4e1b643d7851917ce17b431f86450c424f721b1c00101fa0d8c87786db0cb600048889301225600f427a8ffd2002016c24c840f12ba0a4c2b7827303ca203c23087f111c2214c3fd80b904ce47641af85d3032a11a42ae8685227e1df42ba85b5228906560b481670fe606c40ca8be72d690d8e0008ffd0db617f412d80870c8a40ac0a2859881fb0d8c07e843b0db6196c00090db20023ff487791112102023425984f32256121cb27932f07aa2b3c00a870725710d8e00090db20023ff434c40fd88760d8c265808f0cb6000486d9111210212cc07e932f225613ce22689c089970004877436380020d8c86d443b8db6000486d90ef0996420421d9101119e13cc2a8803509ea1134a1792ff223e227c1b9925f259910ee00090ef087613ce98f912a887700d402a8337096600047fe90010bfa1b6c32d844d25fe226445180fd114a202c03c824109e644fc24a843b0c1e18f441891850eae1ee43f9833289e7064c19b84b3234216fc0ad9431127a1b642858519087a183c26144cb80023ff48008080898b203499a939f08e21b720acc361030a056225ec66912b912361b0839e82a31c0c0a8447d852609cca8244798f661da43d4859f08ce1bac954854088cf0f143cd43e587ca02c222ec979254226b222cd335279d113eb2186ba8873023c3028398886f11641469332883f007c0b04411889a0d7601c889308450d1e13a90d4847b04ec11e434385064b1211ac235069d0bd617e817d28a5084628189ed05ea263410885168673096c0a282270a2e50ca187c60308cd0c2e09f823c85ff180c12d8b2f0b950bd6281813f01f1090e3049266844f096c02181451712513c030840705ea0d72043c25b0db65b4c8d085fd1bce010c1418bd706e62d64990850705fe1e44043870b0a6614e427641fb8f621b020fcc5550a6107b666281cb1bc9047e3d786fe811733240e58f4480931ebc98e402d8b664eaa000c08b000200b42b3844f009207bc0fd848d0b2a26ca016c0010ace022c000848d005a047c02485fd0db607b412d863f0c1e07e436b913308961d420fcc1ed0616112c33d41ed809212dc2198439098a0c2a045c0010ace012498f848d005b1aa48a74001805a00042ee811e805b000408f80490d2200b486f931f21ae11f40f6402d8002113c08f8049096e089c121802d0dae022a016c11f00921b6c2fe84b305c6015422791a103de1234207802d214e12f489985b100720c3c40288a703f10c3e80c901d086d00b608f844f0d22123446088a5297e1cf489990190059090e267912e83f352fca0e80790c1e142c12088310c7a452c3a9819f075a169a045c11f0966012419b82e303de022c0fc8ead119244bc7f8860f10c2196c36d86bb230a0a3409a824321d60c3c88d81c795c6071a187c275059e0ffc8994243a25e1b6c02485fd1d5a) (ReplayFast.packedGroup 6 0xf483a4717a7be1b9a389cbb30f861f54753470d8b6a47a2384ca1b22111c1e0c9816289a316cc8a542b98572134237fcc8109a20ad41618cb085730ae464582b519611be66848d0d0f7e342a379cfa71f4a1f147b346ed99a233e43e78cfe8dd31f7c3e68d108dcf4d549ce833285730b0c15c8c7c8dcb33ec57e8cbc8313062467e46dda32a099c8f4438f99aa33241c08d0a83db0e3c0f646c795be1382360cc5918a10b166fa8dab058a3822354cd911b620b1c6d4468f8f7e3e9a340cdb71b661f246d745318a6219be33787e10f9e344233dc45f223d19be68487cb1a1919a66858d090fae33521b0c08f06c110de21b91268cb310c43ba836d1292427a32bc9490b8a1af21c7cce30702333a0fcc38f03f10e1e79b8f1d070e3dca045c08b1ece0dec79546199b62500c6db42e58326484c0b0855f0eda0b943798216872b38046ff87bf1bf90e361ca8f411e220e3479242e1a23e4484169848f05c118463ef87e51eed0afe15f8dfb1b3e0aec6e542bf8c220afc15e8d988c23364c1638dbc8c132b7ca94927e8c0b58343028fa90fc23daa302c7db0fb21f4c7b445f38fca1f347bd45e98f821f647b6456d8ada17a41c98f8d058e3a522f4cd571cce057c7aa456d9e4a3c8c2b68f20872b382c6f283871ba90e2e1c583951e69179e7768eeb0fae3b3a2f2cbb32d823a621fbc3f701611786b6e85ddadd65b7c71c45d98ab657522e5c50501f1167e7d594791f521f147b4459b8e8e55aa2c0c0c72632059a1c7c38f070652321c7ccb7071e330a2bbcf1f1d020aec77f456b8ad65a647a4456b8ad60e4c1c38f348ad73c4c1c08f1a8acf337c3e78ce48a63335466b87c719b514561f9945917be0db421844ff8d0a1a1c236801089c3252415486bc8903120488f44c59972321c1c08393196d12062409120891b04c488f43f387ee0fcc35e4481a24e1b5c2db960c88bf05cc877443ba05a49ec7d187cb1ecd10e671187c71c4d10de0b990f6874710dc76283a31e3e0e0c79c42cba9c219bc93c82cb0fa63de221bc3fb299a3b121e7c3cf079a0d2c956443195be54a459f441383421ecc2d440c181823a22112c3f727c5005600a80bf226a276c97d41f99922324c1bd8c9481b3368c3ee8d9a81833a6c3e28e9c802b030400a9079002a02fc88781f921a6089420985b30072114453180d92966531497f90f9023613bc87389830c15104eb2f910c844b02fc8879297222507e600a80bf2b8d062667c87d319f5061e24384390ac24bc20c2c50b0b1900560c289db0029061600a84ab0cca0b8c32d818903f21b6cb2f861f030a46140c3861f1fb6208c2e98897269a3b2431d41f980a2597c8d786db051a0614a3984511022201cb334189818200542559073092646bc30f828d10621e8494b88972106013c93985b30a9651cc28588f2830f4a5c86e4185a1ae061494b912c830b014424984ab0cb616cc2a591bb0c3e0a3441880990f42204c477858d0a1649ca0abc5f32311054e0b995fe81fb05c43fe40c38b7242fa00ac015018202fc07e913702a644a451780bf20fe1144125913d0dae136ca51804f1192218406180a282a71b6c0c240fd818202fc83f824b006e3fdc7f9848f0b6603f4894840d08a2208ca4c85e10bb2230c46288410ff6201ca62966700f613c4003805304e607f40fc88bb21364fb207ec0bf1ff212cc046866505c6196c24386db2c9e17ec1ea815681870a34a854015818202fc86c907f049600dc00a912908a2117c36b913c802b030c87f86db0cca0b8c32d801502a644da061c0c301fa44a20a9d487101e23840a940fd8cb61b6cb27848709263fe433282e3082644dc0a988df270a03f20c2c66505c600520a4c5bf044903660c285b32785030e02884931fee3fcc0a480c3226e11442068bcb227a43b42dc80d92931030e228840d006e01442d990a72786230c46280d9030e06243fd8807298a108ca2b84f1049a09140f880c281834e442189391017e030433282e31ff21a62218c0bf22690e863c48e2485d7447c8b2897523de46ac14982ea81834e44060426789ea1b92097c171092616dc3fe946e818302fc89a80bf2602199417186db1ff24364894910f09260514060913d0b72024c36b88c311922304470885310c220340c690ff0aee43b40be8267226e16fc09780c917e63884218828d28c606040a6843b03b63d141d2853084cf0a4ca93418d82f209cc0f2829306c6518c133824103020d7c28b81608183443c2498ff90cca0b8c88e818d018243fc2a88171227a16e43c48b610125063688e8ff90cca0b8c36d90ed02e60e8489b818d0b7e05fc89e85b90dae38821d0d0ed035244f21cfc5b30a962d94a71436384e6540a1b0c17f1fd625c217bc36105d504b602382fd02fa04b4a2842eb84ea05c41cf883f110d04be0cd812e85930a0caa941e38f9638da0c8c19117cd06a60b983ff0f122a8444683a0829f2e24426937681fb17ec2438acf085a005c00c851501e31cb495c876f17bd02fe05f80f1179603f205fc0fd017e17f40a7815d8276132a0a7c0bf000203c488080fd23421b6c2578ffd2002196c88f817106c209d40ae90db011a06a41b19081225611340f18887029d078e91a9261114a10dc41f415d84ea0baa098c171220103c605f91a10db60004078908101fa011c7fe90010cb6))) (q (ReplayFast.packedGroup 6 0x88429280cd0336169c0e9811881bf005436d80df04b60564b6940df8022065411f80bf0e521b6c89480b7227a043c06f89d10d7218c466f825119c1037e39480150db605642fe80bf002206540da882b029e19943b5865b0e4e11c4970816706360fa407680df043605a20b3ca991a3620ac59d81350812085c18f81670a4e150439680ed211614221bac3750c1102a625980a888bb11c4afb42dd8ab60b7206fc17701bd113e258876687cb005c27543dd8fb217ca108c7db0bd104fe09f8210868717f41a1415b8ab6056a187c25b061d02061ee808087a3198c2ec43c386960f4219ec5f509750cc624d943886231bbc3bb42f78b7e0c4216bc40d24d900ee0ea803a858f1b3494042138e925b620acc011002a1b6c2fe8195036a02fc39491291056196c1ab934109e6084c0a296b50a2e07240ac4213816e043c66f8c83057a32a20dac65b05061e4497091690e4d065600880150bfa1b6c33280bf0e521dac32d8373297a1a1423284690e4e143ca2c8adf167629ec68d9497042e059c0ca80432769065605b911d227a1cc4b314167839a05660b380ec829f0cc40ac4011802204ce98f801481db13a40da408784b6010c099944e802300542fe86db0022096c32280150bfa196c36d8665017e1ca43b58011010e03b4375868508d2096c9e380430eae05140a787b3289d053e56f84e904b60652076c0150cca02fc394876b0022021c12d85fd01da1c8c3b0814f04261a0c2fc421381da005433280bf0e521dac00880870e461e643b7876d0bfa1b6c12d93c709d206560a28517032a06d688e9137067a43620a7c25b00860074013814f043903b600a85fd0db6196c34284652762138414680150bfa196c36d868508ca004405f8729002a19943b580870db6096c8d0865b0ea6051428b8515227a447417b90fe80230f0c00880bf0e52005405b84af036a44f410987af0db60b1c33492a90cca1dac32d94590f66088427482d70d0603b429083e50a790b5e64a8c9f0fc23282109c6db106218c429841b5802212bc1e18015016e02fc39486db03de196c10987b30f5e0b1c56f913d0cd203b43cc92d1154a1a0c1f281b50dc90b1e3d786db0cb612bca2c80152342199405f87290ed61bac56f82a90ea657d2154d02b098a4472109c0b7017e1ca436d82130a6244f2109c011095e1b6c9d8865b12920f0c00a80b70bfa13842e282130d0a1c8c22e85f8842712bc2348c790a5e16ba0dac7250e3251ea0acc32d05520b5a008c1b5017e1ca41e1911d002202dc36d913d0a621ee43b492d102b107b61ff8101190106d605f8729002202dc36d86692279004600a85fd0cb61b6c05f8729016e0f0c163801104a618c422784650d0a082c375911d0d721afc0acd66101d3043c8944011802a02fc39480b707860b1c8d085fd0db619943b5865b0ea6004434180e882030af465340e98dd61e6489e876d0ede03b41cc848b223a44f43a080b7020203a489e80b7035a1dd40878158835b159c667410f8efe44d2080d02b042e51ec018816702d206d4b1d87e50f9a336a018cfeb02fe5842008c015017e1ca405b83c3058e19943b5913d223a196c36d87570bfa1a142328621098a40ac23687530e824684332813b00620044074c1770b0100c632d868508ca0cac19483f300de075c07484fe80231d5c31084c5205604ec104821303de13841b787030e56043c0ef81d70a6a05ac074863f03da0044018806f02021e246828cf1244633aa087c10f03591886363860906561962163c0150bfa1b6c39480bf297a4b8437588310c6213a464a8c9f058e31ea1e1c6db002a0a0c8d085fd0cca02fc394876b25c21c7c32d94590a0e02dc1e185190b5e195c3108253044216fc09a819b03bd188632d86db0bfa0a0c97085070a3216bc31e862105521bfa32bc65b0db600542fe828325c2195c1298631089d195e32d86db002a17f414192e10a0e468433280bf0e521dac38f83c30a3216bc05b84e10c7e1acc37f43c38db6005414191a10bfa199405f87290ed64b8438f8373016e0f0c89e85310f724f8cb098657019e50ca32bc0b70cae150c360465782d644d4115d12920fe114411543c38db600541b985fd05064b8416c863107850b6636d865b05b10f0e36d80150bfa0a0c970865b06e608641e18781044a195a3c0c1d70a7607723bac77522391dfe228907e82b3458c8d491cf2162478402881588eeb05c487f40e9842e03a481546f58dea1c043cc474f81461acc3a745d79cfa175c744476b85c6415a3b3c19f24011d860218b5925291d6e2dc91348ea3033408c438182fe44747f58de51c160e046fa474f8b7e4b0a3a5c51d023108ae89b913521b208ac87f433d867a43fa1c3d6e507fe0e1c7b987b90f863dd2399c73f042e1cca39fc21728a5150e876816f21fd13a613a911c870f0ffc1c344e58e861dcc38584e909ca150a275c4eb0e551cce0b08fea8e6344dc2db91348903120447a86110c091cae08b85268e531b6c32d80150bfa12ac30f89db089e094c9a647278a1e1382392ccd119f61f8467c472180c64a52347cfa30d1e3e9238fc65b28b21a1c3c990708b5f0fcc3d985ae8cd319a438f87db0fc2343a38fccd70fa6336233fc5590cfd1c6e1a982c88dcb1b9467c8d090fc63352372c6e50e331f943ef8cd68c231f64308403d8072) (q (ReplayFast.packedGroup 6 0x6d40878001029106d60bc82388337146c22041958e820ec43c083ef16660cca0c4c17902c9059e8959143220244fc86d90810caa1034717403d807a2db20a7c14f039a07040ea8165091a05666348c670f8e31b20a7c0df037a07240b2848d206610e43ef87cd1c75045e17e961328a603e4afc837709ce0cb430340ed8b6a482a04fce3303c637ea045c53519f100be98f801106e600bc04f80ed02660ab408b808b0293450c066c6cd0199022e36b808a822f0ab40ea811722861b3414a87891e15045e2dc86d70f123e9204fc011055a17f405f8117016e027c080d14522a20404066c2951961027e05b809f0dae1b348a1409faba60ab46818d0b1962343460e87bf0f86342467c853519d2107466f408b8f12342a017c3730022052400885fd297a0ab405f8373022e00bc05b868501160044b4f85fd017e0dcca5e8669019a027c10580f2819b1d0423d85350a5e03343a9801f267505260a480ed81da44f20a4c133055a0ffc0a491430d9a0a54782414987fe1b5c3c48f728267447c000911c805f11aca5e8011055a17f405f8373066a0e6c08b80b7005e022e89380f30416022c8a281018d9e4542079cc8102660f64080402f816e0ab401792e701e619a4b408631098a110488f96e50a5e083a079c149223e07b41c7402f816e19a43a087570dce053c29c853503c2027c079802e829f02dc33487530e8211a47af814f0e16146ca65414f816e06b4334846b08d21dec1b68959006204ec0ef852f088218c40a7911f05d610741ff8cd2829f0ab40a4cc810dae04ce66a82bb1961045e021825b282e5b4a076c0012289022e0458d0a813f027c37640cd8a5e110a05fc4652b79027e1ee8386811733541c98cbe802b070c0e58540802303b432d87290cca02fc3b5802900221b6c00a91a1019a1a0c25994590116105c954809f066e0522084c75b227903b600880290cb61b6c04f801509661ca433280bf0ed651642fe868508d2067c19b84b3234216fc0ad80810db21c2c261833304420beca4b874e819b004401480150e52199405f876b0116196c36d809f096651642fe94bd0a0e067c25985bf02b61b6496882210431027e25982a70cc1022e00a834308d217f48d087290cca02fc3b586db05060044259871f0052020628c844e80531b6c32d8011096600a4287801523421ca404694590bfa0204204831f06a60d2c1aa8357292e086469694fb011620ac54c86830a4e080c1ea856325520b940e685408117020436d865b002212cc014850f002a1ca405f8409069617f41a99497042e1a14234808b24fe0d5c1aa9497227a027c05381c101bd027e0e481d5037a1ccc2f0408b83261c1c0e480a681031ca433280bf0ed600542fe802900221b6c32d84b30a1e4684a2c833705060dcc38d871f076e0ccc4d49409019a04d43a5402980221b6c32d84b328b2005404080290022005439480bf0db64c7c2fe80ed02122a64074913d0e62027c3b493e315be0894968940705da007ca04911d0d06080c2b181610396022c7ab87e11f0d027e39480bf002219943b586db0cb612cca2c87310052005404691a10bfa4ec4298843b054e027c0e58905022e1a0c10183d50ac60b940b080cb0441045e00a801100521b6c25993b1054e24142988729017e1cc421d81cb013e13a42fe85070c3205943ba41098052004400a8729017e1b6c98f85fd05061e44084877d27c61ee41769613003e5024a199043021e150c162410f8a86043c89483191542238c876907f226a2274a164109802a17f48d087290cca02fc3b586db05060044259871f00520b6432d9459066e4ec415385fd026a042412c82211352019428e8750821304d414182c926422d6411d89a90e9503b601480110966005439480bf011a1b6c98f872301da13a4375879901d20f5489e86831db63b7c3e78eca81db00a400884b305b218c43948665017e1dac36d865b28b2005419b91a10bfa0d0c141871f059211a49908b5901da0ccc1f9895481db1474276853903320462014c01500221b6c01484b30cb61ca433280bf0ed65164076805d05da0c32076c01500221b6c1b9802915be196c2fe868508d252f43948665017e1dac98f80e9227a03b433486db002a0dcca5e8729017e5b4c240820b03960e3488e40eda27a12cca2c875701521d5c0748adf0966516419b808d01da081410686310d76461413c81350fe6045c084838081db1d5c3a984b328b20cdc4d491a10c7e1acc056834f003e004ca4b87b106121c2c09d84fd01ee072c39895fc80531b6c39480bf00520b2c89e4029802212cc41886310db64ec4153865b002a17f43428469297a0dcc3948665017e1daca2c931f061a0a9c2599459066e46843ab8753066601940768703019a147421884ed09fa14e401482a881db12cca2c833300ca02340f7870b0ef60c1c1ba82170346029c0b181770396070c28480ed0ada4472076c0ed021f47f48f340ed9ebe44a43bf84f5231d0046099801081bf037c3748d090f92343206fccff19f61f1c67c40118db6196c06f84af0022143c00a80bf0e5219943b585fd0e4e1ebc076890d08120d4c1a583550432525c08792a90d0652445c484af016e0d842df84790731043ea4b8b89016e44f42df875b031103b636d865b095e516428791a10bfa0d0c14183730e3e11a41e182192812) (ReplayFast.packedGroup 6 0x4ca0c5c7a50315045632e865f0d2d03c601381ed022a4c0400889b70dae1994171800101e21e9468681cb037e02dc71b80270bf6121c0f18acf2c66077c294842d0d12527400b83af02c2150a078c001004e07b408a85fb260200444db877d0dae1994171913b159e58cc59585290a6a18ec0d68017293a1d1430e80f1016e070429841158dae00440f689b7004e00442db8fa70f4a33e400087a317e64c0405b8115090e2b3c89d92a9095a0f5208ac115159e44ec295949c822b0de47d1802f077a0edc1d481bd039e38847958f451ce635a406d833b0e2a04520f6c0272c9e1b5c33282e303be593c32385b717ea0df20f4c2cb03aa1be20f1c0270bf6004437a8acf0a5214d431d8645293a27d20efc5fb159e14d495f87450c75074eb4f89b72c9d0736108967f1ed506b6329819ba1ea05bc8834195807211444ab418b8d9a3e9a0c2c54b02cd0566b4f87b50ee60e62080c8c9118224b445e8330805b12b403487a5091e16dc46081590b2222f4146860f231a164c2244027805a44fc0138185005a00448969149020244840c593d929be230c878885308ce0d7c7c0418b8326112c228913703d2420a080c01122921b2c2dc961b02f204042a493150e0e43c400b94df08a24c1c8414185805a44fc01680270022440cb0d912d229216e42a886cb0203103432a82952782475c225860f28ee44da016c101005a44ac0b9c54b081a059e366849b031504ae2a5812a82cb4e648874159895a01a436585b709361e9446488c10b2224b445e860f185e11242308184820304040ac415f800244a20acc02d004e1b2c2db87a50002496c0ac91288203040401641598b22183ca3b402d8266009c0088159005a44c400886d70b6e449408783ff04fa5a345239086805b44c488b86d7224a1e240af848f007211443298b6d02e605c4277802c82b31994171802700220564898848f0dae16dc01f901702ca421c057968d2d6a43d49ad84f5139a44ec225941b0fd1059636b901703de01c4228824b0002354426d913b09de13d402784ad28ee43d42218e930c4605f409d85232a9e5a0c07c41598022009c36b9131222e05640afd2a3210d0566247803908a2208c5b685d309ea057487a4149a7522732016d0f52656441a013c02d227e00b40a487a509361b34013814f852a03a632a80e92731009e8888ffd004d052601681338022450a08bc24b08f900b633282e3004e00440169149222656947ce40ed881a0a3a016c66505c6009c076802d02031b2c079c40d01a100b6008911721c200b4247801101e6010436b80930002232489d88610e4209041b1402d80220404870802d021f43d40d49124805b0de424785b70cca000489d90f50dae024c2a584f51186232446088e10ff6218445e802d23b21df43c185d30d0e02fc13888e506c60a4c2858249059e13642c64101a1c203ce84385b708a2014426d40eda25a16e400891310d9647c426088c9125a004460e8655185d022e8e591c30b6a022a074c8590d41037ea20942081a319541be408ba396456c8cf811122fd00c6745967d1d45009e01880272cd100be816843b005e1f8c3e88fb2805f10ec8168f750f923dc2013c031005e009c0e7808b04b65b4c0e380de8117009c0e7802f006227142fe825b0b31009e0188043005e009c09b80d10116037e39187990e02010c00885fd04b620ccaf18061279103460be82830f22045c26540278062022c0188043005e004439185fd04b6033414186770d0640ac3cc821d0eda009c1cc87210969033612d87608117096cb694031805e17f4074828300624c7c00882ad016e040405b8011136e022c06f8531039a070441581590f5a12345df86d71a1a332463987a5029a441a045c011055a02dc39187990ede1db45b481670dae340c6588cdf183a114420e8b9b011633a2018c02f01d20a0c13885fd00224c7c15680b7020202dc4db803101be19bc29885b1039a07040e989c51056056433d873304821b5c06882e0806302dc54c82ad136e07bc391902b0f3214243b7876d00620d5c20483e901e605940e681c5021e16e406680ec821f31c46248ce702be32f2079c2ad02fe3fac6298c6318ba065462d40318e8200c43f983f9044203ca074c011055a02dc017931f021e040405b80110bfa141c4db8133105603a40ae814f055a1b5c64f8cb104c23322074c5fd0a0e04cc4158b6900224c7c970815d029218c40b382ad016e000407484410a5614bc2dc8cdd19ea32ac6738195883a30720a4c2ad016e0ae2099c0b700220ab498f85fd25c2141c4db85310e4605743cc876f16d21bfc3188167016e14c400080e9088214bc2dc86ec821f004415680b7020217f49708507016e004401789b7021e14c406f89c5105607340e082192812059412c8253026606542028feb02b104ce09982ad016e05220cac59b0dcd043e2fe92e10a0e02dc01787410e461d5c08789c510560864a048631088a0cf40ca8a9908121424195852701d2000433d911f033607340e2853e8337315462b838318a103a605b80e909d2325a0cac82b00220ab405b87910e1606d40a481338002150c115410f805e1c8c2fe92e1016e043c8158799043250243b78631088a07e4099410f8bfa00bc3ab87230e824b842838011055a02dc4db877d0f221bfc1298631035a0cf438581950336))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9422b962f1d4214ac45983451f4220a481f40c580521b4c03180570f3e447c3c383ff018a3dcc0e4813e810f01140008ff51ff20e1404389d52275018e031802900ae589c06d90d3092609dc2c540db80ae589c031802904fe036c9c9858b01bf124c24790dc81b700a402b962700c6021e000858b09264362031c0572c4e051401480872cf609049c980630f0a07e436990db227e12742a588972286562c0048b14810f015cb13820e80af015c8978057010e00a436b809d0002437c89c84932726451c9c885b7014b06448a6405780ae3fc47f7808700521b5c06d90d7080202bc24781490d325ad4894913126b6103c32487a5014a0a3406f40db8dae124c0009129272644b42db84c1272244c414f810080af021c014814500ae018c9c88b892726036a0ddd61b0dae444c88b85b703230a7c08084c081b7586c20686d701b609fc8898279222d036e1c28c770bbe445a02bc09d00ae021c01480db0316096caf7800121b23fd42498339029b000487f90ed0eb6150c27a857081b7021c014809d0dae000486c957d221d015e043802901b65ae488d8fed1fde00048949391029244c486b80572b6104c62db944881b7021c0a280db0502517c02180010552447206dc08700521e7c0a286d70b721e147d28ef51f1a0a2c2258043127e0aa488e81d507fe3dca043c0870c02436a043c0872281026e2a58796810f00a43698087272644ac89f840d0a961274045c7850f2d021e8a0809b010e036c89a8499005244ac369878504ee103487785bf028a022c88085510f2d022e0cb81790116076a06dc09b00521b4c88f83ff0f0e03163cf867b0382342a04dc087179600a43699101225644d42a8840d0f0a12643cb408b81160eec4e28d451b62036c75e408b9ae23bd471a80db07663cc2043d1410116021c0a28029127e06ea045c0290612450406980870912051401480710f0a022c8da80c502d6123409880d1135a312c68581230f2a207c1ea87690ede0bbc2458d0d19924ffc0a6809a818b1e146338d0b02fa1e7a045c7852a861414685879f26b21e52043c091028a00a404380c522821e14369830d236a233c0c881cb0362022c02190ef0632099c2e98b8904b60084ace43198e1a46aca308e72811746d43698091011607e418c85df22550c663c289e30db90c360438029018a45040dd825b2bde3ff419c41bb83f243bc895913f222213d40dd4191a1de38d40c88e1109ea44aa0c8c70f0e5a53aa062c08700520c240c58029032205f442f814501a201040698071061a45040fc83190f2a1bec3ac87690ede0c7c07a80c50a2e095417d90ac863f0de41e083b71a8a3bdc7638ed102461f4440f8ee905de06fc1b38e4c863307e43c282871de90c366958e090246209445784550932016c186418b828a2e2400f818a861b46d492291408377177c8e8419182fa217c0a280d100824d64aa180c72bf21e54a19814106de04f416587410a6a513c0c881da827b06f40fa81ba810f00a488f879f0f120ffc09e808708be0704184c6d322810c1e71a81cb1f4904f688f83ff0f121e7c098813d24121b4c0e0cdf31c6904f609895ff11be1ff48804087828a550c0638177188e14140e08b8904b604f403095ef010e0984aa293190a6a17c43c741c1808257e422c935f03810c06000913c85f7101c2028332805345140148001272644f2175c40f09325642100c03f04010b963d094f285c305e40ee40ed881e0922068c3010b9500a6007930101a2018c0a28b89001e00a4899914b228a586c8a880ed2231052692080af0291034600791450052000490191e7240e103436780d085b704ec0be81e085b31d1422342c980721622154c25b2bc508062ef8201274101be193832500de0f5a128ccef1232001cad9420f841e44d210dc0012271003e007914e83d3151c0f48544842310340d6c1ad2595026e91d8293101e026a0f4c4e30e55003e0f4800f0422057c0f4914b081a0aa20f4c00f229607a404e821a849306b456141e9842244aa007c1e9001e027412891450daa452c247854b29c6230c460889104924e448a84249a4864b5c86941e983d20942007d1450daa452c10894e31182003c12490d6801f1b54a7188c1117a230c2d9848f10a6152c916800f272e0a9e14682a684a345148a586d529c6230c2a585b3091e48b41288bf4857305dc0ec42af877a0582108c211229d0aa636a82ae8423452c8a2821105520ae2162c879124e1a7215cd62700025af486c42a98b66123ca248941057108468a2914b058a422488c824b04fe000489e86d5091e16cc2a594e31192230443088bd059a0a3415380b721c626bc108957f05524542162d1452296000489e901f20361b5424794e30c064d941c4963309de11a4235839f073605ac21b870925720dac90982b9a5de438a154c64723750a9ea4e858f231909e6324837c84c34e0c2f5425190a648b400789af272e02dc0df91dc8493152c3278513001255fa11cc49b2d4a0b6a10dd0db226a016c10d422b9dd239342c28ef68437144c86d42118d9219244d78868841f436c6359110841b31ac86d420580560f920fcc27f222107b6295863a83d3010c12d872083c744b404e90dc83bf0a7c13d41d3855a3c1a0e0c25d0b9906b640b88be831704dc17a41338a6a07a2078c5b50022009c0e9818b01e2) (q (ReplayFast.packedGroup 6 0x51cc0818c4d13ad01ae255889724e6317c30f860323424d9403585290a5614b495c8641044256140fd40638caa018a087c74705b104062fd964f017e4f7c08a40fd923219d207bc04b0bee10b2066c5ff085103166a28edb00e639ea04cc50b101a22f404c809b8b1a0a34aca4093896e1b0c36b800e810f41ec83b800d2109018e1518c2e80bb16cc8634045895224e428f85bf27be01b402281a12d4e1b9a02bd1510f0a1b443294045895216fc49c851f186e004c00e89952cc901062df8c368053018c020930100ae00a412b804504b6180c6f382dd010e1b8a022c05d22220104980914100c6011489a933f0419021e2df8365044d0176020804526020172031c0412602015c0148257028a018c12d8b890c064d946f38b59292e2c2411383c1075611a423586e323420e5a031c04126020114031805d800244e4887827f00b9018e0209627008a4c0401486c3228a450489a913f21b61e1420784990135017e8a4939922250116020804500be00a202bc041008a00a402b805f8e4218bc31a89fd08ca2c2202bc02900824c0437180412602015c02f9301061e09c402e405fa8ce0176000913d010e44e202bc041260200a43cf8057223e45048a2867b05021e341ff82ff21de447c145911117f20ba41a68ec080af051402f96330c6a18cc28b94b1039627b2020c0410052095c0a480570082024420091290a9601740089131030644ca030c4350b19017601482570dc63fc434c40578082015c020809d00c600a499f968d0d86004403080c500ba05145c48092818b452c87880cd226d024e99f801100c2034cb0d854b0126050c2a5933f0022586c20686fd2c39024e206816721ed018689d914921ea112ca228f7e8083018c020800100521b0c86b912909260184898829f226616e404988c9020224b489684a92b4227f2052c49329c6152c96b88c080c3018c02090d7002244bc00091292726010eb5e912c8083018c03080110082010c2fe825b0e42096c7be800121b244ec89e8761012609c418b404180c601840088f7d0082103401486c3014a031487090e301264e4c460937921b903167be93930246230c42980c501ee4e640dd40f79efa048c461885301df4e6488c40d38b721342062cf7d2726048c460880d119221844618853028a03148a4911722a216cc088810f031a441a062d0f721ea16e4049829f02024e4c87840a580c601840088f7d000244ec062913c80c300a4371804100c600a406993910002095c8768ff921b244e427a8493227a024c0a688c3067229ac27c404180c2018c07780111efa00a409b81c70082095c36180a5040e1c849c982550c5e18d409189fd2ac22324460850b0e8e146c2918861101a22f417d80f721c2438c86890dd0b721544af940f78e8e090409b817d01a201048c18ab90a5203dc0158fc305261c2c166879104e25542052c001227644f40528f9c81df01840c5806300521b8c069c001272244e486c913d221e124c2ef827f18ed01860308011026e010403180290d8603bc103872127260aa4120862f13fa122c09188c91182218440680d301fa09f489290d521f64d2489040fd859a0b4c07e90d507fe438a07ec29f01fa4492091c09329c6452a07ed107229204bc8a840ef800200441808f7d21b2447489d83210125034e885911321f203f4869406180820184986813701a6018c0148071000229acb5a969d0c7218d41458c9b1886328409187110692295a030c02900c24e4437140618512018c00080290d86222c03090ff01de096c3b085d30aa200049d3913881df1b0c44580e9027d01861448137008200a412b80c72a8657e40bb850501de096c41982f90ec201844a985f108e211ec98c83150dc503be0bb8137008257e406380e90912018c0148459027a4d7c18d825d2d2e158437180ef07a504fe10d8001221e177c63b913c827b550c3ce8041026e57e45e58001051611649af813d06360dbc769913c81d309dc9e94063a25645142068063013a4cfc008913f030a450a06dc7a5029d018e8a290db00c6036c0089143093e00a42fe825b0d8605143b08b8904e20a0c02784bd07fe447a06dd0db005245143719391226a45043c286c30cf1018e888827321b64514031801122860a7c24f911100521b0c32a936301d215bc30787a5226a44fc25489fc80c7444401486c32afa450202bc02904ae0522014c0292602015a014c06300ae00a49c9802680c7015c9808062819b112ca6f40638052018c02b8027267e000486c8057002200a4013933f00c61b5c000913b0eb60a7c2df81d2818b024c052c8c310a60592031c0570052009c99f90db00ae018c0148011226a450c24c8ac30d9a096c2fe8815125a308cab6406380ae00a4013933f0022444489a90db1c36450a02bc029018a015c06680630dae25049c985b92722037c86f80a5228d03360628063043503168a0806380521e140628057028a018c014813f0616033400081450da6011406d87411712096c30182a900425904ace83390a8638d206dc6d31f1a05146b883790002106c0388fb101b63ebc0c882771de906460f7821515fa3cc209fc0290da61e7c13b8b9e81b7114c34a40c580c6051449f813f01b6031402b814500c6033612d8603019a0f042cc413f8f0a00a206dc06300ae051401486d3083601c46b88f8d04b6) (ReplayFast.packedGroup 6 0x14a42918023265e1a342728b9b050a0bec2cf908880bb001483e403d896e017405b80c500f6024c86f82e3071211949ef806b096e0ab490a82930079024e06284b700ba02dc1f0828721be292494b80930526014426f824b2229031603d931f26ba12dc002805d016e004415682e3165617ec56780131272038436180c50202040c08a810f0c5e111c2968529052617ec09180f319ea312467b83491419048e0798cfa821f043c64641158c5a14ac223410f8bf632244bd8acf0e2204544a589070526043a08ac69528023104a348c7e821f178c2e4837d21b9040e6568c7d01fe18bc31c8ca5195e34cc6594101855a092c039915d195a311426b94690a7223c4652874d196503161568ca902020314149844701e614a466e410184964572070cacf0a0217ec59580192d0a004c08784fb0e164c7c243810105624ce2062cc830c5e337a02ec069112e01eca3b8623293a4e2c02e8069095a490417184b7018a4d94291943f0a52038412c82210c5e26a400780ad0b7254c41f3843a81c301ec0629365095a01a4a1f860300ba12dc9b940c5a8ee188c02e938b012601a425684b707c20a1c062954f0c5e0aac00794e72c6d031602e938b01260f841439115049612dc3718e7a818758cc09d862b0c4e031204cc6cf2b4e496a02ec07b090e0e249c5807b090e12dc00884ad24820234171935d0bf62b3ca3b949d09de188c30e852b022a14a4291839900461a143468159030e0a1417d86c3013201740cd859f073e452a04cc6cf013202860fb91128133538c1cf802d0e1101ee002912f000a01ec25b80112262124460e90d700a21654a39407b800a44bc25b8011000a44c403d800527161244a3b860f2ada24b4464912d2b8a44ca03dc4b70022001423f405d8b664322011c72d090e12b4a4e932f07aa138c98c8562800f4e2c86b4005800a01ec050807b00020014011800701865aaa003d29700f6000400284930046001c7e88fd3217a562447d90a5214222d42a8816f024e4d42002c0050046038402e807b000a03840498023218e538c460840d06fa191c2a580012176001c8658493013103860118005000242ec003929721950286b55802317350266255861f112e0264939407b800a12dc04e80230142424409f90930daa10342a5808b212d008e03d805109260014228802301265422011c07b08a2001400389e914c6531401c845108461c742498001081a040c82c905d09ea13c48c88bcb23622f3c25f802301c2230a081c4b720ca298ca62929720da23ec27a919a81e716cc2dc916c80f70014228807b014212dc04e841b081a078c06f94a48143001425b809d000e0004870929721b101ee00284b7099d014e49c94f9009e183c929937b03bd00f63718cb0800f12dc002926b013a1b3c003803d210a41cc09180a5210500f600284b724d6001c000907f000a124425b809d24d6001c839829f0d9e103484290770aa2549ca5495df2105001e22884b70d9e1a44ad54005800e0004002907e800f12dc0088005210e1b3c002800701e6420a003c005000e24e4839804f211210649294007800a1b3c21981372106538c0169088800b00040028451096e004489d849100721b3c5b684f521da524c4618853032a174c4608007223a05740b24007820643b44298bcb014243fa002c007000a00f401c84510cca0b8c25b801121c2298c028842325fe174c87a811102ba454406984db222d00f6228849100721b3c5b684f509de524c4618b53000a001c20690cf007a55342d190d0807b2d4c00386cf03ee434a002c007000a014c5a98346800f01ec0a1800700d200141388451096e00440a29117029243d427a812500790516139800480f701ec0a1c4510d9e00e4a4988c30ff6001c002827102860514228803909222db427a88c9125a230417b969b21e105160be95cc82871144367849129262304464892d1186214c25b801105ee5a6c02f4007800e0014029c4b7002209d4892400789221144a4988c9125a1b3cb354005800a050c02984b700223df423b80068287001402984510cca0b8c25b80110836449405b90e114c64bfc87a8111192e454401387890cfa338a002c00500a601a425b801100f6001c092c9392c35001e25b801100720de422884bf032a2db446188c9118a174c27a884110c2201c87a800702ba445a002c05300f601a425684b700224494002961b033e050c0514005896e004401c9011202a1144332840d097e06545b688c311922314277871d09ea13c4416884110c2201c87a80050276445c023860b220e0386aed93ba80f71b5c25b801122a1014e01c84510cca103424886cf292606545b688c3119224b407040078496599c03d82d3000e014c1a0812503fa29fc41040e190a64e6438e865501c2137443c40e190a60a541368144800b13bc03484ad0496599c03d82d32b52001c002811b051a07f4974918d26360b9c070839106f6060407c815521c90536117834e829305f409d92c902ba18aca3b4145828a194443c86a10d3e1d8c2e392e2828b1cec39e86a28287147c2df85a90892551c4f8413f8926123c848413d8d3616a209bd38b20fd04be32791bd0ce5048e000958920fd02660278098822312a49ef88fa82075a6c89b402380a200e4228840d097e255c164802311862304126824503e21fec40687f1234e))) (q (ReplayFast.packedGroup 6 0x1264028840d0c9e025a135c0a50932099e2268261a5fe267444c425d889a096c9e74215895e11341ed8215100507fe12e81ff21e109760ff825d01421b7c25280910b861fbc2358103056e44da118c44d04624f3a12ec10f03ff498c0504057893a103413b81ff22f6491425e80570aaa154c1ff83fd0bb6175444240a1824e0284842425b8dbe043212cc6df178d028609380a120fe193c13b89b3101e22442d042558dbe4aca128c6df10dd04362de84a5178e11a4235810c824f0224014410d80b6126440688a5273e45bc0c0828d0219042663580988143028404881038b86081a050d391252e040c20681270212092424e854b0f2e1e14050418b9656004c0c584a118263eb2126c0b5210d092636186d3001d09165278a4c83ff193c14981fe8473120c3f742318932103c43a86472669089e37b94ea8437129424186df099a187c0c641af835e239a10ad4c308f653fa107d13d224e0bac88442078dbe1fbc2358206841b00e40be82fd20c21cfc277811b1d49081e252861f25e908160748b0484071ecc235846908da129420a84c707e631e20ffc49d0aae5b549d741fba0fa07e6931912c83e30e9470b4049913220344d99136806f198c0244035806e00d4873403d894600f20f3c5f7299d078e361897f001d077e14f86490d9229dc3389517059e4fe4433952e81ef1d1c07b41d78d9208e2078c57f01e1074e23d845c836b157c0da40818ab202020c8c191068500960128204838f064410141c1867e00420bbc17704c106ee24f92d6830f103c1248549030d00360068154835344e488e800d21fd06562b0826a83231214008418d8942111460780131445062e2fd9428830f1b24324829f00b62b0ca7988110f4222a4a4585a4800300042464183800219ea0b2c0012369057e00088ce82bb000483341558002447a0a7c0011ff905260009142828b00048a041438002418a09fc001210104de0009100826300048a24129800216ea093c0012185049600091cc824700048fc411d8002482208bc001242104560009196821f000489f410980024302081c0012165040600091ea81bf00048f440d3800247ba062c00121dd030e00091ec814b000489a40a18002431204dc00123850266000911080f70004895406b8002400202ec00121b5014e7c589b71f11013e18e91328087175c03d402d8eca08c2011c3f518f1001e63c8022800b17dc10b4001800212dc0144001800a000400340238b5615640214001804600b4000907e8047014c016804f210641ccb5e802280af0a4c1288844809f276c016938b210e420cb0d94770c1e008c36a94e30b662324460892d117a0a9c13d40438ab603da016c0c500ae0004011802d21b2498c89b402d8086015c25b80b7005a187c255927327be013c30193650a5618ec12b806a809f00b402e8099112e013c0844099808600b425593df00ba49cc285861f018a015c06f80230daa3f5c8698c5f0b66152ca71827f049623244608861117a026c166405d805a225c02780c500ae037c01186d521ba045c889405780460004062802d13b644f40819136805b0314b0d80570202015c016802324c6438202bc0a100461b54062961b005a030c02b804300461b5405285b30a96538c7ec8fd521a6230c46488c1118a09fc125889110c2512c4038385180602643ae82d303fe174c14c829d068258cc02e90ce80af008c36a80c52c3600b406184b7016e438488b805104fe092ca7188c911822314430880d100e0b4ca1e81ff07f6060408d81d702d6015a061d0dd2292444c028829f04fe092ca82402d818a586c000802d227600040628101226d017608e91da805b0314021802d018616cc9b2800509de07bcb0d800100461b54a2488c3119223844488853125a017491c9150818700b4050c0c52c36001400080230daa452405080d3289102860f788c311922244429892d00b900b601186d5018a028425b80430cca0a1c13b947701861b8c0118665050e09dcb0d86d5096e003c56b85b7005a51248089117202a43d446181a9052101ee03d8eb0814302848a441098a26008a081c48f0b6e09dc3278c848203008c36a854b29c65a9446140c5818a010c029d2972716008c08080531fae0112080d013008903ce2a894a8818b0314000913b004609dc1c2913c80bb211414a8a4d272e55b43c581e700b9031600080c521b2000401184b702125aaa062c00100461b5425b80431ff23fd40ad80e1221e092c0848ff91fea056c070910f0b7e067c13b84af0cca0a1c0948e79051a553c051834f028e0312070d36523424ae2062c02100264be434585ef2331024e0398c3e80870014003c00122520014011800721ae010c94b80532261001e002800713b644c2003c023000a024433284b7000e078c016913280bb380ca6b4007800a0244003402d89221b5401681308047000402e802320fd017602e8001004644e202ec05d263e12dc0088001004644ec01180010d9e07dc887405d804600140af403d8aba0e62011c023007a4212011c03d00464c7c02e4023807a12dc0118011018a03845cd80931186214c237907881c312dc0088474818b592402e40938982496c2499094804700f4171908500ba4c7c011407ba6da3b3a011c05d090e12b4920808d165617ec5679477293a0064b42852b0c464e2c95f85010a5a) (q (ReplayFast.packedGroup 6 0x224843849f007a10342df829f2c06421436480452b1253e483b860f01e50116843946d20fe03b484386c90c920a7c25185490aa241dc0cb82e50b5500f6006812d01d259b4068968b04ae0114a36803d009e41fc1269077081e15449298817117e580c842404f801a04b407480d104ae01140279603010e44ec635914c810f034436181f6809f003409680e9007a59b40688257008a51b4b4585bf009e021c0a18181052649f404a880f105a305c87c811321cd021e0688257001a15242ad8087222e443c20792cb102e580c45f91148287034436185bf094600342d587a1182e445c09cc655025d00f60cb803c81d304b42df800d028603a40a78149008a192405289230d9204bc07680990f4215440258603026e04e421640e9801a05240a2814f008a0294207931f01324d74062849f01d1050e014813e825f0144097412d825a01ea097c29f29e504b609785bf001a1214044912f226241f43248051053e1b2409694f30aa21e8487e8139832e31e2097c00d226201ecb01912f0c92022483e8051094616fc5e386c3053e04b4a7985490aa21e842d5819721f904b607580ed0c1e53e4894412382fa0bf435684cb0a1a181a08bc50302ad04360868469178d04362de84a30a3e2be4af3851f26963fec09c819c82131e9436685b52ced03f62a6854f116d03a602880d681a3120c5e340c98e7a08b205cc64b0c9a483a047c48527c21b842fe92de807b120c5e38257008a170cb45804f0946023ca18855d007a146429094b90ee2120c9b383f12c71021e02581e709f6288a037c091055901260468234801b003402485c30471013eaf681b70ea901260088145009200340a78045014a1264014813f00a2013c0c78136809f048c25781970b7e15742d587af147e56242c3800d0022051405280e1021101260148117021d00de327891080370044080401787c604a2006c049252e00340249603001a1b7c00b800d006e01bc1458049179609443cf8087225e006c87e911b08b6013c0b88bf8810f0034024808704b211ac03784a5017244e48db9114817300dc3cf808700de0a2ca2f8f991dba3bd422686d32279021e0068049006e005c5e58089010d00de00686df009200342e18537002e04ec0be80d1011251b403780c9094a096423580b9006e44bc7f7910d225244ccb11824b09321b4ca82828d0d7a1aec3d784b8806f005c09d80b902fa01bc01c8037221e44f489c827f04961b4c3c293ad0bbe19d448e8843268900de00b813b001a170c02480b9007205f406884a5089a043401b88990f2a10842778cf2817301bc0068049011241f4842907920fe42242ef827f021a1b4c3c280fc812f1264406916f04c6025a037c017008e012400685c301120244b01929704a21b7c12c8adb0a6e080c03780b9234203245e5927f0f3e0c0c1e8870a810f4a5cb01907f0932021a05cc04701124a5c36f85c315b601bc1288259040611ac29b91a10192129409d817d01a204b4806870b04421ebc822872708061adc35e852b0a224952024c0b9009200342e18089094a024436f81c10fde44bc842911508d646dc09740b9809200342e18089002e129404886df03821fbc8979147210a11ac05c912301d204be103913881d300e422694ff263a200c44c89630f42515c21182410ba619148a7874907fe1e242da87e6817302242e181c1210a0144206813b01221cdc80682f5220a13bc05c8207275e48a489c82650ff10126006804901d244b42e186df08b619943cf81a9226503a600685c30122081c074812f00a205d2097c00d009203a4a2f840d0112420c83c907b093a152c2ef878d025d03a600b8049001a129404485c30dbe2b6c266846908d605dc023866501220a24103806f0286057422680e91db61b4c10741778cca420c24e817683531b4c2da8fa482ef3ef40a1808680930034024808903f50126024800d0b860224048820728da05d62898293226e31948894049802e003409d82f5003e40342778089112e51b40ba8513007244dc024922482eb144c841415da26e12740d44143a8b205dc5b48adf12910036014801702462f2c008807b028a01ac0a78137027e04440528499244e02648d0800d0192004409d817d01a20bf4385848915ea0d62091c0290022043c0a28117a4c604fa08ac28102a902f620691de802f005c00880a18b86070200bc017225e005c050807b252e1b7c894810d1232095489940a1814207e400bc01721e602f408a801701424a5c12e9138822b005c87980bd0dbe129400b80a10122451c2a58103046244e205ec017014202f408a929702461264038817504c102f60508017022a047424e814302ba045c0ff812324e6142c2a585b509ea1034028896701ae203c40888e10ff621e42ba91d9017a199a0ffc0170142045408e849d04cd005e122801703fe02842de84af00724a5c36f8fdd21da113412d8037042a226408d88570842080487342558f0a23fa122c0170189080627791a10621005e13581ff01424a5c27a825d002e15440b7864f04ee44f43c2956724c9005e12a8259040611a494b86df0b8214dc25790ff032e44f420186d90da61e143d781971fea13d4327827704020914b0a921b221e0d7c00b802b0ba608844418b1a84d707fc050929704d509163278277048a45d2136c44d25fe226445289610a16) (ReplayFast.packedGroup 6 0x201c802910320062df4890804521e213d48ec85db0baa22dc45c891312be535ca6d831304524ee416880750f561fc433587d101aa15f2027c003001a018402c860f00ae421c83f849f0c921b2414f804e80af018402c860f0006003402b80eb2275015e030803900b2183c24c844d1dc222b4405881728ae45bc14f82bd00ad0186a36800300160034898864924a6203c448913304ee499202cd46d00b2003484380030d9201fa02cc06328da000c01c806f1006226402c85d30c7e0904030844d00f1018644c8059001a44ec89e86c500c101be006880d011e12644ce4063a8da000c00680630ba601bc0488059114222644cc880d011e4c3c8a89283056a45ba037c003001a01ba031c6c328da000c00680630482021c048806f80de01dc48c40918006024444c8058812351b4006880d0822023a043c241081a51b4001800d0bb6175403f8039010e20344528121011e126422680c91dc24c3ca2b916f100a0a5c3fd86150842244c27880fd017221d2047d2cb2275021e0068087089a44ec030913c810f200c01c945680c3192444c885b053e018409787cb05a101fe844807712320b7c0014077801a4c9484340638d861034a368003001a19043a48063114222644518999101a202c03b807f210e19244348085807a420a03fc8a5101a103401c92cb0242405489d8499089a258477083db22de515c083893b068a0a6c14b92da80ef000c006806f259644ec8a8844d22de4a0c15a8e9080df421cb14908880c71034001800d00c6016484390890c9258a401e891910d2420a02cc00d0072016489d913d25962254b14406380ae127c0314057a8da000c01e800d22a2405480880572291018e20680030c920a7c0309089007a04ac8414061842200e42a580610842113401e913680c34b2c40a88eb101e2244108854b0072002420e85690aca48c4aeb82c10fd6452c89e84a30b7a061a001c003210a00348a6800b225e4b2c40b849f007a01dc8a3405f8a960024250849f0f4a0b1c2da860f264e1632005c03d0006002c842800d229a002424191470b864b2c40a892d00be58243618063229d017e001800d229a00248a392cb102623bc40a892d2272305c88a94c9229e152c24f87a50b6a0184163400b80160034843803d001a014402dc5132291002e01e80090016152c241805b037600d4844405b801601442a5849f248900d646f89192c522ff491c400b8012420c60b89232225000e006800300de016c093908325962044454880f0ff600242e1849f0dc23eb489b800b225a00e422680591dc2309c918400b80de000c093908300b64b2c4078853263e017a001c0030012170c0058283011d002e02d829f0012170c09386e11f5a51b4929880f10a603bc2bf8108800701fc2a5805b093e049c001840d269e4222001c12700fe016c0049127211244cc965927d263e203c87b8437006a446403e884105d2092c13e81fd0006002c2e9808501cd01fe02d86cd0f4a049c03f813920f501fe00485c30d9a16d43d2854b093e1e24a8c896512c6238440688bd0af2054c2ba92cb286a16340b5907509de41dc285813b26ae1502037d6030011016e01e805b2262049c843931f222e092c8a4849d00a201bc361847c80df0024242805b226200f48a48127210e4c7c88b927d21ea127402885c32c1244ec20780d680b700f48a4849d024e421c037807f0efa016c2da915080ff00242e1807f222e1b842fe80bf27c101fe093908700a200242e1824b0dc23eb49f0913b017e11342e9835c80df0144a8688de80b700f48a4854b093a049c84380090b8615e42ba84ef09ea43d409d805b222e3eb429f913b0a16492c226858280b704ec023900d0c1644940b891068013002404c805b001a01ba02dc07f028a00f4087854b00b6024414f8127016e04fc4c281ac80ff00f4087805b093e4c7c03d8655017a205c09392cb027d002601e810f0a96016c0f282730caa0a8c24f921900121954151849f251901de32a80bc80b700340a44059889a108a027d37d15850116063817b028209ba01ec00d008a052401e804f026e2f2cac480c5014a016c093813f24a611342cb404f808a00f402c813f2726029402d804e80b3011401e8051009f00340a4849f081a0a8c32a93bb247901162518045009e580c01e80390b7e15fc965880f00fa20b402c851f2b1253e4307861d01d6402c882811121e613d405d816f00fe044a02cd2cb102a24b4430880f1122016422691390eba09dc0ef4059a59620444548807101e1fec448803900a248c4a64842308424bfc03b82410ba613bc08d853f0a16258489c910f21da1d74106911c809f003402796032299013e022800d202e404c01e803900a2128c2df804f2276147c088958929f24d2c87a819b220e187427a80592742109488b85d3010e0684b538ffa810f53e430e89390042004c28f85bf15f224dc23483ad2c121d4c31794230e6a087202cc0bb1132227c4069235103a016403fc0e50302046c09e404f801a4054808803d007210342df8499089a09b487a8bcb220e013c45388ad0ff64eec405881708461084326864b07b6515c8d385db09e20414123824f00fd013e006803d0b7e09b487a8bcb220e154409d844d093200e4028840d12c2142c29f84ef22a210843c28899113e203492f91a70af6025c0a54045801a)))) (q (q (ReplayFast.packedGroup 6 0x5ac0cf85bf0b5214840d3875500c2589417d8000803b005c03f819f0b7e16a4290816b00da069c961875500c212c42bf834f04760164000815f06f204ec00e80791c823a8c7438105005901fe0b585bf034e051cb128407000101b60cf85bf0eaa018499f84b12a9e01b40a383532c49005e0cf85bf0b521484961855b0eaa4cfc03084b10afe01e400b954f00da0d6c1a9802f805e04c203cc6cd0261005e7208e971b3e3a8c03c8ea1208639fc03f8129002e23dc743894707624e3c3cc87531d3d01fe3e487d11d3e3a2c3918ee480f31f0c1ce946502510186024819f06461c143db85bf18f2018203ac049033e12c446982d480db05341994063833e15740d3816927ea2b7a030c2571d5e053a024c0630b7e01d402e80610f5e067c3aa807500da02040244061833e1d5403a806d258631e42ad855900fe0126024806080eb01d403c846900ff170436f8eae80f316fc0e3806f033e02cc4a892b280ef0e8c1e4815480db01b49e280b300eb0044037c09d00f501b60cf85bf0eaa056c04080630bfe067c040815b00c616fc3aa81ab01460a9409a806d09624d9c345842f08d231e430d85a725ca07b2036c5bf0eaa00642ff83df0d15018e02b814e80930194009801f033e16fc3aa84b1028e018c0a7804880c716fc3d9841318f23742030c021002617fc97c91990d15002600487dd0fa23aa202ec4a70ebd015e00180b304ae21ba029c5b5021d013e2538002807f54440ee403587ea02c200ecd3f1a761a4c69e400d811a000a004ce8f0f863a32001c07900fe00340428497081e00fc03186490012015c04485c300ee015400e8c1700da113401c8035011e154416b95e52bc2000c44c8087270e403201ac057094601e403f800d010a125c5e594310006142c27a92b4803b015c04480770b8600340428009182e01b42268034801b002402b800d182e01b2006c01d0a3e015c00685c3006b018403c807f007e018c03a87850f4a16d4029401d801a015c9898077094200fc03180750f0a01e403f86c50072110c004801d0842013c45088a304e22664405866d0ba64ca200ec05709421104307801d00c2017403784ef09ea508c001862d0219007601f806300ea01e403f86c5081a19242a5849b0f4a0b12006c05709420284220860f007e018c03c807f0c9201d43628785001a120c036801d00c2126c3d2869d018e249a00ec0b700ee015c006848300da11a42de80b8801b01d402b84a101421104307844300420074009807900120174037803500c216f45e3800d0ab61564498861d0c5e18b410e870b0e6a508a01ac03f00c61e1403c807f0d8a192424d87a50d3a249c46688e1112200d491c866d083a01b2050c0570142147c030850b019216d403a40c980f201fc01f806300da018403a849b0a961e143d2858d11da031e47088912a2648e205bc057094200fc031807900fe27f49c9860f00c202d62a581d68143305c004407980ae01e4081808480f3015c2e1803f00ae1b7c03a80a10f3e002460b806d00c61fbc26a80b500ee113405b806100f213bc27a900d0005028601f80630f0a015c0048c1700da135405a86d300ee11347c6403f807e01fc0508056817b4a1c387868480bf141427e860726721c2c34282830de900fe02b960300c2002498f806d081a152c0b38074801302f403b803f00da015c2e1823900fe017c0048074817b022402b403f80ae00fc2e181c100be049c03b80bd010a489c031403f817a021403f849700be00fc02b808900ee01542269667100a200c3fd88a5283a142c02b85c325fe108400184ef017f04ec29f40bd80ae5a3c05f806d00be02f403180750f0a177c03b805d049609fc3699283251e247448f8843113a497c9d094d90006044409d8a8b00c205acb5440bf817a017c03b80570316018c03a86d3017e1b7c0fb807e817f015c2508075090613345e38061031a086c307807f0c92126c01a87a52b1d02f602f8057094227f430f807f2726018401e8074816f1b4c2da8f8480f302dc05a807700720174242806300de1324263846b08d2119405c8421275a2264451805f114a202c05e808500aa0f6c03c811b048202fc2858519295a10f403f860f23421adc08f8642817f11a426380b7016a01dc05c848500c6132423285a50a8a01d43a987850da64a947c640bd88d20174037944681730174037844d288e021205bc48300d9025e6958e0900e6367a04ac09d00ad006e36986cd0036030a048c6650491000e00190ce811f000c868408780064352042c00321b101fe00190e080ef000c83940758006438a037c0031fb501b600190d680c7000c86f40618006437202fc00321a501760018fd6807b126c01e405b84ee051202cc7792a55015e001805c80a3007c00980f4801b00341cc404fabae49c421040458fba3e2a01ec6cd01b5003620585a50ab61dc41cc40098d9a07da001c0090112000a005c2772af5000e027803d010a002c83e840d000600348438649093e152c231887711de24b402f9088807b013c001800b001a00f489880eb0c1e53e40fd403d80060114075803d00a200348a4851300050116028804f0006003430794f900b61924004860f06fe01b400984a128aa53e439e8039081a01449ef843325960a7c3648211025e203c40a88110a9215442a5854d0a9e238444887fb10c2) (q (ReplayFast.packedGroup 6 0x3c059cf7301171e140a2408581661222040c08100aa1f743e88fb4810301547ba87c31ee501a63e18f56807b072403c40398262043c0a4803d0131002e00380010072002c20680190182037c36180810146454489e914f0c9201a406480d501da0a34307816d2211020601c85b501be013c05180290b86002cb0b80a301be035c89d40398016028c06b91368017037c206800b229212542a5801901824534361808b22a1002e0058019089a00e402680812b8202140b99118810b103404291d5123102163ae957b224e5a6c44c842125fe13bc80690f6801700648a385c32296002c226803912322474452889d2ad2108497f850b09de02fc878405b8c5610b2026c05b04ee01740268081a29e000406f914702e64532023c2ab015900c6023803101020824042407180e2097a003c127000d029e053800681cb025403d408981121c5a06bc0c701ad037e051825081a7023c0c440c5802e060a061c01702bd0306051886e817b019408c40b581561aea04dc0ab0d6d021e02784d280c7023c0ca4043802e0312018c0472b320202017c08f057100a6a3f95310141007602794d0802f005c05280c70292035400e813100024d74013862d0c5e00bc072850b0c1e00d400080690112152c2da87a512520a3406880fb0176010ca3f8086803b000403186e3001e0254072852301aa04ec0148007005e01a4044807b2c6658d431586290a8e02f405d80f92a625b2400e803080c7025406a860f0002140c03180df016a030a017c09b0d864d7401780b3804e04c204dc0c701ca147c0f14023822a184c092401b8022016a00bc09b0046005c5f5807a802f008c060814504ee000420787850166037c00d84950a96005a059c0230002103c2199671047a059405982490f2d0306b1a80d28137000420780950022043c0a48185026100d6000810e8047008c000840f086600d4031801111fa0524087828f0131018e04a8100806b008c000840f0cca025404d80df04fe125433280950002037c2a5824900c5008e01480070002043c04c824b26ba0514124827f0a0658cc09d85d302624a0c4f1891d02d6210ca9680f88013002406040038046000a006c00d0069041e0068158820b00340f441038e0e000a07ec2ed000503ee6968002815302a400140b1801a02c207bd1b3000503d61a7800281e70a8400140ef996a000a076c351000503aea42800281d3597400140e7866e000a072d49d0005036e9b8800281af256c00140d5a8ee000a068d18d00050336909800281934ff400140c793b6000a05ed4e9000502eea7380028173273400140b7a5d2000a059c371000502be8b08002815b02b4001406780ce000a032c065000502ae2598002814f02bc00140a38166000a050c0ab00050276053800281273e7c001408f8326000a046c19900050226256800280d301a40014033806602246bb87dd1ab902263e187d11ab502060408002810f19f403c408580060874a4b81eb04850206b618b59048501fe0018067045e3e7a03ec00d00060fdc01a80aa80f3167c03c87d50f921f8c7bd407980f21f443ee8fb680f33ddc3e18f7880eb36446d580731a31017602e800280df17dc2d6406d84265b3c4478e3280c7005c0694061abd6000a02fc6050c22017c3ee87d51ee1017e3088f730fc63ec202cc00300920ccc0d1847101960e9c3f94055839a1bca024c00303460d3a020cc5b0126313a01fd61f000500de1d482ae806735bc6b687c51ab100be9c58002800f000c00390888047064c1704007800e41d401190850c9e09dc0009083027e1e149328919123e302c92f907f154201a40b7835120ed001e01190850c9e09dc0009083000e01a401740078002420c09f927d20fa001c0009083004642143278277112e00be83f8c0b12321682003c0072111008e09f80198dc212143de8002800f05cc84340018006000405995570b82067c03a802329290006003801900924cfc09f80010f42067c03d814902620294366802d889a125c2068655046e249c3fd932d27764bfc2a48137240a0312003c0490002067c0034019809212c4000802d0ee202342ad932f0dc61da49c5819f00b602940a48131028a00643648785032a2e7a016c049271600042df874300c21edcaa3801f0026018c9b38487014a0066207805b029204dc0988145092e15444bf80178f0a00da003c0692a8e1edc2ad8040800301242df92c30ab601840cf87550102000437185ed18f21b0c2d4851f0a1611ec0d3933f027e12c40468017000e045c9d180cd02be004c019801909de4ae40518fc3051a183c0a480a5026e0264062840f00aa125c12580bb087e229c45588ad00fa21840f982cc802f01240a4819f0b7e4b0c2d4851f0a16152499f813f014a01ec02a844d1a0e52b2000c04902924cfc09f8017000200761258098802f16fc961855b033e16a40408c7900c203dc23d81a70eaa01bc33f80170d0a1a2482183c50b3a1e640bf8723008e04ec07d801f278a07240174017802e01242df92c30ab6067c2d4808118f2018407b847b0eaa12c433f80bd0d0a1a2414187990e46151c00e88d3007e555a00ec1cf005d005e2df92c30ab6067c2d4808118f2018407b847b0eaa12c409d806f0cfe017c091860d0d090006024819f0b7e16a4290851f002e05ac036801d0652000429982f28003) (ReplayFast.packedGroup 6 0x51fc3dd87b501a237f4195870302a2070c0e585270a7d00b60028003005a07540e485e0805b00140018dfd0043072c03c40198006029c12580a3000a0fec16083ff0576055401480190f421f143e58079039638e200cc3fb0006028c1ff8155005200040728011000a00643eb8afd004254c403c81cb1c79008675a8dcf077e15da00cc3fb0002001400c80212a621f7478640298006028c00080e50022001406180630f6a033c76940218002001400180192a6237340e58f08803300140018079039638ea004c00900e600646bb87d51ae900663e187c91ae5002600487c30faa3e4a004cf910f923e52002c003000a06f40018005005e029c0db81bf0362023c0618009003201cc06c8d98803334bc69087dd1a4d00267058df50fba3812002c02f000a000400480112a620344008800d004e1b0c00e400d80224c7c01c40098006029c00280010f7200bc0728009009a00641fa86af0d662eec00681c9039e033431f80c30c060a1c03a400d8042001400480190d5e02ac000800d009a000c053802f01162e8c05f816b001d0086000802f0122051200cc009005e00040728005003202bc03380650042004c3a082570d4e1a9431985d1085e1d5c95c87b12b6d00660178009015e001400080e500ce019400c87572b6d0066009874106461ec497c80b50c52186c95c842e801300bc00080e5000a1ee400b87bb0f6a54c437195d306520c6c38080d10c4a18fc30192ad050e01da002c001005e00a400380050d861b8c31680d5003200240168acf003b00740a4402d8a7225b200ec00701ae01ec01680a4803300bc0878003039201142da801902aa03141d04019805e00a408785b5000a18b412b86e30c6600e40f78003039201143ab86650e821014141955d2aa24c8407a81630556030c1118e271c4a387470f87a50f064872002c02f0052006402287410006072400e810f01e201344bf80350456031406183b3074a0a1c0748063036a00140b04019805e00c429a853b0032007601380e480333d7c018801d0032013454e8038803b000c0e5800700660a1c064801d0ae6025a019c00303964c7c025897f0512003c2154029805e004402680e5005200cc0188085003100ce017800300220134055874106ae01140e481cf00660314061840501d2018c07a80db019602f40b0852b03e22372019c02f00520044001804d0066073c0e480e5012e01d40488287023a4d94295803a805300bc0018011009a00cc072874104ae18cc01481c9039e013c03a828705120ecc0739365042e0bec29580bc809f0d5c0558741018a030c20280f501b653bc0658469017a14ac2144033814e000a014c02f0c66095c00880e501561d04014852f0a6a14ec3ab842f0026513406d80ba8053002402681db0a724d9414388dc8013000c0e181cb001200a4019404583aa000a01ac97f0dc6388471a87c31c6d00a603980288063020436183dd00a900be0518002805300a47ad80691eb900a60148f890fa23e52014c7c5008900766b88f8d00e63a8200cc0fb27b63b5c3ed8efc800700d4001801d0099000e01a80ef0b8600a400c80030776021a00cc057009e01f42038112800700a40778035009e03cc59d85c3000604ec0008057005e05f420381d901f2014404684fd012608ec06a852700fe1d0405480c1003218e43198031050d01fe2e18544805f00a401a804f01e6170c001813b005e002c000805d081204041ab85e1036602e4082809c80831c4c2f24029800600d42e180ef05b600a2001c0ef006a170c02080030053021c03e810c8007010401a800b0b860004077805d009e000c134802901420f1403f8c6d0fa2318203fc0350b8607840a381091c0100a601a80410b860004027810d01be00a2020c0350016001c2e180ef00ae017402780f3022a045c20383bb074a027c13481130bc21d0407b807f01d606e4020411380021d0c0894117822a03bc01a804f01e6170c204808712360d5c047807d0566002c02e82690bb901f6000804f00fa12141444115806a013c07985c3000203bc1dc81b3038a102405c809d06ae041600980210209044e0548028810f4bb43cf8485010d044637886fb0f290286a928225014104360868cdb19b21f0c668410d821a344c3ee8cfe821b1f143e88cfc821300d4005800100ae01747f8912d01521e948984101a1fa05c488d40fb8f424f6c3e087cf1da903be07d80ef193103ee2e1803481df00d4005800100ba16d48964035800200d4008810f029203bc0b9931f00f503be00080ed802200e206bc10f0f4a052201ac1450f0a1b4c0008035017e193c52680c31232023c60580b90149027e047841f013d033e0088283007103263618acf004d02fe0a2810f0da606bc550409f819a023c238809c810b14d4037d365050d003e05f8001010a121c007801708d2027c03780c31c6a1f143ee87d71c6e388471987b90a760f341e58097041640a2037c001001e03bc08180cd00c6033c3dc804d01020b2c9ed85350e8201bc143409f817e00040428487001e11a404f80c90186033403187b9009a020cada40c9890e01346d8409f817e0004042848708d20ebc06980c3001e0a1c04f8743136e1da49f1832301c1027e71b809f0fa2388429a9364817f0004042848708d2013476880bf078a0ebc6fd80d3018502fe0008085090e))) (q (ReplayFast.packedGroup 6 0x32c06d4013809a000c0098e4f1dae3bec7738ec30fc641ac93b81d11a8d004e02680150f963b8c0098ebe802b013475d8ecd0027038c021400f800636dc0098db303aa1f2c6d44007801a0044000804d00060a1c00282270186003c0038769047e1ee43ff952527c61e54068832b0e5a1cbc2938015078d001e001800d000e030c008804d050e005c0ea81d1039636a46db87cf0f9636c46d9863900e9005e001800d000e030c008804d050e001400983bd0386006493b8d431dde3b3c77587cf1dd218e473c80731db1004e00c8dae801f001400181bd037e06c41128da91b5e1f446db400d800600040518038800b000c002800d06a6000405380a3037a003c0388067045e02bc01c400f8006028c00780e5009600340098405039e07240ea800506a6094c00b801d0bc2030c074801f2a2257b402c401f801e01340098003014600340e481d5003a1784061806300020394002801f0c2e07c4069846900b6074a00fc00f0006028c011401d801a004c2028003039207540de80a3000200141a987432ba645a400480ab0e0a030c07a86af1b4d005e00080030146003c0728603000a094c02580130c7218c4216846508d6005c00480c3011602fa00bc741001a004c202800f000607240ea80a3000a0d4c04d80350186544407480488027000c051800f01ca005c00681c903aa06f4053800506a6346ca138a7b018a01c41f580350bc2180c057902b05125022007c003001a07240ea80a30002001400895d30026003c06285e1263e18e40134013800600340e781d5014e0004002835300e20cbc11980d5002618e4358887c8027001400683530006029c038822f037a019c05684730146000400f400f800a094c001800d03920a0cab284050146004400095d3039e0754002835306e617f431c887d2aba02242f0802500410036000800f0d860032007c02f001e00440138029159e5a7c1658535006100360168001005e003c0088017001a0014001862f0c7203540098033050600ec03c81bf0022007201dc00100061eec3da86b506561c0c0a88527002900ce000802f01da003a009c0050c6a18e4000802f001e004400b800d0006121c567931f085a041c07f801300f2072c05d83cb045e0fb2016c001005e003c006800508e600a431a80cf2aa100a6007802f003f593c013400f803e00bc002800f0c6e18d4178805f0b620514369802f001a000c04583070012030a007c02f012a0034001808b028a01ec36980a70032008c7d283070396030c0078009026610a2011c001021e152c0a286d301161b8c06380a5081e12543cb401f805e007c04580191ed5007e0178003000a007c37180c70c5e022c7ad8f6f0086029421a81cb03a23d946ff8d5b0a5203747b0401f805e02cc3698144801b00bc006800302aa0ffc0e580c50f1237fa006c005000200343dc80790c7200c2006c00d0033000c051800100a5003600180a302aa0ffc0628017000a37e47b5856b07160c1481585e68013023c000817900c6007a002c0030146001400c803b0012095c01180c50186018c00681d5039e151caf684fb257217fc320878f0b9e121c346400d8002008c0b580030146030c04780c500c6007c01d8019000a3b4c006804c8047006400180a30012000400280290dc602ac06380230392070c0e580790a8e151435784fb0a4e019405b40238076000c0028023005a178401981d505823b4a011c0090006028c01486e3003200ec00b80a7000200143dc86a70c8201343018db31b6a01d41e787d7039e0812004c03b0032000c0518001000a0024014804f03960754b17806d057e1aa432180230d661ad2004c03b0006029c0518001000a05ac06280c3011e018c00f82cb03aa073c020861705860024347401f8f721ed41b78161003e03f201dc03b0032000c0518001000a0114028805504ae1b8c01f80ab00ae00f435387b10c82109c058403d800a000c01e85e080af000c05186e3000a072c030802d00660aec02b86410d5637346768dce80c31a9c32080578c060a1a02ac019000600143218645009e17bc0e581d500c201b491082be80a3006401d806e809f0014001805f0392369a022c00301460314061806301d201bc01fc4fb007e1b8c03580e1050d00feaf785ff0c8900ee01d80298032121c00180a7014600a4016824b07120262014c0030146004400c8001000a54c4a3f87bb0f6a034419487010c4a17ec32040198006028c00b8001000a03940088019005200ec01695312ba651fc3dd87b501a20cac38181510a4e00546d08da30fae366201dc0030146000406780c4805b000c00280410396235c6d040298006028c00880010072000c0518011000200142fe95512aba2d649908021005207240e580b72a6201e2014c003014600040028d911b42368c13a87bf02aa1ad46d2402182d6040c06140198006028c05380e5049600640b580c50186008404c85fd050613dcaae81f50199008600180a3018a000407280c300c605ac008802904e200e41e685fd06d25574990803e803300640028003005a00cc0e4802080670014001839503aa1782016c019005a1ce400180a7048e093c051800101ca004400b800507e254c4ae9947f0f761ed4068832b0e06054429380151bc637dc6bf83b5021648da016c003014600040728011002e001401695312ba6) (q (ReplayFast.packedGroup 3 0x440aa8149018a1b340008019021e035ca8c928512c9001e002877d00060de4003800d0222003c00080a301ca053c05f80c300c6002404780830f2a1cb439781a500260ebc069400f8006028c003800d000603940258005000208fc20281cf03aa06f420383bb076e0ef4088800f0036180c9b2838901ce55cc10f8469066600ac01080bd0a561a02007c007001a000c0728005080a06f41dd83b70c060e24a04821908ca094c023400d80060004051800703224c7c0a4807b02e6043a003c003014600340558379000a00440888287009a001c0bc806301d20024047879501061cb4397800f0026101c01b840501ea) (ReplayFast.packedGroup 1 0x10016000a000c005000244ca002c05d000704c4000c00301460014003879f0efa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41410 : (runProg 6 (evenMask 217) (s41410,get4 s41410 0) p41410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h80 h85 h100 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R (R Z6072 u6 6) u70 70),(R u1 Z3 1)⟩,⟨Z906,Z4122,Z7789,Z906⟩,⟨(R u24 Z1624 24),Z4668,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u116 Z2582 116),Z5147,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z188,Z3593,(R (R Z6723 u6 6) u70 70),Z188⟩,⟨(R u24 Z1110 24),Z4260,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1904 101),(R Z4788 u8 8),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,Z5350,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3775,(R (R Z6924 u6 6) u70 70),Z512⟩,⟨Z1352,Z4398,Z1352,Z1352⟩,⟨(R u108 Z2157 108),(R Z4889 u8 8),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2939 121),Z5529,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,(R Z3992 u8 8),Z7238,Z724⟩,⟨Z1504,Z4538,Z1504,Z1504⟩,⟨Z2388,Z5064,Z2388,Z2388⟩,⟨(R u46 Z3166 46),(R Z5759 u100 100),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,Z6102,(R u65 Z26 65)⟩,⟨Z935,Z4156,Z935,Z935⟩,⟨(R Z1734 u38 38),Z4704,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2627 116),Z5174,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z336,Z3639,Z6762,Z336⟩,⟨(R u21 Z1160 21),Z4294,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1985 101),(R Z4810 u8 8),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2830,Z5413,Z2830,Z2830⟩⟩,⟨⟨(R Z586 u16 16),Z3816,(R (R Z6987 u6 6) u70 70),(R Z586 u16 16)⟩,⟨(R u91 Z1382 91),Z4434,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2203 108),Z4910,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),(R Z5608 u100 100),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4022 u8 8),Z7317,(R u80 Z760 80)⟩,⟨Z1526,(R Z4572 u100 100),Z1526,Z1526⟩,⟨Z2425,Z5085,Z2425,Z2425⟩,⟨Z3211,Z5833,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z6370,(R u65 Z63 65)⟩,⟨Z989,Z4192,Z989,Z989⟩,⟨(R Z1812 u100 100),(R Z4735 u8 8),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z5204,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3689,Z6858,(R u1 Z424 1)⟩,⟨(R u24 Z1212 24),Z4328,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z4836 u8 8),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2858,Z5441,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z607 108),Z3854,(R (R Z7013 u6 6) u70 70),(R u108 Z607 108)⟩,⟨(R u27 Z1400 27),Z4468,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),Z4953,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z5670 u100 100),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4051,Z7522,(R u80 Z813 80)⟩,⟨Z1544,Z4604,Z1544,Z1544⟩,⟨(R u80 Z2470 80),Z5106,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3266,(R (R Z5956 u6 6) u70 70),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R Z6598 u128 128),(R u65 Z117 65)⟩,⟨(R u21 Z1044 21),Z4228,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1885 37),(R Z4761 u8 8),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z5253,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z475,Z3743,(R (R Z6899 u6 6) u70 70),Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4364,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2086,(R (R Z4865 u8 8) u100 100),Z2086,Z2086⟩,⟨(R u116 Z2897 116),Z5474,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z665,Z3885,Z7119,Z665⟩,⟨(R u21 Z1455 21),Z4506,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2322 101),Z5027,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z5723,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z829 80),Z4088,Z7736,(R u80 Z829 80)⟩,⟨(R u27 Z1571 27),Z4640,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2561,Z5125,Z2561,Z2561⟩,⟨Z3282,(R (R Z6038 u6 6) u70 70),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R (R Z6089 u6 6) u70 70),(R u1 Z11 1)⟩,⟨Z914,Z4130,Z7809,Z914⟩,⟨(R (R Z1654 u88 88) u128 128),Z4676,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2586,(R Z5153 u100 100),Z2586,Z2586⟩⟩,⟨⟨(R Z192 u100 100),Z3599,(R (R (R Z6730 u6 6) u70 70) u128 128),(R Z192 u100 100)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4268,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R (R Z1957 u70 70) u110 110),(R Z4793 u8 8),(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨Z2802,Z5366,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z528 27),Z3782,(R (R (R Z6931 u6 6) u70 70) u128 128),(R u27 Z528 27)⟩,⟨Z1356,Z4406,Z1356,Z1356⟩,⟨(R Z2168 u110 110),(R Z4898 u8 8),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2944 121),Z5569,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z744,(R Z3998 u8 8),Z7252,Z744⟩,⟨Z1508,Z4546,Z1508,Z1508⟩,⟨Z2398,Z5068,Z2398,Z2398⟩,⟨(R u46 Z3174 46),(R Z5772 u100 100),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,Z6162,(R u65 Z30 65)⟩,⟨(R u27 Z951 27),Z4166,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1759 u100 100),Z4712,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2675 116),Z5178,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z349,Z3645,Z6796,Z349⟩,⟨(R (R Z1195 u85 85) u88 88),Z4302,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),(R (R Z4816 u8 8) u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2838,Z5417,Z2838,Z2838⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3822,(R (R Z6992 u6 6) u70 70),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z4444,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2250 108),Z4916,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2976 121),Z5630,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,(R Z4030 u8 8),Z7353,Z768⟩,⟨Z1530,(R Z4580 u100 100),Z1530,Z1530⟩,⟨Z2431,Z5091,Z2431,Z2431⟩,⟨Z3233,Z5850,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,Z6496,(R u65 Z70 65)⟩,⟨(R u24 Z1000 24),Z4202,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1817,(R Z4744 u8 8),Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z5216,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3694,(R Z6877 u128 128),(R u65 Z441 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4336,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2053,(R Z4845 u8 8),Z2053,Z2053⟩,⟨(R u24 Z2863 24),Z5452,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z618,Z3861,(R (R Z7029 u6 6) u70 70),Z618⟩,⟨(R u27 Z1404 27),(R Z4476 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z4979,Z2276,Z2276⟩,⟨Z3052,Z5691,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z817 80),Z4062,Z7529,(R u80 Z817 80)⟩,⟨Z1548,Z4612,Z1548,Z1548⟩,⟨(R u57 Z2493 57),Z5110,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3270,Z5992,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R Z6688 u128 128),(R u65 Z127 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4236,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R Z4765 u8 8),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2766,(R Z5273 u100 100),Z2766,Z2766⟩⟩,⟨⟨Z491,Z3749,(R (R Z6906 u6 6) u70 70),Z491⟩,⟨Z1324,Z4372,Z1324,Z1324⟩,⟨(R u121 Z2102 121),(R Z4872 u8 8),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2917 57),Z5490,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z670,Z3892,Z7140,Z670⟩,⟨Z1476,(R Z4514 u100 100),Z1476,Z1476⟩,⟨(R u46 Z2335 46),Z5038,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3132 121),Z5735,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4098,Z7743,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1585 91),Z4648,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2565 u52 52),Z5131,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3288,(R (R Z6048 u6 6) u70 70),Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R Z6093 u6 6) u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z4136,(R Z7816 u128 128),Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4684,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,Z5161,Z2606,Z2606⟩⟩,⟨⟨Z300,Z3614,Z6743,Z300⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4276 u100 100),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z1961 37),(R Z4800 u8 8),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,(R Z5376 u100 100),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3787,(R (R Z6951 u6 6) u70 70),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),Z4414,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2188,(R Z4902 u8 8),Z2188,Z2188⟩,⟨(R u57 Z2948 57),(R Z5588 u100 100),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4006 u8 8),Z7262,(R u80 Z751 80)⟩,⟨Z1512,(R Z4554 u100 100),Z1512,Z1512⟩,⟨Z2406,Z5073,Z2406,Z2406⟩,⟨Z3193,(R Z5786 u100 100),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3447,Z6194,(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4176,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,Z4720,Z1763,Z1763⟩,⟨(R u116 Z2682 116),Z5184,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z386,Z3658,Z6839,Z386⟩,⟨(R Z1199 u88 88),Z4310,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1999 101),(R Z4822 u8 8),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,Z5424,Z2847,Z2847⟩⟩,⟨⟨(R u108 Z595 108),Z3829,(R (R Z6999 u6 6) u70 70),(R u108 Z595 108)⟩,⟨(R u91 Z1391 91),Z4452,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),Z4922,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z5648,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z805 80),(R Z4036 u8 8),Z7367,(R u80 Z805 80)⟩,⟨Z1536,(R Z4588 u100 100),Z1536,Z1536⟩,⟨Z2435,Z5098,Z2435,Z2435⟩,⟨Z3252,Z5869,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z6538,(R u1 Z89 1)⟩,⟨(R Z1013 u52 52),Z4212,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1831,(R Z4753 u8 8),Z1831,Z1831⟩,⟨(R u37 Z2712 37),Z5227,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z455,Z3713,(R (R Z6885 u6 6) u70 70),Z455⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4348,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2060 u100 100),(R Z4852 u8 8),(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨Z2873,Z5460,Z2873,Z2873⟩⟩,⟨⟨Z628,Z3866,(R (R (R Z7036 u6 6) u70 70) u128 128),Z628⟩,⟨(R u91 Z1424 91),Z4488,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z4997,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R (R Z3077 u44 44) u52 52),Z5700,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z821 80),Z4070,Z7694,(R u80 Z821 80)⟩,⟨Z1553,Z4620,Z1553,Z1553⟩,⟨Z2537,Z5114,Z2537,Z2537⟩,⟨Z3274,Z6022,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z6710 u128 128),Z141⟩,⟨Z1095,Z4244,Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R Z4777 u8 8),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2777 u38 38),Z5293,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z501,Z3756,(R (R Z6912 u6 6) u70 70),Z501⟩,⟨Z1331,(R Z4382 u100 100),Z1331,Z1331⟩,⟨(R u46 Z2122 46),(R Z4881 u8 8),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2930 121),Z5500,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z681 46),(R Z3978 u8 8),Z7178,(R u46 Z681 46)⟩,⟨(R Z1495 u85 85),Z4522,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2345 46),Z5052,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3142 121),Z5747,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z887,Z4106,Z7761,Z887⟩,⟨(R u91 Z1592 91),Z4656,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2571 116),Z5136,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3319,(R (R Z6064 u6 6) u70 70),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,(R (R (R Z6097 u6 6) u70 70) u128 128),(R u65 Z22 65)⟩,⟨Z931,Z4148,Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4692,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2619 u52 52),Z5167,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3632,Z6748,(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1155 24),Z4286,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1971 37),(R Z4806 u8 8),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,Z5400,Z2821,Z2821⟩⟩,⟨⟨Z560,Z3810,(R (R (R Z6958 u6 6) u70 70) u128 128),Z560⟩,⟨(R u91 Z1378 91),Z4422,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),Z4906,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2952 57),Z5596,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4014 u8 8),Z7285,(R u80 Z755 80)⟩,⟨Z1518,(R Z4564 u100 100),Z1518,Z1518⟩,⟨Z2416,Z5077,Z2416,Z2416⟩,⟨(R (R Z3207 u110 110) u128 128),Z5812,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z6276,(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4184,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,Z4728,Z1787,Z1787⟩,⟨(R u116 Z2691 116),Z5190,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z406,Z3665,Z6851,Z406⟩,⟨(R u24 Z1205 24),Z4318,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2028,(R Z4827 u8 8),Z2028,Z2028⟩,⟨Z2854,Z5431,Z2854,Z2854⟩⟩,⟨⟨(R u80 Z603 80),Z3837,(R (R Z7006 u6 6) u70 70),(R u80 Z603 80)⟩,⟨(R u27 Z1396 27),Z4460,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z4945,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z5661,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4044 u8 8),Z7512,(R u80 Z809 80)⟩,⟨Z1540,Z4596,Z1540,Z1540⟩,⟨(R u46 Z2449 46),Z5102,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3260 u128 128),(R (R Z5879 u6 6) u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z6589,(R u1 Z100 1)⟩,⟨(R u116 Z1030 116),Z4220,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1879 37),(R Z4757 u8 8),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5245,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z463,Z3721,(R (R Z6892 u6 6) u70 70),Z463⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4356,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2064,(R Z4857 u8 8),Z2064,Z2064⟩,⟨(R Z2880 u52 52),(R Z5466 u100 100),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z642 u5 5),Z3879,Z7059,(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z4498,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z5005,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z5713 u100 100),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z825 80),Z4080,Z7702,(R u80 Z825 80)⟩,⟨(R u27 Z1564 27),Z4628,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2551,Z5120,Z2551,Z2551⟩,⟨Z3278,(R (R Z6031 u6 6) u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3578,(R (R Z6717 u6 6) u70 70),(R Z164 u8 8)⟩,⟨(R u21 Z1102 21),Z4252,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),(R Z4783 u8 8),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2790,Z5320,Z2790,Z2790⟩⟩,⟨⟨Z508,Z3761,(R (R Z6918 u6 6) u70 70),Z508⟩,⟨Z1347,Z4390,Z1347,Z1347⟩,⟨(R Z2141 u44 44),(R Z4885 u8 8),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),Z5506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z3986 u8 8),(R Z7187 u128 128),(R u80 Z700 80)⟩,⟨Z1500,Z4530,Z1500,Z1500⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5059,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3150 121),Z5751,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z898,Z4114,Z7773,Z898⟩,⟨Z1603,Z4662,Z1603,Z1603⟩,⟨(R u116 Z2578 116),Z5141,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3327,(R (R Z6068 u6 6) u70 70),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R (R Z6081 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z909,Z4124,(R Z7790 u128 128),Z909⟩,⟨(R Z1629 u16 16),Z4670,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2583 116),(R Z5148 u100 100),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3595,(R (R Z6726 u6 6) u70 70),(R Z189 u100 100)⟩,⟨Z1139,Z4262,Z1139,Z1139⟩,⟨(R u101 Z1932 101),(R (R Z4789 u8 8) u100 100),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2799,Z5357,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z515 27),Z3776,(R (R Z6927 u6 6) u70 70),(R u27 Z515 27)⟩,⟨Z1353,Z4400,Z1353,Z1353⟩,⟨(R u108 Z2158 108),(R Z4890 u8 8),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2940 121),Z5535,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z738,(R Z3994 u8 8),Z7239,Z738⟩,⟨Z1505,Z4540,Z1505,Z1505⟩,⟨Z2389,Z5065,Z2389,Z2389⟩,⟨(R u46 Z3170 46),(R Z5768 u100 100),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,Z6114,(R u65 Z27 65)⟩,⟨Z936,Z4158,Z936,Z936⟩,⟨(R Z1735 u38 38),Z4706,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2630 116),Z5175,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z345,Z3641,Z6769,Z345⟩,⟨(R u21 Z1164 21),Z4296,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1986 101),(R Z4811 u8 8),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2831,Z5414,Z2831,Z2831⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3817,(R (R Z6989 u6 6) u70 70),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z4436,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z4912,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2973 121),(R Z5610 u100 100),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,(R Z4024 u8 8),(R Z7319 u128 128),Z761⟩,⟨Z1527,(R Z4574 u100 100),Z1527,Z1527⟩,⟨Z2427,Z5086,Z2427,Z2427⟩,⟨Z3214,Z5847,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z6394,(R u65 Z64 65)⟩,⟨(R u24 Z990 24),Z4194,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1813 u100 100),(R Z4736 u8 8),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z5208,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z429,Z3690,Z6860,Z429⟩,⟨(R u24 Z1214 24),(R Z4330 u100 100),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z4838 u8 8),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2859,Z5442,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z608 80),Z3858,(R (R Z7014 u6 6) u70 70),(R u80 Z608 80)⟩,⟨(R u27 Z1401 27),Z4470,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z4959,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z5688,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z814 80),Z4052,Z7523,(R u80 Z814 80)⟩,⟨Z1545,Z4606,Z1545,Z1545⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5107,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3267,Z5962,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,Z6617,(R u65 Z118 65)⟩,⟨(R u21 Z1055 21),Z4230,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z4762 u8 8),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),Z5255,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z478,Z3745,(R (R (R Z6900 u6 6) u70 70) u128 128),Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z4866 u8 8) u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2909 u88 88) u128 128),Z5478,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z666,Z3887,Z7128,Z666⟩,⟨(R u21 Z1461 21),Z4508,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2325 u110 110),Z5029,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3117 57),Z5724,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z830,Z4090,Z7738,Z830⟩,⟨(R u27 Z1572 27),Z4642,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2562 u52 52),Z5127,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3283,(R (R Z6045 u6 6) u70 70),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z6090 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z920,Z4132,Z7810,Z920⟩,⟨Z1659,Z4678,Z1659,Z1659⟩,⟨Z2587,(R Z5155 u100 100),Z2587,Z2587⟩⟩,⟨⟨(R Z193 u100 100),Z3602,Z6731,(R Z193 u100 100)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4270,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1958,(R Z4795 u8 8),Z1958,Z1958⟩,⟨Z2803,Z5369,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z531 27),Z3783,(R (R Z6948 u6 6) u70 70),(R u27 Z531 27)⟩,⟨Z1357,Z4408,Z1357,Z1357⟩,⟨Z2170,(R Z4899 u8 8),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z5582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4000 u8 8),Z7254,(R Z745 u16 16)⟩,⟨Z1509,Z4548,Z1509,Z1509⟩,⟨Z2401,Z5070,Z2401,Z2401⟩,⟨(R u46 Z3175 46),(R Z5773 u100 100),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z6166 u128 128),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4168,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1760 u100 100),Z4714,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2677 116),Z5180,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z350,Z3649,Z6797,Z350⟩,⟨(R (R Z1196 u85 85) u88 88),Z4304,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R Z4819 u8 8),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,Z5418,Z2839,Z2839⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3823,(R (R Z6993 u6 6) u70 70),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4446,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),Z4917,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),Z5634,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,(R Z4032 u8 8),Z7354,Z770⟩,⟨Z1531,(R Z4582 u100 100),Z1531,Z1531⟩,⟨Z2432,(R Z5092 u100 100),Z2432,Z2432⟩,⟨Z3234,Z5851,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,Z6498,(R u65 Z71 65)⟩,⟨(R u24 Z1001 24),Z4204,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,(R Z4747 u8 8),Z1819,Z1819⟩,⟨(R u37 Z2706 37),Z5217,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3696,Z6881,(R u65 Z443 65)⟩,⟨(R u24 Z1223 24),Z4342,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2057,(R Z4846 u8 8),Z2057,Z2057⟩,⟨Z2867,(R Z5454 u100 100),Z2867,Z2867⟩⟩,⟨⟨Z619,Z3862,(R (R (R Z7030 u6 6) u70 70) u128 128),Z619⟩,⟨(R u91 Z1421 91),Z4480,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z4984,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3073 u44 44) u52 52),Z5693,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z818 80),Z4064,Z7541,(R u80 Z818 80)⟩,⟨Z1549,Z4614,Z1549,Z1549⟩,⟨(R u57 Z2499 57),Z5111,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3271,Z5993,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,Z6702,(R u65 Z129 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4238,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),(R Z4766 u8 8),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,Z5278,Z2771,Z2771⟩⟩,⟨⟨Z497,Z3750,(R (R Z6907 u6 6) u70 70),Z497⟩,⟨Z1328,Z4376,Z1328,Z1328⟩,⟨(R u121 Z2106 121),(R Z4874 u8 8),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),Z5491,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z671,Z3959,Z7142,Z671⟩,⟨Z1483,(R Z4516 u100 100),Z1483,Z1483⟩,⟨(R u46 Z2339 46),Z5039,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3136 121),Z5736,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4100,Z7745,(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z4650,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2567 u52 52),Z5132,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3290,(R (R Z6058 u6 6) u70 70),Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R (R Z6094 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z926,Z4138,(R Z7848 u128 128),Z926⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4686,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2615 u52 52),Z5162,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z317,Z3616,Z6745,Z317⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4278,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1962 37),(R Z4801 u8 8),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,(R Z5378 u100 100),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R (R Z6954 u6 6) u70 70),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),Z4416,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2193 u44 44),(R Z4903 u8 8),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2949 57),Z5591,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4008 u8 8),Z7263,(R u80 Z752 80)⟩,⟨Z1513,(R Z4556 u100 100),Z1513,Z1513⟩,⟨Z2407,Z5074,Z2407,Z2407⟩,⟨Z3202,(R Z5787 u100 100),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3449,Z6198,Z35⟩,⟨(R u91 Z971 91),Z4178,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z4722,Z1765,Z1765⟩,⟨(R u116 Z2684 116),Z5187,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u80 Z388 80),Z3660,Z6840,(R u80 Z388 80)⟩,⟨(R Z1200 u85 85),Z4312,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),(R Z4823 u8 8),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,Z5428,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z596 80),Z3830,(R (R (R Z7000 u6 6) u70 70) u128 128),(R u80 Z596 80)⟩,⟨(R u91 Z1393 91),Z4454,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z4925,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),Z5650,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4038 u8 8),Z7368,(R u80 Z806 80)⟩,⟨Z1537,Z4590,Z1537,Z1537⟩,⟨(R u46 Z2437 46),Z5099,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3257,Z5870,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,Z6562,(R u1 Z90 1)⟩,⟨(R u116 Z1019 116),(R Z4214 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z4754 u8 8),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u37 Z2714 37),Z5228,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z459,Z3716,(R (R Z6887 u6 6) u70 70),Z459⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4352,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2061,(R Z4853 u8 8),Z2061,Z2061⟩,⟨(R u24 Z2874 24),Z5461,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z630,Z3868,Z7037,Z630⟩,⟨(R u91 Z1425 91),Z4490,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2287 37),Z4998,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z5705,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z822 80),Z4072,Z7695,(R u80 Z822 80)⟩,⟨(R u27 Z1554 27),Z4622,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z5115,Z2541,Z2541⟩,⟨Z3275,Z6024,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z161,Z3574,(R (R Z6713 u6 6) u70 70),Z161⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4246,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1896 101),(R Z4780 u8 8),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u38 38),Z5294,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z504,Z3757,(R (R Z6914 u6 6) u70 70),Z504⟩,⟨Z1332,(R Z4384 u100 100),Z1332,Z1332⟩,⟨(R u46 Z2134 46),(R Z4882 u8 8),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2931 121),Z5503,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 Z690 46),(R Z3980 u8 8),Z7180,(R u46 Z690 46)⟩,⟨Z1496,Z4524,Z1496,Z1496⟩,⟨(R u46 Z2348 46),Z5054,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3143 121),Z5748,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z888,Z4108,Z7766,Z888⟩,⟨(R u91 Z1596 91),Z4658,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z5137,Z2573,Z2573⟩,⟨Z3321,(R (R Z6065 u6 6) u70 70),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R (R Z6098 u6 6) u70 70) u128 128),(R u65 Z23 65)⟩,⟨Z932,(R Z4150 u100 100),Z932,Z932⟩,⟨Z1712,Z4696,Z1712,Z1712⟩,⟨(R u116 Z2621 116),Z5171,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3633,Z6754,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1156 24),Z4288,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z1972 37),(R Z4807 u8 8),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,Z5401,Z2824,Z2824⟩⟩,⟨⟨Z565,Z3811,(R (R Z6982 u6 6) u70 70),Z565⟩,⟨(R u91 Z1379 91),Z4426,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z4907,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),Z5601,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4016 u8 8),Z7290,(R u80 Z757 80)⟩,⟨Z1519,(R Z4566 u100 100),Z1519,Z1519⟩,⟨Z2418,Z5081,Z2418,Z2418⟩,⟨(R (R Z3208 u110 110) u128 128),Z5813,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z6362,(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z4186,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,Z4730,Z1788,Z1788⟩,⟨(R u116 (R Z2694 u100 100) 116),Z5191,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3666,Z6853,(R u1 Z411 1)⟩,⟨(R u24 Z1206 24),Z4320,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2032 u38 38),(R (R Z4828 u8 8) u100 100),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2855,Z5432,Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3839,(R (R Z7007 u6 6) u70 70),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1397 27),Z4462,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2268 108),Z4947,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z5666 u100 100),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4046 u8 8),Z7517,(R u80 Z810 80)⟩,⟨Z1541,Z4598,Z1541,Z1541⟩,⟨(R (R Z2460 u16 16) u44 44),Z5103,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R Z3262 u128 128),(R (R Z5953 u6 6) u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,Z6590,(R u1 Z101 1)⟩,⟨(R u116 Z1031 116),Z4222,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1880 37),(R (R Z4758 u8 8) u100 100),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R Z5248 u100 100),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z471,Z3722,(R (R Z6893 u6 6) u70 70),Z471⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4358,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),(R Z4858 u8 8),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2886 116),(R Z5469 u100 100),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z643 u5 5),Z3880,Z7087,(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z4500,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z5010,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z5715 u100 100),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z826 80),(R Z4082 u100 100),(R Z7704 u128 128),(R u80 Z826 80)⟩,⟨(R u27 Z1565 27),Z4634,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2558,Z5121,Z2558,Z2558⟩,⟨Z3279,(R (R Z6032 u6 6) u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3579,(R (R Z6720 u6 6) u70 70),(R Z166 u8 8)⟩,⟨(R u21 Z1104 21),Z4254,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),(R Z4784 u8 8),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,Z5323,Z2792,Z2792⟩⟩,⟨⟨Z509,Z3762,(R (R Z6921 u6 6) u70 70),Z509⟩,⟨Z1348,Z4392,Z1348,Z1348⟩,⟨(R u108 Z2145 108),(R Z4886 u8 8),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2935 121),Z5507,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z703,(R Z3987 u8 8),Z7204,Z703⟩,⟨Z1501,Z4532,Z1501,Z1501⟩,⟨(R u46 (R Z2354 u38 38) 46),Z5060,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3155,Z5752,Z3155,Z3155⟩⟩,⟨⟨Z901,Z4116,Z7774,Z901⟩,⟨Z1606,Z4664,Z1606,Z1606⟩,⟨(R u116 Z2579 116),Z5144,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3331,(R (R Z6069 u6 6) u70 70),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R (R Z6082 u6 6) u70 70),(R u1 Z9 1)⟩,⟨Z910,Z4126,(R Z7795 u128 128),Z910⟩,⟨(R u80 Z1635 80),Z4672,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2584,(R Z5150 u100 100),Z2584,Z2584⟩⟩,⟨⟨(R Z190 u100 100),Z3596,(R (R Z6728 u6 6) u70 70),(R Z190 u100 100)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4264,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1934 101),(R Z4791 u8 8),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,Z5358,Z2800,Z2800⟩⟩,⟨⟨(R u27 Z518 27),Z3778,(R (R Z6929 u6 6) u70 70),(R u27 Z518 27)⟩,⟨Z1354,Z4402,Z1354,Z1354⟩,⟨(R u108 Z2159 108),(R Z4892 u8 8),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2941 121),Z5538,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,(R Z3995 u8 8),Z7243,Z739⟩,⟨Z1506,Z4542,Z1506,Z1506⟩,⟨Z2392,Z5066,Z2392,Z2392⟩,⟨(R u46 Z3172 46),(R Z5770 u100 100),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,Z6130,(R u65 Z28 65)⟩,⟨(R u27 Z941 27),Z4162,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z4708,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,Z5176,Z2646,Z2646⟩⟩,⟨⟨Z347,Z3642,Z6777,Z347⟩,⟨Z1193,Z4298,Z1193,Z1193⟩,⟨(R u101 Z1987 101),(R Z4813 u8 8),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2834,Z5415,Z2834,Z2834⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3818,(R (R Z6990 u6 6) u70 70),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4438,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2209,Z4913,Z2209,Z2209⟩,⟨(R u121 Z2974 121),(R Z5615 u100 100),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,(R Z4026 u8 8),Z7343,Z764⟩,⟨Z1528,(R Z4576 u100 100),Z1528,Z1528⟩,⟨Z2429,Z5087,Z2429,Z2429⟩,⟨Z3219,Z5848,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z6398 u128 128),(R u65 Z65 65)⟩,⟨Z992,Z4196,Z992,Z992⟩,⟨(R Z1814 u100 100),(R Z4737 u8 8),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z5209,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3691,(R Z6862 u128 128),(R u65 Z434 65)⟩,⟨(R u24 Z1216 24),(R Z4332 u100 100),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2047,(R (R Z4839 u8 8) u100 100),Z2047,Z2047⟩,⟨Z2861,Z5443,Z2861,Z2861⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3859,(R (R (R Z7015 u6 6) u70 70) u128 128),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1402 27),Z4472,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z4962,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z5689,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4058,Z7526,(R u80 Z815 80)⟩,⟨Z1546,Z4608,Z1546,Z1546⟩,⟨Z2488,Z5108,Z2488,Z2488⟩,⟨Z3268,Z5989,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z6618,(R u65 Z125 65)⟩,⟨(R u21 Z1060 21),Z4232,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1889 101),(R Z4763 u8 8),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,Z5256,Z2753,Z2753⟩⟩,⟨⟨Z481,Z3746,(R (R Z6901 u6 6) u70 70),Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4368,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),(R (R Z4867 u8 8) u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z5479,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z668,Z3888,Z7129,Z668⟩,⟨(R u21 Z1467 21),Z4510,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 Z2330 46),Z5034,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3118 57),Z5730,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4094,Z7739,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),Z4644,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2563 u52 52),(R Z5128 u100 100),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3284,(R (R Z6046 u6 6) u70 70),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R (R Z6091 u6 6) u70 70),(R u1 Z16 1)⟩,⟨Z921,Z4134,(R Z7811 u128 128),Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4680,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,Z5158,Z2592,Z2592⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3604,Z6738,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4272,Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R Z4796 u8 8),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2804,Z5371,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z532 27),Z3784,(R (R Z6949 u6 6) u70 70),(R u27 Z532 27)⟩,⟨Z1358,Z4410,Z1358,Z1358⟩,⟨Z2181,(R Z4900 u8 8),Z2181,Z2181⟩,⟨Z2946,Z5584,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R Z4002 u8 8),Z7255,(R Z747 u16 16)⟩,⟨Z1510,Z4550,Z1510,Z1510⟩,⟨Z2403,Z5071,Z2403,Z2403⟩,⟨(R u46 Z3178 46),(R Z5784 u100 100),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,Z6170,(R u65 Z32 65)⟩,⟨(R u27 Z956 27),Z4172,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1761 u100 100),Z4716,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2678 116),Z5181,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z352,Z3651,Z6798,Z352⟩,⟨(R (R Z1197 u85 85) u88 88),Z4306,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),(R Z4820 u8 8),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2840,Z5419,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z592 80),Z3824,(R (R Z6996 u6 6) u70 70),(R u80 Z592 80)⟩,⟨(R u91 Z1389 91),Z4448,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),Z4918,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2978 121),Z5636,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z776,(R Z4034 u8 8),Z7360,Z776⟩,⟨Z1533,(R Z4584 u100 100),Z1533,Z1533⟩,⟨Z2433,Z5093,Z2433,Z2433⟩,⟨Z3236,Z5852,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3514,Z6534,(R Z87 u70 70)⟩,⟨Z1003,Z4206,Z1003,Z1003⟩,⟨Z1822,(R Z4751 u8 8),Z1822,Z1822⟩,⟨(R u37 Z2708 37),Z5218,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3701,(R Z6883 u128 128),(R u65 Z447 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4344,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2058 u100 100),(R Z4847 u8 8),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u24 Z2868 24),Z5455,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z621,Z3863,(R (R Z7034 u6 6) u70 70),Z621⟩,⟨(R u91 Z1422 91),Z4484,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z4989,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3074 u52 52),Z5696,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z819 80),Z4066,Z7543,(R u80 Z819 80)⟩,⟨Z1550,Z4616,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z5112,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3272,Z5994,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z6704,(R u65 Z130 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4240,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),(R Z4767 u8 8),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2774 u38 38),Z5285,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z498,Z3752,(R (R Z6908 u6 6) u70 70),Z498⟩,⟨Z1329,Z4378,Z1329,Z1329⟩,⟨Z2112,(R Z4876 u8 8),Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z5492,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z677,(R Z3974 u8 8),(R Z7166 u128 128),Z677⟩,⟨Z1489,Z4518,Z1489,Z1489⟩,⟨(R u46 Z2341 46),Z5040,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3137 121),Z5737,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4102,Z7746,(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z4652,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2568 116),Z5133,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3317,(R (R Z6061 u6 6) u70 70),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R (R Z6095 u6 6) u70 70),(R u65 Z20 65)⟩,⟨Z927,Z4140,(R Z7852 u128 128),Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4688,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2616 u52 52),Z5163,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3619,Z6746,(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4280,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1969 37),(R Z4802 u8 8),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,(R Z5380 u100 100),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z557 91),Z3791,(R (R Z6956 u6 6) u70 70),(R u91 Z557 91)⟩,⟨(R u27 Z1374 27),Z4418,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2194 u44 44),Z4904,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2950 57),Z5593,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4010 u8 8) u100 100),Z7267,(R u80 Z753 80)⟩,⟨Z1515,(R Z4560 u100 100),Z1515,Z1515⟩,⟨Z2411,Z5075,Z2411,Z2411⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z5788 u100 100),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z6202,(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4180,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,Z4724,Z1773,Z1773⟩,⟨(R u116 Z2686 116),Z5188,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u80 Z397 80),Z3661,(R Z6847 u128 128),(R u80 Z397 80)⟩,⟨(R u24 Z1202 24),Z4314,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2009,(R Z4825 u8 8),Z2009,Z2009⟩,⟨Z2852,Z5429,Z2852,Z2852⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3833,(R (R Z7001 u6 6) u70 70),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1394,Z4456,Z1394,Z1394⟩,⟨(R u108 Z2261 108),Z4930,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2982 121),Z5656,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4040 u8 8),Z7372,(R u80 Z807 80)⟩,⟨Z1538,Z4592,Z1538,Z1538⟩,⟨(R u46 Z2438 46),Z5100,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3258 u128 128),Z5871,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z6564,(R u1 Z92 1)⟩,⟨(R u116 Z1025 116),(R Z4216 u100 100),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z4755 u8 8),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5235,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z460,Z3718,(R (R Z6890 u6 6) u70 70),Z460⟩,⟨Z1254,Z4354,Z1254,Z1254⟩,⟨(R Z2062 u100 100),(R Z4855 u8 8),(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u24 Z2875 24),Z5462,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z639 u5 5),Z3873,Z7043,(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),Z4492,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2290 37),Z5000,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u116 Z3093 116),(R Z5708 u100 100),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z823 80),Z4074,(R Z7696 u128 128),(R u80 Z823 80)⟩,⟨(R u27 Z1559 27),Z4624,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,(R Z5117 u100 100),Z2547,Z2547⟩,⟨Z3276,(R (R Z6029 u6 6) u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R (R Z6714 u6 6) u70 70),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4248,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1897 101),(R Z4781 u8 8),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2779 u38 38),Z5295,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z506,Z3758,(R (R Z6915 u6 6) u70 70),Z506⟩,⟨Z1344,Z4386,Z1344,Z1344⟩,⟨(R u46 Z2135 46),(R Z4883 u8 8),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2932 121),Z5504,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R Z3982 u8 8),Z7183,(R (R Z692 u6 6) u16 16)⟩,⟨(R Z1498 u85 85),Z4526,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5055,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3144 121),Z5749,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z894,Z4110,(R Z7768 u128 128),Z894⟩,⟨(R u91 Z1597 91),Z4659,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,(R Z5138 u100 100),Z2574,Z2574⟩,⟨Z3323,(R (R Z6066 u6 6) u70 70),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R (R Z6099 u6 6) u70 70) u128 128),(R u65 Z24 65)⟩,⟨Z933,(R Z4152 u100 100),Z933,Z933⟩,⟨Z1726,Z4698,Z1726,Z1726⟩,⟨(R u116 Z2623 116),Z5172,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z331,Z3635,Z6755,Z331⟩,⟨(R u24 Z1157 24),Z4290,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1973 37),(R Z4808 u8 8),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,Z5402,Z2827,Z2827⟩⟩,⟨⟨Z567,Z3813,(R (R Z6983 u6 6) u70 70),Z567⟩,⟨(R u91 Z1380 91),Z4428,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),Z4908,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2954 57),Z5604,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4018 u8 8),Z7310,(R u80 Z758 80)⟩,⟨Z1520,(R Z4568 u100 100),Z1520,Z1520⟩,⟨Z2420,Z5083,Z2420,Z2420⟩,⟨(R Z3209 u110 110),Z5816,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6364,(R u1 Z44 1)⟩,⟨(R u91 Z982 91),Z4188,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,Z4732,Z1789,Z1789⟩,⟨(R u116 Z2695 116),Z5192,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3668,Z6854,(R u1 Z415 1)⟩,⟨(R u24 Z1208 24),Z4324,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z4831 u8 8),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2856,Z5439,Z2856,Z2856⟩⟩,⟨⟨Z605,Z3840,(R (R (R Z7008 u6 6) u70 70) u128 128),Z605⟩,⟨(R u27 Z1398 27),Z4464,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z4948,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z5667 u100 100),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4048 u8 8),Z7519,(R u80 Z811 80)⟩,⟨Z1542,Z4600,Z1542,Z1542⟩,⟨(R u108 Z2466 108),Z5104,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3263,(R (R Z5954 u6 6) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,Z6591,(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),Z4224,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1882 37),(R Z4759 u8 8),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2732 101),Z5251,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z472,Z3724,(R (R Z6896 u6 6) u70 70),Z472⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4360,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2070 57),(R (R Z4861 u8 8) u100 100),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2888,(R Z5471 u100 100),Z2888,Z2888⟩⟩,⟨⟨(R Z644 u5 5),Z3881,Z7093,(R Z644 u5 5)⟩,⟨Z1446,Z4502,Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z5011,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),(R Z5716 u100 100),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z827 80),(R Z4084 u100 100),Z7709,(R u80 Z827 80)⟩,⟨(R u27 Z1566 27),Z4636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2559,Z5122,Z2559,Z2559⟩,⟨Z3280,(R (R Z6034 u6 6) u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3589,(R (R Z6721 u6 6) u70 70),(R Z167 u8 8)⟩,⟨(R u24 Z1106 24),Z4256,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1902 101),(R Z4785 u8 8),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,Z5333,Z2794,Z2794⟩⟩,⟨⟨Z510,Z3763,(R (R Z6922 u6 6) u70 70),Z510⟩,⟨Z1350,Z4394,Z1350,Z1350⟩,⟨(R u108 Z2147 108),(R Z4887 u8 8),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2936 121),Z5508,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z3988 u8 8),Z7205,(R u80 Z709 80)⟩,⟨Z1502,Z4534,Z1502,Z1502⟩,⟨(R u46 (R Z2355 u38 38) 46),Z5061,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3158,(R Z5754 u100 100),Z3158,Z3158⟩⟩,⟨⟨Z904,Z4118,(R Z7775 u128 128),Z904⟩,⟨(R u24 Z1615 24),Z4666,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2580 116),Z5145,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3337,(R (R Z6070 u6 6) u70 70),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R (R Z6084 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z911,Z4128,(R Z7796 u128 128),Z911⟩,⟨(R u80 Z1644 80),Z4674,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2585,(R Z5152 u100 100),Z2585,Z2585⟩⟩,⟨⟨(R Z191 u100 100),Z3598,(R (R Z6729 u6 6) u70 70),(R Z191 u100 100)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4266,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1937 101),(R Z4792 u8 8),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,Z5359,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z522 27),Z3780,(R (R Z6930 u6 6) u70 70),(R u27 Z522 27)⟩,⟨Z1355,Z4404,Z1355,Z1355⟩,⟨Z2163,(R Z4893 u8 8),Z2163,Z2163⟩,⟨(R u121 Z2942 121),Z5568,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z742,(R Z3996 u8 8),Z7248,Z742⟩,⟨Z1507,Z4544,Z1507,Z1507⟩,⟨Z2394,Z5067,Z2394,Z2394⟩,⟨Z3173,(R Z5771 u100 100),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z6158,(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z4164,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,Z4710,Z1755,Z1755⟩,⟨(R u116 Z2674 116),Z5177,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z348,Z3644,(R Z6778 u128 128),Z348⟩,⟨Z1194,Z4300,Z1194,Z1194⟩,⟨(R u101 Z1988 101),(R Z4815 u8 8),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2837,Z5416,Z2837,Z2837⟩⟩,⟨⟨(R Z589 u44 44),Z3820,(R (R (R Z6991 u6 6) u70 70) u128 128),(R Z589 u44 44)⟩,⟨(R u91 Z1385 91),Z4442,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,Z4914,Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z5618,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,(R Z4028 u8 8),Z7348,Z765⟩,⟨Z1529,(R Z4578 u100 100),Z1529,Z1529⟩,⟨Z2430,Z5088,Z2430,Z2430⟩,⟨Z3221,Z5849,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,Z6494,(R u65 Z69 65)⟩,⟨(R u24 Z995 24),Z4198,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1815 u100 100),(R (R Z4741 u8 8) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z5210,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),Z3692,Z6875,(R u65 Z437 65)⟩,⟨(R u24 Z1219 24),Z4334,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2052,(R Z4842 u8 8),Z2052,Z2052⟩,⟨Z2862,Z5450,Z2862,Z2862⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3860,(R (R Z7028 u6 6) u70 70),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1403 27),(R Z4474 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z4965,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z5690,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4060,Z7528,(R u80 Z816 80)⟩,⟨Z1547,Z4610,Z1547,Z1547⟩,⟨(R u57 Z2490 57),Z5109,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,Z5990,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z6619,(R u65 Z126 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4234,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R Z4764 u8 8),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,(R Z5258 u100 100),Z2758,Z2758⟩⟩,⟨⟨Z484,Z3747,(R (R Z6903 u6 6) u70 70),Z484⟩,⟨Z1307,Z4370,Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R Z4869 u8 8),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z5480,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z669,Z3891,Z7135,Z669⟩,⟨Z1470,Z4512,Z1470,Z1470⟩,⟨(R u46 Z2332 46),Z5036,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3123 57),Z5734,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4096,(R Z7740 u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1584 91),Z4646,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2564 u52 52),Z5129,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3287,(R (R Z6047 u6 6) u70 70),Z3287,Z3287⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R (R Z6092 u6 6) u70 70),(R u1 Z17 1)⟩,⟨Z922,Z4135,Z7815,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4682,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z5159,Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3613,Z6739,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4274 u100 100),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z1960 37),(R Z4799 u8 8),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2805,Z5372,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z550 91),Z3786,(R (R Z6950 u6 6) u70 70),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),Z4412,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2185,(R Z4901 u8 8),Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z5587,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4004 u8 8),Z7257,(R Z749 u16 16)⟩,⟨Z1511,Z4552,Z1511,Z1511⟩,⟨Z2404,Z5072,Z2404,Z2404⟩,⟨Z3180,(R Z5785 u100 100),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,Z6171,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4174,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1762 u100 100),Z4718,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2680 116),Z5182,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u80 Z384 80),Z3656,Z6829,(R u80 Z384 80)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4308,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R Z4821 u8 8),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z5421 u100 100),Z2841,Z2841⟩⟩,⟨⟨Z593,Z3825,(R (R Z6998 u6 6) u70 70),Z593⟩,⟨(R u91 Z1390 91),Z4450,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z4919,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z5645,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4035 u8 8),Z7365,(R u80 Z804 80)⟩,⟨Z1535,(R Z4586 u100 100),Z1535,Z1535⟩,⟨Z2434,Z5095,Z2434,Z2434⟩,⟨Z3251,Z5858,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z6536,Z88⟩,⟨(R u24 Z1006 24),Z4210,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,(R Z4752 u8 8),Z1825,Z1825⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5221,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3708,(R (R Z6884 u6 6) u70 70),(R u65 Z450 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4346,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2059 u100 100),(R (R Z4849 u8 8) u100 100),(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u24 Z2869 24),Z5457,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z624,Z3864,(R (R (R Z7035 u6 6) u70 70) u128 128),Z624⟩,⟨(R u91 Z1423 91),Z4486,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z4995,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R Z3076 u44 44) u52 52),Z5699,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z820 80),Z4068,Z7688,(R u80 Z820 80)⟩,⟨Z1551,Z4618,Z1551,Z1551⟩,⟨(R u121 Z2525 121),Z5113,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3273,Z5998,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z139,Z3570,(R Z6706 u128 128),Z139⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4242,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1894 101),(R Z4776 u8 8),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2776 u38 38),Z5290,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z499,Z3754,(R (R Z6909 u6 6) u70 70),Z499⟩,⟨Z1330,Z4380,Z1330,Z1330⟩,⟨Z2117,(R Z4880 u8 8),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z5493,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z678 46),(R Z3976 u8 8),Z7174,(R u46 Z678 46)⟩,⟨(R Z1494 u85 85),Z4520,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 Z2342 46),Z5041,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3138 121),Z5745,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z883,Z4104,(R Z7747 u128 128),Z883⟩,⟨(R u91 Z1591 91),Z4654,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2570 116),Z5135,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3318,(R (R Z6062 u6 6) u70 70),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z6096 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z930,Z4146,Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4690,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u52 52),Z5165,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3620,(R Z6747 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1154 24),Z4284,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1970 37),(R (R Z4803 u8 8) u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z5399,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z558 91),Z3792,(R (R Z6957 u6 6) u70 70),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),Z4420,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2195 u44 44),Z4905,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2951 57),Z5595,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4012 u8 8) u100 100),Z7269,(R u80 Z754 80)⟩,⟨Z1516,(R Z4562 u100 100),Z1516,Z1516⟩,⟨Z2414,Z5076,Z2414,Z2414⟩,⟨(R Z3206 u128 128),Z5800,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z6262,(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4182,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,Z4726,Z1786,Z1786⟩,⟨(R u116 Z2688 116),Z5189,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3663,Z6848,(R (R Z402 u70 70) u88 88)⟩,⟨(R u24 Z1203 24),Z4316,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2011,(R Z4826 u8 8),Z2011,Z2011⟩,⟨Z2853,Z5430,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z602 80),Z3835,(R (R Z7004 u6 6) u70 70),(R u80 Z602 80)⟩,⟨(R u27 Z1395 27),Z4458,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),Z4935,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2998,Z5659,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z808 80),(R Z4042 u8 8),(R Z7376 u128 128),(R u80 Z808 80)⟩,⟨Z1539,Z4594,Z1539,Z1539⟩,⟨Z2443,Z5101,Z2443,Z2443⟩,⟨(R Z3259 u128 128),Z5872,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,Z6570,(R u1 Z99 1)⟩,⟨Z1029,Z4218,Z1029,Z1029⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z4756 u8 8),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5240,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z462,Z3719,(R (R Z6891 u6 6) u70 70),Z462⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4355,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2063 u100 100),(R Z4856 u8 8),(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R u24 Z2879 24),Z5463,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R Z640 u5 5),Z3875,Z7051,(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),Z4496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2291 37),(R Z5002 u100 100),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z5710 u100 100),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u80 Z824 80),Z4078,Z7700,(R u80 Z824 80)⟩,⟨(R u27 Z1560 27),Z4626,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2548,Z5118,Z2548,Z2548⟩,⟨Z3277,(R (R Z6030 u6 6) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3577,(R (R Z6715 u6 6) u70 70),(R Z163 u8 8)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4250,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z1898 101),(R Z4782 u8 8),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,Z5296,Z2788,Z2788⟩⟩,⟨⟨Z507,Z3760,(R (R (R Z6916 u6 6) u70 70) u128 128),Z507⟩,⟨Z1345,Z4388,Z1345,Z1345⟩,⟨Z2137,(R Z4884 u8 8),Z2137,Z2137⟩,⟨(R u121 Z2933 121),Z5505,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z698 80),(R Z3984 u8 8),Z7186,(R u80 Z698 80)⟩,⟨(R Z1499 u85 85),Z4528,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5056,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3149 121),Z5750,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z896,Z4112,Z7771,Z896⟩,⟨(R u91 Z1598 91),Z4660,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,Z5140,Z2577,Z2577⟩,⟨Z3326,(R (R Z6067 u6 6) u70 70),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R (R (R Z6100 u6 6) u70 70) u128 128),(R u65 Z25 65)⟩,⟨Z934,Z4154,Z934,Z934⟩,⟨(R Z1733 u38 38),Z4700,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2626 116),Z5173,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z334,Z3637,Z6759,Z334⟩,⟨(R u24 Z1158 24),Z4292,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1974 37),(R Z4809 u8 8),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,Z5412,Z2829,Z2829⟩⟩,⟨⟨Z579,Z3814,(R (R Z6984 u6 6) u70 70),Z579⟩,⟨(R u91 Z1381 91),(R Z4432 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),Z4909,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2955 57),Z5606,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4020 u8 8),Z7312,(R u80 Z759 80)⟩,⟨Z1524,(R Z4570 u100 100),Z1524,Z1524⟩,⟨Z2424,Z5084,Z2424,Z2424⟩,⟨(R (R Z3210 u110 110) u128 128),Z5829,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z6366,(R u1 Z45 1)⟩,⟨Z985,Z4190,Z985,Z985⟩,⟨Z1791,(R Z4733 u8 8),Z1791,Z1791⟩,⟨(R u116 (R Z2696 u100 100) 116),Z5196,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3670,(R Z6855 u128 128),(R u1 Z417 1)⟩,⟨(R u24 Z1210 24),Z4326,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z4834 u8 8),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2857,Z5440,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z606 108),Z3841,(R (R Z7011 u6 6) u70 70),(R u108 Z606 108)⟩,⟨(R u27 Z1399 27),Z4466,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z4951,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z5668 u100 100),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z812 80),Z4050,Z7520,(R u80 Z812 80)⟩,⟨Z1543,Z4602,Z1543,Z1543⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5105 u100 100),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3265,(R (R Z5955 u6 6) u70 70),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z6594,(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4226,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1883 37),(R Z4760 u8 8),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2734 101),Z5252,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z473,Z3742,(R (R Z6898 u6 6) u70 70),Z473⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4362,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),(R (R Z4864 u8 8) u100 100),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2891 116),(R Z5472 u100 100),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z647,Z3883,Z7118,Z647⟩,⟨Z1447,Z4504,Z1447,Z1447⟩,⟨(R u101 Z2320 101),(R Z5017 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),Z5721,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z828 80),Z4086,(R Z7711 u128 128),(R u80 Z828 80)⟩,⟨(R u27 Z1570 27),Z4638,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2560,Z5124,Z2560,Z2560⟩,⟨Z3281,(R (R Z6036 u6 6) u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z184,Z3591,(R (R Z6722 u6 6) u70 70),Z184⟩,⟨(R u24 Z1108 24),Z4258,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1903 101),(R Z4786 u8 8),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2795,Z5348,Z2795,Z2795⟩⟩,⟨⟨Z511,Z3764,(R (R Z6923 u6 6) u70 70),Z511⟩,⟨Z1351,Z4396,Z1351,Z1351⟩,⟨Z2152,(R Z4888 u8 8),Z2152,Z2152⟩,⟨(R u121 Z2937 121),Z5519,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z3990 u8 8),Z7207,(R (R Z722 u70 70) u110 110)⟩,⟨Z1503,Z4536,Z1503,Z1503⟩,⟨Z2382,Z5062,Z2382,Z2382⟩,⟨Z3160,(R Z5755 u100 100),Z3160,Z3160⟩⟩,⟨⟨Z905,Z4120,Z7788,Z905⟩,⟨(R u24 Z1621 24),Z4667,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2581 116),Z5146,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3339,(R (R Z6071 u6 6) u70 70),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41410 ok41410)
