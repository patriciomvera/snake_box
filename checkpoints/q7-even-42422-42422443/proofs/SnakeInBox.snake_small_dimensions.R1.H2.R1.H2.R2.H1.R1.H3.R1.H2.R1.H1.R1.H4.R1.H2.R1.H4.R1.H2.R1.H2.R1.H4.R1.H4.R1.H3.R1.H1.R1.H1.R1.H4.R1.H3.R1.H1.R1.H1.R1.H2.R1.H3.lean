import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 1071953475720052784) (lf 57349)) (node (lf 15906218125) (lf 1008893187614048286) (lf 15906218125) (lf 15906218125)) (node (lf 1958095) (lf 135805524607027) (lf 1958095) (lf 1958095)) (node (lf 61030076833839) (lf 8707863076682223829000) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1206988890263601156) (lf 3408255) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466531) (lf 9150359763266782461976) (lf 1466531) (lf 1466531)) (node (lf 1117015867253129368) (lf 12013928496) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980549813) (lf 1071933684510752780) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 878296496611885096) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953542829) (lf 9150422816960100646942) (lf 12953542829) (lf 12953542829)) (node (lf 140202833862815) (lf 90165322604580) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 15838576720) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 8264979113515059462196) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047)) (node (lf 3326241) (lf 107760730013728) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3318163) (lf 999906875724660804) (lf 1597575)) (node (lf 1450159) (lf 131952939237420) (lf 1450159) (lf 1450159)) (node (lf 51132995625029) (lf 1112496869227397128) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762097385646) (lf 130851279847436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95668115996806) (lf 116561319952468) (lf 95668115996806) (lf 95668115996806)) (node (lf 417815) (lf 1080987066072563736) (lf 417815) (lf 417815)) (node (lf 14967070931) (lf 14899634270) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 108861986488346) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345243) (lf 900827139401121836) (lf 14832345243) (lf 14832345243)) (node (lf 16980025501) (lf 9298113868637915480104) (lf 16980025501) (lf 16980025501)) (node (lf 70925010329633) (lf 96762392371248) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590881) (lf 738675006653104154) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 1080987068756918336) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711983305) (lf 9127854088) (lf 16711983305) (lf 16711983305)) (node (lf 3309873) (lf 1071986461069115424) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 1062958370958999622) (lf 13221601413)) (node (lf 1369121227842879528) (lf 1008916277358231624) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104419007622332438) (lf 9396215820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111830139851395718072385586) (lf 76974404141068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 9076653869361316282518) (lf 8412471988117571960860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 1112496870435356698) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 96768029491236) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 1135014320159031342) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 1080973873275011116) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 1071964475467087940) (lf 64328745918533) (lf 64328745918533)) (node (lf 3358983) (lf 8117459189826991996954) (lf 3358983) (lf 3358983))) (node (node (lf 11879653543) (lf 1144037463741677664) (lf 11879653543) (lf 11879653543)) (node (lf 1646791) (lf 9371981927318366765128) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 1071931485487104008) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 882795695508586532) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 120954869743696) (lf 9740205143286557491204)) (node (lf 106114751733905) (lf 1117015862554853472) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430052505) (lf 1062947927746248716) (lf 14430052505) (lf 14430052505)) (node (lf 8389599349) (lf 8781442889593360089100) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188937) (lf 1008913529384468508) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 8412553052910864777244) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701915) (lf 108863664209952) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980599021) (lf 11812208688) (lf 16980599021) (lf 16980599021))) (node (node (lf 15235063971) (lf 954870335869190202) (lf 15235063971) (lf 15235063971)) (node (lf 70922862469153) (lf 9372062976718496792620) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547845) (lf 135805524607056) (lf 16443547845) (lf 16443547845)) (node (lf 3358995) (lf 1062939679260966944) (lf 3358995) (lf 3358995))) (node (node (lf 128655344107682) (lf 1144052856904466556) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794243) (lf 1080990369439334496) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517228) (lf 792708309798223880) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3342663) (lf 8781713118765142343716) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 8781641067768174051376) (lf 90119)) (node (lf 15906250925) (lf 774711504548495400) (lf 15906250925) (lf 15906250925)) (node (lf 22549364817) (lf 12013600776) (lf 22549364817) (lf 22549364817)) (node (lf 1648386740300103726) (lf 1062924287440945160) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 112711552868493) (lf 107212585435160) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460663054386) (lf 9150368770466037219352) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6241869907) (lf 13288128563) (lf 6241869907) (lf 6241869907)) (node (lf 9298276040562678857908) (lf 8781641047976964751372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952629915) (lf 900827139132686376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980074677) (lf 1080987066475216926) (lf 16980074677) (lf 16980074677)) (node (lf 9371954918371161194702) (lf 990882084149420068) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 129757136912476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113757855906) (lf 1026930679290298440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 9371846808334429126708) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 630578723212591112) (lf 16175128805) (lf 16175128805)) (node (lf 3227941) (lf 120952453726240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 873787397950718084) (lf 3375461) (lf 8191345268403510935620) (lf 873787397950718084)) (node (lf 12819243183) (lf 1008905282241953844) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 98415418146824) (lf 14832804051) (lf 14832804051)) (node (lf 16175194289) (lf 8191048000041778364428) (lf 16175194289) (lf 16175194289))) (node (node (lf 113261375897734) (lf 16107724944) (lf 113261375897734) (lf 113261375897734)) (node (lf 1515687) (lf 1117024659184746520) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 15838666860) (lf 16846119067) (lf 16846119067)) (node (lf 2039993) (lf 129752707727386) (lf 2039993) (lf 2039993))) (node (node (lf 34636831121435) (lf 1116999921515298860) (lf 34636831121435) (lf 34636831121435)) (node (lf 1135012671697354908) (lf 9298167911833444024360) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010214945) (lf 1112510066051481648) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238421467232) (lf 738675009874329626) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8486285992611741450374) (lf 131955758227542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1117024661869101120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16174882985) (lf 7231817306008113594376) (lf 16174882985) (lf 16174882985)) (node (lf 3473717) (lf 7305703376888051138596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 8707854103567829532742) (lf 4764803079)) (node (lf 106114751783085) (lf 1144024266179592264) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 135799081533452) (lf 14967038151) (lf 14967038151)) (node (lf 2007251) (lf 738667310071709708) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 1116999920173121560) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 990876586591281178) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 120957285662756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528777241) (lf 900827139937992756) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 135802974240838) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178761) (lf 1062934181703188506) (lf 3178761) (lf 3178761))) (node (node (lf 11879653541) (lf 1135032463510175844) (lf 11879653541) (lf 11879653541)) (node (lf 13490495625) (lf 9298276015816687157320) (lf 13490495625) (lf 13490495625)) (node (lf 16040943843) (lf 7305649318299359805448) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 8707755005684329529380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 1071986461069115472) (lf 92919001391241)) (node (lf 8855301943827497320616) (lf 1135032460087623780) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101239449) (lf 1112519959240359948) (lf 15101239449) (lf 15101239449)) (node (lf 8389566565) (lf 8191237151226128269324) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 1116999920441557020) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 9371846795140289593372) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 135804450734112) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549853) (lf 122058944790596) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528357404707) (lf 1135014320964337722) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953526449) (lf 9150422825756193669166) (lf 12953526449) (lf 12953526449)) (node (lf 134706081079461) (lf 135805658841168) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490073) (lf 891809487940616224) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416805) (lf 810733704497758236) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738501) (lf 1144046261780856928) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 882780302345797640) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 882802289357127728) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 8781713125362212110384) (lf 548883)) (node (lf 130303739076749) (lf 810742500590780460) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 74770213502984) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828892453732493) (lf 94567664214060) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154597) (lf 9150395792063801491480) (lf 16443154597) (lf 16443154597)) (node (lf 8255168603) (lf 1466448) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 999876091680899084) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 1026927928699289640) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953493677) (lf 9371720700947792756776) (lf 12953493677) (lf 12953493677)) (node (lf 9371954918370892693662) (lf 1071955128611618852) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148553160883421374) (lf 130856782774366) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412526040113757855876) (lf 1135017070347386952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 9371846811632964010042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081639) (lf 96766150443016) (lf 16712081639) (lf 16712081639)) (node (lf 3408169) (lf 8590589984) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 8707863109667572662340) (lf 4630585349)) (node (lf 1958063) (lf 1116994971833925690) (lf 1958063) (lf 1958063)) (node (lf 16443482325) (lf 999897532694511624) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 792710503452639244) (lf 958563) (lf 958563))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466535) (lf 9372062965723380514840) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 1466496) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 13153894432) (lf 8389615707) (lf 8389615707))) (node (node (lf 10551960982613777399830) (lf 878307492130979886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1135039058768003112) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 891820490371940420) (lf 6913040483) (lf 6913040483)) (node (lf 14167680481138641207360) (lf 8191147086930162090010) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 26940786647049) (lf 1026943873429831776) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080990369708572840) (lf 8781343808202534502408) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3408183) (lf 8781442902787499622436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 8781650087062056714310) (lf 13355786375)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 9076798001593970114710) (lf 806241099718197260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 8781388846397831544844) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 9371720694350722990108) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 96760446189600) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 11006902308) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10625756950164884652056) (lf 1026927929504596020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 9371900847131911159852) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 1112511167039520838) (lf 15369789637) (lf 15369789637)) (node (lf 3293449) (lf 8781713113267584204826) (lf 3293449) (lf 3293449))) (node (node (lf 12416589993) (lf 1135033563021803622) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188874250) (lf 9150611997831264501844) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2056427) (lf 8781388844198808289288) (lf 2056427) (lf 2056427)) (node (lf 3195205) (lf 1071946878650286116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 8781650099156684619868) (lf 7379454313395251101828)) (node (lf 8855301943827363070096) (lf 139654084034686) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950537) (lf 16577151002) (lf 16711950537) (lf 16711950537)) (node (lf 7852564533) (lf 8117459182130410602508) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 878304192522305566) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 9150611967044938924060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756520478) (lf 16576938016) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023825007) (lf 13288210502) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 55528894308389) (lf 963877535526600768) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 8412724199592309817390) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 1062946276330831904) (lf 3244315) (lf 3244315))) (node (node (lf 1450157) (lf 954848892573876252) (lf 1450157) (lf 1450157)) (node (lf 14832738445) (lf 9298276031209849946212) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 8781541966586139164680) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178833) (lf 8781532981377116962864) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 8707755023276515573828) (lf 1335429)) (node (lf 1360121175547961382) (lf 954857688666898476) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14430134419) (lf 738665113665699848) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017742) (lf 9395896332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11745353873) (lf 107214867136570) (lf 11745353873) (lf 11745353873)) (node (lf 466983) (lf 8486340027006813945880) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 14765416540) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 10335027226) (lf 2023655) (lf 2023655))) (node (node (lf 1279072873855819802) (lf 1135014319756378152) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16980123821) (lf 9297996775047603634216) (lf 16980123821) (lf 16980123821)) (node (lf 70925010329693) (lf 882803945067020336) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 15972958318) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 1026937276360065108) (lf 6912548903) (lf 6912548903)) (node (lf 56629748359175) (lf 9150611983537613340730) (lf 56629748359175) (lf 56629748359175)) (node (lf 16711999657) (lf 120955406614536) (lf 16711999657) (lf 16711999657)) (node (lf 3408175) (lf 120954869743648) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 1062957272789778500) (lf 9463472261)) (node (lf 26941189365801) (lf 131954281414720) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1112519958971924488) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 990868890009731084) (lf 1007699) (lf 1007699))) (node (node (lf 10109185075051814371347) (lf 878300893584719896) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023615) (lf 6420223628153316507676) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 806234503587856410) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 14898937888) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966579351) (lf 1026927929101942830) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 9372080988917983051816) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 135802840023108) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8191237158922709663770) (lf 3326211) (lf 3326211))) (node (node (lf 10920724715757726105608) (lf 131956429316192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1477220814650114056) (lf 1080987069293789256) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 891787497707929608) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 8117450188125295378468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3539315) (lf 1071965571556163654) (lf 13355901063)) (node (lf 97318390276241) (lf 1144031962760986710) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101255881) (lf 135799081926668) (lf 15101255881) (lf 15101255881)) (node (lf 1859763) (lf 792710505600253964) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 878304192388087836) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 9297942725255005323292) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 107756703342624) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020102025499227619436) (lf 120958090969136) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 108863664685126) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244301) (lf 891802890870751264) (lf 3244301) (lf 3244301))) (node (node (lf 12550791341) (lf 138554572824700) (lf 12550791341) (lf 12550791341)) (node (lf 1925325) (lf 9298167937122211463254) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 8117360100739585015816) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342661) (lf 8781641061171104284708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106507) (lf 3473789) (lf 1071977666184069212) (lf 106507)) (node (lf 417827) (lf 6862891440528599253016) (lf 417827) (lf 417827)) (node (lf 1117015867253227720) (lf 11006271524) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114389) (lf 891789700623810572) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897477251082) (lf 131954482855966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2056379) (lf 9150359766565317345310) (lf 2056379) (lf 2056379)) (node (lf 123710025195679) (lf 1112496871106445348) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023595583) (lf 130855172161606) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 88255274378863047984037892) (lf 131954483134528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 9371954891426951331886) (lf 1630403) (lf 1630403)) (node (lf 13208400238163494748198) (lf 6493884492663606050824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522847) (lf 990899676335603744) (lf 3522847) (lf 3522847))) (node (node (lf 11611185293) (lf 1116978479159509020) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 1144050660901109880) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368015970476) (lf 8191345235418162102280) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293521) (lf 8707755012281399296048) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 96765613834288) (lf 90117)) (node (lf 11879686309) (lf 1116979578671136798) (lf 11879686309) (lf 11879686309)) (node (lf 184724396580936) (lf 806221308240166920) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438291503) (lf 8781650052977196253192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258698) (lf 3539327) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466515) (lf 9297933715856727310360) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 16577331248) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443547861) (lf 76974404534284) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073901723) (lf 878300894658461736) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953542813) (lf 9297996769550045495326) (lf 12953542813) (lf 12953542813)) (node (lf 140202699612319) (lf 98417297195044) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 15972810832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953868501719538221060) (lf 9150422829054728552500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 8190984947447971807240) (lf 16040911015) (lf 16040911015)) (node (lf 3359011) (lf 108857020432416) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1062957271447371844) (lf 1335443)) (node (lf 16040468655) (lf 1116987275252531244) (lf 16040468655) (lf 16040468655)) (node (lf 64327672045637) (lf 891787497708085256) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372022478413690945710) (lf 9396289548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113260302041222) (lf 117660831580246) (lf 113260302041222) (lf 113260302041222)) (node (lf 93696104730989123072213014) (lf 9150593950447406153752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 16577708126) (lf 16846151899) (lf 16846151899)) (node (lf 1693419988264583224) (lf 10335420442) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14832345229) (lf 954870334929666092) (lf 14832345229) (lf 14832345229)) (node (lf 16979959965) (lf 8412724196293774934056) (lf 16979959965) (lf 16979959965)) (node (lf 70925010313297) (lf 98418102501424) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590849) (lf 8117306067439661121562) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 9150593972437638709312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983273) (lf 693629111553441800) (lf 16711983273) (lf 16711983273)) (node (lf 3326257) (lf 129750962896928) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 1071965570347958342) (lf 13221798021)) (node (lf 1369129474381430828) (lf 131954818285640) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248573974) (lf 16577036300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023669) (lf 6493992581253686394892) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 891811142845382682) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 107763145932836) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793629) (lf 1144021519413788718) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 9150485875051465343020) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918501) (lf 1112519962998456388) (lf 64328745918501) (lf 64328745918501)) (node (lf 3383707) (lf 8707755000186771390490) (lf 3383707) (lf 3383707))) (node (node (lf 11342766217) (lf 1035953271707844708) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 1117024662405972040) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 74775380885512) (lf 15906726115) (lf 15906726115)) (node (lf 3506491) (lf 891802891542118436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 1062971565098647632) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 1135030261064368224) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711868569) (lf 1112518859728715788) (lf 16711868569) (lf 16711868569)) (node (lf 8121131109) (lf 792710508821479436) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261038684137005078) (lf 1026927927893983260) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526425) (lf 8486340029205837201436) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 135802974158880) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599005) (lf 108864805060676) (lf 16980599005) (lf 16980599005))) (node (node (lf 1368227) (lf 1026927929907249210) (lf 1368227) (lf 1368227)) (node (lf 11806208975238511067168) (lf 9372080991117006307372) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443547813) (lf 130849266335795) (lf 16443547813) (lf 16443547813)) (node (lf 3490067) (lf 1071946878649925664) (lf 3490067) (lf 3490067))) (node (node (lf 128655344124066) (lf 711654512695427100) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 9298194964217533874272) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 8117450172732132589576) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375433) (lf 1062939680603734052) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 8707863098672456384560) (lf 155655)) (node (lf 130304007577741) (lf 900812294115098664) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580936) (lf 9127780360) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648386740300070958) (lf 1071931486695702536) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 774704907479523460) (lf 107212853870620) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716797751741530148) (lf 9297942723055982067736) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8255152219) (lf 13289021510) (lf 8255152219) (lf 8255152219)) (node (lf 2023543) (lf 990868892426141708) (lf 2023543) (lf 2023543))) (node (node (lf 981886983818403986) (lf 954870334661230632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550774941) (lf 9371954882630858309662) (lf 12550774941) (lf 12550774941)) (node (lf 8265145767599913156766) (lf 990882085961695268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443678942) (lf 130856648556636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412490009117514285188) (lf 1035937878545055816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 1080987067951611956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999717) (lf 84671522357256) (lf 16711999717) (lf 16711999717)) (node (lf 3309861) (lf 122052099571744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3391845) (lf 8707854102468317904964) (lf 1089541)) (node (lf 16040468655) (lf 131953476108340) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 135798813491208) (lf 14295916741) (lf 14295916741)) (node (lf 16175177905) (lf 8781343810401557757964) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731940489) (lf 136352529252472) (lf 9731940489) (lf 9731940489)) (node (lf 1515671) (lf 1135039057694261272) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 16577822828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 1135014320024813612) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671697289372) (lf 9371954888128416448552) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 12987084341976450695200) (lf 1062946276330856496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 116061638510497148659564608) (lf 7231916395095520575514) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1135039060378615872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711753897) (lf 7305604282303086018568) (lf 16711753897) (lf 16711753897)) (node (lf 3506485) (lf 792723699739787300) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9666409167489918369799) (lf 3309935) (lf 8781641079862801956934) (lf 9666409167489918369799)) (node (lf 97318524526737) (lf 1008922874427998292) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038103) (lf 806234502648332300) (lf 14967038103) (lf 14967038103)) (node (lf 2007219) (lf 8117306059743079727116) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 8264916049926136627228) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 90163376324640) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 122056797306916) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293661) (lf 954870335466537012) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 8412670155297269645356) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 990900781685899334) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211529) (lf 1071941381092147226) (lf 3211529) (lf 3211529))) (node (node (lf 101716168319113) (lf 1144039662764933220) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 9372081006510169096264) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 8117306057544056471560) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 8781541981979301953572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 129750962896976) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 131956831551590) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711852233) (lf 98415686975500) (lf 16711852233) (lf 16711852233)) (node (lf 8389566549) (lf 8707745985290935238668) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 9150539909450900865052) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 130849266098208) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980484317) (lf 129755526299716) (lf 16980484317) (lf 16980484317))) (node (node (lf 55528894275619) (lf 1144021520219095098) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624272048) (lf 9298059828740921819182) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497435301) (lf 12013535312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522841) (lf 96762392346656) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416781) (lf 837755302262030364) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 9298276029010826690656) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 8117459179931387346952) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195211) (lf 8117450194722365145136) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 1062946277673500720) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 837764098355052588) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 98415417753608) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 96766418878476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828892453707908) (lf 107213927612460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098979476296319140) (lf 7822257240352062128152) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 974928) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 8781713105571002810380) (lf 974935) (lf 974935))) (node (node (lf 51129505521691) (lf 1035935127954047016) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953493661) (lf 6862999535715749363752) (lf 12953493661) (lf 12953493661)) (node (lf 9371950412022486253726) (lf 1112519960850972708) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 14899216478) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150548933142830039098) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128777) (lf 107761266884616) (lf 16175128777) (lf 16175128777)) (node (lf 3457321) (lf 999920069864292384) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 8781650085962545086532) (lf 2483134469)) (node (lf 16040452263) (lf 1135009370343440442) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 1112511162878771208) (lf 16443416773) (lf 16443416773)) (node (lf 958547) (lf 882782497342226444) (lf 958547) (lf 958547))) (node (node (lf 96766755176584) (lf 878294296514854936) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466519) (lf 9372080980121890029592) (lf 1466519) (lf 1466519)) (node (lf 51133398294557) (lf 2023552) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 13288128544) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579287) (lf 900827139535339566) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 1144046258022760488) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 891820486345408580) (lf 7181475939) (lf 7181475939)) (node (lf 3162371) (lf 8707655920994969059354) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 1035951072684589152) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 9372081002112122585152) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117019166727536808) (lf 738665108095631368) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3424567) (lf 792723702961012772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3391859) (lf 999907977518104646) (lf 1237127)) (node (lf 106114751783057) (lf 1008923973939626070) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255893) (lf 1112496869495832588) (lf 15101255893) (lf 15101255893)) (node (lf 2056403) (lf 738667313292935180) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 878296495806578716) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 98418102239264) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889558109) (lf 107763951239216) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10625756967207516225564) (lf 1035935128759353396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 1080987067414741036) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 1062958375723958342) (lf 15369789605) (lf 15369789605)) (node (lf 3326217) (lf 1062934183045595162) (lf 3326217) (lf 3326217))) (node (node (lf 11879653513) (lf 1144040762276560998) (lf 11879653513) (lf 11879653513)) (node (lf 1695949) (lf 9298185950421209350228) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 738665114269679624) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 90168544067620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379454317793297612932) (lf 3391869) (lf 999920072146010204) (lf 7379454317793297612932)) (node (lf 1466419) (lf 1135043455203901560) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 417824) (lf 15101141145) (lf 15101141145)) (node (lf 7852433461) (lf 8191246158425383026700) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673615379) (lf 878307491057238046) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414197357163462682) (lf 9298185919634883772444) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12913288357932669026334) (lf 806241101328810020) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023824959) (lf 120959567364166) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1080987067548958766) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 5682227753418909384712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490077) (lf 1071953475719790624) (lf 3490077) (lf 3490077))) (node (node (lf 11879686285) (lf 1008892088102420508) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 9372063007504822370404) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 891787501600555016) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211601) (lf 891809488611885104) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 8781541999571487998020) (lf 1597573)) (node (lf 11142328850567662002214) (lf 963864887921655852) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 1112479277041090568) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 120955675049996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13892837521) (lf 107215269789760) (lf 13892837521) (lf 13892837521)) (node (lf 466967) (lf 9150422813661565763608) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 14764925020) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 90170288537626) (lf 2023639) (lf 2023639))) (node (node (lf 1279072873855819788) (lf 1144021519011135528) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 16980123805) (lf 1080969474959999016) (lf 16980123805) (lf 16980123805)) (node (lf 53332690051105) (lf 1112496871911751728) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 6493992588950267789338) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6912598055) (lf 1035944475614822484) (lf 6912598055) (lf 6912598055)) (node (lf 12027664485213765386246) (lf 9150620990736868098106) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712081637) (lf 122054918258696) (lf 16712081637) (lf 16712081637)) (node (lf 3440943) (lf 1062971565098647584) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 1071964472044535876) (lf 11074084997)) (node (lf 35737416622125) (lf 1116998270368809024) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470535) (lf 135798813884424) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007667) (lf 999876089398689804) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 878304192119652376) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 6862945485923151052828) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1112479278249050138) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 15838576672) (lf 16980599019) (lf 16980599019))) (node (node (lf 14966841503) (lf 1035935128356700206) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 7822257251347178405932) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520133) (lf 1112510067393658948) (lf 59930162520133) (lf 59930162520133)) (node (lf 3416479) (lf 8781532969282489057306) (lf 3416479) (lf 3416479))) (node (node (lf 10920724719606218145800) (lf 1117015865977405536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 9298167929425630068808) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 990866690986475528) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 8191237164420267802660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 999920069864292432) (lf 13356032135)) (node (lf 106114751766673) (lf 1026943870007279712) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950551) (lf 1112510063635562508) (lf 16711950551) (lf 16711950551)) (node (lf 1728691) (lf 8117360102938608271372) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878307490923020316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 107764152565792) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14020102025499227619420) (lf 122057602613296) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10699552943005363372067) (lf 1144021519816441908) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738356162593) (lf 9150611975841031946284) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443613413) (lf 120952453726259) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 90165322481696) (lf 3260685) (lf 3260685))) (node (node (lf 102266259734690) (lf 139654084452478) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 9150621006130030886998) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 8191147077034557440008) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 8707863092075386617892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 221195) (lf 3539325) (lf 8781713150650979549278) (lf 221195)) (node (lf 417811) (lf 6862900447727854010392) (lf 417811) (lf 417811)) (node (lf 1008923978503880856) (lf 11006828580) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114357) (lf 990868890010124300) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 1116999920575774750) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845856923) (lf 9297933719155262193694) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862871) (lf 891802890870874148) (lf 140202833862871) (lf 140202833862871)) (node (lf 69827243663455) (lf 13288603718) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 9298185929530488422446) (lf 1728707) (lf 1728707)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178785) (lf 999906875724562464) (lf 3178785) (lf 3178785))) (node (node (lf 15906218149) (lf 1134992877669023772) (lf 15906218149) (lf 15906218149)) (node (lf 1695943) (lf 1144052859924365436) (lf 1695943) (lf 1695943)) (node (lf 9298226494919463764140) (lf 8707854069482969071624) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342673) (lf 8781541988576371720240) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 8191345257408394657840) (lf 155653)) (node (lf 97318390243469) (lf 1134993977180651550) (lf 97318390243469) (lf 97318390243469)) (node (lf 184724396580936) (lf 1112466082901360648) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648386740300103782) (lf 999873892657643528) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9887652997285959254020) (lf 3309953) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387139475112869924) (lf 6862972505321892069400) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 13154803780) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 8191345237617185357836) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402579759250) (lf 878304193193394216) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980123835) (lf 9371846796239801221150) (lf 16980123835) (lf 16980123835)) (node (lf 140202699579551) (lf 90167940087844) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 1048656) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229436549) (lf 1008916274136809483) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 9297996781644673400884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959)) (node (lf 3457315) (lf 990900775847247904) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1071964470836330564) (lf 1597587)) (node (lf 11879702695) (lf 1135001673762045996) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 891811141637423112) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194349) (lf 6051225687487578062860) (lf 16175194349) (lf 16175194349))) (node (node (lf 113261375783046) (lf 123158389719136) (lf 113261375783046) (lf 113261375783046)) (node (lf 1515699) (lf 9298167903037351002136) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 15838576691) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756623416) (lf 120956614574106) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 120956816408716) (lf 1026927928967725100) (lf 120956816408716) (lf 120956816408716)) (node (lf 864793395117523100) (lf 1080987067146305576) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332555735073) (lf 135801497845808) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889394241) (lf 8191093043734633545754) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515811) (lf 1008923977362178134) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9298167925027583557696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081609) (lf 6051225685288554807304) (lf 16712081609) (lf 16712081609)) (node (lf 3375413) (lf 130850474541088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3162479) (lf 108860241739846) (lf 1105927)) (node (lf 1369129474381430824) (lf 1117002668415320136) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038163) (lf 1112473779751305228) (lf 14967038163) (lf 14967038163)) (node (lf 2056437) (lf 7231862344203410636812) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 84667764465690) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 108862657576996) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 878304193998700596) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 9298059827641410191404) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 107764153057348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424519) (lf 990876586591518746) (lf 3424519) (lf 3424519))) (node (node (lf 101716705222821) (lf 131956697751652) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512009) (lf 1135039060915486792) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 6493992579054663139336) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 8117459195324550135844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 1071978764487606352) (lf 84122371432583)) (node (lf 132503030800529) (lf 1144037460319125600) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101239497) (lf 1071933684510515212) (lf 15101239497) (lf 15101239497)) (node (lf 8121131093) (lf 7305793435686459179020) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218440) (lf 1035935127148740636) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 5369126944) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 13153992772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1859747) (lf 131954483085370) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705568800) (lf 6862999539014284247086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 130853897093200) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 90168543707168) (lf 3375385) (lf 3375385))) (node (node (lf 1417261) (lf 756690508969213980) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 1117024664016584800) (lf 1925339) (lf 1925339)) (node (lf 1639378441399468076) (lf 8707745983091911983112) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3457353) (lf 1071946879858491428) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286727) (lf 3424599) (lf 8781650074967428808752) (lf 286727)) (node (lf 11611185293) (lf 131952670801960) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 16577003528) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 84671790792716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918820095555379332) (lf 107212988088350) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622757) (lf 6862999526919656341528) (lf 12416622757) (lf 12416622757)) (node (lf 6241869851) (lf 16577511494) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8707863078881247084556) (lf 991351) (lf 991351))) (node (node (lf 981886983952621714) (lf 963877533915988008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980074669) (lf 1144046257351671838) (lf 16980074669) (lf 16980074669)) (node (lf 9371954918371161194654) (lf 1112510065246175268) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678910) (lf 14764998748) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526037914533249156) (lf 131954818703432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 9150593965840568942644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 9127067656) (lf 15504023753) (lf 15504023753)) (node (lf 3326245) (lf 129749620490272) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3457381) (lf 8781641078763290329156) (lf 872488965)) (node (lf 1433767) (lf 1008908580776837178) (lf 1433767) (lf 1433767)) (node (lf 121510330785989) (lf 990890333439754248) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507124990128) (lf 693631317019148300) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 138551552508028) (lf 11879456909) (lf 11879456909)) (node (lf 2023609) (lf 1144046256949018648) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 15973376110) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 11006148640) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165847) (lf 1144021519279570988) (lf 52229017165847) (lf 52229017165847)) (node (lf 1135009372759752860) (lf 9298185926231953539112) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 15101321437) (lf 1062946277069520944) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421270592) (lf 7305703371390492999706) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1144046259633373248) (lf 1646665) (lf 1646665)) (node (lf 1117024664420122824) (lf 8117261021547782684680) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522869) (lf 8117360116132747804708) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3342703) (lf 990900778263347270) (lf 1122439)) (node (lf 132503030849709) (lf 1026937272937513044) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 1112479277309526028) (lf 14430036119) (lf 14430036119)) (node (lf 2023651) (lf 8191093036038052151308) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 9150359765465805717532) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 90167939727392) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889607277) (lf 129753378816036) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 53330676293657) (lf 963877534721294388) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 13134604253569890156580) (lf 1112510067527876678) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227913) (lf 84670985928730) (lf 3227913) (lf 3227913))) (node (node (lf 12416524453) (lf 131956831969382) (lf 12416524453) (lf 12416524453)) (node (lf 1646729) (lf 8412724220483030745172) (lf 1646729) (lf 1646729)) (node (lf 1958123) (lf 8191093033839028895752) (lf 1958123) (lf 1958123)) (node (lf 3547567) (lf 999889283538616356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 130850474541136) (lf 6198790635083801870468)) (node (lf 8855301943827497320592) (lf 136355549151352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295834777) (lf 135799082319884) (lf 14295834777) (lf 14295834777)) (node (lf 8389566517) (lf 8781532961585907662860) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640520) (lf 1144021518205829148) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 1080987066340999196) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 130849870561312) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054703836) (lf 130855037943876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 9371846805035894243374) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 16576938064) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162395) (lf 990888681219162144) (lf 3162395) (lf 3162395))) (node (node (lf 59926403915789) (lf 864776900026302492) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9372063005305799114848) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 8191246156226359771144) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 8191237171017337569328) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 8117459212916736180292) (lf 1106053)) (node (lf 1433647) (lf 864785696119324716) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 738665109102297096) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 107761535320076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671497351) (lf 107214061830190) (lf 10671497351) (lf 10671497351)) (node (lf 466995) (lf 8264979098121896673304) (lf 466995) (lf 466995)) (node (lf 6107586587) (lf 2023504) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 1062926486464200716) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 131954482937896) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123829) (lf 8412553059507934543912) (lf 16980123829) (lf 16980123829)) (node (lf 1843297) (lf 90168543830052) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 130857722298476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2751782947) (lf 963886881576763476) (lf 2751782947) (lf 2751782947)) (node (lf 1630279) (lf 1080987068354265146) (lf 1630279) (lf 1630279)) (node (lf 16175128745) (lf 108860778528776) (lf 16175128745) (lf 16175128745)) (node (lf 3506473) (lf 1062970465587003424) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 999906878006476868) (lf 4630618117)) (node (lf 16040583343) (lf 900825488254632000) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 1062947927477813256) (lf 134705007206597) (lf 134705007206597)) (node (lf 958515) (lf 891789696731185164) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 878296495538143256) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 6862900449926877265948) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 84665818152986) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523833403) (lf 655392) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095707) (lf 954870335063883822) (lf 12819095707) (lf 12819095707)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1112497972765573188) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 7305793443383040573466) (lf 3227907) (lf 3227907))) (node (node (lf 31339370061833) (lf 131956428505099) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664419893416) (lf 792708304429383688) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3473719) (lf 7305793448880598712356) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3473779) (lf 8781713137456840015942) (lf 1368199)) (node (lf 132504104607919) (lf 1026938372449140822) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868629) (lf 891811141905858572) (lf 16711868629) (lf 16711868629)) (node (lf 2056371) (lf 7231916387398939181068) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 878297595318222876) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 8412499009715336232988) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 96765009592352) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 108863462883376) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516225560) (lf 131954483036212) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 9150593961442522431532) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 1112518863621029958) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178765) (lf 792723697592205344) (lf 3178765) (lf 3178765))) (node (node (lf 12416524425) (lf 136355548954635) (lf 12416524425) (lf 12416524425)) (node (lf 1679555) (lf 9298276022413756923988) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 7231916385199915925512) (lf 68726792478821) (lf 68726792478821)) (node (lf 3260741) (lf 8191345250811324891172) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7379454317793767399558) (lf 3416479) (lf 8781713149551467921500) (lf 7379454317793767399558)) (node (lf 434227) (lf 1144050654458658936) (lf 434227) (lf 434227)) (node (lf 16711950489) (lf 1466400) (lf 16711950489) (lf 16711950489)) (node (lf 16980582645) (lf 8707754992490189996044) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738740763) (lf 954870333990141982) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 12913288357932668993566) (lf 1112485875990003748) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023726687) (lf 122059079008326) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528894275589) (lf 1026927930309902400) (lf 55528894275589) (lf 55528894275589)) (node (lf 811075) (lf 9150593962542034059310) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 630578716770140168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440927) (lf 96765613572128) (lf 3440927) (lf 3440927))) (node (node (lf 15906250925) (lf 1026906486611935260) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097415308) (lf 9372081021903331885156) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 1062924286098538504) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244369) (lf 8117459201921619902512) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 891820486949388356) (lf 1204359)) (node (lf 11142328850567662002214) (lf 1008900884195442732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 806241099449761800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 122055186694156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968593) (lf 109960827043851) (lf 13892968593) (lf 13892968593)) (node (lf 516147) (lf 9297996766251510611992) (lf 516147) (lf 516147)) (node (lf 16846135515) (lf 16577691740) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 96767358402586) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 878300894926897196) (lf 10537361549) (lf 10537361549)) (node (lf 12148121757) (lf 9371846801737359360040) (lf 12148121757) (lf 12148121757)) (node (lf 70925010329681) (lf 891811144321777712) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 7231862351899992031258) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11342766243) (lf 131955624009812) (lf 11342766243) (lf 11342766243)) (node (lf 12027736542807803314182) (lf 9298276008120105762874) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175112393) (lf 129751499767816) (lf 16175112393) (lf 16175112393)) (node (lf 3457327) (lf 1071978764487606304) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 990900775847329862) (lf 13221568645)) (node (lf 35737416622121) (lf 1135012668878323776) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 9395658764) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 1062926485121400844) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 7822176177757792567324) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 792718200235491354) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 15972810784) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 131954482987054) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 8412553061706957799468) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520101) (lf 999906875724562483) (lf 59930162520101) (lf 59930162520101)) (node (lf 3514795) (lf 882790197950447642) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 1135030264486920288) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 9371954905720602493000) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 999873890375434248) (lf 7449960547) (lf 7449960547)) (node (lf 3391803) (lf 8707745998485074772004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1062970465587003472) (lf 1122313)) (node (lf 132504104607917) (lf 1035951069262037088) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255833) (lf 999897532962947084) (lf 15101255833) (lf 15101255833)) (node (lf 9224480056518695862450) (lf 8191147079233580695564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 954870333855924252) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7379508363183486566428) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 107760126033952) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 129754184122416) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 878307492936286266) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583841) (lf 9298185928430976794668) (lf 70922862583841) (lf 70922862583841)) (node (lf 15906676933) (lf 120958292295760) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 990882084149297184) (lf 3293453) (lf 3293453))) (node (node (lf 128654538801314) (lf 1135043458626453624) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 9150612004428334268512) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 8707655911099364409352) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 8781650068370359042084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1062971566440939614) (lf 1155085)) (node (lf 1482931) (lf 6862945483724127797272) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227672) (lf 16577232932) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549861) (lf 999876089399083020) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421711769747) (lf 1135014319085289502) (lf 87421711769747) (lf 87421711769747)) (node (lf 16845856923) (lf 9371720695450234617886) (lf 16845856923) (lf 16845856923)) (node (lf 123710025162911) (lf 891811143516471332) (lf 123710025162911) (lf 123710025162911)) (node (lf 69827243663423) (lf 14764703824) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 9298276001523035996206) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 7305541231908302716936) (lf 16040911075) (lf 16040911075)) (node (lf 3211553) (lf 1062957271447273504) (lf 3211553) (lf 3211553))) (node (node (lf 1417357) (lf 1144000076923781148) (lf 1417357) (lf 1417357)) (node (lf 16040845519) (lf 9372081032898448162936) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007367613317292) (lf 8781641045777941495816) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375445) (lf 999895880608383024) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 8707854091473201627184) (lf 548869)) (node (lf 130304007577765) (lf 1144001176435408926) (lf 130304007577765) (lf 130304007577765)) (node (lf 22549241928) (lf 9127223304) (lf 22549241928) (lf 22549241928)) (node (lf 1648378493627318318) (lf 8781713103371979554824) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293082253) (lf 107215269134347) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716797751741530148) (lf 8264925054926368129048) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376104027) (lf 16577495108) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8707854071681992327180) (lf 16443416757) (lf 16443416757))) (node (node (lf 981871590655615122) (lf 878307491728326696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550840477) (lf 1080981568916996126) (lf 12550840477) (lf 12550840477)) (node (lf 140202699514015) (lf 135800692539428) (lf 140202699514015) (lf 140202699514015)) (node (lf 140204578824383) (lf 122060555403356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6641602578041397330052) (lf 1008916280780783688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910645915652) (lf 1080973873811882036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 8781280757807751200776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 1062958370958917664) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3514795) (lf 107760730112068) (lf 1597603)) (node (lf 131403519221927) (lf 1144008873016803372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531287651155091538) (lf 1112497968739041288) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 132507192107185) (lf 693631313797922828) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113261375897744) (lf 125357412974692) (lf 113261375897744) (lf 113261375897744)) (node (lf 1564857) (lf 9371954879332323426328) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 15839158380) (lf 14698569883) (lf 14698569883)) (node (lf 2040053) (lf 122056126218266) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 131954482970668) (lf 1302559) (lf 1302559)) (node (lf 1135012671697354924) (lf 9150593959243499175976) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010313249) (lf 990888681219186736) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926620958785) (lf 8781388854094412939290) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 1026938375871692886) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 9371954901322555981888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081577) (lf 6493947543058389352456) (lf 16712081577) (lf 16712081577)) (node (lf 3391797) (lf 7231916400593078714404) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 8191345269503022563398) (lf 2617319431)) (node (lf 1369129474381414440) (lf 1135017066924834888) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134471) (lf 98415686189068) (lf 14430134471) (lf 14430134471)) (node (lf 2007267) (lf 7305649320498383061004) (lf 2007267) (lf 2007267))) (node (node (lf 5838659603) (lf 131954482806808) (lf 5838659603) (lf 5838659603)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218715) (lf 135800021450778) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 11006509092) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342732825) (lf 878307492533633076) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 108863664291910) (lf 64328208785445) (lf 64328208785445)) (node (lf 3490055) (lf 999883785980477466) (lf 3490055) (lf 3490055))) (node (node (lf 97318121808009) (lf 1117018065000661092) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646789) (lf 1144046260170244168) (lf 1646789) (lf 1646789)) (node (lf 1941739) (lf 7231862342004387381256) (lf 1941739) (lf 1941739)) (node (lf 3350935) (lf 8191246171619522560036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 122054381387856) (lf 84122371432581)) (node (lf 132504104607889) (lf 1117018061578109028) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950549) (lf 1071955127001006092) (lf 16711950549) (lf 16711950549)) (node (lf 8121131061) (lf 8117450174931155845132) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428900450345598984) (lf 131954482839580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416524441) (lf 9150485866255372320796) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 120952453488672) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549869) (lf 120959433146436) (lf 16980549869) (lf 16980549869))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 8412553062806469427246) (lf 12953575601) (lf 12953575601)) (node (lf 134706081079493) (lf 130849870561360) (lf 134706081079493) (lf 134706081079493)) (node (lf 3408153) (lf 882802288551657504) (lf 3408153) (lf 3408153))) (node (node (lf 26941055082509) (lf 774704907478728732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 1135039062526099552) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 8781532959386884407304) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490121) (lf 7305793455477668479024) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548871) (lf 3473751) (lf 999895882890199088) (lf 548871)) (node (lf 15906218149) (lf 1134999474738790440) (lf 15906218149) (lf 15906218149)) (node (lf 6107603027) (lf 693629112828510216) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 9395503116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401540) (lf 107213659177000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 8264952076524132401176) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087635) (lf 655411) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 8781650055176219508748) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 1286173) (lf 1286173)) (node (lf 16980074653) (lf 8412490009113151242280) (lf 16980074653) (lf 16980074653)) (node (lf 9371954918371161129118) (lf 1112518861339328548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443547838) (lf 129757271130206) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113556504708) (lf 1117002671837872200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023721) (lf 90169080578056) (lf 15504023721) (lf 15504023721)) (node (lf 3375401) (lf 130849266335776) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 990899678751719492) (lf 2483101701)) (node (lf 1564847) (lf 1026922979286351930) (lf 1564847) (lf 1564847)) (node (lf 14832804037) (lf 1112510063367127048) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 738667307118886924) (lf 1007733) (lf 1007733))) (node (node (lf 11879456905) (lf 139651064135806) (lf 11879456905) (lf 11879456905)) (node (lf 1564851) (lf 9298275989428408090648) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 16577839214) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 11811553312) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613844549654) (lf 878300895061114926) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1135012671294636188) (lf 1117024660258488360) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 15101313244) (lf 891820483057057843) (lf 15101313244) (lf 15101313244)) (node (lf 14167680482238152835136) (lf 792718202181648410) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 26940786663433) (lf 1144031966183538774) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 9298276011418640646208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122792) (lf 8191047997842755108872) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3359031) (lf 8191147092427720228900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8707863110767084290118) (lf 10134560903)) (node (lf 106114751783081) (lf 1117009265485086804) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631495) (lf 792710503654096908) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 878288799225069596) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 9297933718055750565916) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 135800692178976) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607261) (lf 130852890460196) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10625612834976808796184) (lf 1008913530995081268) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 999907980940656710) (lf 15906676963) (lf 15906676963)) (node (lf 3260681) (lf 8781641055673546145818) (lf 3260681) (lf 3260681))) (node (node (lf 11342749833) (lf 1117019164512288870) (lf 11342749833) (lf 11342749833)) (node (lf 876635) (lf 1080987070099095636) (lf 876635) (lf 876635)) (node (lf 1925347) (lf 8707601867903835865096) (lf 1925347) (lf 1925347)) (node (lf 3178821) (lf 1062939679261327396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379382255801213173892) (lf 3309947) (lf 8707863122861712195676) (lf 7379382255801213173892)) (node (lf 8855301943827497287824) (lf 138554572406908) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711852185) (lf 12013748250) (lf 16711852185) (lf 16711852185)) (node (lf 7852564565) (lf 882782501369053196) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 1414197357364863026) (lf 9298167905236374257692) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12913288357932669026390) (lf 135805658841120) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2089087) (lf 13154385988) (lf 2089087) (lf 2089087))) (node (node (lf 55528357437477) (lf 954870336271843392) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 1112518865097424988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 999895880608120864) (lf 3195163) (lf 3195163))) (node (node (lf 11879686309) (lf 900805697045331996) (lf 11879686309) (lf 11879686309)) (node (lf 15906611405) (lf 9372081019704308629600) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 8707754990291166740488) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342667) (lf 8707746005082144538672) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 8191246189211708604484) (lf 1204357)) (node (lf 61027123601455) (lf 900814493138354220) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 806234502379896840) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 108861046964236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745239175) (lf 107214464483380) (lf 11745239175) (lf 11745239175)) (node (lf 516153) (lf 8412553050711841521688) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 14764703795) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 1071933685718958092) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521677) (lf 1116999921246863400) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953428125) (lf 9150422822457658785832) (lf 12953428125) (lf 12953428125)) (node (lf 53332690051153) (lf 135800692932644) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 15838740588) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 9150593969139103825978) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999689) (lf 9127460872) (lf 16711999689) (lf 16711999689)) (node (lf 3522857) (lf 1071977664975962144) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630814725) (lf 3506535) (lf 8781713136357328388164) (lf 4630814725)) (node (lf 1450033) (lf 1008911879311720512) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 1071955126732570632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007715) (lf 76971182915596) (lf 1007715) (lf 1007715))) (node (node (lf 5570256915) (lf 878297595049787416) (lf 5570256915) (lf 5570256915)) (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 738675004706947098) (lf 68725987057749) (lf 68725987057749)) (node (lf 114248139091603012690067514) (lf 14764703776) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 14966579355) (lf 1008913530592428078) (lf 14966579355) (lf 14966579355)) (node (lf 4362592287) (lf 9372062974519473537064) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 107764152664132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 8117450182627737239578) (lf 3252619) (lf 3252619))) (node (node (lf 10920724719606218145828) (lf 131956428505155) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1477224663142154308) (lf 9371909869724328706120) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117024664285675688) (lf 882780298318970888) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3506487) (lf 882795692287361060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1630343) (lf 3506547) (lf 1062958372301406278) (lf 1630343)) (node (lf 132503030849681) (lf 131955757809750) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150809) (lf 1112497969007476748) (lf 14430150809) (lf 14430150809)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 878300893853155356) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 9150368772665060474908) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 135801497583648) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 11811815472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516209176) (lf 1116999922052169780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 9298167914032467279916) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 1112519963132674118) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 882795691481792544) (lf 3195149) (lf 3195149))) (node (node (lf 6789194545579406164104) (lf 136355549569144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 1080987070233313366) (lf 1794253) (lf 1794253)) (node (lf 59930565189677) (lf 7305703361494888349704) (lf 59930565189677) (lf 59930565189677)) (node (lf 3293509) (lf 8707854084876131860516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7379454317793767399556) (lf 3441021) (lf 1062970466929311836) (lf 7379454317793767399556)) (node (lf 483379) (lf 1144052853481914492) (lf 483379) (lf 483379)) (node (lf 16711753881) (lf 2023456) (lf 16711753881) (lf 16711753881)) (node (lf 16712114405) (lf 8781541968785162420236) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 1026927928028200990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532059) (lf 9372080982320913285148) (lf 1532059) (lf 1532059)) (node (lf 140202833862875) (lf 882803944261713956) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726655) (lf 129755660517446) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 88253503491431971867082756) (lf 1035935129564659776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 13208400242012121219110) (lf 6051162634893771505672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490079) (lf 107757508788256) (lf 3490079) (lf 3490079))) (node (node (lf 1417381) (lf 131951865495580) (lf 1417381) (lf 1417381)) (node (lf 14966972615) (lf 1135043461646352504) (lf 14966972615) (lf 14966972615)) (node (lf 8855504637150434525356) (lf 74775381278728) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260753) (lf 8191246178216592326704) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 990899676335702084) (lf 1335431)) (node (lf 12819243183) (lf 1026915282704957484) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 882803942382665736) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 129751768203276) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13892968607) (lf 109964250185800) (lf 13892968607) (lf 13892968607)) (node (lf 417831) (lf 9371846792941266337816) (lf 417831) (lf 417831)) (node (lf 14832853147) (lf 14898937907) (lf 14832853147) (lf 14832853147)) (node (lf 1693423836756623476) (lf 107762474844186) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506572230797) (lf 878307491996762156) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980025517) (lf 8265096200508301541416) (lf 16980025517) (lf 16980025517)) (node (lf 53332689952801) (lf 1112497971423395888) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 7305649328194964455450) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504384708614) (lf 1080973874617188416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175112361) (lf 130851011411976) (lf 16175112361) (lf 16175112361)) (node (lf 3211569) (lf 122054381387808) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 999907975236288582) (lf 11074117765)) (node (lf 35737416605737) (lf 1144019868133081152) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 12013633548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 679987) (lf 1071933684510359564) (lf 679987) (lf 679987))) (node (node (lf 945853788618670227) (lf 900827138058944536) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023575) (lf 8264898035527627112476) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 882803943590625306) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 1048608) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022470681) (lf 1116999921649516590) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 9371783753541599313964) (lf 8523341883) (lf 8523341883)) (node (lf 55531981545509) (lf 999906877402497092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 891797393983979546) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 1144037459110920259) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 9371972920119112007752) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 1062924286098145288) (lf 8255299691) (lf 8255299691)) (node (lf 3440955) (lf 8781532974780047196196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 1071977664975962192) (lf 40134926082057)) (node (lf 132503030833297) (lf 131956428898400) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711868617) (lf 1112511163147206668) (lf 16711868617) (lf 16711868617)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768329) (lf 963877533110681628) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 1080962877084827676) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 135802839924768) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 130853695766576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1351843) (lf 900827140340645946) (lf 1351843) (lf 1351843)) (node (lf 70922862534689) (lf 9371972904725949218860) (lf 70922862534689) (lf 70922862534689)) (node (lf 15906676901) (lf 129754385449040) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 999889283538255904) (lf 3326221) (lf 3326221))) (node (node (lf 128655344124076) (lf 1144050657881211000) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 9298185957018279116896) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 8781442887394336833544) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3227975) (lf 999889285820432420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1206980094170578948) (lf 3383707) (lf 1071978765695696990) (lf 1206980094170578948)) (node (lf 1532083) (lf 8264916047727113371672) (lf 1532083) (lf 1532083)) (node (lf 1117010369560772760) (lf 11811577904) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549845) (lf 1062926485121794060) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 1144021518340046878) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542837) (lf 6862999530218191224862) (lf 12953542837) (lf 12953542837)) (node (lf 140202833862863) (lf 1112497970618089508) (lf 140202833862863) (lf 140202833862863)) (node (lf 69827243532351) (lf 14898937936) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 125906229436579) (lf 1144021520621748288) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 630578719991365640) (lf 15504007367) (lf 15504007367)) (node (lf 3277089) (lf 1071964470836232224) (lf 3277089) (lf 3277089))) (node (node (lf 1941677) (lf 963857191340261406) (lf 1941677) (lf 1941677)) (node (lf 1827023) (lf 135800692301860) (lf 1827023) (lf 1827023)) (node (lf 1957999) (lf 990866693402886152) (lf 1957999) (lf 1957999)) (node (lf 3391829) (lf 1062946276331094064) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e11282c09097208442552098aa2158432e520787d248161bb842f0725480e37a8608a403100486151678802459a8ffc03503da151439b51fd835647ee2b885b0a3ef01e48fb50dfa1be06da41fc83f0bbd47e601c808ca3e70ebc01a91f3080d47de01691f68ea71f1c3a951f7a3e647c28fac43901ba11ea8f9c7f30eae01fa8f8c3b3080d01de28e840880eb01d400a8076a3df0ddc1f4842f00860e328f6c5cd04460772850c04922c90646151864121421ec20c4c191003206228f5c055046602928f4c1330581479e24d865ca3cb0f3403751e383aa0b023dcc2a30f9a1ee23b7c86d0edd47860fc917ea33f173c8cf50ff8582015411680a8902b43fc40a513386ee0fa41e5803d2265477e3a5875790da1d5a8eec37b07cd476e1bb8043071d47664b9897f0e3625ea40bc81710921f528ebc01d01454756361870ea3a72cd4594871b1671474611782c0a39f08c484751cd8a4e130a8e5c2310b9a07728e4c1f9238f057c0f051c58b9a077a3d1c7c70f451046208865ca2c317348b0485390a619028e1c01d0219470600f818aa35308c42e691a88eef209c3bb51bfa36a19728ded18b0fe520f641e886d0fe546ee20f84daa3730ddc1f49186a36f1dfc0ab482590c22092406c863101946d61be85cf07cd46ce2e885cf0cb946c602680ab014946be1189188a35b013401c80ab00e11e063e38780a357172c2e4865ca353078c00f80a8a34f0ddc01e83c9071d46961218153042a049c05451a38946172c1f351a1804a0f9a8cfc16503c5463601f918ca33b0df432e519b83f2435a8ccc15f03b5465e0af8186a32b14642615193802e042a3afc7c70ebd464621784d4a31f007c052518d83f2024a3bfc8490efd462e4368814a313173430f51878b9a0f9a8c2c0a7230702a48c0c04d016545fe11885cd21ad45f602680ab014545e61bb83ed008245e28bdc0c9101145e62b2838ea2ef17340f15175805a02028b9c7a10ff145c634d86970a2545be34d86970a1145b61ec822d02c607728b5c13b06aa02a28b4c15f0051459e11580a4a2cb00b4031516385ee04228b0c15f03c5457e01e8072a2bb07dc8adc15f031545668a98080a2af0f548aac283050200a28a9d0990bc105de0d88176a2a316041de83a6a29f06ac039514d846202923d0c8210f4144be01a912ea2970fcc04950b987de42e2840c19921014526292840a90832084420514787da024a288c0430721143628883dd0a19142e1ef83e50a15184e309860d07cd43de34b835121ed1c3e34b870ea28b00f41e483908fdf1fbc1e851438fa21fca8a0c081227f101489ec75f0f8e1fea3a6c85b0e9944ee436883c85e309dc07882f0a27309dc178487d90fe21f289bc2b706d544d689680808fa321b43e85133885e0e32898c76d0ea944be03f8383225b1d7c3e387d8a257206c43587f0a2531a4484047cb8f961f3443d47bb90fe1eea893c1151d3d1f2608a8da286c71f241b151259d623854891c1111d3d1e9e0888eaa8e771cec3d38288a243153c32e511f81921034220511da20a0a2288dc69709f61c3c15b845090a3214414451198852197288bc67d0bd21bb288ac34906d50a1e34682cb050d443e1aa861c90131a3433290950d461eb688788088e7f1cfc3d6428984ea0a22889c6970d721c2a3ffc8750ffd444671a8e33075e38da3d7c2a30d461ebc887c87f10b9443639d87bd05dd442e16a868d22151e4e427879290c3218c430473d8e7a219a885c1bb0d4644263c9884f10c9441e16a868d04ea199c0b682878d460a1c882d0f910bd440e0b68eaca2031d5c87fc86d0ef943ee1a5836a901f203c41ac84f1069214687d80e28e871d0c4288640a1fb43743b250fb8ece43e643a87a6a1ef1b1438750f58e861ebc151483190fe20c284fc2a3213e1d92879c1171d3143c62c182c0a1df1a1414942278d2e0d5438787110caa089c16050ed875e3092875c1870add1da608a81111d6d1cf639e8768a1d309fc34b86c50cb90a4e13e8292a1cf3fbc36a8feaa1cb0cec871c6b305dd43860b781b6a1bf20c443f878ea1bb21fc40450db8d721c326bfcd7f1af60ebc6be50d98b8e435e0af81dca1ab05740d450d3893e041a868cba917ee1c645fc50cf80820232866c4490749432e10883f3007e023a41fc83f0fa7216c3e944438d26110a846c04121191e6e10e82a30f36218c3d943a786f20e9a864c04107da023a102c205011d1e76427879ca18f00cc0f3808104821d5c436879ea18b028c052807100de035c1a982e72121430e111861c8e6f02043ac87370fa60e12860c75b217f212440b50bd86de151401b8384a17719f432e50b98b8e0f9a85bc5c107cd42d610085f6a1671f5c3c5c8210f1542c6250865ca15f12941f3478980661e24040c079010142b601b81b1076242ae0248062a153088405250a7803e00640e98070a14b0b8c1b550a3887e190440590a190ea214a3edc86b0fb5427e43f87aea13b073c038509b86ae1ae4849476d90d61db284cc84110421d723c4c1790eb2216c3c4509786660bbe13b82eea12b103421f50938d2e140438750918d320684160508f880202a2846c3ed071d185e34b86172117069c2c35089858a09d40b98286a10f07440e082c097b71a443498bdaa10b0ccc19a8b68a10701641d550818a6215da34fc68d0d3d) (ReplayFast.packedGroup 6 0x205e40b838290af0fec02883a710ae0e92973c05106f20f0c4164817902e4902972c6d50a4e1312971c2cb0d414b8607591d0a3cb02ac026803923c94b7e1e09254a5bb015c96dc379078220b296cc1090a260d4636283510e1929765208a53072e297296bc5d124854b5625484a70aab15542b3865ca18b02b486252d38ba20f9a968c42f07760e32967c1f3011d4b3602083ed085e0f1c1c652cb8a8a4b12964c52d09a54b1e1f785f6a58b16ec2ef50a9809a42a28f1c1c323c54b0e07580e905814b061e6804d00de01c407580e90386474416081350141494e057822124a54afe24c90b8a417028c90580a4a57b0e044ba52bb846608d416051d1845a474295cc13902760b02905c3532415490628d9240a15302bc854444f889e107295bc2c10d5216da95ac17f00511f163e28640a5670a9c09e52b18256124c07b52af846a4612956c05300aa0b028f4c13523d14aae24a8497084e4aa640287b4a54f4a041f352a5881a14c4213854b1056200a951c19921be2112950c40d087e109c3ff880aa53f43d43c781baa53b107c42a529b8c3e162431152998aba0e2a94bc05b05814a56222841ca42b057c90a50af8b8242ba896d12d00fd4a4e28c84bea51b0fcc94652918aba4232947c3f3042200fc049528d8402024a945c20101214a262c283a8a50f079c040528582ca14da941c439083e11fa8a6c401229944b68968384a503171493fc5c30cb949f636584bea4f717142e19242a4f3479c32e85c507cd49de11881e2a4eb14e41c252738f622072938c37707d60f9a937c1ab00c515ae1f5856aa23f17041fc8625223d4976011818a8ad715ac8ed51df83ce06c492e90a0a2cb45d48ef9164a4db171c0fa81dca4d707940405269894e1972933c23121b1499629881990aee19bc931c8330fda152a930c3ef0be6477637286df23ce477432e525f83ce42b492ed1df22e9496e3e8874d247748ec8ba5259808615ac90352578402023a92ac3f910d9494e0fa81d30c5609aa91cc1fb02be073c91c525187d6157490d524f8b8e07d491a5233807a48ca926d1210bf5492e1a886c50e2544862ad91208f67152c41587b2a4930f4c1ef85f6a48f170431285f6a48b088486c5243885610cc32e40fb891a03ea920c487098148fe3ec923d8ebe01fa91dc035076242840b78384a47300ec91bc55f031548d61f5862b0aba17da919c3bf00a201ba06ac0d101aa00a2918c6d50bc948be87b8622a45b16041d1522b871e0e3421586830aa21972857c3fd215d48a61e4838ca44f1b542f047ef88ae0e92009c0130fdd485e90b8384a44b0ec41c15223807e07e404550cf87da433a2a9c1610aa54886111861ea43f0fec02b921d842a02a28ffc48d01f1220e3e28882a35f0f3c26151a9803207722b6c5590ada1972008c76d091a004407b51698eda123407d801180221e128a8c7c505dd44be016807ea23f160430e50cd83d645d2862c22b014d42561fc83a48aa7154c2be8536a1030f7c0ee488587f6015c8a6487f87f6015c05448758b0606a2439c1cf00e521be1e083a690db16041d347cd80ae1f32435c3fb00ae028a431c05106f245a242dc8050849216620091a882b7056c3d94857809a431242ac079225d1cde01a8736850f199c143485386de47fa427c693223d21163489080905b0fdc86645798d2215e22bdc6910af515de348857687070dbc1c1438786de0e1a1c2c36f070910fe349843e904f1a4c84a46a58d1a1a92350c68d0d411a8e34686a288831a4c22047038d1e1c0a380c68f0e010e7e1b8839e85e709dc17940fb80f603ea07cc07b01f10e761b8839c81ef01ec07b428584ea0a12145c27505150e6e1b8839a80ff01e403f408380f2020a042c0790109200620091ae8f9b0fe48a847c58f9a1f123cbc7cd0f2d1de63e687788ed71f343b5476390c61d8a3a2c8630e891f1e431880080271f1c009478d8f8e1e323d8c86d0f611e1e43687868e83209c3a04739904e1ce2408c8271021201641388048fcf209c3f34773904e1dca0adc84f02b520ae427882c8fcb213c3f2482190ea214a40dc87510e51fb643a882a8f7b21d43de474790fe1d1a05cc87f0171012e43f804a8d6f208435b47eb9042221239ac85b0e691f7e42d87de8f0b21ac3c2473390d61cca3f4c86b10891ede435881a8d6f21bc35b464190b219023dac8570c811ece42a864087a31fb41e847b18fd60f423c2c7e907a10a8e3db82a28f071ed415147638f660a8a3b0c7b10545056e3c2815a8e8f1e0c0ad40b98ec202e23a0c7630171012e3a0804a8e8b1d1402547398e8e012a009c73900251cd639a80128e671ccc009521b807a0e3a8a2c3772289436e34b90da8a230ddc28843ab86f20eaa1d1c3790745420e1bc90828e171a5c38547138d2e1c4a386c6970e1910761bd841c871b0ddc1c647118d2e1c4205fc283017d422e34c908a8b0f1a642c350898ce242221d4c37907510e961bc83a48a6f0df429b438b86ee0e2a1c9c37707250e461bb8390871f0ddc1c744518d361142908c377242147ae20091eaa1b307ec86c4bdb8d1a2f6a846c3772119212620f84d4903f212440f521983de435a90bc7d10e9548560f7818aa42707240c5521180860fa421a856d0725479e24e91e6a2d300ec8b4520f83a601b28c8c3e9232148361e983dd09a9)) (q (ReplayFast.packedGroup 6 0x51c602f81baa8df065c0db546d8cda0a223e5c7cb0db151ae333828aa8d31acc89c546786aa1c42a32c7190d5a1c0aa31c6a10db6518640d885ea8bf0eb489a418385b61a140c18292a8bb14e4896487d90fa1e3aa2dc6eb0bf151664528028a6ff0d4c9bf545785ce0b02a2ac11701054d8e1189362a8a700ec14681cb030d514612082cd0485513e0fe93b0a89b048c8c6544b80de16a4036544980664a1aa23c1e522fd51162c290d4a887127c9b254418dd21972a1fc11100fd458e24f812122c550f616091d105ea076aa1dc1b103ce091aa1cc1b104814f0e9e18548a86f217c351543580ae00a2a19c18f0b3e061aa18c28d039a061a917d22f22ed50be0fe8092a85b1494204542b87c6188aa14c6150c59505e02483b3282d509e1fd805710d60e94093843909e1505ea0b91f0a84b1734311460b80ae1fe4305884b079e1812a11c0ad26a550861ec81e0a37b46f4261508187c600a2421c843080507ce0f99080a70f0de49c3541f8a5240e2a0ec12706b2054a8e0c0152381485601d9214a837076ca0cc0230215505e98c8062a82b0ecc8f893192141047e1f8811f23f1504e0fb90d6a4ab015c92a4569841e171c9fe45578ad2155c32e541187fe028a305c3fb0ff21fc442587b709e613bc093843901520eac10a85710c15503e28b8408a65f0f5c997540d807a0e42a05c2cb0515502613b833d0f71501e0cc85798a6215e28d0c2f703bd0bee25482fb23414bee0fd91c68f6716ec2df87b2a353157c1f98211248d420605682212352023c00a8019210202928d4c22107a60f648d492faa5170fcc94540f7891a044c07b522980720fb49145405907a177aa01c031076a0e0a976d1b125da4dfaa00c03507054ffe1e3842f27754ff60af82f703c14fee1f783e50bce136a9fcc04907394fde36585dca7eb07ac04053f383da177a424c10f10914fc62af85f4a7df045c91ec4c3247a20629f6c379077620b29f5c36904d14a268608082a3b70ef48ed405b80b64a2294bc059252d4fa61f6838ca7bf4f7c7cd851d1f194cb608f932ca7cf01a417380eca7cb04dc08653e38dea18129f0c8690d454f7e294852120c54f760208392a7b74c8c03053d980920ec403053d7839206229eac1b722121a8a9e9c15f031d4f462068426a79f1fdc202526b8eae49aa9e6c53103214f2e0889366a793015c1fd83a4a78f0324950522d87f248b29e2c2670b6d4f0e35187ed10bd46868d0810aa7830eec1c553bf876a10129dec3e907254eee1f4838a93df27bc4f8838113e94ee65208a4b0702296a9dbc6650d414ed628093b386ae1c429d8c3f10246024a9d7c68d05ae030c3b1456d8ada010c1c953ad83fa0cba9d5c3b5006201829d4c03501014e9e2a8857d25094e9697b86a0a7471fc420453a18eae1fcc20352f18d660cf4978885ca73f153c8f3512d806a44b29cec0d300514e6e140816523cd4e6634382929103206c44053978862479a9cad143080d4b8e33392e2a26b00d489a8382a7271a6434b8618a7230f941eb8093271f00640f0473786de1cda1d0c4510742120a9c6c5bb0f094e2e093843909e94e260f585e0a70f015c41650c1a18213029c2c4870f61137622a83a489af135c1eb84dca70704440f58082a70300d4992537f80de01c40cf92c2a2a7454c042537d807a0efc42b537b84024de62e381e0a6ef44f42045375875e45229b9c3d907ae0bdc9b8c10b26df008c0f0536d80920e6a9b5d14307054da608a9367806a01fa9b2c2f702154d8e20091b08bfb198c34f45f58bea0f642fe476780be442a319c0c50592038c3b2876721ba43e421f86330511068e014915503460b0235dc6bb0d7a0f9a9b0c3c500a249529afc3af08094d761bb83e907cd4d6e2e69218a6b31ae437653578cce1a8a9aac66b097a1b6a9a9c05707f602929a8c66b059e0a229a7cf790daa3df29a6c3550c2a436a1b2c71906720d929a5c60f0e214d26309870ca68f17042fc53458d721c3a8cac48723294d0e24c83fd07cd484e021815f0aca484a9a0c03303da020299fc51708054cf698b91f0a677045c98a9148a6731b2c26953378b721b2c2fc533589aa137424286cb0f0a20ec2f04205807e0812285c50b0a120d5c38644898092121c24453338f261ea2995c1b72656152a998c04900620dbc3a587dd0fe601841cd840501be147c0a4807f10aa1d6495087d30cde0e12997c3e50bed4cb624f84d4a6571fb43c85329a64e44f48a45327805a4c9608b807ea6474c642025321893e042a93fc5fd0bee1aec93f531f8e6a1d6298ec55d248d4c6e2e285c3086a10b432e48438f0a1fc23c6c78d10854c663a987faa62f1f7c3fa5315a27a01fa989c5df21320202988d13d01014c3e24687b0a16742cc1c2530d8b82187a985c5cd24ed00360068062a42f0ec40189216a6131b2c2fd53078aba0f1c8465305878e14e4846525787e6495a981d0b302f14bee05692faa6030cec3cd52fb83e64bea97fc75300c54bf609c80a2a5f7088404780a507b2007c0ee5217a15a151490b52d389464b4a97cc4a30942155297bc7b910d14bd625183e6a5e700dc2a28386a5df11341d244898916122401883b10736018406292eea5e31eec17752ef87060e141cd839d084614c4851525187964942976d17d06a646c2975c3ff027645f2974c3c310ad) (ReplayFast.packedGroup 6 0x47a48e89184a9ab44ec965548f90fe076c080c34f020204f2976c04d015600e497653fb907a4dba05ac12b016a03da9cbc60729aa4dba98fd31109aa1ba48f3531189b24e5c26b52fd809a00ec8aa426d8452029c1a4826ca1e71da48798ea4a56b061495a427183120c54138525d802e4972944c04524de470293cc05325f9470e09b91c3211d49a61eb83e50bf141ce34c869b00ae0eaa6d7c3ef0bea4fec2fd4d5b891a121c6d74d218a2e148c7024d09806a33ee988840699930ed41d78db8998b1404282847c997b3e9428e8f9c9973145c2918f9e996f1a641d54cb58412516a639c3ef24f1305608b924097ff532ca354a7589261e1242bc62b27e107160e28ce68e8b130c39cc48d090e3d1a36cc493025603e231fc5c70442077a31ac4c507021012150c5c70442468214fc28304fe042a14eccb9075a0ebc42b8f1e852b147c294907284e70ebc203417d824e1bbc279404b83fe012a0bdc41f251103ee2549268809703ec639853902f6012c690817d0abe3402025c4ad0a7205ec31f82a104f60a7c31a8279006a0dbc03c8c7f052a09cc3aa87590e661f4c1c38385076a0ebc02587fd084d09ce29c817d006a01fc14e811104e50a762af8cb6852b14e40be86eb07de00d403c8121093e52c453a84d9083e011428a83870fa61fd420583ad075e171c2b49163234233ec04f948e84e7157c66540fb98e605ec1398cbd196a332414a8d5b01f6331214ac539006a01fc3ac87d3070e44b403c836f263e0a8414f85d3076a0ebc3a2804b10ee1d943fe803500fe1d6c3bf863f05420a5431d8635084e0394292829d02ae0d8436c427398e614e40bd82731a4205f42b48d0084e714e40bd82a1052a09ec14f863504f200d41b7807918fe05f468487550eb21ccc3e98045070a0eb41da83af0e72012c43387650d460a8414a827304ee171c2b482f723422ffc60a8cfb045a08bc1fd83a7258603942c58a9a9a1315a4684938119954dbe28f84088807100c1c14d278b8e4dba65eccbd01f6349a639cc73250f0fbc94354db8b8e17ea639cc73191d327e1eb8c8987ca17ea639cc9706de01e46399381022e1d5c98f87f3008a4dd4a0791491912327c56fc3ad10591dd63f9940e853b2b7c07d82a1052a0a7c14e836f00f24e0408b85250eb61d5c98f877f217e1fcc2619375090e1d1402587750eca04c40728150a9b30fbc37584daa9af4ddc03f543f888e1972929c01b004e061a859c3ff0151339e146818899cb0f4c1ef85fa982310a426d4c0f8d36035c16040ff864e03fc197417b8c564914110817a95bf0ed4994417b8b8e077c92991a129ae14e456f8269035605ec6088d0082f709e413a8035181e05ec6728cc50f1604443ae807e95bf09d4182830305fe17e456f83ef19cd304660a8ccb196e0ed4088912c981f09e413a803502f642cc3c583b50eba3044a1f8c0ea9af09d42fb85f507de0c241878adf19cf332465accb501f6339a664c11702223322859c27904ea42cc0bd54d58fd21fc2a69c035075e53328a1c38522864cfaa68c6cb0be9533e9c094afa27a50b2981c03726050d9638c8364a4570f1c915516980f645a2008c07b002151f6339947c82ef00bc0bb510585964412a32c6630d4502e613d80b88e8309ec3a0474784f21d1a143c275050d51360ff94aea8170ce4a3253fd8cce502a9f4c1f727f94e9e2e793a6a42707bc909535785964d5a94ac4a12529431620090c4907f20fc1c2516b87fe45aa9eec3f128994bee2e392faa73301049f4528587da4f728ddc5cf2509172616e93988aa717242a94a778a2a136253ac03506de09ec13c8733263e1f3c08791bb070d05f601a817c947f29d451f872314ed5336a658406a8b70fbca2d54cba2860e12a64c3f706f24afaa63c3610485531637594b0a50f171c37585fa82fb4a1c0f3875d0f1605f2a61c3ef0dd6171c2fc54c1890e13c2a5fc5bb0c0d4dbe17b936f020944c63f98408905b0de441640fb822a4da489880faa97b088c8d040fb84f609dc07d531f84f609e401a931f26cd443e8878618a977148c20445e58d9617920bec27904ea00cc0be4849a80221249b3485586de2152a5cc03d281a115c03951478082451aa5bc3bf243552d602192d082ef09e413a8176a75701249d554b387664fe2965c1e925954b2624c92c8a963127c09084da8807450c201421f83e20bd410f81daa95f171c17a81dea95b4b0c03954ab83d652a6a16913d28a9529e43087bea94b009c0ee54a3875e42f2a50c62109e5131e26383e6a58f171c963522d88920f04916549f80ae4b7aa4ec4870985526e3a188710db546761bd919ca613130c2dc9308a93308442fd5497815a459a8bcc3c722f15016a0291f0a92b00bca49c1b1282d524602b93eca5af0ddc1f391b525ad430e2e686292185523e22983a4a91b0dc4441548b8c3a186c1ab85cb212552262ae93fea79f130485f93cea90f0fac1dd9298a90b171c0ee52d187d24b42a41c3f126594c0e9818384a8d7147c202535b808210bc9f452ffa5fe1f62441c4870f091c060f380848c430cfc35a82ef11061c0230dc62107be186a882d46b220a4b8a3e5c22326b50d9635687cb06c9520635986daa8ff19c414454778cd251daa3ec4b927a151ee2ed86d8a8f30b5435054778bb61acc36c54758f761e92a39c4cf0649))) (q (q (ReplayFast.packedGroup 6 0x210414e8cc9183a36ac6af8d2318520ec46a3925506f2015c6b29155259600fc6814dab99920a746d594f49b9b0ffc09b91d7021936ae60e829d01fe1f3c3eb88411b563c041d6805724aa0dbc6e690010b764b6c731cffd14ea211c7974dcd875a015c92a836f25b63c0c2dd92cb1f9a29d44238f209b570fec1d68057074e15fc1d292db089a111c9964d538256044c17691fe99930a741d6804d183a02ac01c91ad00de06ac17381c3039e354c6af8cc89aa70eb460e91ad053a073c01c804d01fe1f5c4208d531a46455468183db259646c41188d649aa70eb460e91ad053a073c0e1804d007202ac03782e703563326a7892ec983b0a7470c43d18b9a10041189185009a04d409991e305ee078c00c816307a10a7614e8c1d1b55314624694f2983b0a7460e83b501fe1f4c3fa87d710820eb402b83fb074a0e9c62892550afe33246df92db26de3802664c057199236d496d936f1bb5332602b92db089a111ca70932d259637349b78db298a30fec02b83a70ae249549cb429d983a0eb46288cc925da0ffc14e4cc998a20ebc70b4c51983a398a625c7d30fea312c718936f1cb9312e3e987f50fae2104625936f1c7e4b2c7174c4b9d1e4b2c72640ff81fe324460ec3ad076a0ebc6258c35183a304c6018c2524aa0de402b92db186e4554618803f26de305ca6a87f298971964325837f009a311c62a8d53015600e48d69155039e33f42b78545114d311e026837925fa455401c8c6118a2311c625925525ce15140f48c6718ba4fec96240ff81fe3324a7294f4a9ef0ec477854f59de20ec46cb54f382261302a72ccc9075a0134a7280ab007246b4976806f0356070c0e781d529e30f4c1ef84010f1b023c0f280ab009a03a49618f011d8e3b5c3c6815923a2078c1a780a08f1b1e3478154ef846a04ec84754ed82c621d2a75c48308f61aa42828c0f0b06188aa74c3ff29d2461411a8233258553a60e7804d0276026440f92c2a9cf0d842908152a9cb332470c54e3803245daa47c04d080208c42e6908f03ba04cc09a801902c6478c1e8c3d100e520ee0af883a999303fc1da83af199236529c8c07b091a50b4957d38d0fe1464e29683f10932048c26a4de1a85a00443f84dab875e0ed46ca4da38ff250b26bfc0bb021933261d780ff075a33241ff92ed1c2d33261d783b501fe0eb41bf836f1b4635fc6648def1bae37b428f936f0fe21fec3db8781108e36ac03d812b092629d427884f3271a16e421c86ef1be2200420082312336188c6f98dc90b220d849798155083e037423f4da381fe368c14ec0ab00720eb497683d3011e079420083df235a07540e781c30356013403783af01d24b0c6f08ed5075e3bdc02683af1df216ec8e880a1069e078c0ac878d053a3d623c6c0370a8a4b2c3c68178853b0ebc1b78fc7053a400e9b78a750fe1378601c80ab2581368e1d780ff1c2d20ee17b81f703b5207e2c190d487a303ac96191e9255d03fe02b8da31bc203fc96d8f0107f60eb402b83a5087249541b7883b1ed63ff480085bb108e3cbc03d812b09260f4440f84f10a42400a41dc83b1dfd2136095849309e120ee1fd83ad00ae0e9c2bf8571074a49542268447265a3c0c42385bb06de3b1c965883b0fd229d430286f51e99211e0fe82f7023a4dcc9c8919301251e8e3de876081ff0fec1d68057074e15fc2b883a524aa02cc73f8e591d0221ac9a985bb01ae085411791d125b6111c09e8607108e213489d87a3259639240e680ff03ca4fa414685d129ca062207fc5e104861b2c1ac81f7051a03fa6f0cda307f60eb402b92ed1cfe4b6c1d6925507f64bb474085bb1cb2015c1d3857129ba39f472492cb10761fa430286f51d0529d603d8a749b470fec1d68057074e15c492a83b51cc64e5c6d18ddf1b6a4b6c6ed851f26de182c37a8de0a65b015c1bc81f9007e057ca47802923a207340c585630cba02fc2e894e69b470ed41fd83ad00ae0e9c2b892551b4636fc70392db1c02147c9b7860b0dea38226d1c05725b6495402b83fb074a0e9c2bf94e10ae211346d18dbd29c6373496588410ff210246e9c5291c09368e2dd836f1ba6538c6d992f32596107c41d88410fd21fe43028409281e14542708dbb271a0fc403d932d1b45538e0fc803f02be538ca474dd38b76147c9b787f30ff2182c89d884b0dea4b2c30382151ba6523e02b837903f200fc0af948f0051538621c83fb00ae3704701844d088e147c9b787f30ff21fc489d87a10f6e53841e785b909e213bc093812b015236c410a91d129ce37440f4824306c205040fe811d05ee188456354e783f200fc0af91c9039a0bf40c594e58ac61972a70c05706f253846e881f9007e057c014948f29c750c48e854e18a8a07a42ef539780ae02cc6c38d851aea4d4c2dd92db042a4e5c6c14e6387f60eb402b83a70ae2495497694df1cc24b9c72e8e310a3e4dbc30586f51cc5537e1fd92ed00ae0e9c2b8925529be38f474992e71d1a147c9b7860b0dea3a52a6fc05725b60fec97694df29ba53847268e3b259621043fc84090a523a42a70d4dd29be16ec1fd92ed00ae0e9c2b894e1259620ec42087e90ff2181437a936f1c8153861fd92ed00ae0e9c2b88e2f0a3e4dbc30586f51ca5537e1fd92ed24aa3882a6ec05707f60e94223844d25da0e9c2c2803b039e218c03980bf01d6) (ReplayFast.packedGroup 6 0x1fe43fa874d00621f441c294030cde137c3f887db0fd6311c1b7941727564db40da80df2542202429293911a2a3a9e1b086d50e6134564238f289937211c9ca4c9789be311c76289d580621fcc3e8838528061fd43a687f10fb6505c9d5936d27f2037c407c827101e211241fc40700621fcc3fa874d107e3b340d8806300164b743b78f0f1e12211c93c8ea882fb1004118880102fa02a239ac407016a325c3f887f30fa21fe442587351a2600c41c2853b280619bc3db8c4725ba0fec02b84ad07824b7c1d283a7087215c476785bb0c0a181c347821510fe049c765851f0df61bd4278840f084e1ff468a87428e8f213479347359a26325c62380b51d8a00c43f987d1070a14ec29c94030cde107c3fa874d0fe21f6c62384ad06de0124327941726da4fe49d585ff0b7606ac0da81af27a210342b880df0ffa1ffc950874710be29d435180b90e6a3a6c664948308e218b44ea4c97816a344c20387f10f6e20fc02b83fb192e147c1e083a5087221344238ea8992f00c43fa874d0fe61f44a018ecd0362018c00483850a7e20fc1bc866f06de49d4787483f8fea1d3476690ad1ded02d668980b523c24f7420387f30fe21fd43e8874d107e4bac02b85bb00621f441c2853b0a72500c337836f1976211c0d5806300124e3464b9391270a4b6c7534c979936325c9558ea4a5d700c41c2853906de32ec42381ab282e3bcc9c88ea0907f00c43f987d1070a14e4954803f00ae0de48aa83fb041a057c65d883f037e50f422683c107494aa601887f30fa20e1429c8ef9195333bca0b40b59a2647849ee840700621fcc3e883850a721fd43a6876f007e059c10692891e123c546528ca90fae3bdc1bc92db1e1e057c4238029016a3aa293cc113256149d620f83f1095a0ffc24c852d07ce520c6528ca90b723aa495587b0a4c701249fc8063035e318a689cd131b19466e03d919a9a27344c6ce8c471b1d03e609380f8a4470d8437a872ca3cb147c27951578b020eaa731c40d25524f42689cd9d23c2344a6afc5bb0bc1344e9ee836f1b32367c42393911b15341e29c8cba99df06ac65dc03f03f2456a631c53124c615da146cc43051a03fc6248e1e98b720d44324c49988e3842146cc2b1c3e03fc71085bb18b603fc62484070fea1d343f987d100620e1429c828d0062317a62dc4070fe20f7c1ff836f27d2340a146c0fd0166028c07f8e1f1856316c117822d1c4216ec20387f30fa21fc40af81f706de30fc14682c123d249e46814c5b989203f405980ff080e1fcc3fa87d10e9a00c41c2853918b6317e0fb928898b702941ef9412989303f46b8428d839a0a34a188189005649d2622c8211066211260ec83110ba1a8a41fc15f03ee0a340c747d78062101c3f987d1070a0e0c33787f50e9a1fc43ed87f910964eac9fc936d0ae615d42a580e101be1034414882f0f721ecc86e8743042e182437d843e8c9f00c48f894170fe61fc40d787d10fb60e0c1c293f926da19bc89493d1053b201441b40fd81fe0a7407e8c591ac234943278d07217a30743eb464f807202ac32782bf189103f614e80ff188a320c01c80ab0c9e0afc0268cab1a46316c67785bb107e03f46674c5b9956348c32782bf18b600e41b784070fe61f4485e8d13108e07f465d93b12722343262dc0390156312602680fd83f2057c911808f07a60f548be802901fa02fa622c29d185203fc1b78c6318ae09cc3f987f90fe21f4442590bd189a348c63485bb1892317c53a8c45107608549018c6c9893318c63485bb07fe31248b88485094a1e1403d8c4498930ffc6348c6318921a5c34d8137188a01ec9c8938d18b6121429685089a47100434b869905cf08c4a12429d81fe0dbc14e82e71cb23ffc9b190010b76455c7d590bd0f9e398c01c8d23009a0ffc97591b1045a4e5c62542e7853a03fc1738d5f26c6455c763883f0b763c0a6afc29d1c3121ce18e818c8f1b00ec1e6887285cf0a7473f80390156357c02694ad26c60f348d6806f25da06ac17381c307a60f7c3c6519b891a4e328abd1e523360134055803901d603a41179156a95b0f340e791aca33746c41ef919aa2af08b416081f922ad4fee05d8028a72f02ac1ff92eb24f2478a41fc0370a8a07a441f53959d923a6c9c88ecea43f0d842948154a3af14948025157a2ae023a797c3ff21a90a7607f829d01560f34797840122c318b452150d5879a4bb2839d17304813ff63b780f69e5f00e4055804d25da227c8aa4d47809a473a14ec29d1c3d072e0e581bd05810a7607f829d04e61fcc3e890bd1a8e3842721c34f22c1351e6a381cf007601341e6807301d603a461f91d09b5716ec53a4d47853a073c01d804d01fe0f3403980eb01d2057c13987f10fb61fcc3e88c3f03ee062ca1e853921aa0e142b880010739340e70e8a751c19332631685b098c3032c1604c4b879a52b214ec29d1c2d040605283db07be0ffc01481e3014203460688100985707dc8bf429d809a0de414e80ab00724554974429d853a318472f83c529bd0a7614e80ff1856390c85e936125ce312a623d395217930ae1e28c4729bd309e093921e853b0de497e83c329b903fe07f829d1852309c61583b11a91309e1da83af184d30a61fd9072853b03fc14e8c94983b210496593631ad10a7634d8699075a01341d483af191903fe1d680ff0fae)) (q (ReplayFast.packedGroup 6 0x1e562b886068e8b214c01a807906de36442038d090fe61fc43fa87570fa21f6c3a6807f28020e142a085d70f62103c2598ed50d175054a5993ab05a606640db8427100a1e5221fc885087e17fc42987451b8a3d547d48c9723e110fe2ff8f711bba3fe4203843f0d150d6e005803519de0d6a51ad2dd1c05282e294904c90df079c7e447d7880e44f4a24476b8ba207723a2c0350ed50d6e005886f02c2002c03e80b306b61d14435935306a630a41fd8057006a33ec0f280fd078216141d28a43089a16542c48a0b031208fc13e8a350fab0b6416047459b3a1d1475d8ef7080e1fc43ed816727f21a4465287d686b70584005949f0bfe0d6c7c39447006a02043ab87f30fa90d6e1ad8d9c82c3002c0b08d1525ce3b74a4f885307860fec02683a70ae2343c7d88faf1eaa147ca35860b0dea3eca68ac00b006a33bc00584070fe61d5ca248ecd1a1f058467ac3c3102f30a41bc92fd29b9058600588171dba33d476a88531d82534c29c83cd0076073c664880f02ba05842c34cf5809a00d403e885319ea3ea47b48d1f1a3a511c0408757079a1e343f9877d28d653a47fb4cf59a1e00d4429807d080e1fcc3ab808103ca0f348bf8cf519e6523c78d4d138a721cda687c853006a01e48f981110ed63d5240bc00b006a205c677d3a127e9205e77b800b102e21be20387f30eae512476648178076057c0e7880f806a534c20385390fe649ac0c547d5a0ae1ece294840a8efb00ec84e4771a9d61aa427e847e89031aa4240476ba2fe079467d47619aca35a48e8474f8872049ca60474586b6415207bc03123e21fcc3f887f50fa21f6c3a6940301ee0e12327c5390b5d0d6e018941723e206c439a429da5ba3a3a146c76b01c50646415854a81ef00c407b40ffa7a20a7442240fd87f621ba07bd41726da0e749d580c5101d02de2de87b2816b1734917400d8d2a1202005c0ff01fa02d41468ed71d6a365c3278f01001a3b1c67793dd1dfe00c4077812b00161d2c3a7918b0ede1f443bf8efd01ee0e0c1c2851b02261d146478c93016e108c29d86d902a61b44320835b22a1002e9ee8eff025603bc0188efd0a36044c6478c93102e108c210877d01c2037c3b080630016011c0c880f68ec300c477f8113102e10842118c93191e146c09580ef035606bc0c886d91a0e0e143ea877f217e054c3a2835b0da244343b041918ee21db43e9877b10260e140a987450a760d6c36881908efb044c030815100163ff43be464f8c9e33be4238ea299530dbc3ed84890f09193e6cb8f01001a3b1c6cb8f0119520dbc77e864f0f9e123403d938d1a1d193e246807b06de193c3a58cef1a1f47847814cef8b761ec2327d2dd1de20124018864e995300349ee8ec6801b00c485e854503d206c43ec93030ea6003264dc4230842428a41fc3c1284d20de1a587108e8f0f048b0428d9c3202d607e80ff051a02d43a38837080e1fcc3e890bd1d8120de05a8747106e20fc1b784070fe23b7c42385bb1db629d474e483f9b22101c01887f30fa20e1429c92dd006232a476a4837816a1d1c41b883f293e326c7b791e11eaa42f43e987f5277e14747ba4c9b8bfe478464b93bf28d614a48074c978fe61f4485e8fa900621fcc3e883850fea1d343f887db00924fe49d58063180321140cc80e121bd20fe41b8747016a4784916883f1ed23d5485e87d313ab1fd48f8483f8bfe137c770852908161fcc4ea87d1217a3ea241bd49f016a1d1c6eb91e11b8a42f43e987f504e51d1e05a8edc89e704ac24984f28dff527c7fc443f809217fc0188d2d1a561fcc3fc87f10fea1f443f587db0e9a500c1c2936d27f24eac03185470a7e10340628845033203844198837107220c480987ff104220443dc885d0a520d7421386cf087e1bfc351872a8e6b012401887f30fe21fd43e887db0e9a500c1c293f924ca018a345c031282e47c43f987f113aa1f443ed8bff280649949fc40b5816a1a2c6238ead1a2602d439a8057007e0de48aa8c2907f64b6c1e083a5074e1134223857f26591cd62038eb300621fcc3e883850a7232a2345c0b51d75193e1c280630c9b14e467740b59a260dfc05a869b0d320ab415e86430c9a1a54614868b188e1cd40eb856f19fe47c43f987f50fa21d342d794032756107c06e847d0c9e325c297464f895a193c2ff862c8e6b344c05a8c290d164f7439a91f12292353239acc2906de1cd43a39391108e31c23a3cc291a464aa239ac0310fe61f441c2853919523532345c0311aaa1a2ca498d0e8d173004345803102ce1f5c39a8d6f26ea1fcc3f887f50fa21f6c3a69403070a19bc931473598021a2c0b387d7095a193a05acd13016a1cd441f8c9b080e311c1b787f90fe2212c3db8d150a4a1d1c2dd939107f6015c96d83c1074a0e9c21c85710c0e085443f81272982211c79247478a4a0fec02b92dd25be0f047ee83a5108e10e43a34d15988e0dbca4f8fd90b761fc402b92db1faa29d44238f229937344c05a8735107e311c64d91f122923f1264dcd13016a1cd441f8d151aa617fc623836f1935354e3f9876f188e3a9c7e38fc51f96173411881fd108e077c6a98f1e9d4f00c43f987d1070a500c33787f10fb61fe43f58c47282e4fe44ea864f036a211428f883110ba1a8c7538ed09a2b20fc64bcc4706de325c68a8fc52722211c78f4d158fe6) (q (ReplayFast.packedGroup 6 0x45c3a04745822204aca7347418daa4732358c49f0242136232ccc291a99188629c84e9839e4572258c41d235510fe28d949c82c312948e1415b8c422992005c16100163b5a03ac80301c21e4c0db40119dfe29d4751400b80ea00440b0800b006a01f40599353042a3c049fa875d1096056c2dd80570f2a03f20adc00b006a0584008807500fa02cc78093f50eba1e840f59353042a056c7c794c720d9056e005801100ea01f4059888480eb0584778843f001607ac27483b10e6e14ec2a0803527ea1d643a68659035e44d490b816100ea0dbc3a293f50eb21d3402480610eaa1f6c3ae884100f216ec9c6938927f24db4258840f0d621a44062815b0e66323c95587410f69056e13c815a8e8b058478146598762428203ac075001610fc0b084e929ee18264298ec689d305840088d96892b02cc8a6407580ea058400894f480eb002c21f81eb02c2004439b8539006a4fd43ac874d0eba1e8403e80b308023ad46cb8f05298e085462f80a4802300440b0800b006a527c21f93f50eba210403a874682ab47a443f407599ea004600881611d690046005843f03d6058401a93f50eba210403a8d4702aa002c01a8161087e07ac9fa875d002201d424a8d47079a21041b781cf09d214e430444eb86c2055a274d3f50eba212c3aa8cc90ae23c0c2dd93e300f233242b8862d20da16dc2dd938d0c0a118c27484eb160d1256005804d02c21e346a381eb006a4fd43ae884102ab18242a28ec680eb004421f8075001600d49fa875b0efe049c06e815502c23c120aac52106c2055203ac011001600d421f93f50eb61dfc3aa875d0fd621040f5804d02c201e43c68075092a18269628f02892b049c1b785450a8214ec7e88d011a0a4e3437f848f10423f4c42f852106c21bd43978155029f0b5c35140758022002c01a843f02c201f40a7807507a30444751414f9a460f3464883d080eb4fd43ad877f024e539c7824011801600d421f93f50eba210402e816100fa00440a780eb01d2351c24a874507fe461410a807525961d8224ac00b02c210fc008814f1a8e00d49fa875d10823bfc07480eb03d601f41ff9185092a14e49628760892b073c07480eb079a332434c908b0cb247420a7c03527ea1d743d0884103d6013402e807d0f1a351c3a283ff230a0854a638075259641b203acfd10c123f0a008c00b006a10fc9fa875b0efe0584093807501ba20b40a787cf06c23bfc0b08127001600d49fa875d10821d540f5807906de04dc6478c931e063a8c2dd92c5271a4e2400885410a761252416c1111dfe04dc75147cf81ba049c0a7836120ce03a4026813b1ada35ac8f192c30ee308cca764075801600d421f93f50eba210402681610f1a01d43a3cec725963c0a3a2d06525963f3203ac00b006a10fc9fa81611dfe04e409d80751a4632448f14075827604e4200804d0f1a0f343ac87d300ea01cc7638c951922026400c92f310ea107c16085cd0ee1182601a93f50eba212c3d0884103d616ec96586092712514412186070482502c2ba887d03711bfe2df84910f09175e353865c887f3c040b0c00b02c20eb41da83af087e175c6eb8ddd00ae0fec1d3882d293e15c46ed86ff1bbd13862dd807901021d743aa875710964e343f984e08dff01f40598db526a64dbc10a87f9109652fa2ebc00b02c20eb421f85d70dfe0dbc76e87450e8e1d5c3f9875d10961d541fd804d074e15c403c886d0f9e3dca436c00b02c210fc1d686ff1dba1d143a388178eae1fcc9b74747985200d404081ed0e8e334ca6e8f548e8f00d404081ed00fe0fec02683a70b0a30a49c08111102e33cc7d687471e351d169738eda8dff10fc0b083af1da9175ea4f800b02c20ebc21f8f69006a1bfc39a80810eae1fcc2eb936f1fed1cd60f687348baf002c0b083af087e3da468e8d1f0dfe0eb401a807d0bae3ea40f680810eae1fcc3a284088fb319f42b747cf8b764e34270c4e10811125e1fd83ad00ae21b221fc00b02c20ed41d6803500fa10fc9fa875d0eae212c3f9849701661f3c02b83fb074e4d4ca4f8571042a52fc6e0936f1469125e0058035087e4fd43ab87f30eba212c420875502c20eb403c836f009a1f3c1fd92e7074e15c424b949f192e329420487d9293e4b9c65e4ca59f3a4b2c7af4c97806a4fd43ab87f326de4b9c3ae8841081214a464b92cb1fbd325ea4f92e720fd1f662dd938d09c3138430244978f9e0de497e8161075a30a4a6e4495892e1254a4d47cf801600d421f93f50eae1fcc0b083af08123acc3a2c161075e14a477d443f801605841d783b5075a01f43a2843f016637bc6df8e0726a6015c1fd92dd074e085470085710a3e4dbc3fc87f110961edc30383cf284d10fe0058161075e0eb421f81e71dee205c766443f801600d404087570fe610fc973840927be1f3c28f8fa28f9f10fc005803501021d5c3f992e708124f7c83e4747893e013409082f722c6042c8f48135002e0754625443f801600d404087570fe605841d7843f1f0d1d160b083af293e3bda2ebc04d0efa53a43c6443f881214a482b40f790a601e41b7804929a6101c07b8541087e175c3f987f10fea5234a0087b10fb61d34207868a8e6b511c7d4443f8f9e1f643ed8753296642849d582d302de4a8a1adc7f30fea496c39a4161801605841ad807d016610fc76e87470e89) (ReplayFast.packedGroup 6 0x36146018d811b46079411093911ae60bdc8d081db07b2174400c922aa31f0bdc8d081db07be463a6d1c0af1b46210467a8d88a4db02bc6ce81ed1b1a207c04187570fe6428ca168dfea4cb02bc9328d70a4d74b2494a8fc2a4cb02bc6ce842f006601e41f483710b7607b4931810f266a14546d65263806607b4042875d1082496e96292498a724ffa6fbc3eb0aba18ac917842b1bed48be1f583c7253148b6104855d1a55483e761920f245a458470a8eb107664ca46b58ee6a45b02bc6c9521787664852907c0af1b263bac84e920f1dca385490ac1ed19f5483e1d98ee4a2c307cc8b051cd8eaa1d643b687d323fe0e1409385391aa602a28b0cee522c2483c8fd8f011d6a386410483b100963dd49b3912d0eaa1d643ad853919263bf431587db0e9a1f4c85f85f509123c1436591cca41f45846b58f00a3f702bc6cb51c384120a828ddc48d02261d028c4c1ab0b6945868b08ee4a30b02bc6c64c5f8daa317a8b0c1f3015e38646cb83b1008d454611081f1234144f61108f23893e04847915135a50235b288cc1f31ced44361d69426a1bf07cc71f48238ebe208a854c377007a455231fc1f50c7d429e088881700fd428e2948408a14324740b88924a13b3854841c0331d8541f641e92c4a0ab32ac65382c0a0270884936500f8a4a145c71d4ffd82223aa2138c0350eae1f4403f83850706043c1384fd3824a279a43ec87d26e93ece08b8f06815f0f3405746b18dd61ac2057c221015e3eca7e1c6e328813ece02690a7014a0f7c7b442958a4a0a527d8c52720b53e7675981111d413e1e0b882869eeb045c77e4f6983e207726d6d37701011f263e48117022236b27afc41f1a253ca6214841c9e4f0e141c182718a72107c6d74207840e09c2792c171142109c631581c90abe09c442b4ca9a77e00d403c87f30fe21fd43ab87d10e9a48ec1ad8385070632a43378421016d3c8e17b941a9e3708246894f119a4237e4753c51d1bfd37de10485f50dce49fa6efc3e509b5376e29c91fa9baf058c0f14db5878a0e9231ad4d10c6929de37583ef1ada344c1f2841f14ee100a6b6c6eb07de17ea195c6cb065535ae3158d658b8e32d23e4c7c91b75354e31592489a5718ac9634d138dd636ba687cd2b008e343c68981c69a5b1a6434a85b49a57214c7638d0f1a1134761ff81370145343e023804d015e0794854822107be0ffc05091a103ba077c00c82f5027a032c90748858a72533243ed13d270120b60909442903f045c6cc47d5a7d2362a3d3d08704d51cde17b91a103b60f94a0c4609a10e4ada301c0c52541103e08b8ec887a309f43ea4291844220ea10fc223231107168f6801f211d011e0238d97006a071414887370a7202043ac874d07a2011c10f822124320f7c0f78221251202a210fc40f044207bc0e4821e881f072401a80810eaa1db489a841f0e6e14e409b84df024e07bc110921902be076c0c483e505da20b41838ea310fa47fc77e43d1808e1822148c853008e0a440e48ec68523011c0f2860907a21f2c14843d1844248640af83df03b602a413f801500aa014ca188c9528790a4602381c50c120794110840f0c06087e90c815f10760f641f285cf0ba2087c0ed813d01a20afc06b8291031214e41e8912c852309fc1b78291060e0c2432e8c11083a43cc94e46038276137c0f280352432057c2e881db105a1c34896807f0a72176c3aa81890fb60c1c1848ad915ee3bc4781860327f1103e0f28047044207143048c2900ae5114207868b87f6057c41d821f03b604f406b87612106164c2c68d1d04d1103e26f815f03b620b413f912d257214e468743438fb61d520e2c0471d690656110887e808f011c0ca8853006a363c11093a100fe044441d8d8a832b011c6c640f780aa207a05cd2dd1e21011e684823703ca02e402381c5032a03dc8bf8ef8832b08dc0ca41c58392079411081c522fe3af20e2c237006a0dbc4428407090a1fcc3ab87d1225e0e141c1810f0a72107c2598189038a21f47c241c5880e1fcc3ab912f06de221401a87d1070612cc20783850a821fd43a687f10fb6214c3454047817207143e58237072a0884023883b27421e9c89741c580ae30a405c81c903ca0884a22887f038a527c75e41c5839200d41b78885080e12143f987570fa244bc1c283830a72107c0c4827d021e07148f4887d21e502e64298237017234ac0ca80f71f96079442985cd297a3c7c08893a1225d0656429803506de221420393290fe61fc43fa87d10fb61d341c283830a82103c345804681731f3c11b83951a56011c4298ece808f00d403c836f110a101c99487f30ff21fc43fa87570fa2212c3a6912f070a0e0c0888541081e02e402383430ffe109a05cc06300c2037c21387fd0ffe02e41a181950e6534ae4298eac868716ec41987990af252fc30283430431347617f81889a2b345482283b11bed34561d783b51be5343e10181c49a0b0b549ea4d018b72088490c4363a1f20d8a67ac6d51abd33ce101826899a7088c0f88268999307c48f64cbd803e00640374ca580a20ea264bc6530dd9323e2bf91ba838f071c90a4c5f8b761772583c6970c3528d624384be910b01e4957840690fb057c86b81db07b20c2426d4875879e12fa436c0fb0219200e9b584068f9f0fe42c090c28f6b134c3cac43122311d8602b83a48e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x1144954c52f08f54a8e13f827d10d621fc1258253064d4a86a6084392792322a94ec12122a54a666048c3f227e44ba6e6c4a51b9942a602690a8852f0a5c1775215a51a002a8a9c49f053d448e2ad8c729e8304447a0509983da4d046f0d099258932d60898de0991b14bc2414761876a343a1d0c13703290a463b0886a808f004405783a11b2a0e840088047242a385c65a82910b7632347794cb5a95e4c9a646cc8d191600b41f48499085e14b496491910d96043c8a9912f03da1d747628841196937de1f4842f1bee4b22148c02d1dea4dbc85387f31d421d5c9a082911d890e86023805727da0e8490a804700ae0fec05783bb22460e9a1d0c057008e4fb41d0476184ae21fa1d0d215008e015c1fd83bb074e15c41d08e1d0a3e4dbc30586f51c450e8602b83fb07760e9c3b08c29015e00b41d0829508121fcc3ab9327010207b49098ec8874300b422683bb0b760fa48f793ff085e0e8429c851508121fcc3ab913b225e02042ee811103da1b2ca588e9a9bef37dc9dd52899f86134a1d0c57f088e0e8293fc4d908a6136a90ac0af1b2e011c0088ef11c32015c9f680111de2015c1fd83bd074e15c477f927f1eea3bf490a8f04a4ff49fc0888f231d4549fe016807f0eba21042dd93ff054214e49f98ec6a4bb1a1432e477b82a253043db877aa42b121c2dd86f50e8218143f488128d171a2c83343a186ee0fa49ff842f0ac2162c1d0468b8a3641821d0c3a101da0a948f3865d0d76134a023c68b002202bc0238d93015e36546b883fb00ae343c1d68761074e1124891c5711b36147c9b7860b0dea3682023c68b0022448c77180af076a011c70b5123a45a3854016925d242a101c76187f30eae088441d9123225d497602b83fb075a0e9c2b892dd1dd2147c9b7860b0dea3bba91ac17102da4b12916c0570b7602bc1da8047080e1fe442580fd25ba15c470e93e31c451a2e0578d970d163862791c22103e23c8a345c68b1dca00b42dd8ec703da1514989468b80223bc496e820303920884345887ea41f111c35b428f851e158c0c45207805a33ea8e6d19b0fe1461668e8d72a2c3156c9cf4ffd875e343a794c5bb28093a963d98e8a9a570f7426d4a2b82e228aa53bc031076202043ab933090af4e143f9933e8dfb14a42928dfe80eb0f1c20f9398802307cc03a80111c311ade05e8f288aeb143c22985128a1704dc0544445875a47ba201c043240d004603a80af0022365a103c3df0a5a11142854011840e004403a80af0762011c9228f00840f004403a92131dc901d610380af1ae2081c53b83af0022059c11b803110ae100c2568407282e1fcc3f887f50fa21f6c3a69403070a52cc9b693ab0cde15d403a93d0880700c41d78167046e491461e8c411c3e386c2dd84070a4a505c3f987f90fe21fd420187d10fb61d342108423070a1224a5993ab0a7615d407080df036e08840af81ef03b61e3c176874321ea1b4437e86b690af081c70747298a3a1ca2103ca77075e02bc0238011040e49146ce4207839200d41d780af008e458443e93310eae1f448978081070a043c08881e50a7249741038f0928863ff2103c1c924ba0624103862b10ae4cbc18a82690132041c6958ea4a2c30ebc0578047248a3aea89ec0bd252929de53b80112426385265ac3e92422010c9de85390ab217748f3933894ef004453b8cb5015e484c6c94cb5876600b465a82a119f647dc0f28111227a3a7a65ac3b32652484c7734a778022484c75842a18aca4ffa008c01105423b1c70880af1d5a0ebc0238ecd1b1e21f401a83af26623b243ab87d1225e02041c2810f03ca14e453b42a180220dfc8b08cb5054200448c283af188e387a8c2c0af1ae218ac1d780371c4614a420394170fe61fc46d181ab0fa21f6c35486a7070a52cc149853902e215c45c584710b61368e02483af0fe61fc43fa87d10fb61d341c294b300c614e42b881ab0b5d32d670782a180220a8465a83af015e011c6ce887d0c5635946cc4cb590fa01e41d7803706e2012499887570fa2020491d9403070a1d243a6854702d21f6c3fa873326da51ac063c0c725410a8600882a123091ac61f786b085430ebc0578047006e342475d81e5075e18ac110863f2026171c15082ed003e32d474c90f31d6e47348974d09875e3422008d20f0022368c7634df78a724fda6d1c0af1b1e38441d98ead26523b241f4842f078e0e3400c91f7022247ec74d4caba45e49ec91a4011a41e368c0088cab1bee383c0f6924f1d7537de6558e0f076600bc67d4d03878e16c2655c02f245a32ac6fb8cab076600bc1b885bb080e505c3f987f102de44ec2ee86cb1c461b5470d83e9085e52c49648d0299570ecc017932903da32ac9278f0899570f1c1f4842f27fe48bc1c685511956329c00b801924d647ec78790a71d5148b6916927f1bef310c70f8c3f1bed49fe91683b30b76101ca0287f30a7244ec9ff8e1b19ea388a916c3b319f5004675a80111c3147ee11081f105ee076a008cda3241e004464a8c911dfa4c9c3ae88411bee3c040f68cf51e090046017837107d210bc64a8c91078e4ffc9168551071a14e478080170b7607b493580810eba1d5442080110bc61b2ca584da3a41e368c8fd52798b8e49c26d1d24f1b4549d600b9294a4db0bb431f526587fe4afa6d1c371015e49949368c051aea) (ReplayFast.packedGroup 6 0x1a1c0c750b7880242da9f9cde101054fb62e381dea7c71914328856ea7c3032c9efc50102794f6e15a82a703ad4a9e1bb92f9254d4f5603c91f2a77b17041fe9270837f02ac0df53a3a71a4e8a27fc7bb09fd4a8e02085cb07da0ff4951507da0fa102298dc049263533868d58ce0a73f151484c539788624b2297ac02302194a8e1bb92f52455172e1ec85caa54308d484750e1832e08e487052338cce447497150d1a54243449518bac994b01441df803d246601c422b858f194947e605591f8a5d302cc9a950ab805e06c485552ab807a0efc0288072a5431bbc955520f8e3a4a820dfcc1f25d103de0df80f6838b08c40e24d2783fe349a35bc525197113fe19f84fe851f126c35b41cd839a0a3a253c4a7241d420e01a9082a6fb42a49be40fd80ae03f297ec5cd25f94cc643e9330a72b1b041f3538988ba144a9bdc565228947d621791f4a6f30dc49c6536b879215aa3f7c3bf00a2073c2b2915f296e50341e987eea67b304c05590caa67300bc0d88062a247153c891533580820aca53bccbf14ed1e9e056800a8b97172c915426da2ce014c115862904da1e9a997c7f3095e1022996c76100154c6e1d993daa627186488791d4a60716ec9c44cfd83da16ec67e52fd83e252f2437c1eb10dd471e0fb91c6a5e70c0c0f0487390e6062a975c61506aa1c3295fc1e703d63f5a91fd23f1dd54aae86892ab25471c7495152ab8e2a2eaa951c72317f54a8638a871b17491f9e3f38866a47f07b40f58fa6870f00d491f83869c8b3bac72a81e91c894a763af9324a53307f48a3411f8156047a3fbc517090e130485f87f7281d49f6228847ca4d307cc0055263883e49f28d7d26909b1460667085b91bed447e10993b0a18f4c6c9ae4d1d809a3472859c1370a1d41560f594550eba1d6c42090bf244e0f3c3a34085805a0212792c11d2319356602690b29a9f020c3ae875b108242fc8d785e29a97030ca0493e09a8b0a2c99981b8988b1a442988c44819b032c06680a2947b1c5451e4d418b8614da26ec46b09b9340e118911e99fb1b548ac4ce186ee0fa49a146b5814a0d4c05144ff8d6a0bba27bc4ff09ee0f9a661c11500fd32fe1d9932889d7149c27540d38832034c05f4ca7829634da637d33d296530fe0f6803319f530c602b83fb074d30b67928a1e984b06c48634c1f85020a0c1bc9434982f17041f79342982702bc00542b387d60aca586c3c70ad51f5e1f5855d06b70f1c1c742b38aba0ef41c7424385620abc15282b3194241520bdc55d1a05052e6508ca7187e0d6c11b8ca100160a0413e81eb029605ec8548cf70076090c3ae8841039e063429c92c521da3502121c17b02960d6c11b8ca1001642a467b92fd07c2336c61f81eb01064e0c087829f197d05ee1ad8c3f03d605ec3f9875722ea30220bdc407161a0d6c11b80b3187e07ac650800b075a05ec1bc805726a60fec1d39155042a15c401580810eba1e844258241297e43b463780431a8105ee1d68b0d06b608dc059814b187e07ac13f8c1f0486338467e936f1a9e37348f785651986352c28881110a4a12340bd4243829647c42048c17182614948f78c2c82970d6c61f8b0d046e51243ae875710821fcc0a5824301664d4c60f87d7075a30948f88409182614949b78c2d186212646fb83ff18d716e49ae4c2582962c341ad8237048602cc9a98167187e51243ae87a103d63384612824706c235623ebc35b0fae30fa60fcc6b080d090e61f835b046e328400590a919b651243ab87f3214635120a5c35b187e51243ae87a103d608dc650800b042a052c8548cdb298e35120a5c35b187e085486381b128921d740f587a104861d5c3f98167046e32840058c13183e08c46378409285a052c9318c2c987f2c3461f50ed850209fc9854d31880234c48474da3a2e6531a698d181014d344630b85b4996300c46d14cad87d615742f94ca183fe3266140827f26f1322e1d78c4698eb0ed46234b0d986a0d6c11b8b0d00163212586c1fd161931be61b81b11a21309661281b119f92c36586828104fe432404b81da986b0a0413f937a961b0ddc02091549093045ca57807e8e271fcca16435b86b631d232dc7570fa21d4c91d435b9902196c389835b1092015c9f68ca09093212458683b319152c36586929c90934afc61f80af2652328464c83e9085e14b424c84d5021e4a642948cb086b71c4c32d8c81015e21246358c8519160d6c6018d0f18ce30d21adcc3f05620abc15282b31a1e21f4650905519320fbc24c835a98d731ac60f83b31a6131ae1da90ec9093015c96d8ca086b70ed4256801126621d5c3e8835b109214549af4c678502404a389c1f31901196e64082af0566137c32d813d195a0abc15984df027a02bc140828318de1c4c586929d25420de402b802b00512c36140827f25451c4e095828104fe4b2c95584df0caa0abc148887f04561c4c6338c6b0dea2c32965c111102e44ba950d0a718054a760578c3700223092656c0ad218a21ac65680111915196e64080af253a326432d933f0fe61d5c95081f3187d4afe0578c08a56f0f1c9cc52af845610042e086270c394aae62a801118ce4a8e11591768cb707cc61f929d0cb54a869938c088cb702bc6048117015e0acc15280ed075a147c26f865b225e0ecc3aa875b0f6e42fc60a843f083e1b2c95081272546)) (q (ReplayFast.packedGroup 6 0x71c5a18b4d16aa139c1c09028838f198c0e3869f0d460b548e98715162117f6133836b0a5e0d246ac41c790be206c33181c7169e2cec5a887152901071e33181c7168a0e0477341c790be206c42e87bb038e1c54366836b167e0d241788702838f52049aa86ad167d04165ae8b4b167a2d6c5878b5f0cd612f435982d50e2a518a034d435037a0424188831305fe0c5416e8069020a071c9f3941b0b6e099c2fe47699dce045c75845fda1f62adc03e85fd022e143c75845fd80fa3b9c287cc130165071ea1a8069020a042416e93e701da019c0e393c522ba3b340f38edc838f0b74076806727ce07ac0f681c722ba3b020e3c27d06ce099c287410585ba03b418a83130622071c2fe81050a2a50d4084835901ba50347ba87688f8f045c75781eb1d751da68418769022e3ab40f68eba8ed327ec4fa89ef00fe176c3ad91b71ef917f651289e7097a2862179c349068e2b3214bc3b11a1d071e0828069037a0c4c17f8315038e27d45338a4d145e29a433086b308ba1da452a82f30f7e1f1c9e841c785ba0c5417f8311286a01a40828297037a04240e38a45149e29cc1c085db10e1071e33182dd062a0bfc188943500d2041414b807d037a042455f81eb03da176c4f18a5114de071c31e82630d460b5450741c7838e14447f542979446285c50f8a251432198c1c08a330e2a289c510845d21f6286c131840d1412109416a87ff286d0416034831106260bfc18a81050f7a288c50f8a25143a1c8414b8a12820b0c4c18a89f102090a5ea3085fc838f28c47d64105a86a06f4084831105fe218443881ed020a0e4455e8fb9038e3222082c2ff037a218414b806906260c5416e8017020a506c79b8a03140240ba438d02b07220e2c00c9420852f218403481bd02120bfc18a82dd06920a5ca0d902a852f07b414b85db14e6294453786630c7a519416a836b04c6283a31ec86510be20ac3ff854d0c7a109214bca5b14ce2934517829714d12186034943505fe0c549dc89e3157e176c5338a4d145e0a5e39086610d66520443b887110c21eec14b93b6957f06f40848f08957b40ac0f58fea80d3322433d943505ba0a4c01d8abd00d2457255ec67b0622291e16e8f75052528ce5128a23142619a443b88610d3d28b65bb84b916dd1ef63de8a33145a2d5a519c4bd09762d22503ca33140e12ec25b8abc94672c8459484b9158528c695f8e8703d2392a503ca07157d28b625c8b4e942728945098a230cc252024f5c3e10051143e28785b693c729445348381148d1c0e57e871515f506f618881bd08e611d417f8315062611a46ef8c890e06278c2d9470385ba074c38141a3868e068a4f1c1a703bd1c0e381836a910300e49d84703868e077a287d0910b5911869ed836a837b0c4c18a84d70b920c4c18a82ff037a13641ec91c6837b0f948e3415d837a0572084c31106260c5464f81091a260fbc23484d882130c4c1888c890a1e0424230450f8072452a084c2dd062a0bfc1898311145a327c084834907a2190c97d829288c328cc13e82dd062a0bfc1898311145a509464f8ce50a1e118451889e317be27ec4f589f513ce27f44f986b3067a19a438b947b11021c0a518c315062217d413382dd1461118618a8311145a50941898c8914661182287c349181e142409e446199ca17d416e862b24a20dac1a483470a1e2b441e690f31eea17244f8846095a301940544a33862a0c445169425193e33945688349146502fe06980bf082a11e27bac1cf23821df2644c2dd01d92b4616e8315062217d4315836a946328c41b54a33a71214ba518c347289928b618a831115a217d417f825527d928167ba8eb493e3292c4f84a019402281407889f30e4227ea502ca330e4228b2500ca010e422812501c9f9146203c45014aeb87aa0f8c2fd4ad185ba209615a836a8a1f33944ff8c890a1d0bc619e82f08a5720942954acf87b650aa566c04d01412b2627f887129012b1e331866f15d52ade5678ac915a22b1c5668ab70cd61c5427f885d28f12be688481b985aa065c0dc44e795f2139c5b04ad985aa438256bc23928612b165628ae715d62bc457a8ad7159a0e042ed82391fdd2b1634f82d510ca217c3c9881b0372065c56a8ad315b251dc5624f6b8046078a695c51b0a2e3daa3f3c7e707712f7e4f989e309ce27f25e6cf790a3e407a58fc3f30be52b2e1e98d2a94b3296425c84bb17a529665e684bd17bd13b603485b288c33a147458e671cf613b428e84612771292e0878a4b1595281e58f84bd165127fe1e983d70a1d13b62768a59140e138c4ff4a5989ca139c52c45358a6a0f042c35441869204f20aec15d031550e61ea83e109a950d616e83cd01d950c60cb8d049b7300446dc4e359c7e004471a4ddf87b2377a529d0870b6d13b65328a5309da2802a13c1ef2331509634b834b07a12fd638d872117e9069e1a38699034e0f42a0dd14501d92cae38a8b2a97bb2fcc5f8871717b950661f1802703c5040625e84bb132d01560b180550201292e25e84bb149527c656589f3096e27c2565c9fb14a212e453147bd95962b3c25b8ac88f331ef43cc537d81564df294ed29d1031465636a9194a40b01041f89204a8271644241510fa21e4d12a05c1e92871471601c80ab011d0336200804d23d601bc03886b5019a515a111c22323895016360870aa7ef) (ReplayFast.packedGroup 6 0x1c3c18c831706020c441b582c305c218dc31d8a7b0c1a038c478463b8d1a2f4c5898aff15b62e145b28b81018619840cb834114b61c8431d93a4950b066c43046378c1e17fc54688bb14f22a745428a9914fa065c3068a9514b61c8431b92e318b615da306c60d09ee02246984ab586020c4455a82cb05ae2a3255ac6c10d86194418c83170602099c1a5831106d60aa41708bdf14f62ad45e98a8c956b038c5e98afe81c704fc061873d01c529ee56d8a7915c62ad455d81990cce09d434686a3050e21740b8886115c22b4c2f5942894b7296c53d814317d9296e0a48a5b16062f545c24bed97da2a3454e86670e4212eca314bed81861cf45c28a5b8e4212ec52d40e3970a198407186a2957306640cd8ab897bf183c9a5858706f20fdc5eec3e70bde18b25eac0c30e7b4d5c071c73d01c52f4e333911d26ad2f4697b935697934b4c8df4ba787d60e325bec335032e0b3494f4b7b8a462d4230cc5c10c4a18625b8c77118952dbe0c090d6801b1a6c00648778a4621dc9184b6b966a42da5b3c20f2269127624e86bb09b52d7e5f28be70e462e825aed37728912d6e28e8b51a6ee4fd25a7d37726812d36312934696974c4498f84291f852d262e38b4583fe516a1d1c69b0d320e8a5a1c1ff0b8e42e459a8d6c967f0fa424d849d24120e2c21a83dd07ca479c2bf8537003e0e9a59ec7f303ca09c259dcbed17de1c8c5d34b39a3ce10b48d5935c966b126c1ee9122965b4be49de4b23a5e6024a590c34703c52c6657d85f8962b2bec1098aea96230c1c0f04b0f95f6083c5754b0b859648ca57ec4370ac64fda57dc6e10dce467257bc4870daa4a4a57ac163045a5212579c20107e6171c2fd928f061e4bea578c1231a252bbe1d9914895ab0ef421693ba8eef1ddc3e14ad1832e08f40db46af8616536a299c6690d5e14cc3204acda3161ec499b84c29593145c24393ce958f33eca0a81e50356456a562c3b323bd28be2e383f307cd27f62b283c70a2121b605e886c831307ac0c48eba93eb174417c91c686cb30a467141898312079c2af8eac869b50fc9e441898312079c756418983ca079c94385c700fa08dc86b815f25f615a48798125069a06240c7803b06ca0c144fa807d046e02cc4fb49f580fa4d342d380b313d227f44f68a2f13f10d962fa832f05c2071a1a6c07d03ca07ac9438569024a4bec17c85c721ae0d34879823706120bfc2fa9239016627d44fd89ed0cd208fc4f286250b4e1c344fc89fd05a20d92561c5c725f60fcc947855f061e17ea560c6b502792afe30f86c324852af61ff92ec956f0804a4244af895e4c0a534c3850a7208049234a6787e608048e2426d880209b2532d37f014529863e58fa0884f12ec21344c7899a131a52dc2d70cc2518a52ccad101652086332840d104129561a98c6094a319b414540e7818a039a527c67b05be0a4a06cc0d927391b6e062840d088243f407246398ce205c46a244278cd60a243d5873f100a21ec21386390db52936a0291130bf1291e10981230dd646ba522c123251528ce365923c850709fc14184a527c928c60a58c90945f1c748824a2d87f6015c9e48593075528962c4859d1861287e05690c8943312bc9bc4a138dea14845854a0f8e2a25fa503cde122e9280e0cc8d44940317b438a897c9067501c29888330fda15324ffc087016527c645789ef8e3a22aa4f5cc13215234da4f1c51d081244ac27842818076073c140827d03ee061a43bc83d081121c6282835701ae1c3c329845090c30d0406190f49037159c95347ff8a46149c7bb406580ca32223deca6114c61c54532470387b217449154643a94e1a8a179cf6f1a563db2032c06505ba0bca0c2c6431885019616e818500c918f61bd837707aa136421b418585fe0c4431e417f830a05fc342827d256a42044f5869e85e702bc179836a8d3f1b248ce406585ba43bc032464398e2044463b463d89ce46622fec62b0add172642e81bc89cf0d1c129836a838f0d1c12a836a837b0b5435141a786760bba0aecf851e8239c2084c7691c29019e87981a31c35019616e80ed06220194033868708da291a082c03b02b9022e01f808a80cf01942e482dd27ce03b4033915c80d33ac40898e9e80cb0c4c188806505ba03b408281bd00d2386ca1a82dd00ca03b41898311020a506c0848069062a069c4f18e14834f1b5471141a39c1e044c706410980ca01a4084831106260b740768e1f020b00e40454065820a0b74076806500ce4f9c03481091c3e0c44189809307b20f5417f915d03be078414980230c86068a082c2dd01da019c9f381050cf64574149410585ba03b4033805d28364f9c0349435037a0424188831305fe0c542d985b7034e099c87d85fd020a139c0e38a59140e176c0b7863d0cc62b5c516463d97d612e45ea41c78c7a1c0c0e38bdd17a22e645f9866b1591071e33081c716462c545fa869f28c252020e3c66105aa1a8c42f881b038e2dc45b38bf529011c0e5e98bf1165a2dec33281c68c7b176c31e8bc9166a2df45ea823907023faa31ec6630c7a474c58c8b390d3e13fc42e463d8cc605bc16a8ad70d462dbc5b583810c79139e2738ac70bb62bbc57a8af715861c6c0b78ac489cf2b045788af315aa19840e3c1970472442a082c31106260bfc18a87bd1c360dac1a487bd21f6024c4ff8ab7020a))) (q (q (ReplayFast.packedGroup 6 0x167c5188697172123be5cd88790ba62ae41be8379120e24645c28b970e4a185c48a890f122618942d2859b276a519c484891111de137c27d86690a6224342a48397019220a486e8442940325ec4bf8a0112f12f76391871d13c217b44ed4bd595722ed43918719276a277a5e9cab912fa25ec38a872112fe4ed44b94bd187c60f542d385a30be521e643c8bc103fe2f2e1f183d50bf2167c5754bc187c6009c5dfc305177b0c640f0490587c60f542d385a30bed21e61bb8027003621e448a8a310bda17a4480891103160c54481817311a333e457d4879960a2ae448c89150c4a21e448b87150e42246c487834b0e1a4ed436288ef120a43ec16c890325e24d5a43cc9151232174c1f183d50b22166c48985fb122214c43348549105621e418b830111a2241435986dd097612f4487846712152ede48a82e112f12ed6391872513752e76464872311792e6e1f1802703fe07725ccc34503c52e5e48c871912352e4e34b86b9233929461628a5097230f8c1ea8afb03fe17ea311c3e307b6235417081c70c452e264c789910e2a264a498c85112612e165c089189707168c0c34b7f96fe27425c0c9070e46245a5bfc9cf0e4625da5b6c96d131e1c8c4c84b05957218ac5828ca115692c161f183d5041217e434a8697160a2da64ed89d70e3a25e2582c30516092d9612d88a88fff1ffc80f85291ef12d1e1f083d508de11d42694b1d93b2275c391897896330ddc58c8de2962f2c5c4dc4b1986ee0de480f83b320292c5e4ec872113ad2c4e4ed871d13ad2c161f1802703ea0782581c9db0e322762580c05f118d2b6e02f88ca95730de477d8ebf15b6388c1bb8eef1e0a21f41d7803500f2052c1f083d506fa0dec40191f3083e043c7868cb315712bfe170824e95270f8454948e591ca0e5c46f41a18342161a56dcadb1e092ba618781e095cb2c440c3446185c21182571d2bd12dd2b6e56d8ae31dc12a561f18a9495c70f5400d80ad259d2b6e1bb8eef046e2b6c0054ae187aa006c047831701192b6e0a5801b06f2495c6598b150a723bec1d794cd006202ac6d04ad387aa006ca174abb846e002a55ccfc309b52ad61f183d504122c62036c1ab01ba01b254fc3ff2345206e1f5881a953b0aac89b4a9b80a236d254cc3e9085e4f0254bc49906ee10d42168bc8952b009c0f04a93804a041c185810c951b0bdc0ff9370950b00c41da914294fb449c773441d802a005c223841d07ba0e9253dc69508f129e659683eb071d25167b5810a90eb44ec8c585230daa21d491348f19aee343c6e748d585c2098c87d48bb82be07dca29485192821c8c49f404f809e4fea3c8c4a507fe42ca286c349068e029a142c2d328c9050e172828502862db41a3824906d5050e1428143153e0b9446a8b1d05a62f1c2cd859104ba2efc5e0836b06020c441a48b9117122c1413b947f0e7a1e92142c8d50509093e1a3824f06d50a161728b4702862a7c58e82d3178e166c0e38591177e2db45e0816f21c20a14298879117961fb433485db0a951396336816d09ca0a2a142c2d3062a2e240b6828509cb4ccc45d44d7859219b4428414388ea2ef44788b890626019457480cb019e2c142868bb709ca050c2378bb5062a12e426b8f9291e3235458e82c708ea2ef42378463176a2edc33982890f562014a3e93d115d212dc18d8bca91ab169c5e348bb847251ba31dc49909b118de1e4915e8c674e8404146138d260a8c40884428a574e549a4450785962f4a213c2d728c9058695680a881c70b24a364095a8ea0a22044c1fd04ce022452d86151a61022621386150c1e0d2c133836b05ca0b8416182ab01c6429418c831706020c4434b80950a0e1c3c28185010a0a05845ed852b0112185430782770c2613641bb85ef11ca237c45888d51572235c062833b17a117be03382130f4e01a4773452b8696099c1888301062e42941b582ab084e141c38785050a02140c26f82e50a56184c4ab88c911d226ec31989aa8a57109c04a834b04ce0c041b586150d2e022604480b329c60b841548a311895141e30a86c30e0a17ba213c34b04ce0dac17290a506320c5c41b870d276a141c28185050c8a18f423e40e381c6026431b80e30696099c1b582e105860aac8528319062e0c0418884270d8614ac41b85ef827a042c01191768a57099c1a580e306d618dc161830106221c142838bd31289109e387870d0a061404282852b151a22ec53c8a9d14fa2a5430987210bde0a1c213816702e22a4c54b919f0d060e242b7452b89be2f4c56d8b8116fe0524062852a8c6f0d2c13380e306d60b94852831706020c445c18a9b15ca18dc38784df0a0214145cb8b930c67052431946378696099c071836b05860b94188830117060c645ce866d214a0c5c14487a51062259c1708b1705520aac32886c30d822f7c5cd85070bfe1c143098845027a02245cc8095021602cc2ce801700e5141e36086c304ce20dc2838bdc81c70c64180826706960c4407186370c762e0c5808b9d04ea0b24a3687a511e2194436186c114f62da439e8b9b17be0aa487d4a7b84ce185452dc1ff0c5923c6975870d16d2183c5cd873d8d222a12350c05f0c7118ee172826721f518de1808267069642940718a9b0c1b0b9487d452b85ae1cf45c28b810cc21c8425d852b0d41038e1a58267214a2ad4386860f25d6) (ReplayFast.packedGroup 6 0x2b941f18027003639142d18b11031d391655c87230d96234c1f18027163a39145ef4b9987c62e6427f8f4186462ba60138ae897332e6427f8ab913ba1c744f088d3163a0f8c0138dad1c8b377c0ee4de186fa0ddc0b6816f12b22724342856e9bbf0f8c01392eb0d8a07826dac02107b6028c0528615276934ae1f180271a5536b655c88d3163a0a641f18027115a34ae12f862d061649da642c25f11592e6627f8b99190a0c746718cdf1a5534de1cb8ee29a57256414c8cb31392346e48c8cf782e233da68cc679086d33de1bb8ec299670df41bb8cb299c7336c013801b063a337c0c64c859732009c00d8c8519b6062c66fc5a713b1336e2cd89d8990b13fc14c837d06ee32246428cb38cee15ba644c3e3004e2c42642cb99139224ac1f1802712b219c484481730f5220ac4ec81dd0c22274462dc5310a992e6627f829907c6009c33a86ed0d7e0c8c0f048df86ee3baa46cc37d06ee15bc2d19252919f19d49ac44ff89fe235c46788e90d2a09f433d919d13ea293a27fc8cf11d2316c46988db05320ddc1bd82c511be23ac33a84370dda4d6446e86bf11da19cc14488d909fe1e9246fcc5b05322ae41bb8b98919f316c46988db05322ae416887230e4e1c7447588e111da4d6484d867f119e237429784df09f645ec46f4c5b91a6236c55c837d06f6316c64288e90e3a23b434b8c60990b234c46d8c5b18ef0df41bd869518c328c47e14c5b95720f841ea84d911d6136c391846711d12fd64eb89db0e2a27625b2c71b13ad18f61f086790c792c866428fc291a70f8c0138b6503ba234c590825311512d9659088d316c92fb60b98286979707249294b9b84b62e425cccee70daa3baa591c3d50036023412d80929643234c1ac83e106ee009459183170602042c590836b11ce2edc8928ae1041a3b4c1bb8ec3036202ac6c94b2187c6009c5904b238036009c46983e307aa2c8c1f18377004e078418182f71735234e1f183d5004e006c4698bf51645234e5cc837715720f8401288d3062e0c0418c810b224a23ac474871511da02245f648d398b6071c156829917322ed45188ab9179624a4469892b0e2a50a449648d386fa0ddc1bd88d298b72ed401083db014a02a41a4836b055a0aa41708c5a91a70c6c7e1810911a5316e518801b0042312c0594c0f8602078a5ccc3e3004e0b940e38b9904ba07725ccc2e5038e0f8c0138b9906d52fd614c825d06020f8c01381e3046218b25e5c37707c6009c00d8bcb238e0bfca194bf387c652925f8c61503c52fbe47588e90e4223825f6c377224a222a5eec50121ed2f461bb9124979748fc7224bb584ba0f8c013825503b92e4627381dc960b2ae41f1802703ba07842738615060a0b9458a48ef94fa385214cc299146223bc582837b17220c041a28aeb06d60ab417c912097230f8c01381ff03c12c5658a8b9113821c544de4b918e361c844f04b1593ba277c38b89ba91a30bfc0f04299972228c4477829903560ddc2f685e9162a0c5458788d097230f8c1ea8b9103fe17e25cdd12511cd2e4614c81ab17222c54477831505320ddc493895502da33dc4684b91863223ba507c67f086d23be0ff837711de247c14c81ab162a25e455c83e3004e0784507897502de3b0a507c37d06f6166c2f4855b12f625f48748a0e962b009c00d92368c230df41bc861121152c3e850816d02de2542482c96d120a168458e4a01920a2c742d0898c920b16742cd8b6c91df0ddc58288ef1a3634644828ab91ece28045758b15161e079472a8fa71fd200cc580c5291b59280655c8377160a23bc68d83791fce3464482829906b206ac1bd9121140216742cd8fe916da0ecc6ea82f917352806582837711de24141ac829903562ae400d8021163a168450080731baa2c044c64adb95b62642500cab9120a0d6458e837708ea2d1c3ff89b891df24141ac829903562c1455c837d06ee006c1bd802106c208fc4778a011722157c2ad8f5721d206c46db8b9b163a27642d0872500e611d44dc4b9b8ab6157c00d80210b3a17ac039832705ba0a4a5c8c37719b62e42500c36106ee336c5818a0117be166c5c84b97972e278438f89bc972f1c9438c89c096272ed44ee87271379280638e8bdd125924165828ab906ee23bc57d8d1906c2336a477cd1b06c2337a43cc6950a93174c1218afa853323bc14c869506ee321457d4299853223bc5cd8ab906fa0de42a48879269a185c1aa85ad268a137c4eb82d10e4e26e484d84fb11f226a4064880908ca267243cc549053223bc5cd85d315720df41bc8879146218948458905122e273c2d4898f15f60ddc1bc869b1a6a0e5c4d5490585a21c744e589d30cc614c49e1487987c60f542fb8bdd13ad152614c88ef157217a458988ef0be2156c1f1837d004e0dec87481e0853323bc5cd887915720f8c1ea837b120e280448282990d2e4d3435c85f71932448214cc97b0ba625fc4bc871b0bd216a42ca897312ea25b44bb86630a62152441487ed1062217c33186a305320b5c2bc88bd072e11744b84a0190f223bc2f6897891df2e6c43c85d3157223bc5e58bd1163a18942cf85a90b2a2db45bf8b9712f628044ba897d17a6519c33485310e4223cc26f854912e620a427d90dd12e20e5c0648442972f2ae44778bd117962e5c5ee8bdf93be1c644ee4b9791de2ae443c8bd1163a)) (q (ReplayFast.packedGroup 6 0x25f44bd872112e61c544bf839905320ddc58e8eeb0daa1b341f180270a9a23cc5f88bd28a9b257408783e107aa0ddc07882f11e6e1f0c26d8773023204fc27fc46911791096009810f07aa006ca178013021e2ae407a8b13064e0e645e843b787c6009c5f8439987c200940858bdd020d0c9e5ef87230e3a27820bac6970d7228c48ce40f581ea004c08783d506ee006c0ba8013021e0f84012936483030ddc08783d5003605d6a1788ee81eb0df41bb837b190e2c82079c3e3004e0c7c0f040139572234c27f801301e603d40c081750732059c013801b163a2c4c2658327170a063492982cd0b122dfc0cc83b70e460a1c4ac43b7963a255c4cf89dd0cd6351402e88ab04be27fa193cb1d0b3e16545bf8327105e1fb439f885f076e255c52889dc876f1c8c9ab8958864f0c9c39189a1139214c4332854c864f271c4ee866918b5060619380f3157213fc0c080f502ea063c67181670026234c013801b10e6162c5a38b111402231c4aa8915139a017c167866d14050c9e07a84ff1622168c0798ab909fe060407a8175031e338c3928167002612b44aa89b9138a19c452884cb08b61eac4ce89a9100a1034212418f804e006c5c1818e81eb03d40bac4ff07c6009c489416b84ae077207ac0f309fe234c14c8ab906ee03d40b583b7163a2c4c775832713ba2f7c2ed817512510c9e0b580f50a720edc27f8013157203cc58984cb0d12234c1be837b0e461c744f090e91b5a0c9a2b1c9b90e4e275a1dbcab901e605ac27f80130733133c1b6869706fa0dec630436d86da270438e89ba86db1c9c38f89de82d706040b5430793b61c7c4dc41818d2a004c1be837706f62c820b5c0f502d6256466f8d1a82d703d4079801309fe2ae40b5818105320ddc77580f50bb613fc67b891d1a56225a0c0c6690e4a12b44aa89b908b605c426589a914a22674206885b0f5505ae07a866901e62ae43928013095a13fc0b589551372116c26589a9133a103421288070e7e4d4423a88c682d703d433480f315721c9400984ad09fe0a641bb8eeb0d9a169c481890f04ea132c22d890b121a1a4c20684250ffa201c3a1873f0a7a294207ac0f3002613fc469829915720ddc1bc816b01ea060465989c912221c944e289b10b2a11c422d89c3131234dc4d34181963a2e142cf89c90e46271a0b5c37d06ee133c63b87d913621c9c4e340f581e6004c25684ff05322ae407a89c912a21c8c392866d138a271c4d884cb08b626644d3840d114e10946958807161e1cfc52840f581e60b3427f88d305322ae41bb93e319662c7407a89dd17be255c975885109ca24a469588aa81eb2ae414c80f3196613fc39189591b5a441c49540f38026234c14c8ab907c20f541be837701e603d429c856f196619f43428683120a25ec4be8b1d128e134c38a87211dd6167c2c4935712fe241c4bb885d10ca441c0cc8b1910621f942bd907d076d03d600984ff11a62ae41be837b12ea254c51880f512fa133c4b9816b120e169c4bd871b12fe1a5c7e1416b91a625d407a897d05320ddc7758a3101e6004c27f837d06f60c8c0b58fc3161e33e207ac29906ee254c77588d31572176c48f80f512f61c54390897f12e613fc14c81759a5636d207ac8d30532254c07984ff01ea169c48340f586ee3bac7228ec281e7254c27f80f311a625d414c83771dd605ac4a3867101ea2c444bd416b86420c744be85db123d03d64ba8167004e006c4a3818d27fa16543d489771056316a079c16709fe234c0798323063a06044be8947120e19b4163828b21f2217c4a98b11037a25ea079c4ff11a60f8c07980f5060e471a07ac97d15720f8c013801b030e168c4bd8b1d0e2a25fc6ef8b6e81e70f8c18791c6802713fc46f83e311a6004c7a0897c80270ddc55c82990ac632244698013196625d4079890702e205bc5cc40f38b4e25e2009c37715720a642b18c89129a1b2c469888706da0de44bd8b1d0e2a3bac4bf86d5170216542d4859f12ee25b44ba83970732176c2ea8971123e21c418e830b152623cc4a3895d1e6e05d40b580f301ea004a5c0c8d3157225ec39089730e2a25fc14c83770d962c747758b811c8a25d44828589163225da722c5db02e22e6648f831d128d2c661d688d305320ddc1bd83790ae20e5c2d9897127c6446a2b1cab9053225341bb86cb11a60df4013801b06f60de45cc897b163a1a3438a86610e423bac4bf89730daa2c644398b81120a158c2c482d521d225dc4ae8199072e25c4438845d11e6352c45e4b198b52073c58c896c9733254c588c0270036166c2d3887292a7234c4bc4913863a2c4246fc4ff1732237c18e895303ee244a4a9c8df06ee2ae414c87230d96234c58e895321ce097c455495395720a641bb8361269d244e1bb8ab9053232244a687251966244c4dc89c512aa116c4d4817112a62452644cfbd0daa3ee24a9c4710b3226341cb89cc929b0ddc1bc90190daa4052489c29919662ae4392837706f23bac36a90151f72169c64485910b4a25340b8890f122624241cb845b121925364a7895312920e5c22d894c99130de41bb9015136216442d289c313122b961cb845b134d237e14c8ae51c8a32242d38cb3124e27142ed88de99130a646598ab906ee3bac36a8fb91ed632242ed8b0f12213dae1bb8fb9053232cc4808a4f161d2b961f180270036) (q (ReplayFast.packedGroup 6 0x110c26f946683772c742ff86150c1e24c45bf819b225105360dd8ab906b2039c04689e1163a16245bf8b1313ba0b440a6821d170a09345b683550c2a4bac38893b50d8a137c27d88fd12d226b419b8277072e032430941bb95720d64073808d13c22c742c48b7f13ba0b440a6821d170a09345b68013126208f4166892b05de06ec22085ff058911063cb88690f1e20c42bb86310d450bbe1bc83b5076222b412f8ff2859b08f41688379059a06ec56883b50762059c6f0862b1fe50b36168878f0f2e1eec43486a306fa0dec317865f212e43a44b442c58bd63214316424d963a06640cb8b7f0c2224c210ecab90b3e2c720a6c0e715720d642ce8b1c81cf023466d808d00262ae44e480e7029a1752073c08d1392004c07389bd029b11c44c8838108ce2682073c08d13c216444e889c900260df41bd85a70b4a24644c88381134211bc33c88cb21d205344b481990d220ccc13b846f11960b3c02f8455135a031484f80e6830319e4162408d95720df41bc8725011a060410e824d11c22e5c2ea861725d6166c4d986451362169c48782cd033216944c3885108de230c02f8639129e0b1616f8b110525093610e808d0302004c23382c5049a11c4308831d08b60d5430a92eb276a1c4435586c509be11d42d382ef034e0cdc26b890b133623044ca844112c1135e1c08911138623144d3896308830b340cc80c5072e09dc30942ef921226044c488bf1306257c4c582cd033219ac0628693081a09dc19993cc849b0b14009832f04990b1655c835906fa0dec2d186770b1611d42cd8b03133a245446389cd08b643a41668691033226a44b2840d018a09dc19982a3102211041cb8a00843b02340c08ab900260874177846709ae0b1458184710b360c72162c01307c60f6c22d8bdd276a03d4355847508e20b142c5859b0c390b162ff82c5131a24244c089891306257c307866b081a09dc2edcc4513150b16197860f0af20e0449c8911138623144d382c512c515e649a890b133623044ca8961058b08f4348805f018a0b1226bc4710b4e201c4c6431d9326272c1c089a285df2ae43928379172e175449b8871134a169c55c85d5121e0b340cb823d0b22166c2d289b31362261c428839708de15e446188390f2e51c2162c27716f90936238898c843b00841ed80a88437166c23389250702248a0d3c8f7070223d20c8c98b0b2a24220c0cab90e460d6401083db11d22c7419381810322259c36292eb015106460c08ab906b21c8c3598191034e2e7210cc31d03c1069e55c821b05da0d6458e81a7043224a41268a5a84330f8c01381e503c1069e10d88fb066e0d6458e837d07b60de449888ab043a24a411d81a70f821e7410c81930336161c5bf421b91f60cdc1938359163a0f6c2ff860f0c2a2dfc498819b11560874494823b034e1e6410d421d84be021c52c41918d6609dc1ac8ab90e462c4c193821d030223ec19b8b1d059e051406181910ec604be097860f0c2a2dfc0cd8930825f064c55c837d06f2161c5bf819b1262519c26f812f0eee0bba10ecab9163a0df41bc86910d262dfc4d5860f0b0e13ec15a871083232ae4391818111f60cdc3df90e283032ae41938b1306b22c74391837906ae2f545ee850110e24d2c2ff861512ce26ac5bf8bdb1262421413b86b30336060455c8359163a2c4c193850106ae4d2c5bf819b0236032c07791391b6a1f049f3879d170a08f410e418191920b3c06287630f7e439208dc35727c103d61ab9092811b03d40c8810f15722c4c19383990e460d6400983790bb6046c4ab808d08d211947ce88c916da051c1d78eb482372ae4589835903020b14a3687ab0ee62ae43918b130bb612b408783270732051c08d83790a5a114c26b8f9d1d7210f44d545db884a114c4ab8469135623240a380c509ad06460878ab916260c9c1cc83e107aa136c56980668203079c68440f5821e009c00d85db01ea1fb408081910b4216942d589c5031a26744aa891502e212f476441918fda043c2ed80f515720d64009885b0d1216442d3859b10e61b5436984bd1296266c4858999058a51b4298817103221ea2439d3ad1c351a261bc899d131a12f43448ef290b7043c07a8ab90e4a006c010885b131a261c2d3847500e5216e55c872500360084403807308ea21460098ab90baa265c2cd882b870226c2403c0130b46169c197c9c507022672080c7ed021e03d41bc832f020212f408a899d134616442d2839908b6266c4c08ea1072e2652197c10f0bb60d6400983791de60cbc0f28d091df91ff66878f088fdb043c2ed869507c60f541ed827d0cf615348ce87e585f6019a344c3b11b3110961bb837b05331a1c21b408d821e2ae4589832707320d6458e801307c20f541be837700360dec1bc84db0d0e43a44b3846908ca23245b681471d324444078808d11f64ed431287a6830311a45ce40f588ce18f2009c29901ea004c08785db084a234c19482f7030119c65cb897f12fa1c5c4b94307860e25e2212c2990d2a09f433d919d0026043c1f183d507b60bec21245db87c20f5426c846709b517564ec8725137115368c68a4e884b0a64009810f07aa293c8c68bd086db0db48ec42998026043c4698ab907c6009c07a8b1d084a25ec4be87150e4225fc4b9839905321b1497581dd03fa2f4214cc013021e234c2128ab901ea) (ReplayFast.packedGroup 6 0x1e0c1518835102244a441389750d0625ba07ac08d012a25fc55c897b0e4225cc27d89710a0223cc06484df0182251c1658469101225ba060c095011a25fc34b8ab906fa0dec13e818112f619843908973031a236c07a919d21d21aac4ae81bb12e2030426f850111e6046417880c9027e1efc45e880d08d2209c4b740c1811a0dec1be809512fe03d4874895d04ee06044bd866115721c844b9818d0d2e09f48ce86ab07321a3458e8013043223cc5e98357023617fc30a860f027a22f44988b7f01820b5c19d819b0f7214bc3cd887b095a08dc36e821d8ba6002a10cc37b06fa0254046897f01ea43a40c0897b0cc22ae43908973031a236c1f083d5024e046409f88bd08d2136c29741bb86f60df404a808d12fe03d4874818112f6198455c872112e6063446d837910e211744798119027e22f207ac08d030225ec3308ab90e4225cc0c688db012a25fc00983e107aa1914343868501ea25bc26d897511e612f41c08b6d08b214bc4b884df278d06360468ab9012a25fc10c896f031a2db422c8971043a191434280f512ea23cc064808d12f62ae458e809512fe16a45c282d50d46202442e84df106206ec385421d92f62db422c89710d1a2c7413e869706fa0dec8ce90e90d56257413b89050b52164c4ba8b8516fe14c416a8821286d06360468219031a25ba10cc37706f6132c14c418d811a02544bf801307c60df4013837b070225d434290e904310606046821d12f2004c2cd85a5030206344ba421d811a25e42d2821d12d90b161f083d508ce136c2a68066843b0eb404688db00260f841ea801b0042166c0bf85a712ea22f448380730702017c4b7846712e6136425d81491b75063610e896e82ff166c4ba801308de25bc1c0847712d904be4bc859b12ea004c097896f070216944b6412f86ee0dec68c4119811a23cc4ae86b315721c844b988db05e203c43df87c30ee6046425e896f09fe0cf413b8095011a25fc55c8b1d018604bc9d7416d87c6009c362830125d6077204ac08d15721bbc0c68b1517ea05fc38a897b058a2ae438a81830d5a02541a289570cda0f54013801b06d60c0418182e11252024c4748917030e17540b6873f1d823ab4708887b022e07ac36e409595721c544ab86ad0d1e0f8c1f08027004a259c19f8183152a0c5c474810b012a245c17081c703c5025654e866d058e0d1c49f81970bfa0dac1a488fb012a0bc22fec275054e0b8c464946d0f4a21842fe90f4868f0b1c13a83470c22071c4e782e303322324a3687a50f7643d417885fd818a23ec4d584fd89fa04f22eac2c305c20a2c0b68916858b06340468ab902fe1c544bd86ef17ea0f8c01382d9038e0bfc0f1418384ce22aa0bfc08d12fa0b141898ab9031a1bbc5fa808d12fa0b1416c81c7162a05fc2ea83e107aa00841ed84db0a5e1164289834906d6099c052417f8baa2684046897d058a0b6455c818d0dde2fd4518801306fa0ddc010802517120e044e486850af6060c032836b057e17f417f817e83070b6400d8021004a060c87782ff123201cc0bf8adb181917560c6808d12fa2ae43778bf50baa099c45645d58dde28c4046897d058a1a1c2bd82d906d515ee1f183e105720d1434f42c5831a277455c86ef17ea25641658667058a167c4e48327a23a5192162c919031a25641628919139205c44ee86670596519442f90f905150b1616289a1031a27744ac8667059609d455c86ef17ea2c542c4859d13a22e240cc868f08d2114c35188cb135a21740628397106243d437b857a858b256419382c512310c9e55c818d0dde2fd4009859f0b5227241c08b88858b06344ee8667037a217c87c82cb0511063637782c5031a0b3613e8326831b2ae40c682cd08ce2674009895508b611c423a89a9131a231c19782c90b46162c48a89cd0aef017c1cb86da859b276438b89b8831b16942cd82cd13921bbc00983e1003600841ed837913220e044d0818d0b22169c2378455137a274448c807315b626b428484e3072e37b2166c59b15721c5c16689b108ea166c2388989003600841bc88c50b22169c4e180731222017c5728d94859b169455c87170dde1a3c1f0801b00420f6c1bc82cd088206344cb846f08aa230c2d389a50a1216444878073018a26cc02f82d3072e0664a038c231bda20e437c87b8831b28c416286ef064e11d4233894b031a05c42bb418d88ce116c4ca859b031a15de2d3890a831b2304013801b00420de40d5805f031a01cc6e483970b22266a220c98708ce2602166cab90e2e28c416286ef00260e044c385910b4e262c484832712920b3422d8982859b05c41638013070219a4356840d059a1cfc14543278d2a0f8c1f0867b05df467417f86c8859b14c4347864104ea09dc4a482ff12bd0b16377808d00262ae4338846712f225bc126c59b08e225d410ec38112d902360098ab906b2023437787190ce20c9c581847108ce166c0a6c99101cf26841c089c8811b02344f08ab901ce0d644ee82d1029a2724331821d183a06ea10ec08d13c22ae40738b1306b22774168814d139208745b68459135a198c34693b506a223f44b4833704ee03243d78ab9163a09342d48b84843b27740098ab907022684a32885d10d220c486e81bb276a23f41a88969043a114c4d6421d8d1a0324a04819395720df41bc81930b0e2dfc0cd83971262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f20c1c8a904b6249c27290e512aa0bfc4b24143818202544ed808d0cc2263408d823702860f8c013824f1ed1050e1be837905c62edc4638767032e066449e86171399046e060809513b60d2c1b582e305b2231c4aa80f583264d5a032c119018202540098a3100ca0b8413188d50b2a093c1b589df13a6250c1a483450af61a34330819b11fe25ac2cf831d0d0e256c1658d4b0371019608c80c10286019407a89170236198487d82c305c60b6445981bb120503d607a898f05aa227c133808921f6063c49082d9126613944a440f58b120d2c34b8a310026009c010818305c611740e390fb035208dc13382c1019622ac330846901ea06f486e85c8837b442c1d888a3111a213c45041838b1206f446482d303060f8c01390fb031e0b6449f895709ca303c49441bd8036008403983db0cc20b540de8215032e086487d82d904921a8c42f90f9049a022405993b101520956280852e849b038c44b424985b222e427288b50112222210cc23704ce1d9c44441bd8cc206f411b8255116e24ec0cc8766837b0b5433090fb05b2063c49781bb116d063e1f1802725d61b140f080891b6901960a181190182025455c89df1712246c33082d500ca256c0c78943038e0b8c46681bb8d46064e42f90f901c5063e04a8143157204645c4891b00ca256c4ef82d50cc203040098197031e0b8c0c9836b04ba1394496419385aa1a341a4834511fe25ac22e89af037a0324a048868831f246c0cb801b004223340398767046e08e4457892d016617ac3d34065812a04644ef8661146203041f183e105b20bfc34281c70d9215ec4a1919d06d6065c15f823700ca1d9c466414394620464060809500262ae40a189df063a272c5c4891b0cc2063c0e38943032e064c4ad868708d215ec466836b046e1d9a0c9c171032606e623488cc8327109c02f8af8831f272c4ef891b05c60b64466895b084e017c0b888650b661e4c30881b91285050e0c7801b0042030408c814305c601cc0098193011202cc57587a68327050c16c88ab111e229c7c38896831f2ed40604143838e43ec12e82671156223c4538893112a19840b78ad68233030404a801305ca046423381430b3611c418e90fb04ce05fa0a1c11908e2050a0c6cb0f1222240c0b989008287046423380c1012a004c0c682cd02860c744d1895b0b46162c22d84751236274c4d788cd058e15da0c6c0c102320b9487d8695002628c455a818d08ce063c0c9824902fe0464060867711b20c4c1cc82c51115064e34a8a31156a09ac1018cb302fd063e06082e521f60464233801307c20f5401083db09ce096c05493b50a02522c297858b09b60c4c0c78193070224844998909025e25220c9c939122224940978950831f242c49a8923025e252a0c6c4670026168c130817f914e227c1c088a08233030417280950232276c87d817f04c222a20bfc0c1031a19e4237817f05ca025408c89db21f61a545188ab506fa0de40c789550c7a0c5c49388d90b62185c4638915127a0b24272418f86f60df433c90e907c6009c18881e0831b04640bf898d01820b9404a89db21f61a545188ab507c20f54269818d1966080c0c7867707c20df41bd802521d20c4c0858b2300ce239a0c6c32f00250606415899682ff11dc060846b0232009c00d817f12aa0c442d585a10316293a0bfc119137219b44ce88c7096e038c3d5880508be4f444d441198182025455c83e107aa0f6c08c817f1382050c235845f09a6268c28484b71d6e1484783417f85ca43ec13385a5113d046606082e5075a04640bf859b14621a54060809500260f8c1f0831d12b619e4177417f8182071c1f180271ed243ea08cc3ad01820b940e3859b012a004c08c841f07020c7449c90fb11aa0974488812f124904661d680c105ca071c2cd809500260464237831d126a43ec46a825d1216248c097c2c709c9046606082e5038e02542d38119119a22dc45990fb058e139412e88b482330b2406082e5038e166c04a85a70b2204bc08c89cb127243ec272825d124904be48d90fb0237099c44741198592017c31c80f5832e066449d40c1811a03044a380f512f2166c2c8817f12ea25dc45e82c90232169c48381990d41046604680f502320f841ea896d08d6134c097411981ea02344bc846712de093400940f5811a03044a3866d04ea02544bf8ab906f60de458e897b0e420b2c4b980f5023225c4438845108ba23cc15b88bd0e224d2c144861516fe1e9439e893082332ae4046809512fe03044a3866d163a25ec165872112e603d487b895d0d66060408c8bd30236185407789310676190c89c4119830202344bd8ab90182251c3368b1d05961c844b980f502322db400988f308d225bc1c089750b122dfc1cb884f0f5a1a8a0c0cab9011a02544bf80c1128e19b44bd82cb0e4225cc07a90f702324a0c4b7852f09960ca208cc4590a5e25c4256846512de0a249e888050f5503d60468ab912f61c844b980c1128e19b404a897f09be13ec280897111e6032407a88bd02322db40c6882703010636046897b05961cec405418188ca25ba08cc08d12f609d4165811912ba0604408886726ad0606046897b01921a3455c8b1d012a25fc221839712ee352c307819282330324046897b0d1a2ae458e809512fe0df41bd86c521d20d4497585ff0c1e24c45bf83410336) (ReplayFast.packedGroup 6 0x32615786b906ee0dec19e870f213613ec26f88f312e20324404896f0667132421b43298282275a193c61703b903c603280c10696096c18b8301214a2a74475839912d2232c07893df11f90b4658b8ab883f301944ec8141818228c40a0826700ca07e419489dd05a2256416c90fa85a328c4194823b81820224032892b11aa441c48c41f98282019406082670696429404481f91256232c4ee89c9084e217c87c823b12b205cc9fe423b818202241f1802711a107e606081410112069e1f18027269a07720a0ca3103220304167808d269a2e4c15183292136197c34081a702fe2b8c168833703f2252c4cc8935064e23740a0823b1246097c2f6862d0bfe183c4cd819b183a44a211dc23b06c64222193c32317da248a0fcc19105a2197c1c0833b0d46217c87c81f885e323741c088e2859f28c4167832901190b3e1678191146225d41c082f112dd0b3e5188191059e0c9c55c8b13065319f45c94327946226c41c0899705e30a8c04642cf94622ae45898727172619fc33e817e858b02640ee427594620b120c8ca3104ea064416782f1058b0b1404642f1832209d44b689870666263a167c96d130e264c38f8ab884eb064413a8143059e0d2c8528a31172619fc33a8482859f09d40c8898706fa0dec4c98a3115721c6c4c786950cea197435f83e3004e2ef2166c0930a1d050e0a180c08307094c0c1414384a6050c06041918322263213ac065132106460c88909059a263c16a8ab900ca264413a89890cc61a8c4328793059e0bc42f6862d0b66183c4c9871d063225b2178c98f121226244908ad9126618442d942cf8182095c12f893321c22482166c909018228c428a837d00360dec010869508ea166c22d844100ca22fc0398989130619bc4c882d3018a1a4c2068675172619744c986ab0d7e257c13b833f04ca25b416682571266065c3d19096859b01944c8869514622bec03289910d2a28c41be837b0cea197435f895f04ee1aac2cd89890c5a17fc2c885da84cb03041ea801b04ce02cc18d8319012506460c885a7131d06462ca80c104ca28c4032899104ea26240c8896d05c2188c1b5862d05722bea0c8c66300ca264455c81ab032203041328a3105a21c74351899310ba217c9a68b93106243e449986810336252489490890bfe24842f6862c84eb030451883d50cfa17a41778ab91726264c38e896d04ce0c6c8c6850e82ff0b3c4cf40c191520b3413a817f114228c4060867f17260ca44f88ab884eb119c13a42cf931e0e044e3417f883e004c16782cd064e11d4178817e864f0b3c166832708b60d04178841f0652004c55c88a7063a0e0438e898e86830b34060837b06f21ae488d42f186522ae44f780c10cfa0bc2193c2cf083e22a4166827508fd0b3e19482cd08e211cc19382cf05a22322193c0c1064e0d0433e88a686830ca44548ab906821c742ce89c6868322a451880c1172616744e5433b8cfa1a044a843279462030419388ab06820cec5c9434195720ca438e88ae864f22ac3378326867309f4340865c86671c9c55c42cd859a2ae217fc339066625aa177c37d06ee17a42b742cd859a0bfc44d82ef11490cf62b1897885ff030433a82ff11490cee340889686530b3444d42ff859a226c060871f05e305d445742ef8e4e22aa166cbc101810b261bb837b086d0b1e5b289b8858b19d45c942c386ee0dec15fc4c9141d0a6633f8298854719fc5c9429986ee0dec26884368513437441342758026166c238817e84d70df41bd827d24b906861be83790341029653280a484c70ddc1bc8fab1f520ebc7d3408d811a01944be409580ca02544f0425d82ce378208cc49b0231093e1d89330849b19dc46c42498b8e2a3210cc03127b1081e1098af083f319cc14441c783f22b0a0dec2c9051106ee1f9949880ab08b402a41b9806a0e120d4c56523b506960d2853483270fac98e40f7846603da032c6cb00c9063e00c9256830f0ebc654416d875e203a09fc51b0ef5046e24d8c108233194c10340f58ba64cb2060c8ad00cb03d455c811900ca2c5c58a80c107c6009c08d8b0506a2078208dcab902320194013801b00420094455872128b103d60608ab90232019458a8b1707c20f54012831701122fbc26c8ae10602042c033406580ca11cc07a80c1012a009c00d811b031e23340b68193125a06a41a282ff06060dac4ad88ed05c204fc48d8187220506a604a80c10236063c4668a950327049c18b8301152623b4078896a831f046c09380f50182063c18b808906022a4c444889901e2222a0c7c0c101ea063c5f9411b81ea030408d81930732063c18194188327019407a8119018202544ef88ff02da0d241b582e105b2246c4ad859d050e05c44e5411b81ea030404a80130036046c47f834902da2a7409e800b03264a34476852d00cd064e060836b055a28c41f183e107aa0dec18b83030d9249320b6c267115d046e07a80c102da063ca0c40f580ca030404a802113b611640c9868d1352046c11b80f512aa0bfc189896511ce0e6413b8473118e0b5c06280f111f24ed42ff91670456098449e8915032e4c02078c13f01e23a6207ac06501ea11cc46340f581ea064a0a1c3e3004e060a032c0650286064e08c89d68307096c0ee41438182025408c806513b60df41bc86610236050c48a82d50d4621743dd81831a22)) (q (ReplayFast.packedGroup 6 0x2ae416383070d2a19d418c8a31233a11ac04984d5030a239a085c0e70b4a042c010814101820f5400d8ab906da0c6413382cc8217042c073802102822ae41b683cd05e1042e07385a510f200840a082c71571009618385a506d9008601080e708e20c7c0738141004205ac012831503f10096012801b062a0f54049868104fa0f841be802706f611c42ce8ab904ca16a40c5829306120ab40858fc300cd05ae190802180420c8c1f18ae88043039c2398141004205ac23288dd11ae22c433981bd21f2217c23888e904ca4b8a0b5c37702d61afc0bf802101821b8c2f7832482d728c40b58021028203040ba8ab916d20c942f682ce82d72ae413f81750042050406083e3004e2da40c0825f02d506060a0827f02ea00845b4826502fe039c1ea801b0302024c0058afb0dd631c46218115193906060ec85ed032105fe010814101ce0f84012829f02161afc0ba817f03b206040c6820115722da40c8c62d0b262b3a0c6c1410182143c2f681f8830305d4060825f03f105fe1f080250182041c1f18027058905d634a8675233900861f0802500420c14085402187aa006c0608319012628c407383ad07c6008457d86eb055a0ae41b582671886019ca2e85f68043030428a814101ce0eb436583e307aa0df400d802107b60de4049850f04ce098412992530c3e06440c680af01520d2423885af0b0e0aec09e852d00ce0684763414181820f5400d802107b605040bf81752136060418d80930a1e094c054418182ea05040c0817f07aa006c10d86e9034e024c473839900cd069e0ba909b07c20094187810d034e080a10dc6970d720a8c1be837b21d251cc9ac4203899e04920d3c17501ce14540c0817f02821a5c35c82a3075a1b2c1ea801b0126043c2679359079a1a9c005867d27ae06847638f010a8a27120d0c379034210143f9918b034e37ec6589048834f130c2468ea8834327144eb89550a8a0a1a0bac0e702ea16ac06081810282002c13082ca82eb068433a8174834305fc34b86b905460504929819103020f8c1be802706f20c9c2d7419186fa0ddc3ec4181834e05fe0a080c102fe097c316830d076d05fe0a086b901ce05fc33a86ed064611ac238943882ff05040058ab9018200841ed825b04960cf484d80a882831a5c2a440f38a323bf2073c0c9018201940738095011a183413389d881cf03cc06480c107c6009c19180e705ca2e42073c27501922ae40a0817f0b4e1644073417f85860322073c141004e03cc191801b03160644064867501ce1a54060837d06f616c4518865d0d7e0604571817f05fe086c22d84cf0a5e137c26b8999121615e40b7823f04ae098a0c0c29901e50506079832301921a54190820319322bea073c0c9032211bc0738141030217c42f6832e8303030404a808d04b618320a0c18101ce032407983e307aa0c6c0a0418181ce03242378ab901e6023433a847519322e4c0bf859b060d039e06480f3034209ac07382750301039e064846f00ca1a540c8837d06f628c4189865d049a19d4073427584ea0322135c69501820df41bd80870a1e096c518808d0cea19720d0c0c908de0194079819101821954322818117260234073860d0626096c1264181819211d423780f3012a0c84101817f812a2ae40c8831d03021c7c18d8ae281e728c40d080c902fe19d4079869501820f841be837b004a19745c986bf02161b8c101826b05920c94167c25f0015080e659824d0406002a164cab9019209ac161c30708ce0b3a135c0c90cea06441ea801b0632024c164826a8343032443c817f81921a54060817f012a02343068a3104ce2ad20c2c3e307aa0f6c3f2417f81e603240c880c106fa0dec0328095011a183412d824d065a039c33c90e881e7032406083e3004e0b7c0798095011a2e6c30640f381921a5413e837d06f619ec32e86bf01e505062fd859b0bf1032606480c100420f6c55c817f16d205041308aff05c20dac1a480a8828303240bf8a3102822ae45b480951a5a19f41be8377004e006c18c831515f643aa0bfc1410192025433e8ab907c60f541ed82ef0b3e061488b817f03420bec8c6806704c90686191832124a506160648095034205042f4867d05de16240c2426591da23a438e88da830b02542678a3115720644060837d06f600947e193dd0a1e097c3148bcb061214b49908ca3030a1a6c1bc88e511da1bd46ab41a18282032404a867d0b3e0bbc55c801b06da0c540fb919682ff0c6418a9252828303240a082c3065105060bf81a101920f8c1ed82650b6e050457f861e85e3030400d8ab9058e099c90a80b2858f0b1c4ed417f82fe0684178867f06ee0dec199800d01810ca61b68ab885e305fc0d0867f06fa0dec51883771f8610da161c17f058606820fccb691571003634c84ed00190686064809482ff032404a819101920c740bf83e3004e06845df8ae283431c7455c41418b6e06842d640c983f2050406485b701820234178834b04c20daa178c08d05c216da15fc2bf07620ebc6fa42bf9bde0ed482040c986ee0dec06482bf03f20504167c32f032103260648359059d0b2e19e8ab881931a5c35c82a302820ca4064895485470df41bd8338819307e40a0819101920a8c197426b80ce0bc2064c2cb0c9609fc0a083e3004e2ae45de80c883f3050434b81f90d7209ac194850712a9) (ReplayFast.packedGroup 6 0x4c31285c107de42dc0d08b350c8e15f49cd8536850b004c60b427f8fe6092a13ed1cd080d09ee01c944e84f345cc2044275a3c62dc2136c037299909ae1e48a7884cf0ebc758424b84961022126c1f304990996118818a849b09340a082650ba6002c7584265849a099402092571d7509961318a6718263df2131c0211b19093601080ab1b19025e009803f21b24bec0af8af3013a025c51780290d8e106c2ab41b7a2ce007c6644187802617041f990b70c4a100460b81a1166a15f458f910f0c3101960f68064818b03143f84065830e0192062c7db049900860db8021018a3acc1d98c3f1c1d098634c8b06811f525c00a8401015a18a4136808f07b24e4a010c0211d75095e9b68061078e47d2126d4b3030f15c486141838fba196c3f04021804218ac6b28ebb030600840db80c51d66061c12681e507664abc2b894b30fba1f7c3ab87f522ea101471c85231c81093601785c10c5601241d9822b08024abc98693930ae2160ca5987dd0fc21f7c3e887530fea018c20281ab04d209342fa8539070a1ffc7c0424d86961004115814b0d721c3c1b481f8830f06dc0108eb3030238d47cb8ceb19da061c7bf424b8a463e020e4c28f085e15b437184da836f07cc01040c5818a00849098eac8307493c01040c5818a3d5c01087cb03023dfa062c0211d6600440628183036e008475981c914c107e695c816083933ff43e58e3e836f031412681f8830f061c2918fa48307031412680211d6601241d9814b199e38bc3b08f61030218ac7b192af0ae215f4a59802703421f747ae87570fa244bc25c8382818b3ac401080c50392060c75940c5849600847598f611eae00c46668ccb046e0ecc8f88c6f299a200ca0b87f90fe21fd40cc85410a761fac3ed874d1a0a4db410c8f65081a0b4c06281b70f1e20c486e8743108a209c37886cd0e51060e1d980310305092e01085d3046e3acc12b8eb1036b0ecca66880304e631bca0b85310cde1fd40cc874d26560b4c10c40219d5e3acca4a8eb304c600840da824b04c20a847174263876600b40c242619d6600840da92cd04970984a4a824a84c30ecc1268185001638ca125c24b27ba3d5a125c3b300625334a0b8539035632ec12541b5836a3aba12ec6ff1cc5086e23d85a508f907662ae9204836b06d4a4a8eb2837b14747c041b59d5e06d40de802d1c1d06f67598021036a06f41d9818524b238ba0daceb3260e095c1d98c6f0ba6505c0d781d9038e31bc2b983b323e21fc43ed936d00921fd43a68061018a505c0da81af0ff2212c3488ccb1eae069ca668803087619bc05b854b1eca20a4901821721e907662e981911eae46a47bf4191a99a200c3378c6280433acc0ec8021032238c47b6802d076633ec3e391f683233aec8f887f30eae4334707402183b23acc10d825d292a3dc40098f6d00423dcc66b83ed02960642010c3b306e2101c01087f084bb3acc0ec821b04ba0fb41b891f10fe23aec1308eb71d7a466c7928e9884c30dc47ae80211ec509768f08eac84370ecc10d802f292a3d9c7b885452999086e10d91e10495086e10d825780623ac210dc21b07660dc4a0b91f103561fcc3f887d1049632ec29c83851efa3dfc010d19b0041092e0058f5684370ecc7ca8f79006231d4a0b94cd0c9a3d720ecceb3043607641e3856b1d5907660ec85d31d66095c12e82611c623d9c6688cd504950986126949284bb3acc0ec825704ba38c47b38cd519a2174c125c24b030d09760ec8eb3037b174c12681bc84af0ecc7bc8e391eda4e840a6424d805a00c471941bd876606f40c28e328497148c770423b8c4a00bc2e083b304e65334a0b8c6f196214e40b881ab0ae2491c2f985b11dc20c7c2388523171507669838eb303b2086e017941703623aba101c03103790766101803103b1080e0ec81f99d66174c0de41d9838e3d5a0dec3b304e6505ca66880318de1fc43fa866f0a621f6c3a6854b26da086441780c505a60a320d3c3b304e653344018c6f0fe21fd433785310fb61d342a5936d043220a406282888343004c2e0840107de2dac930418d802601042e583ed045610040c64191880208c42e6818d87ce062e1f68041078e48ac84686c3253506160c48cfa8307341ca66418180223aca0bfc0af1b7237020bac5c703c505ae13c827b0e6505360c493a882871a0c208414183fa4322085c7190e3a29ca078d3152145039e0098351182e43da064c01323aa4e5438740c1876642aa04ac079095e4e32049c3bf2791023628191d480cb52cc1a191748043211c74c401b8d3629ea009c013003600840464027a6be4c5c1ce402599621012010c0650042006c01289dd08d6039a012c01b00421a7406480270b5211b448c88cb004a16744e4828510be43e4212801b1232272433182d512b205c414540258d3a006c1f0802507aa13641898959004e2ae411d8b14804f1a7404a80258042119c23280c880430d6400d8021069600940138143012603c41b5806512560b645db89dd220e256204ac01b05a1024e013801b004a0b42013c02101820f8c01381830c190096010801b018202241338065004a166c2d2814c804b019400d83e307aa03244ee85a90b3a17ec3168615123226844a0892b04ba199456b4021812a006e07381410042006c0128ab880370c6c08580210282039c1f083d50036))) (q (q (ReplayFast.packedGroup 6 0x174c3f987d1066e372c01881b4867300c41d787f30fe21fd43e887db0e9a500c1c2936d2756151c3014337806e0e1418fc53906210c560938d4686230fcc2e390b4853715f46a0426384620772083c303020d08ee1e686250b82068a0eac3fd272642c416241b38a5240ba0b9ce131c22053c6b8417188d2115c52e414f95de4c6406040e381c6053c9288a671c2905be9288eec82af1f14871414f81c600340a78157285a02cc0ab8e1302de0ecc6b8416f8fea1d343f9918b0a4a38440608d7b078e0fac2ae922f14820e3c20f852f002a31448c241579b02392c72d83b301821d343fa8ea4829f0034983814f0a4a10249838ed31d861fd43a680c11b25053e7f58fb91bc60ecc060874d0fea1ecc81740e3801a038c0a783af02ae384401b817326ea1fcc3fc87d10f420e147098625079a388c1b08b9f02de07940b8416f8a7205bc2fa417384e6396c01b83cd075e1fcc3fc87d10f420e14312817303ca3a2c1b08b9f02e3091c1888171170d05ce29c85f51d160d845cf816f96820c540b98b8682af05bc139803702ad068e2009393019905be1e6814b18fa033601c80ab0199053e071800d029e02cc2ff83af0c4a05ac01b81a30a4a4dd43f987f10fea1f443ed874d070a0e0c29c8547084206cc6bc8c4f00920094a5980630ae206ac0b78171188a3b842d886cf08e228a450e831f14c506ce01b83af26ea1fcc3e883850fea1d3431280b3215a301420091eb1b120d8451c850d08c22a741e88a2b1419068e01b8d812926396a0b5cd77028e392a0a7c00d07e605ac0a78ed9047636420a7c03707e60ebc0d1814f26e9068e13987f50e9a42b46cc416b9d92363c0a3c031028d055e1f983af029f1fcc3e88a68828f4dd43f987f10a4a05aa098c215298d038e006813101c600dc0a38e110a4a0f341d78c7d03a9038e09883af06e200340ab82630a4a4dd43f987f90ff61f443d08781070a0e0c2a3853f08420a6c5338e13079a038c2e381ff234206cc71140e3987a31048c58e0d0346049424681af098616fc29987430e7e388c42e84eb029e038c5738a4f15b90a6e7108525075e32bc1e681d484c704c45338e1a843714a477041d5829602ac55e852f148106ce10a8361298e05bc1224185a1463b820abc3af028e4dd43f987d1070a0e0c21184211d9e4dd43f883af029638441e68c7b18f231f497680ab016e0ffc44e948d1d95051e5338e4a826304c401880371b1d04c60068185075e4dd43f987d10706108421183850a721fec3c087f90fd614940ea853f028e367c6058c071ae236441f985c7040217ec3658da106c21cb439886f70de21bd432087430ef22174351814f0536055c90f81130261051e1d7800d26ea1fcc3e88383083e0e1429c87f50e9a1fc43ed87f90fd6462c292941718de4c6c9b690ad036605bc34880dd01be10e410d83f318fe12242e382010bee17ec0e186cb1dc2137c2618809028e1cc210dc3af001a4dd43f887db26da02cc0ff8439083e288450b81c30b4a137c4048a2283ab06149ba87f30fe214940b58d8e835f01ec987416b875e1f441c184210846107c1c285390fb6174c1b88049036a505c637931b26da06ac0d781a70ae21a4406e84390322137c24381c3004a16c423889b502d602dc3d841c38a5e086a063c0c70e65061613987f50e9a3b246cc90ad1db100360068eb280430ffc026814b035607540e18241257208548c180a2801b00340108629030a098c1e581d31a5a00f40a58cc919a6007c1b38b7082ff0be40f04021801a00840bf43338a46535a165c1cf0d321a542d942c38bca134a151c2d5095509362ac832e809f00cc756400d9d5e061401082c31b1a0f24026803d0296013c4fe82a3039e159407b878d01d203ac234846f001a312c95d8e432541013e0c28021049a0b0c0278d8d1d5a00cc1658b7b1d7d0b2e01e91331d5a00cc5a8814b059633a40268f93239e04ec09c8274865f479c177404f830a00846c692511d75004e009804e865b004c54f432980262d0a193c01309390c960098bc88643004c295431d8026131a06ac01301a9036600980d88633004c5174313802642da184c013215d0c1e009926485ff004c27b42fb8026448a178c01318e50bbe009918685bf004c8aa42d580261aea168c01326850b3e00992d2859b004c85c42c580260f9a014c01300510b0e16182c51ee600840c2824d1b1a44cc7b682c91eaa0b1e01e82c6859316ec03c803303da4d048ac87550eae4cbc9bc42c58042061412682c31b1a00f416282c78aca13a2162d13303120b1c1648033058a3ada165c51d1f310b2689981891eba0a2c7b242c58b7601e45a882c527e90b1e8998f631f2e00cc5bd8fa4858b456450c8754858709340c280211b1a0b0c1e4856b1d750b0e16192511ee10b0e89992511ec23e54a2487570fe652ec7d142bb8356312a151c3cb0ef90a7e0d581c303aa09048f4921c85331fc4a07429385ee375c8f4428f85ea08bc0ef428b99ea20f4a5d4185830a09341458ffd1d610a360a592b91a610a2e0c2824d1d6234240f58eae850f1bac1434185830a02bc13142898d6e3e620c2c1851d75099e91c8f56830b0934133818484ff1d5c13f4185830a1bac7588287850e0794684428784e21fcc1394185830a3d9c0c487690c65061601a81851d5d09361268e0e8343) (ReplayFast.packedGroup 6 0x94136800d052616ec14f8339259a0dc40a58d93190e047c1e68e9f157a400c7744339a92a00449668ed2853f4b347614293a59a3bb2136c0a50467174c93441ada59a3baa0b9d2cd1f790296052802482e314a47e0416f8022002a052c1fd014903fe609816e814b029407f83f1001a05c48e28173076601240f992cd1fde507c0ad4173a59a37920b8c0a524d105be071800a81ff3f84966801100163ef206dc3af04d9029600680db001a03fc1838233001a029407f820107e205bc8e283ad26b603fc0528d9282df0804440830702de07cc10085c707e205c420587f90fd606b436585fb0aba364a07fc0a5001a0ecc024830702e603fc0ad85290a3e4b3481a40ffa60e3b4a052c00d01fe029409c82338a52147c5338e0482730ebc09c41ad9b36488c6d040dba59a3b0c10084ad014a036c06288811b1d029629680a482e7082c0088a1f1dd905c69668dd482df4b340b78de682b74c8c99c40ff876612b407f8139a6be1fcc3e8813881ff147c19c8272804f00bc02483b3004e4d7c3f987f10fea0ce43e887db0e9a2ffca01936d00c6151c07f414f8dca4e5a08cc119250104e63758213223e048c0158f2681b714a428f8fde818b01241d9803126be009c3f987f10fa21f6ca018385073619bc95240a587e21bac091863a80ab01348e781271a460f2c09c813b23c6457c06e806702a10096062802500aa02940578e12814b0314026814f007a05c406d802500aa00340a5817302b6348c052407588020134057814b094a04dc6989171254208cc03a415b8a4a38440f48e211886056a0b9c00d02e2149406d84090fe6462c062802500aa05cc03381ad091a1d0471141ad8a4a10243fd8781009a473c093815306c238b20b9c52508121fcc89d918b06e205cc089848d27221d0474b41739c5638942dd81e9244e38b20a7c02500aa03146098e14818b00340b880db004a01540b9814f1c260314006814f1c2606b497e8d72835b0034389848d0226462c3a08d88829f149411b840901661fcc3b7814f0b9a08c48a68d31003e049c0f182ed05ee35cc08991fe829f053c70840c588020314577417382e600447104171804a015470d415b807a052c96083cb009a02bc204907d0ff214e43d0921b07a60f640ad915f01d203ac8e882932305056e026829e81b7009402a8e1e814b473c09a813304e901d662592c323c6112c05d80da80db0bdc8d081e101324bd2035c10f2531015602a806b00ea0034292817080ab0294006806b00ea0154036884702b60dc405580af009a3cac9c8914d1fe1056e2a2834280db304c0578fa680ab211c0a581ad191607a401c806d05ba3304055805480db322c0f4852508121fec3c087f90f421fcc3b7918b0fe20dc474f8113233612340d787410b72056c1e98039015601348d8917d042a049c120806d02a1056e77480ab009a0ffca0882c5024e13e4281815b23fd06b629281ad08110b761b8852508121fcc24387fb0f021fc43db876f0226466c09586d929ce52820d6c1ad108e0b720d6c7f106e24d8c8cd81ac85bb304c78e41ad98263efa052c075014a06b20b8c3cb27320fb48d38039015601348d6806f0b1e05c20d6c1ad00e909f60578fee835b304c775417b98263ef2035c06b00e905ae1b0949a80d700340d6806b014b0fb48d383cb273200e4055804d02f501ae0b580390296322c69d80ab015e3fac0f4805580aa07f402680ab0072471451083d3289645f48d880a500d629542ce8a0905ba30b20d6c039015601346098fb907da0f2c8d3939902f746b4037858f0b3e115c5358a43072e295a0b5c039029635bc055804d182640ac1f683cb234e4e6405291ad00de0ffc2cf846920de147c52f40c1908e36a203ac00d018249a41b8817b035a09f403a9391067a05ac00888471b4d05ae006852502d6102219ec3712722211c6d2418b8456098203ac00d0a4a10243f9807507da052c20085cd0462348c0c582ee80eb462c29288471b6201d4628427d801a1494898918b108e36a4089848d0e8237a20d6c00d24d203046ce817b829605ec0d6814f066e07cc1d9814f06e20cf413e88471d390cf602083ed1dbe320c2e5840104cb0994177433783e63b4a0d6caef0fe6462c7618525078e06b49cc841f18a106b64238e9a82f701241d98aef0fea1d343fd87810a4a3b340a7802f00c606ac76e8eeb002202b478a90cf0c5208ac862810f283a09ba060cec903e603046cc416b8fe644ec0f4930525890306060874d13a903060608ed881c7004470340e1875e0124018931b2966018c6008384806f004483a402581c602bc071833703e6003401280371ae22bbc3f887db296615c495740379ae218ac1d9804915de1fc43fa87db0e9a52cc7088571005e018c0d5817b002239b2012c00d066e4dd407181f30a4a05ac01b8d71075e18ac012833d0b2e4aba01bc0370022361a01bc00d26ea1fcc3e883af006e0e0c21083430a8e1fd43a687f10fb61fe43f5862b0a4a012401294b32756018c34e80e101be06b400886912252319474b8839188a1ee436786f306ba1caa19ec7f50e9a0124018926f06790d0e1d79375006e532a1a0d4bb1bd10cde07180af066d0cf63f987f10fa21f6c1c28ddb07390cde07183371c350cee1fe82d503a9023e105808e866f0cdc9838ee6866f18ac11b8273075e)) (q (ReplayFast.packedGroup 6 0x4aec3b8828c876f07ac1ca800d29523b221cec399072a0e740198b510dfa00321cecd8f07330ecc0168cee87030e54012432f88020cba1bec2d5071e0dee921801905350de60dd8e1486ef006403942c3a3ce0b0a1b6d2511d990d8e2e08347090a4ef46cd434787d61574656926307150d0e31285c107d61574656838b071e19fc00c829b06763c421a0d243245d0cf608791f6866f371416ec03306663b82168c0bd02190a7e384861e84fb1fcc1a04249890e145c8de940e842315746ee420d872a00320ddc20d27ba06ea106c07d01170e5404542058a4a00320e3c30f0d5d06ee1ca807d0049068e3e5902c8333128c162414f806231bca0b81b10321051e1ff850a82330ffc08c408b804a30ac04540e18b9a4fa2060c00b2055022e0128371001a052c0d1808b018203841a381471c424e44021856509d2010c6028d730e064fa20a3c34706e201741d98e21002216ec0598e1d10ae0f1c44e40138076057c45d883b00264742070c0e1004a068c045833681c300940d1808b023a0b4401281a30116038408ec14f1cd5038601281a301163854060802502ce051c00640c1804a068c70d808b801a081407091790ba60dc40cc808b272205bca5680c0811706ec0f985d300163fc46f382dd0156083479d811d011506ee819933d1c0506662e9837103324e440b788471d3d066657787f50e9a1fc43ed87f30fa2174c29281671dda03fe124800a81c345e4102800d01c206640e380ff295a37920ccc1990375070e0188bfe837705bc77541998766003457787f10fb64db421c87f3231614940b3837104224a3c2af810f03322b2421f841f0d964fc40dd85b910ae000c98d80dd038506660d38ee881c303840e380ff206d0386292816715de1fcc3f887f50fa21f6c3a68199046e02b407090cb206d066614f827c832300c41d994170332064214fc167028e3bb213ec00b206d08168bc82050ba6003413e8011053d09f60b39071205a147c99e800b26be37f411b87f30fe20d0c3fa4205a2f2071c13e902a8347003419e8205004a068c1b883471c424e441b1800d008e159402184e901660d2c6b9436386e24e44023805d016638341a5c2f71b990d1e2e9834702de38521a3c52502ce39b49ba800b18261fcc3f887f5046e361c1a1c7d10fb61d34070433d804a068c70d4205840a00940d18337961a387a102c0250346081419b8e6b247235ea19bc025034603fc168d2391ae1081626f8167034e38520d1c00d034608141ec83ed066e0b440f985d300160ffc1b8833d27224fa40a58da91982435219ec3ff0296379c6a190d485a30cdc10283ed03460b440088339815e37f2168c5d307fe052c00582d0866f08140d1800d066e0fb40b3833915de1fd43a687f10fb61fcc3e88525046e00440708eec86730ecc57787f10fb64db421c83ed07ae174c1ff837100163bb49c88e9f026e047496c433787da0a7c0088f0a853f174c0058ee6840b068c0069179053e174c10283711dda4e447928e9e853f174c773820580161e9c10241a383460a7a168cde31a76435214fd179038e3baa13ec0370015068e26f8167034e071c07f40db824e1bbc27a408f88020bba012c00d004a023c06d81a304f90a4e94a8ce0818b10041f480c484fb10040a58e1507d244cc1e393ff0aa2158413e8c05065d09f61f4842f071a005c200827d0a2a006c197427d8766100420287f118861f6c8f3936d058a10e4258426d86c2531c10a8d59024e04dc8928152834310040d041a3834609b42948c8b1ca509b62e985ff26be1fcc3e894a326be1fd43a687f10fb61fcc3e88c13001635dc124c23701c1068e0d185290a3e3a441428e948347052c0d185ff095a009c1248401182606862e0862527260682124cd85180a068211dc2851825068e7278c4d0341036e0478025001a036c11d8e211c22052c0d182490a2a14a41f485bb085e44cc1e393ff003614e42a8856123ce134c36585dd10821fe48f88d8884934ffc29c907d03d2004470941a38346011c72a94951af60f340f48c530b76174c20487f90f42212c3f582491cd23954737862d0dea0d84302872f048e15c434e9188849307a420487f322761fe43d0907d0a720f3402385d30a5a00843168b250b6e48d45278b8a84770ebc62441a38a5239ba0b9d1610599056e24f81a281b7036c0068025011e05cc708823b1d2639ac74680112266147c72f8d850766056a11dc025011e522470a415b8092056a06dc08f029e00940478e1101b608ce29c81ad8b8e07fc6b641a3824209220b9c1730a5a12641ff916f0296046473583e9085e0f1c9ff838d0aa2005c935417382960ffc08c814f82de3a4a08cc52d093202968b783ef058a0fbc0a78118811f009404780a4823f09f46f2408f823e023a09cc0ab2299047e119811f07e24b3409c812323f2364a09cd495066d047e119829e818b1264177408f811e06b40a5811e811f0034062814b02e604e40479268827304e4005418787e2173416841398296170431281390a3e061c1e681a2830f0a14619818682e717fc25680270a5205cc0478f1682e712b42ff80270a3e14a400582851e2503160a592cd018a05cc67c8186818b4b340a580c504da08ec0bd426d9b9e306c0c340c5895a031428f8ecd050a3b2a0d3c031034d047e2e08625030e10049c940a5814a) (q (ReplayFast.packedGroup 6 0x33ec0f6803680eb01841e38021146205ec019820d015e004403a862b245e107c40f807f0eb642fc08f8525248213141b186cb187249ec656411f878e15741f5838f003248bc31580af146230bc6fe927b080208ac189829b157d01d61068075023d05261ff81c103a207e208fc021015e37ec9a087570fe6428c6ff407580662122030c17b006600841068075023e0ecc0248cbf002240b4957857127f21f743f087df0eae1d4c3fa807f00c20524202411f80ea28c40198011015e378c6f38117264a14943aa875b0eda1dfc9578583045602bc610862b03ea18fc0e282ed024e47fc0a98da906b247a40e8826880eb00cc03a83b3197e40ac0f681b3228101d611b811f26821d5c3f9807482f700840bd81ed042105ce0b992c684230794108825707d210bc1e3838d003247b212bc6291aca3baa108c2112912004478a42119ad6004481b417b872a0034108948902f508460108211078e0fa4217838d002e4ffc2a885610a7244cc01980810eae1fcc3ae884102960e540068287228251ac28a801b23ce134c365825704e60a4c700840118d6178a12bc7590e9a1d543ed804904ad0a1e1d983e9006602049ff85390aa2158489987570fe6052c1ca800d04e6428c61d832e84e700cc04087570fe61d744208395001a038c85192c51c1508461ca800d02f700cc5808eee8203428c81a4075a14602bc6f4402180ea084403a8ec1020201d40108395001a21f476c814f875e0a1a080c02100ea0ebc4298edc80eb0e04080827300ea05ec01083af006a33bc0058d0903ca4f54a69814f021e14e46e88dcb248e04549b98da484e7040403a817b004234240f283af006a33bc9ea94d3029e200c08785391ebe373a080c101004105ee01083af006a33bc03c827319f64f54a6988030fe607940f3875700ea002c02582c305324e0433783af06e2080c21084b9096630640bd42998fe21f6c1d780351006534c337807906e2372c685829885870ebc01a8803083e534c29c93d5021e344a14ccc6f26da069c2b9825c80eb00841d7803519f6079c9ea839500ea103c006417b816e210a03ac3af006a33bc1bf8cfb03ce05ec401841f29a614e49ea810f03ca344a010c075004208460dd8e12804301d40108edf00ea3b0403a821100660e5400688491db109f6365918b097d086e44182988423086c03a827d04220b0c7d78dc5093214b419e9190858709f410d807527fe522429c8edd03da3ca46c8421180ea3b041ca800d0066429c28f821b085e00cc13e83e900ea0f1c9ff9489071a005c10881ed105a3cca108c539228241f41d9821084fb44cc10dced300eb0e0403a94490eae1fcc10d8021072a0b2413e8243058600348519039023240d2161d4490eae1fcc9b7800c84fb0e0403a821b058651243ab87f30812079c0198cfb075a1d7442587a1108200842e985bb258a357c29c827d1ddd0b26a2487570fe610240f38395001a1ffca54902e8587086c0108eec84370e0403a821b058644cc16194490eae1fcc0f3875d10822b1492d8395291200348518e08858751243ab87f303ce0e54161925105920d0c00690a320ed0d0ea54800c8593512416487570fe60e5400690a31e190b0e0f394490eae1fcc5628395001a428ca548dfe84fb18b43928717048e47f4302421b870201d401094490eba21040f38ac50066086c899827d2912381a13ecc39186e0fa45a88515085e4ffc29c85610aa20b0a10dcf0b28921d5c3f994bb1e3101d67618381043601d4a448ecc80eb0e54006827d06da01d44248dca866f045ca6b427d881e47da10dc399076e06168998d8e82e300f41e58d2307d210041c6838f086a154459c402180420e041ca821b02e232047d381a11fde4d043ab87f3030a00320b8c1bb072a00340b894490eae1fcc136c4090a523bba0b8c14b03423ef484e817116a1086e0108ed30702008410d81bb072a09f400683371f7240a4a2481e70eba1d6c3d0877f205e1ffc1364337801a149408b909d29ad09f61ca800d04fa3ee440b9448851b200406d91ce84fb0e54006851f022e420ca6b417d8eaa1edc0be421b872a086c7f581d51ba9086e10d8ac52892378c3ab827c84370e547dc8dc703ab0ecc02ad3290019008601083c707d210bc1c68015226606ec24a402187020154121802103aa086c9288edc84370e540068cbf1b2107561e38d29066e401a010c38100aa0f1c0dd839503aa494401e836d2892079c3ae87570f421fcc006821b1ade4dbc010906e84370e5402a836d001a079ca5441d5870201541be828d03aa2b14a2487570fe6090c1e384090a460d0c70441d584860f1c10d85231fbe3f8c68b93bd165a29e42e08625245e0fac251801908660a6c0ea421b80ea086c204428d87020154146837d84860f1c1be8ac51bf630bc19b437d878e3f5c68683378b82189491783eb0aba32b4200837c851b0a3416ec39d28910a3603a940f04371fcc3ab808103ca064c7664075805a363a02ac1bb072a0a3419b83d1001a0b747d6900526821d6c3bf821b007a01d4640805485bb0e54006811705ba3b021e8c395001a3b6428f81171d8200cca6b439d8eae1dd219bc395001a0e7465f8117066d0e767d68dd90066485a146c3c703760e540f5839d007a0edc019934116a21d743d0800d052a348c010c04d0296008403980eb01d2) (ReplayFast.packedGroup 6 0x22c00681690306047c11d81512892079c3ae87a102fa19642e98243029e04c4826417d8306022c0a881e7001a01342008efb014b14940524151815e3b5208fc00d0306174c121808b02fa047c0d08ef2823f51243ad877f009a10042e08525022e18941188d4710021874093835702a2037408f81ff268a17d4131858d06ed05f600681690ba6090c0d0817c8307022c70b41698306174c121808b03960a140e490150cb205a20e4c08b015e00340e48033040651243ad877f022e4944118808b1a62049c082901c84070a1400685d304863f9c68f8ff5007a29e429280f5075a44fa0e5c08b030600340e485d30486072ca2487550f6e351c093862524a206844008f35202e4054377848d23c9072e05792511fcd07269288e6483071704118818282fb022c057804d1fea3fdc0e485250c4a05f20e4cff52702395a0bec48702f907166d194ba838314a428f9052837714e431a41b981163bc20dac1151e5906ce01e83c908562e9a0d3c7f3231607120bfc1ff02fd068e17e91208117022c2e08627041228c40d183fd272608ac957930d0b061c240a493eb03f1068e045862703ea088c87b8800832700cc763408b82ce022a08fc4010b8208c440081ff0c3a51349a2811e83230cb4890924682df084ca2d416d8402530a0b3c6250b822d12045c00101163bf20a7c04d29de0f3420086250b82187498680a90b06140495c85052586120207bc04d039e00ec07b8c4a81c7478c625408b81c618942e08001192a324476b84010116365c024802d029e3b941f581930aba32b40f282d501021d643a68b0d1d8e4ce41d6838f06f60e2a0a7c0011dae497c9338ec68117000407192391d8e28147828eb51dae022ca24410586c2149c0a940e3820a053c071862500023b5c6cb8167260e3b920b3c0011d8e06c402483b1063e00820a7c00126c63862082c0012352386207accc3264a3a62071c0011c3103861b085271741029608b94550eba1d6c3d0877f012b0d848d2408b8a4e0d843ad877f062a054a032c133026a04148f481cb19cd00de96a82c4804300c497f8384800300840328565006e000401683b300862b1a000c0650002022c01084451b320194010921300ca00041d68021008603842b2838f07b200dc0458095014903860328001075a00842b285110aa6022c6048c0d13ea490a04ac37101c21d743aa875710821fcc6cf8d91012a1022070cd9103d6020c08a87d480030004010921300c900069d080a5006e038407180810002101c3f887db073610e40458c0d1812043c032803700420e540068111103e362c1f4849f0391038e045803703d63642070c0a5011600dc0b68d90814b01940458021161a3672032c06501ea0292032c1bb004200dc04580a501c6019489781910022038207ac3b3274101960718eeb00ca030401040e381c6029407a803681c700dc052802d0042059c07182370369038e01b8065029e002a060c55f035902960528037075e022c060800b1a1e093c07140c180ca053c01b406582de019406080210022068a032c03700ca05bc060808b004200443e58de682df03040b781a7075e1ff401b41a7836603020b7c037072a21f400640c1811600dc060816f0323364c1cc8ed282df0874060c16f018200dc53e80210ad23baa060c16f006e06e4060804b0382012401b8035075e01e4010816706e2101c40194d318de1fc43378691032214c43ed81a704ba0e6a0e0c08b1b3106e60108167006e21f40458115040636742b48d8a82df05bc01b91f7014b364c045c0af014a022a070d12501c23bb2045c1b9011600840dd814b224a321c009408b843a022a0dcc1b9075e3b4c045803703d6020c3ab87f303720ebc1ca826d001906e6045803702da3b4c0b7d3d5006d05b60f586328117008416381b91dd600840e7808a823b045c78440ff822e3c2a052c2c70041022e010803b006e057c0b64037806e07040454037814a04741bc85d304220834010816703760ebc0b7800b1d1e00dc28f80ff28d5047610881bb023a00842af81ad011509361f794c4814b02941bc85d302de06ec1088e20814b0844045814b037614b424c811d07fe0292108c08b0382084207fc7f30fe21fd43e887db0e9a03fa108c0210f9609340108211011500de0088036849f1f2c010424d8376002c70a421187de157c107924683ab100412641c58a2e28d20e0c2a1004106e691c80208367491401041998b8a06620c2c5c7030707fc8d0417b8aaa0e2a0b4c03d04d5031e1f591a6806f02bc6c3402786ae4a82012c55d07d60f1c1c78019245e10cc2e0829b067632b2010c395004a008411b80371ffa00d401381b502f5009e0108037075e00d403c8371041a21f4008817b009229dc0c1824f004e0e6c3ab87d10a3e50040dc923b0a8e05a4063874882f7008401b820d002221f47fe80af02f64f2c6c5818525fa37f20c2c14f1b3905ee0108037075e21f47fe80af0eae1fcc9af946b0a5237fc0088a311c12068408c8e02806f08340bd8021076600dc9d0912f0222103c7918e9a82f700dc1068ec302f606147648d8f022e3b4485186d50fe6462c89d874725ca0f3c20f85dd0a7245120bdc36d1b1d047e2c785f480eb428c83c40618a2e121c1a34037804201840bd8075006e01961ca81d4806f493c01b840100ca3c2201bc3b30066))))) (q (q (q (ReplayFast.packedGroup 6 0xdec6e1851f29522d446ff802b25a10dee1dd814b005a2d4428a851f04c633c41f492d1085e2a6414d8551083a4a221bcc5171d4d0dde1208371842a0d8a1b6d4bf281639421b1d3c90e9e21fa1aed4491d910346068802886b31edc3f484f1184e52fa0d0c02d27dd036630e81a121e1008e01180d886a7490c288434d882a2bf21a0c0011de90ca60058e68837f00e40df430583d241f213bc3fb02db46cc9ae416787764f22079c11b2912059c0798025023605b413b86f517d109de0b383288337170c2e2834082df1a6434a85ac82cf046c0b78025060a444c28e8be90dea046c2ae92510d9609dc0008a5f01664cd49489285075a107c0cd816720950d0e14d948707f6431a0d9c1b30aaa031a182c30502350cee233847127310c162e38cac84ef493c08d416fa91214ba0b6d405222632b208dc11b1dfe082c0b6816f041609dc08d852f0a520fcc1098edb06c22e842e385f906360c149c7928c8417046c77f8b490415047e018811e863b00d407842779692098c297833d02363bfc105c11b1c3a046c0b78ee9006a3ecc078416f82363ae2096c74522024f2a08dcb49023604b4297802506521bd4290833b17d1051601a93ee825b3ad408dc025029604b411b820b04ee0d8418e86f5028a14bc0b7811b280a0ab415c836b17590c76000820b004a0d0c0cd8ef907f60fcc2e38201063a17e21a3cc291aad0d0e096827706c2082c11b851d004a14bc5d08a9d108e5104584812b1d5509de28e800d04ee0caa19bd4050e161b0c162432b804a3af2105cb490415083e9bb814c841704b4012852f04164dbc0a287f30dea1d5c7768e2127023c2a105c51d001a09dc28e8e3f03122d745a9820f1ec5051628e8144825b2d24096411b87de05bc375812304260f7c08d82fb0be9066e1f78a46825b04b428e80250a5e082c19b819b06563b7a0cdc02503363dca19bc51d06860cac19b43438a3a003413b90de841714741058e551fe20fcc37a8be904262932105c51d04160d0c195c6f5028b2fa41958711249620dc385911306ba0d5c5ca86ab16be05145844343867a39b2105cf7f1c661bd41f9820b149a2fa20a2c12b028a44e40008aa10f7e118c237880d17ae213c5e74337a1be052c0578d9f041214740e185390bea1b9c3708337067b02b452f4337800231a473b80fd078215fc1a6433183ca4ea213bc409008b0fec02b86f50a3a01120cdc6f50a3a003402b83fb081201163f880450c161edc10a857110fe4e2c1d5412d96921474012852f066e1bd45f4832b0e22492c385911328ce0adc15a833106ae2e54329865117ce2dcc584827710fe0034228858706be04b40958bd717c251a4349819b0f450cde28e8025068600d419e9009066e3dca19ec0350a3a3af4a6b811702220cf21a1cf7f1fe240b405781171bce00b4a6b433da3863d3a022c3fb00ae147437a87f90fe2182c42587b70ae2480c1d583cf00890cee388946728990cae5f4883717410ca60128f0282e707d40b9431fa496519c9f6418383060c7c393871f17f10c7e0c18bad0e362ea20d3c3c1034e0842189c5230a3a40a2184c1a7287e0eaa14fcbc3178e1c545e24235880208d414f429985323bca0aacc2902a9070e1da81c2812f30d404b40d9802e03620a1c69b02850bf6250844e82ff17440bf42f387de4772164c69319350b0e1f48a9685433284194429b877a2cfa14cce17022a3a82149c5230a3a411a144c00d1f050a1e7f9851d1fed0a1634b86c30cba105c209847e81b3106406c42738a5e098c52040d981b21142131c26304ba03cc7d88f8a84072f941018be6847f2e845a9823f164909b601880351ae109ae8e987170e422cda131c17d0d163e4212ec5290d6e14747c9425785e6147c8eb424fa7d2049211dca6d14e21c54537421d97d22f9c38c8ba084234a5c97782c084071c545f4410b947e042c51e8a3a8377474c5958b2683730d5c0644025a4ce00920dacb3b241e2fac38c8ba2834f1a6c65b41a186ae0d4c30f418397d22f9438e8ba082fb0a5414440258b8205f4012862502dd05f62e98243004a084c0c1817c83231b9c32e418387e617041fe82c5094218949c9819082fb009410983f3169a1b84923854f0ab618942e982430b8210041899393262603ec255852f0b16163420b841308f1059e0d3933e823f0ed4a664025804a340c0dc402582ce0092045c35906550096681802501163b12030c5050755011621c84ee804b340c0458ef3023e060c0d0817d004a0ed403081b103ce4594022849480c3022c76a4025823e060c0d085d30486022c03081b50a4600920dac11f02fa00cc200808b0b8218940da81b12892079c3ae875b0f4242fc0dd83ad039240741238361001907269388485068d06ee89f9448836b18942e08fe71fee0fac0e48309036901860c1811f0342022c2e0862503760eb476a94490eb61d5c85f87f300c252ec80e41bb80664cec00641a18066189c0be81a104060ed40068525264a045c3ad8757225a42fc3f981f50375080e2e084010c4e08ac30f8261255e174c121808b0b06003429281170392405c384814903f2072e10493ea839349c46568485146506860198517066e0032012d01d0c4a009477a417d8116365208fd36103724d840458ec514ce4d8408f41699582028a0a7c3ad267d04c6886933e823f) (ReplayFast.packedGroup 6 0x147c5a7418d831a361a03ac1f300e900be0178ec280eb01d412c949f06b10966518803700ea1f3417e83e9045618a49ff826104b10dee0008c5707d20cbe9ff82598aa215841974075806e28c403a837b0002096480d800d008e406431581190739096612c837b07423dfc96e903325963c8c79d43a186f60e8400083d107f605ce315817287430dec96e83a11efa40c40bd90388743065409380471ef60f049e484391e463a6424989e31f010e76105901c86f740b47bc8047205618ac1bd800125ba405212cce671cda38cc0238e6b00220964732437b841640ba12cc62b299210da03ac03700ea0964a44800d00020b5e77c80471ded096692782d70002412c0238f8480eb00dc03a820994620fec614829b26ba0ef49e480d19532111c2b091b280eb28c403a8c2907f6015c1de93c9073a0dec068844d04120964905439da92241d47ca906f02f641da1bdc1d101a318ac1ce407586f60e84a4880d11fb24d043ab87f300e90e861bd804729220e84068c04300ae08840ca815f01a2509a1d9c75d0eae212c3f994bf07c2101a1d0cf5d26821d5c3f9826308110dee74480471c710bf60008ef280eb01d47cb42c387ee0ef41d183bd07d20fdc16182cf071a4eec00b82fd241109f60f69249140d09de34d83e2841315741dd8d53074632aa0cdc27720dd04a61e39209071503ee0898128806f00dc07d841082f7011485140fb81f600dc76940fb806e1f341fd8c29095a28c41de8c312792524412b80fb02f60fb4020908d273248ac2c5858908a60b542068337040505ee51880fb077a30c42b880b302f64d4a07dc3bd2792111c618857f07f630a499a9487009e02cc219927101f60dd20bdc2151dc252ec3fc884b07f23b720a7ce61008a3972027c3eb0b8a49ec0bd4037806e013c078c0011b29013e0f980f10f9a03c401b804f2922493c6cf8d5b1a4212b4033818d029e36720c6cd85008e35d2027c0370742367c690822103e2470c8fd815f0e6e063408780471aea013ca6b418d9c0236146df8dcf00660dec992417da49e36720a7c0792746001ca6b403783e603c40c6819b006e011c1dd93c9087230c4a488449024e32e420487f11d721edc2214131a256110a01bc4ad006e019c9278e1f225e1d543db924f07764f2421c9491032a049c2218f0e806f524425680370a4605f201bca3104120eec9e48447087252441fd8c29006e065409381310132053c1d941319d76045c99384410eaa3c3c3db813084130eec9e4844729220fec614900f1c3e00de1f58209006e0e2c20f927b081249c42fd87f3090a09f2224c57110fe0854a5f884b0ff252eca078f9e829f053c78744418fe61fc43ab87b7225e110c746403787d6159c01b439d877a521c2ae84550b6d04a665a812904fd0cce0b281dc8337066c0f981c8833700440cd81f3249e39d20cdc19b00fa0726023800c8337493c1d74037a50200da0c6c0f1031a0724224819b1d7a00b408b83332922000c83f437b8442053a0cdc19b03e611020cdcebd264e1d6c85f852507f630a4518949106f6066c83d437b873a4c9a0e4c18d00020dec88c419b8c560f1c0cd81c8831b03c43e680f106f628c4000818c889f1b54124418d845618a4130818d1c2d0dee006802d022e0ccc1bd414f8a2e1d543ab87b70fe6053c1b143b3805a0eca224c1f31c41111611081f1231d04c628b84870261110e28b94c08883493c749443b8f96391a1bac3fb00ae1134224816884ff16ec246840927461fcc3f8837506e6462c8b484c321c61b5c36887c4849750b412540f183e603c20e6c1cd0cb90186115887f00ae1004314858100c2186a084c22106c503c670a84ad04fe04246c9802d01e23bba13fce15095a042413f4437823639ba13fcdb704fe44ba1cdcd1d094a01b2149c29307360004291851720a50e6e000839a884f0f741504115891a04548609368852700048268fc505262d72212d2e71c39107629c838688371b842fc4419a29e1e2220ac0012095104e01987008823000476a440d84363b821fcd4bf1dbd000e08b851f2952535c12485d900050f9e0008e5687c71a641d443e1875a15c461843db936e4e8a1eacf351b56406a1e8cc291a690ede28f8eb08437002c10d8eee847b08f45d043b39d764c9470f43af80023bda1ccd40b1f7d0e060df936320350d761fc915686b3000477142d78002412213bc5170a3e3e5210dcf1704ee4b3416b82771e0a3c4c0008ef3256e107c035c06b0fed000e001800704350b5e13b804125a20e5413b8f0506fe0ef40be852f211a4e6461893c91772163c2c58457164a2f9455082d70d4a017c3f342779e0a0d7413b828d8002385a13bc277007a4b44146835d1d150a3678984871e0a145c1c08277077e01441ae814b012630c421c8571281e1fe43f887a10f6e0d641b1839903d20a3472843998126113410a8c29048206ac97092aa86bb3c14789800107320d74006851f07372d74762435d84ee00f49688f131e0a0e641cd83af0eae0d721d7c7f326de3e621cdc1eb0a2e52a45ae8eac87333c1400081eb04ee0e0400694a922663bca1c0c7ef04ed0df628b8e8a86f7000477d42779e0a3c4c1bd80010166052c7208c6d1cf2147c1dd8a5f0a5e4b442178a99083a0a6c2b0827686f73c14000837b001a37cc0e0802d16a10dee7898f0503d6)) (q (ReplayFast.packedGroup 6 0x1bac1f981ad169214e42c494cd075a0e9c1d483dd24fd036e0188d9925ba00c403a8d2108121fc43db87f30ede462c1b788471b1a301c6cd8c0b1b16314403d811314ea1b64279842308421bfc12485bd067e055a05cc1f3029101d601880750172301406d40b980ea057437580b9075a4e1c01a803102b606540d194d70222362a0d1c51f1ba5065610780311b7a14746e14075832a00c403a8d7502ba08dc6c0942d0fe21edc29280b31b06121c41f4195806201d41ca8195006201d40e68d8080eb0574018803500ea070c1bc820f29ae2d7442481cb0f9101d60ae81a3006a00c42038cfb0fe6079c0c48757109201d46e541c39bf221246de411f9852036e1fd82a0817300d42038b3d19f501d62e393e90386362a018c03101b602e4018811f0a72084c1f980011de6211c0068001040a3a84089807483ab00040128ef8806302e4018828c817302e4119811e831b0fec61483ef0b8e08042fd8c8f05e502e601281d51e1607540c685d3048600940b48539150a02e20c6c18d03ab047c29c85d3048605a41da840700624b7470e80451c4506463008244831b00c40128e2082d3171c0ff83fb18520fcc18c83110bf6323c51686bd082e0642018c031076a05a444281ac82d305a402a807d000200c41da840719f61fcc0f38757225e0a642b4840f1eb105a60b48031076a101c67d87f303ca1bac138416980fa015411b92dd01660ed41e0827282bb052402a803714624b740ae8d6b031a360c6ba851f02d1063601a8d6b031a075428f94d702223c8c6c541d59c02011ca4f8e02831b30a46df8d0f075a4f24618844d088e16142bf92551b824e7c0628db282bb4b740a48055006e05740ea8d811a4205a60c6849702d1075602b803700aa052496e815d03aa07bc6fd804725be0ce20f7d4cf006d075603c836f1b7636fc6de8d211a1e121c1d693a3186216046e0415d82ba360c0128d871aea05ec6c4415d86fe05741bf94cf0c56082c6e141cd84da35c499d8d8c839715a46e541c98a3a382a0e1ccc31b31068e02b8ade832b0eb49c38d7c82d3361420287f30fa242f43e588f082bb18ac1058dfe80c3045c030414980aa364206dc3b50062200c20f811f0a72081a030c31d1dc1015602a80370016015403080251db63b7c13e841080c3015496e841080ab07cc02a803700620ed45188061060e052400080db03824efc3f9815d00020dfc73c862b041505763ab87d126ce0e0c1c2810f083e14e478d4149801a036e1fd8c2902e5018602a803700c2057400080db0292413c73a92cb1e463d0a0a4c0010ec2011c7398e770292070a06dc03700aa01840ae80db02d23c3c96587cf032a05ec7918f50832b3c8c7a941699d1a1f3c749817b1d29036e023876100ae0ed40b4946b0a3e1fc43db8195045618a41ae858110fe10e406d861a832b011c3b08e2082d34b7c747415d801a05741da949f1f423e6c20380451f4505763b083b51c76527c71f8407023b01147204061806e018408e815d075e00043b080470f9639da0aeca31023a0154614822103de057c90c94270ed60f642e7852d0f2a2d2c18792c8823b000401b92dd1dee0ed43b081cc80c3003402b80608213171c162405583e6015206ac05710d60dd40b483a50756069406a407586de4efc3f9918b091a4c240d74061a5b6003202ac037076a01d40848061293e0152030c0250ec204743b080250002018482441498a8a10ea084c00100ea1f3c70b407580ea00dc51881090292057431583b500020dfc994800d06ca072c1058ebe82bb05241da93291d7505260e481950c5600041bf8149041641320a4c3ff0c56000432c83b50442404c0fa8af5003e05940548587026e04ec95c815d02921aa4327912c832b075431583fb000219640ca863f03ea2bd41a783c104221aa49e482ab03a216dc22381a3027907560008659039718ac110819503ea2bd409d92b90292072a0e4c00120924b7408ecf9503364efc3f98757023a4d9a084c075006e07240ea80011c2e18ac1bf83c125ba403c10593bf0fe21edc0848e9083ab00041da8e751c7a14948a487f10f6e015c96d83c102123a320e4ce870c560004738805706fe4b6c1058e8a80eb00dc03a87610002072473b407580ea00dc91687611a023a2402b83b506de4b6c1e08e8f0a2e4cfc3f993850a5e261203ac0370ec20ed403a81cd8002311c7234075806e1d8401883b500ea3a24728854522860a7203acc47008e38ba01bc075006e364204bc097219505f60bd8ee0818b057c4fa81f7039a50f201bc0751da60314966807502fa00dc00087cd1fe905f606292cd018a01d401b900900023fd41f68a31077a4cd4846939918624f242a8858902863db40be900502f610320bec0011fea0fec16740c580ea05f410480c524221f341f48a310002347c0ea8402818b082401280750f9a09640008ff91f524d043ab87f3018a10241438ee0818b0824062817c84b31f341f3420980ea10440be94b502fa01d410482c300020962161cc29041228c416183432016404413ecee100ef011403b42098002082472b8ffb04fa3ea2068c0d126b90bf61de83fb07d20e3c1c68561085a05b61de83a3053605b212cd4891ff105f603a80371db101d60be80751b2505f603a80f103e601d40be8a3100ea00dc6cc8d71058652d46cd8d8f1b1a) (ReplayFast.packedGroup 6 0xe441c58299002e0f5c9b24031806201a4000802f1c2d00c6017806300620ef40218c1f186215fc6148148806300bc03183bd18620fec03a8069005600dc11b80090ba600c4035803f0a3a1034518858927762b5421a816c80d700bc03183bd186215c4034802b006e002411b84090ff21e84425815706d900fe1de93c918520fec62e80d0806300bc0348031007e14741be403f806200bc03a8069201e3a12018c02f00c60ef4618857100d200ac01b8009046e10243fc87f10f42212c3db8031007e055ca5f403f9ca23a240f481b106ed00c63f9913b005e01a403a802b006e00247478e4d1d0a16ec0f492271d2100be0358031005e00fc60f83c12792113422380fd0afe1614035807a81730dc4a5f407b805600041e880c4805f03f4a4f83c100d601d401793c9087215c4015807b076e00ac20487f30ff21fc489d87870f42036c3db821510fe049c27a84f10d1e0f3c248848f017203ee7bf80771f0102e6256802b006e002405c81e9036205dc2f085df048e19a429e816a817300ac05c8fbe80f700ac7bd8fbb020200ac01b81b1001207a43fc87a1048e0d8481a402f878203f42b8949f00d601d40158037001201ec07d8f571ef207a40d8800f049600bc3f882150f6e0d8a07dd3c9087200ac28f936f0ff21fc43db884d01b608541b188471e6d036e42587a1005600dc00494bf073101ee0158037001240a48198d3d1a7e3dec7dd800f03d206c4423802f1e72085c03d811304fd01ae03a8001259a0f1c8bc9399083e035403582890296036c779800926de1fcc8c5800115ee3bea06dc401078e4e64215908d0ac20fb46a891ab04c901ae9cc841f211a14e4000828900d6081428f904680d7036c0358001005600dc004904b060a3f1206dc001005600dc0049051060a3f1a06ac3c7211a15842a89399259a0fb40208009005600dc11b85d300ae0fec61480fd183e4f2426e922b0b12115c22982d525ae1034142825d040501d696e80690002385c1ff802b000201d424c83f10296035469a91b5059e1e548c940d5a59a01d603a802b0002035480a901b001216ec01580011a6634bc1448205108e3cd403d80fa81ab0ffc02083ed078e45e4846853900ea00ac01b80010012052c167922b1aae353467f8205060901d603a849907fa03548dc806281ab061c03ac075000201a470b4075805600dc00080090512052c0609015040a47847da807503d206c413c82468183348c951408183ca07a48bf8e4680d300b403e8069018200ac01b800903d602043ab87f3000210240e08288818301f40318069078e03548f7802b006e00240f5802d01021d5c3f980010182102206ac07d005600dc00481eb005a02043ae87a100d2000406a828901b63f2ca1d836120b1036e03e802b006e0024031806900020a241e381eb005a02043ae87a11082460406d90551df5036e8268fc506c250ea06ac069001200ac01b90cd0eae1fcc3ae884103d6018c00085bb240e10241d68df701830814779406980c600ac01b82370f9a0fec03480c1008606a41ec80b327d20352060c0c100d2018c3e68009005600dc016823702ba3f745ad8fe480d35244031c02b00023b8c031802b00d2527c7364069801200ac01b81eb005a018c96e8069240d018e004802b006e174c11b8063018300240158037046e43340ab83b280eb00041b0901c80d30eb492a903316b640ea031d2dd0652015603b8e6e801300241d7806300aa00240ec803080c70154a44802b006e015400080091cca018c0608fb480c700045ae8307202e147480e405580560154004930706b1015602a8b0d0012018c015803700020a4c70b406380aa1574015803707d60004004823707fe49e425283c705320e3c00a800d0166049405184f913e608145054055801200c601583588013090c0048d9d00aa00ac6c9402fa0e61022004c0090062090c0158037005e0fec6148243046e3bac1de83ed0082423461893c9071a15442b085890b16050ca4892d708a6115c16a821b050a098c101402f9dd6010417e40098062090c61483fb063201d40188c29012e090c004400f8a2e14947bd400987f60c6496e8009075a30c49e4841707f60c641f982010b8e211c0b484ab0b12106a004d2dd266a00940158009205240b45e6840b008a40ba004c20107e60fec18c933525ba00ac06d8485080e1fcc3fa874d108e05a4017806904c6018c004800f144a2b3206dc025005600dc0d88fbb1f7e3d5c05cc17b1f8100c60158031004a1f34775403181b60ef4121803118520fec9e4817f25ba02e40688e8681733a3405c8e9282ff0ef4618857f27920fec614824325ba0524068802b006e05fc83a907b05ba3f820bfc17f1fb63f5ca0780451fc505fe0158037046e05766128157842a4ba20a4c9f50aca0d4a06dc243006200ac7754031806201561de82b30aba521c00a8019191e09dc0bf9242806300ac96e8c2907f60a8402a8e671cd239b428b80310811015661483fb05424b740158037005a01543f9875700fe036c016917503ce3ee4992818881b715a447740d18536034205cd40f008a3a5202ac40900560c4c817802b0a2e40d2018c0451cdd00ae0158abb017200ac55d8001006205746ca403180562aec02a402b806200046ca802b004a00c46cf4075a2c20632015c07501b6447c01580150246))) (q (q (ReplayFast.packedGroup 6 0x48e402a8033214e018c1fd817b059a127c79e4063800e02bc028800316ba3f9a02ac00100063ed41fd8062806f000c028802b0002001c057805525ce3fb4034803716b901a60048003000e0c1c91c8fba80ab002400180548057001c0288009000600ac18392391ef63d5c0de8b5c80a3001c0048a67051a0144034817b1c4501a6003842505190146003828d00a24b9c71c8e3b023a503a028c007079a0a34028827700cb0fec02d4063800600041e8805b8542002202ac307202d011600480250a4a147c838403f81fe535a01cc15b1e3d00de00180070a3e14a480e92e7206900260038c1300063bac0038c130012000c0038031007200fc01792e71dd2147c01b403f8072001c001802f25ce00fc3ab87f326de040201fc0090062000ca248ec28073000c003800d25ce3dec07d8c2b0006001c018800d25ce3dec1e18009009a0fec1d3857119b2337400081eb00ba3d5c019944919de1d7442592df07723dfc3f185bb2132138430285430a7a0dcc37d8742806f000c00083d1029610243f987572706000c00380131d3d00c60018007015e3b4a015c003000e02bc7b34009800e00c40a580090056001c609802e805700e41e2805104ee073c431884701a6016c54d8c4b07be0bd48e440098056001c01880091826001c01b8001000601141c08001007e4dbc3f881e9000e000c2ff80ab037e07f4423889107a900de02a8006801300240038c13006d01560df800c808b000c00381bf1f6900fe0018007037e405a01bc0031da500c60038c130056000c0038e69000239949b080551cd900be00183588057002400580070296000c97380011cca34d47974009815e001a001c0310012000c012802f0056000401b820516ba30ac7e4400980060094004802f000e00ac01b913303362d746158fd6805f001c0178001006e000c01293611ff100ae0048037000e000c0128063009a00fc1df909526fa10e47468315008900260158001000600dc003814b004a355402694ef01ee001c0018025005e01940008037009a3fe4004800d07fa21bc052905680cb00040018037000e0094973804d027239d2004c00725ce0022031c001006e000c012800700c644cc9be8e8680c739d413d9048808b04c4a0740378062001c0a58003007e00040068037295605c47794037805e00fc000800d000600dc39a94a8806f00bc0008037000d00fe003800326c60a32004c00100123bca01bd1331fe900be0018cc902c6007c0178007146200f41e581d30c5234b46254031800e4d84001402f83e20bd41114009a266001a001c0072266000c0178415000600bc0188001000e00dc0048a671ce100de6a683eb000e0034854851f208e0ffc01b4009800e02bc7fa8b5d001100c6000802f000600fc003800d1a9a42a41e580310a3e2af4823403f8006001c057802f1fea4124738800d000e00f450581eb000e2d7483e86211f8900de0cc81b2806302ac1f6804d007a0f2c8d3807100de4e64234859f14bd00be0008003000e00bc9288007015e0034a54841103d63bda017c003000e385c055814080134dac7e24003800e4944017800724a20024015800300621034787817b1e29002600392510012000c7844009800e4944004802f80063aea004c00724a2001c3f78009000621240198ecc8013001c004800324a2387a004c3bf016242346529398800700242e98007077e014413b80af26fa30c42b8802b0062095c204840d029e00bc806900900063dca017c007015e095c20487f30eae4d0403c85d3081a14bc3fc884b2276052c2dd80450c0e0f6c7b790051f5e0854246945518be21fc79881e50a720192004c02b0ba608dc018840d0a5e0974003937d005e07ac5ae8b53001201dc1458f06801307dc004402f8056174c11b8031081a001c9be802f1d1238e40bd8e848063001c1df8c31012601442ca8036805f001c1df8c310ae2024c21c937d0296014413b900f08121fe43f8884b0f6e00fc0f48031005e16ec303821510fe0d8c0938e4d196a004c714402f9d1e3944426802e807f001c9be900f046e0efc61880930ba6014401f828b20fa103429c8595297100fe11b8007077e4df480784090fe21edc3fc87a11862024c2e980511c7e3a3c1b18215038a090420681ab006f1624a5c4031877e014413b8e2f10c6004c069402f802638aa015d2e7000d00267288fd929523d8a003c02b000e00bc6c94007807e527c000802f1b2a001c28a802f1852002408780312322302414d4031a922001c0178f10801352440048063000e00ac01b803103d600bc9f9853915323c42031c02f000237c400394910392380a003c02b006e00c400481eb005e2d7420480070fe61fe41e7875722761e8442585df0bc2020c29c8669096a367c0318215005600dc018800100fa00bc11b80b326a637242018dea80c700ac01b8001001207ac1208833297d001e0158037001200c45a8800700f200bc9d18d9e806300c401fc02f01e100c61dd87cd186230a41fd802f001200ac01b82370ba6524406a8d871806360c03b840d0b1200c46c083e905362b549dd82c5086a46ca018cc310ae20024a0785170ff21fc442587b7017100be018802f00c601a400087cd18aa0dec004802b006e00040348075005e00c403187cd1cf239cc0408e71281e1fcc43a8877089e107c29c810f078e) (ReplayFast.packedGroup 6 0x37e015802f94ce304a015c00d0201009e0bb851b02f900369bd9229040e037c854803d015e49441e5838d07220f4c1ec8539004e00ac0178187001a045c0f580830eba21040b28102804f034c29c9251215200f4057804d0066063c0b48eaf02da4c940f6875d108205ac118929b004e09d20b5c0af24a205b4962816a831f51240f3875d1082059429c8171258a03c20b2c04d0462351c691929b06ae09d2081c187258a002207ac1c901a5037e899804d228a0f2407486370b4632341e480e9089611fa05bc0b901a600c60888070800b03d4002803300d24ac40184097815e12b4048c0210202035401080910172493c05887d70082034c00781e7016606c40ff81a481232c3408040218042040c139800b01aa02e404880c5012e003a048c04501a60ec4012836f00f2012c08b932710aa44b43aa87590842108c3ed874d0432037c07d80f1016e4fe49b68785291a15cc24582c8804302e4081827301aa00843a480b1215a0112010c10304e603540b280b100160084059809103621f6c012836f108e0114078807107624fe40c890ac81230d840684021801607fc0d880d30b8e0fcc0c78091008a07841d880490042071a0c8c74b0ea206bc3d0819082cb040c06a816524be01120d2caf51412075c16d82e105d2284450a82111445059613980b0820709cc081807d0166035405c93270eaa1edc96e80f7090e146c41f410387f609cc00580250b8e28c4069831904024b7413d887f156e077c0b281030d8e069213dc27301a64b74423822f0016080457a83fb017201c407b812b004a03c45188059027a034418f852f142506961fd80570956192420b8309034a4f22139c1f301a6088406a827300ae02e499387550f6e4b6c07b83c10a360d8a139c27304f305c4022802504ef0044078427383e6035405c80d3008e343c07883b10f9e01120a1c143008e024a138c42108461d0a136c01f2615044e08980da84cf2aac38a8aa882eb007c0ba426587ca170c2e285e70f6909862e381ee84bb1bd41d88a4884b3128c36082c480b30aac15b8059034d008629c802084af46cc199865c84970ec4022424983a60182121c6b108d20932120c3c707be0f64915838d0d8215d210dc42b227905fe0e0801102fd06ce0cd81ad008e06ca0c0c18103510146049801100a1085e1858dcd024908461b08b0a83e307c4111420f93ee0c8c537420d8e0a082e51883c70c524e9c90485d714a507660ec819484131b0c9154207a266036a089c11300e105369c0814c840b0a8c17741f98c92325a0f7c49f058907a615182c483b3044c8dd88150209075608981170331036613080d883a700cc67e417398ce05ca009c281002503ce26f80f2839f0ffc0fc41cd85aa1bb20c9d1130e161b0c2694109894a0422000c0010325072e00087388393000450241c5800227aa0e1c0011acd07060009068837f000466341bd800235820d9c0011d0106b60008e7e835300047c741a38002358a0cdc0011c6d06660008e26832b0004741418d800235a20c3c0011f9d05fe000904082fb0004831417b800241aa0bbc0011f1905c60008f0082db00047ff416b800240020b4c0011a49058e0008e7a82bb000482e4157800235720a8c00120c1053e000905a8297000473e41498002419a0a1c0011f1504e6000902282630004810411f8002409a08ec0011eed04060008ee481ff000469c40fb8002324a07bc0011dfd03c60008f0281b7000477e40d58002365a069c0011c3103460008f04818b000464a40b980023ad2058c0011dad029600090248127000483240818002417a03dc00120d901de0008f9080eb00047c4407180023a8a037c0011e9101ae0008f4a80d30004790406580023d1a031c0011e8901860008f4c80b7000479f40558002410a028c001207d01160008ef0807f000481e40398002352201bc001208900d60008fb6806300047e6402f80023eaa015c0011eb5003e0008ec6801b0004724400980023f42003c0011cb1000e62c8001801e00bc00194cf005600340048025000e0134007802f0002412c96d8003006a011401f402f801a0cac004400f801a00240128007001e06fc710402b8012003c006802500020d1c032400f801a07540044003801a002401280031dd9003602880310056003c006936f0fe61d5c01793810a3e2d74003800924723b22017c051001e00c4006851f0071003e00684df00a200c4015800f04c6083a007c0510062001c00684df005600240018f79001e00da006c0510062001c0158009005e00d4006884900aa4b9c91c8fd5052a2d7202ac051005e00d4018800d10920004003802b001248e47e28a0b16b9003601780510062001c015800d041e4b9c131402f80a200c40158007000600bc9739029001e00e65ae80388063001c0578055006205f402d4031800e02bc02a8051006200ac02d92e700c2401202ac007015e3aba01cc0070012000c91c8ec2806f2d74133402b800e013402880090ba6090c0158035006e015428f83cd007209dc1fd8c31279215fc22382fb05e24dbc372843129ae1fcc0878757066236ba01cc051006e00ac01a8055214e147c0008009000e016c5ae92390071016e0008151000d0156004811f001200942e9824302320d0201bc00d07f608341b2805a805700ac01b851f000601440008009000e)) (q (ReplayFast.packedGroup 6 0x8840294081808e05ea029c263015e035402986290c560434067807b010206a40e084870daa03749a980ad034206ca06ec1a903e6045a067c0530c5218ac08680dd019e03b2086c05128460422067c011021a1bd4067410d82ba00fca118074819f033c22b843904c602bc06a848709de20743ab918b021a4d4c05681b3005a072403f410d8a5e06040bf82d708a2465405681f9149503b6008862b0c5228b40c081f305ad014e29780af005e0374076846f08c6043423b93c900a6060402880e1012603cc008811781de06ca076c2630a5e2d7c0c19345056e0a9c07640dd9e26037408ad2fd00f5037603b815101ba004401b935310fe0f0405681272792065421c81c9027d024e0c0803701e60b5a029d39900a501569e482630a5e02040d481c10346070c049807b0daa2ddc5d28bd9177601541af8335072e10f43cd8be3032e1664594410d815e0bac0178a31080203d40764109828605f2081c17f008e03e402a40fb8cba46ac2be920081f302bc14b80d481eb0aac15b813302c1009e05780d502ba05fc0bb817d004e0f04993882306c503be05780d5264e1d5403c8055291a16e48a840eb826635fa072d1e902c1038e04b80e18102004401f407580ea011c040402f805e00440c5818c81bf00bc008818c80a7014c0568a3126a609bc843813501be029a051d28508d64232029c0ad00a604cc051916710d6037e1e9800c819b05bc30440a380a604cc05140c787ea023a061c0b902e2011c07840b5880202d2052c1eb140d027e09b82d0812b19f41c9409185aa42ea045c48507ca07740ef801f05da03e4054406d895a03d2030ca5f0e2e29c2015c259005500ee02b886b27921ad406b84fc80571c3409d802a806b49cc2774021a60e008410993b1148a006401a83df013a077201ac0e5004100ae1aa80a68053099c556400f96662cbc38a8b30801b00340c08011001e00fa010c3f301b6003c05c400d80560202003c67f0399001636a852701c22bb418d8be68003035400080ab14ce304c0a0810080030354002800107fe129409b9171009a051c14182f7045e08b46bf810d002e038a000c0d301aa001400380db0052003420f8001264a1d6c85f8c1501ed001e899803a800b001406d80b701a603548998034800b034c0ea802901aa003420f80070396001401084c0800b204c40c876d0ebe0012010c4ad04c5001e03681d500520354006841f07fe001c08093670eb642fc01080c318a100869b3875b0efe1d743d080d5009a01a40f380610a4e0252003c0d507fe07540148007001a42a4215800100fe1d5404581bf00d601a4010824900dd022e06a800d085642a497383ff00f2001c24680c501e201149bc802102e101b608180d48097107c018d29d182900a601480d518260b1c080402981aa4dac01480d526d60404069800d083e012c018806d10aa0e1c1d68539059501b606a804b00620034218842926d60404140841f083a2d9a025c04d04861e32003c0d5004a304c080804b038a01b48998163035a0f24003808b0332351c09381d8811703540128c130202012c0e2806d0792001c899816301ea351c006841f024e04dc0a5924110321e04082819480db0f2469180cc800f00940e280af02d20334003404b81aa02bc05880d5004a304c080913301b605c482a80d0807704040ad8c128073454c24f82f722c646cc4a2809f03dd00d6006841f0202304c119838680670e1c080402f985200e2014c15f007601340068101005207ec60940219036031a007c101001e12b40178020801f00ac0078101006a12b407a80d326ce1d6c85f8033095a03dc920841f001a024201ac00b008e05c2015c4ad00560402019c3ff0211003e080800f095a00ae078802518260082007c071005603540808c1314ce17fc007841f01a6030c08a402b82020174256802080530d3401440138b9a3da2006c00d001e00946098100801f00ac081800d0116003c08080b918260484038830701ee04b4068400f8056037c09281030056043c06f800d0116003c07f8013006a029406d804b05ee104c3ad90bf0eba1e2c0f3803301fe0474653804d0b8e07fc57a839b051e078409892c302b2006421f86cb00da14e415d817880db171c17b81ff03c200640268c9f0bea01b4a25401380260492007c00f01d603a401580df024a304c6508185018a4742007c08b01be00ac092800f1826036c05c85c703fe0bdc07781e1079a32f2077cc130b8e07fc036839b090a327c36582630289003e60981ff0056022c0818c1301be03bc0f3800f0b8e093a077c08b0a7200ac087912d075a304c06f804d024a28c406282f70b8e093c57a828f03c2003c961815900321062045c0df01a500ae06f80d3001a00ac080404b8272074c08f402b8096072401581031826171c0ff8071030a4fa4693809913ce079c007404b982600ac375824d159606fc150402b8206037c07780b70056304c025808b01b61bac56580e5818a0a82045c0b9029a1d543ad876d0efe42fc07b81ff0db204ac28d843f05da022c0a9404b8056304c081811701b602e402580f08187149c068404b98261234025836f01be03bc05b8079029a1d743aa875b0f421dfc85f80fb0f0a16fc2de80d100ba149c1b084eb020a3144061812704e235643b2821501ca0b4c122411789325362081c0af0161) (q (ReplayFast.packedGroup 6 0xdca448101060e0094016803301e203dc068825d008900ce0118307004a008401b80e7276a519c0ba80a0805b008c23280350042034ca448101060e0fbc07b80d1025a53140384023818a109c03f8b49146201bc1f7807b085e107c01080d3004607943758d6d09b214e40878032804701ec2178101169200840698a3100de0fbc16283fb00f6107c01184d9021e02143ac87d3005a489402240239692008c18380250dbe17b4889807d1436287451384e301ed01f65a48a3100de0fbc162807b086210a404e825680f70fbc03d402387de008c03dc6eb09a5008e1f78b49146201bc16283fb060e008c010841f085e10a422880d700fa01ec03fc001017101f608790d3016d01ee01080d30202092c42a40798a1a009a028c50d00a1017658d8725166100de02e8036803b017400e405380a6035203bc3c901a901d607480d4807b00f406a407381560352026c04d01a900c634b80308073048401c406f87b20992035c3ff064900ae015833680770fec01d4069895a0722027c04f006901961ff851280c71004173405b894a027a02cc3ff04b1015e1ff82ce80ab04dc74c4053809a01ca028c2e1004d013e0c4819a8097002c080400980124452024c0091539011e004860c807f0024698400b8012002a01bc009016500d600480b0805f0024316402780120daa00ec00903ad005600482a91049004e0da80130e421c6c3938bb28027004c38f872517f9004e5d78717176100465b08b630e422d62004c0b900120074017806b0f9600bc004801d00d600940378027293e016c07c8101078e005403280af01aa0124314806926821d543ed822b080206fc518802d0b9a430c10f857100260e7c00f80190872423c00880d9019600c41f4806300964aa2018c209011d00be0178025003a03c2017c027022202bc06a802d00fe1d543b68031005e1b6417681f0805f005407b401d8bfe00bc00e8035077600240b38375088e52441fd80df14620fac02792710aba2a640f485f304be327a01ac5ff0063009c03e80c2803b009c03e80471462002400e8101006205f403793cb0eaa1edc01a817a80630404518801d005e0fec0138009006e1d54018876d00ca044411081f5012e022c166814e806f009c00493cb00e100c62ff80df005e0fec0048031012e05cc0314031804e1d543b68111006100d637a852109e500c693686d8805f009c03e804704f1007696e801504ee040400a8181004e01f40818119012e00fa00ac629005e28c411580150b9a08d49008583039d00560178a3105560a9c35481d1003a00541e385b514a615f40184015803a107c0e8822b06d209a40f280270202517c00a401d805e28c40128027003a040400a83ad1a1e05c200ac1d104560da413481e5004e04049d4875b217e1d643e986a9054e0aac96e8a31005e009405780d5005a00242da8a530afa14e41c282bf1a2a0ec402d8289237600fc29680150019007635482a705560ffc1e38a530ac2007491085cb24ea46aa00ec3c70d520a9c155822b00121c141059295003a02fc280908e8063490c1c4832c804f07cc069401185564aca004d2fd01e20024008804480134bf406f800914620fec25380fd0782161401b805904424d4c0568031004e18ac17d80cc806328c407e858500ae0fec01b81a70d524b7497e871100b20f042bf8009094e037c01a80cd06d200c201ac22126a602b497e862b018500c68688183099a0242013c077010201ea00ac67d0ade163c679400d96be00343928721175100365d5872717ed00260068137094a002401290c5018e04dc115908f002a28c425283ff22e203d4314821b0482187c11a820c8013003496e80e1004e07cc96e817f030202bc06a806d0366011c081932700f604043ad86d50a4e0f1c85f84c5083e27f400481ed1a9e14e41108391002a051a013c00d25ba038a006c52f03e600c4006862b00a203cc04b8150801b00c406f81f3001a28c403a81b306ce0da4013803500a601542c280fc80ab06cc0848181008e03ba029c0e5058247a41ee80bb020e03aa01ac2530889009e518817f004e0fec02b8225034d00c60068629100243dc0db825b044500360f9800d0c5218ac131852f0366042403c8075090e00c403b8181035205dc1e093c905221bd42dd8439276626fc01a4031801a18a43158075021206cc029852f015e035402a803101fa0f0420f941280eb01d40ae405582120b5c070801101b90036131852f001a0cf497e8051829228c4028810901fa0f049e4844d023616142ae80370199003601780530a5e28c405780d5001a527c07e83c1279211342c280370e220b043548483083e07cc0c1819502a201dc018c02d006100de51882a704520552006c00d006e004408a400d805e014c131852f146203cc006818316be444c0fc93450d7203ec15b867f24f9003629780f3005e28c4353800d21ee0154385870f01f604d432b886c80ab233c87b86a9005e098c297865309521b04075822708a2033c070817f00aa1b540568a6280ab05fc0c082370126011c02a40cf8d8228c420092010e0e160c0724093878e165c08092010302040c0d9400d8d4e14bc079826301262ee41e38a5f015a0fd410e81cd08020032049c52f04c6014c55080f3015e035402f8b2514be166405682510c36024c0d9818102fe01d400880ee80a7) (ReplayFast.packedGroup 6 0x68800503ee000c02e800500020024340800680130014004805d0096010c9e940098006017400280010cfa001e4fa86ec800b001403f80070006000401281f9080200f4025884707da0812002c07f000600140008007006a017401782630a5e00f402581fd228e0c6c11f400780060ffc000800b006e008402583ed008207340038094800b0004002911321b645ac15a82a7003a0132002c003000a002c0078009055a0a9417480370042012c01783ed0082060c91580570a5d0026007801d033a067c00182b1057a00040058037004207f40fc804b22da076c17c920900820d6a002c2e1002a00740074001800a01bc00a800105c20124518800f00660072002c05d006a00141b080b8800b00040d5800502e2002400d4005800200142d4859f01a642340254009806a07ac123879f0eae01a40414005975605c400186d501b50006005800900020014008800b0026003451880370042012c017804107da00c2009c001000a00440018697001600dc010852f00960ffc02083ed00b200ac157922a8023000c005801321a228c401b80210a5e012c060802e800b000c002800f146201bc000800b007600dc010804b228e01041f6830310b200bc008852f04c620dc101401180ae48aa007c009001500160058005001301cc01e4005800628c4037800b000a002401b8021003214ba004c001000a0044007800500220004005800900be009c14f40098022002417180288023000c12a400580120b8c16c80010016001400b805f0022007c0118027806e00840304023978a1c845e1401f800628c4037800b006e0084131801980964a8c0174011801602640088b77006e07f401a823916ad004600482d9001602640088b8d16ea04bc01d8b548023002416c800b01321c5400c8b79171e04bc01d80108033002416c83490016026c04c808d00322e2c5b9812f00762d4a00cc00b064200dc01083ed0095005e0058099002e2a945438a8f154604bc38a8a7f154e022455040178016026400b8aaf15161c6c5558ab301122a0c11c8034802f002c38b872115522a245588a91011204bc54040058692000400b808d00120b8c005809b009228c403780050042211c025813d198a0fb496b4005806e002a000c0190072017400580190136012c000803d07da00b4022801e8003012c005800100fe00dc1f68041007e0012000c019026e000200cc0030032008c87b80350a5e098c023805d10b2519c0178b73047a009a01ec0510015008e005805500320ffc34a804b007a010405183ed0cee00fc1a880230002016c15784a500d500fe8768030807b012c1ff8695001600dc026803d00ee45ac16f805300ea0bac87f401980320174025804f00020014118803e800b028c2c580628003000c0258695001600bc05c8001022600dc02083ed00ae001400181572455001601a81710676001202ec00b00ab0084028c03700fd013e252879108b6019200cc019008b20042c88062803301fc00c801f800601fc00580370a5e008401780448033007c1ef801900760a3a00fc019045e0d14054801f03b600ee00581fd006d00e617280088067057c0fb943c805b00b419b402b8046173417f402780ba2c92011c0c900b21c3200cc2e5004d005e13581ba8017000c00d8017004a008400580350032013c293836100da008c29789f3146e0c6c41b87bd05ca01e452f859b19c9008e00183ff069604944f6807900a20b6417289e513d2441c4fc4019802e0084005800300320d2c0338fd28033000c29782631439005e001802302ba00d400b816303d6002c5108019005d008e0b88017006a034c82a80b88033472c00f914c802f002c864804a8017005c0058021219e012a005c023002e27dc0f2807f0046002c042875b0efe1d543b681ff003600d40178401229a08c400c801f014e0bb409391ff020a0154180830d016a43dc2c8810a801707fc0058023002e00ac00c830d13f500ae01789f68047034c0018067003607fc03f81e522ea05c43ae86d51082357c07882f70031005e0ff801706160066136914c802f012c087802f062e006400b401b8006036a00cc141003600644fb401b800614ba00cc003042d005e51c820f0e4a297a005c00302c61b540d640038046000c1f4804a8007008c02592cd0016008c025842f006600bc03f803713ee02dc24f84db006a20b43748017017a0e4c01c8539037a063405280028017006c011800b009610bc01980d1005e01fc2678123006e29c4537823b0e321a542388a39071a0c5c17280491462006418191d103b5006e011804b085e00ac019807f280a0cdc92593b32226519c56581df03c6007c0508087006d002e01580330046002c0c9842f0095002e00d803b001501861e3804a8017002c8c88a310936018200dc0230095002e011800b01fe10bc1e3801a80df0ab415c8026808b011410e87250e3e2fea030c42f241a0c9c0944045843a2eb438b8baa8077008c01980d1005e01fc091803700c229c452f8a6f0e3e0c6c51c402b807614b424c83ff0066034403f8023005e00dc0258a5f07d210bc8c8802b25920c6c538871f147100ee01192cd009500ce011800b02020fa48768d23065d00b60dc90f710b1008e03f8021006e008c01680b88047008c1f783fb0782098401d402d8042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34356 : (runProg 6 (evenMask 217) (s34356,get4 s34356 0) p34356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h39 h56 h71 h74 h80 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s34356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7665 u104 104),(R u1 Z3 1)⟩,⟨(R u85 Z1131 85),(R Z4777 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5942,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2819,Z6875,Z2819,Z2819⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3882,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4963,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2274 108),(R (R Z6186 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2979 121),(R Z7014 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,Z4256,Z656,Z656⟩,⟨(R u94 Z1528 94),Z5255,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2418,(R Z6369 u104 104),Z2418,Z2418⟩,⟨Z3233,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z922,Z4556,Z922,Z922⟩,⟨Z1726,Z5591,Z1726,Z1726⟩,⟨(R u116 Z2626 116),Z6725,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3475,(R (R Z7452 u80 80) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7743 u104 104),(R u65 Z27 65)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨Z2857,(R (R Z6915 u10 10) u74 74),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4016 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1369 27),(R Z5038 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2313 101),(R (R Z6214 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),(R (R Z7179 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u94 Z707 94),Z4332,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1545 94),Z5388,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2445,(R Z6461 u104 104),Z2445,Z2445⟩,⟨Z3276,(R Z7312 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,(R Z5734 u56 56),Z1799,Z1799⟩,⟨(R u116 Z2687 116),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3550,(R Z7486 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R Z7773 u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4861 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),(R (R Z6035 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6945 u80 80) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨(R u91 Z1393 91),Z5082,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),Z6256,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7203 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4416,Z780,Z780⟩,⟨(R u27 Z1570 27),(R Z5469 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,Z6562,Z2558,Z2558⟩,⟨Z3340,Z7364,Z3340,Z3340⟩⟩,⟨⟨(R u116 Z1022 116),Z4672,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5782,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2729 101),(R Z6791 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3594,(R Z7530 u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3860,(R (R Z7807 u104 104) u128 128),(R Z163 u8 8)⟩,⟨Z1244,(R Z4886 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2258 108),Z6090,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z582,Z4164,Z582,Z582⟩,⟨(R u91 Z1425 91),Z5132,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2385,(R Z6314 u80 80),Z2385,Z2385⟩,⟨(R u94 Z3193 94),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4480,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1626,Z5507,Z1626,Z1626⟩,⟨(R u116 Z2581 116),(R Z6620 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3401,(R Z7408 u80 80),Z3401,Z3401⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4732,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z5843 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6828 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3651,Z7564,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7676,(R u1 Z8 1)⟩,⟨(R u94 Z1136 94),(R Z4784 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z5962 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z6882 u128 128),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z289,(R Z3976 u8 8),Z289,Z289⟩,⟨(R (R Z1330 u10 10) u30 30),Z4976,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u37 Z2281 37),(R (R Z6197 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2998,Z7025,Z2998,Z2998⟩⟩,⟨⟨(R Z668 u69 69),Z4276,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1533 94),(R Z5294 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2429,Z6377,Z2429,Z2429⟩,⟨Z3257,(R (R Z7280 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z931,Z4568,Z931,Z931⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨(R u116 Z2674 116),(R Z6730 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3491,(R (R Z7462 u80 80) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,Z7754,(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1182 71),(R Z4831 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2144 108),(R Z5998 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u116 Z2892 116),Z6927,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z4036 u8 8) u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1380 91),(R Z5051 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R Z6223 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7185 u10 10) u74 74),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z727,Z4360,Z727,Z727⟩,⟨(R u94 Z1549 94),Z5401,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2455,Z6472,Z2455,Z2455⟩,⟨(R Z3285 u56 56),(R Z7319 u128 128),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z985,(R Z4636 u56 56),Z985,Z985⟩,⟨Z1815,(R Z5747 u56 56),Z1815,Z1815⟩,⟨(R u116 Z2692 116),Z6769,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3568,Z7503,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7784,(R u1 Z92 1)⟩,⟨Z1229,(R Z4867 u8 8),Z1229,Z1229⟩,⟨(R u108 Z2201 108),(R Z6044 u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2933 121),(R Z6951 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4112,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z6269,Z2367,Z2367⟩,⟨Z3155,(R (R Z7209 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z790,Z4432,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5474,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),(R Z6572 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3351,(R Z7374 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u116 Z1028 116),Z4688,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z1859 108),Z5786,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2738 101),Z6797,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,Z7536,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z3864,(R Z7815 u104 104),Z184⟩,⟨Z1249,(R Z4892 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2262 108),Z6096,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2951 57),Z6996,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4180,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),Z5156,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,(R Z6328 u80 80),Z2394,Z2394⟩,⟨(R u94 Z3203 94),(R (R Z7252 u10 10) u74 74),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z890,Z4508,Z890,Z890⟩,⟨(R u94 Z1643 94),Z5529,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2585,(R Z6624 u104 104),Z2585,Z2585⟩,⟨Z3437,(R Z7425 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z1108,(R Z4755 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1936 101),(R Z5849 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,(R Z6847 u128 128),Z2790,Z2790⟩,⟨Z3661,(R Z7644 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z7685,(R u1 Z16 1)⟩,⟨Z1140,(R Z4800 u8 8),Z1140,Z1140⟩,⟨(R u121 Z2093 121),(R Z5969 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,(R (R Z6903 u10 10) u74 74),Z2839,Z2839⟩⟩,⟨⟨(R Z297 u69 69),(R Z3991 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u94 Z1351 94),Z4988,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u37 Z2290 37),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7030 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z673,Z4292,Z673,Z673⟩,⟨(R u94 Z1537 94),Z5326,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2433,Z6394,Z2433,Z2433⟩,⟨(R Z3262 u128 128),(R (R Z7285 u10 10) u74 74),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z935,Z4584,Z935,Z935⟩,⟨Z1762,Z5671,Z1762,Z1762⟩,⟨(R u116 Z2678 116),(R (R Z6752 u10 10) u74 74),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3509,(R (R (R Z7467 u80 80) u104 104) u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,Z7760,(R u1 Z39 1)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z4846 u8 8),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z2155 108),Z6010,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2916 57),(R Z6934 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,⟨(R u91 Z1384 91),Z5055,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,(R (R (R Z6230 u10 10) u74 74) u128 128),Z2335,Z2335⟩,⟨(R u57 Z3111 57),(R (R (R Z7192 u10 10) u74 74) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4380,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1553,(R Z5413 u56 56),Z1553,Z1553⟩,⟨(R u57 Z2490 57),Z6534,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3290 u56 56),Z7338,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z1001,Z4652,Z1001,Z1001⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨(R u116 Z2696 116),Z6777,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3574,Z7510,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,Z7789,(R u65 Z118 65)⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨Z2222,Z6054,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z6957,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z5101,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R Z6301 u80 80),Z2374,Z2374⟩,⟨Z3166,(R (R (R Z7214 u10 10) u74 74) u128 128),Z3166,Z3166⟩⟩,⟨⟨(R Z799 u8 8),Z4448,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),Z5480,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2570 116),Z6584,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3357,Z7395,Z3357,Z3357⟩⟩,⟨⟨(R u116 Z1033 116),Z4704,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z5804,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6804,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3633,(R Z7544 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z190,Z3873,Z7835,Z190⟩,⟨Z1253,(R (R Z4900 u8 8) u56 56),Z1253,Z1253⟩,⟨(R u108 Z2266 108),(R (R Z6172 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2955 57),Z7003,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4208,Z621,Z621⟩,⟨(R Z1470 u30 30),Z5180,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2404 u39 39),(R (R Z6348 u80 80) u128 128),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3213,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3213,Z3213⟩⟩,⟨⟨Z898,Z4524,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5566,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R (R Z6714 u10 10) u74 74),Z2594,Z2594⟩,⟨Z3445,(R Z7431 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),(R Z4759 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1940 101),Z5860,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,Z6854,Z2797,Z2797⟩,⟨Z3689,Z7650,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,Z7738,(R u65 Z22 65)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z4804 u8 8),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u121 Z2106 121),Z5975,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2853,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z334 71),(R Z4004 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1364 27),Z4997,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),(R (R Z6210 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4308,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1541 94),Z5361,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2438,Z6454,Z2438,Z2438⟩,⟨Z3268,(R (R (R Z7292 u10 10) u74 74) u128 128),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z4600,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1775,Z5695,Z1775,Z1775⟩,⟨(R u116 Z2682 116),(R (R Z6758 u10 10) u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3538,(R (R Z7478 u80 80) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R Z7767 u128 128),(R u65 Z62 65)⟩,⟨Z1202,(R (R Z4855 u8 8) u56 56),Z1202,Z1202⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨(R u57 Z2924 57),(R Z6940 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z429 u10 10),Z4072,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1389 91),Z5074,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6238,Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R (R (R Z7197 u10 10) u74 74) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4400,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1560 27),Z5417,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R Z6540 u104 104),Z2541,Z2541⟩,⟨Z3327,Z7357,Z3327,Z3327⟩⟩,⟨⟨(R Z1013 u52 52),(R Z4660 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5770 u56 56),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2700,(R Z6784 u80 80),Z2700,Z2700⟩,⟨Z3579,Z7525,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R Z7796 u128 128),(R u65 Z129 65)⟩,⟨Z1239,(R Z4882 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2254 108),(R Z6072 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2943 121),(R Z6974 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4144,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z5113,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,(R Z6309 u80 80),Z2379,Z2379⟩,⟨(R Z3180 u30 30),(R (R Z7232 u10 10) u74 74),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z830,Z4464,Z830,Z830⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨Z2577,(R Z6598 u128 128),Z2577,Z2577⟩,⟨Z3375,(R Z7402 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u85 Z1070 85),(R Z4716 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1892 101),Z5821,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,Z6823,Z2762,Z2762⟩,⟨Z3641,Z7555,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3877,(R Z7842 u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4909,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2270 108),(R (R Z6177 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2975 121),(R Z7008 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z642,(R Z4240 u56 56),Z642,Z642⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5219,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2412,Z6364,Z2412,Z2412⟩,⟨Z3221,(R (R Z7263 u10 10) u74 74),Z3221,Z3221⟩⟩,⟨⟨Z906,(R Z4540 u56 56),Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5571,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2618 u52 52),Z6719,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3467,(R Z7447 u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u85 Z1127 85),(R Z4765 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1996 101),(R Z5870 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2803,Z6869,Z2803,Z2803⟩,⟨Z3694,Z7657,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R (R Z7666 u104 104) u128 128),(R u1 Z4 1)⟩,⟨(R u94 Z1132 94),(R Z4781 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z5954,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z2824,Z6876,Z2824,Z2824⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3886,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4964,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2275 108),(R (R Z6188 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2980 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z660,Z4264,Z660,Z660⟩,⟨(R u94 Z1529 94),Z5256,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2424,(R Z6370 u104 104),Z2424,Z2424⟩,⟨Z3234,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z924,Z4560,Z924,Z924⟩,⟨(R Z1734 u38 38),Z5595,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2627 116),Z6726,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3477,(R (R Z7453 u80 80) u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7745 u104 104),(R u65 Z31 65)⟩,⟨(R u85 Z1178 85),(R Z4810 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2134,Z5993,Z2134,Z2134⟩,⟨Z2858,(R (R (R Z6916 u10 10) u74 74) u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4020 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1377 27),Z5039,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R Z6216 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7180 u10 10) u74 74) u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u94 Z717 94),Z4336,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1546 94),Z5397,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2449,(R Z6462 u104 104),Z2449,Z2449⟩,⟨Z3277,Z7314,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,Z5735,Z1812,Z1812⟩,⟨(R u116 Z2688 116),(R Z6764 u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3551,(R (R Z7487 u80 80) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R Z7774 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4864 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),(R (R Z6036 u10 10) u74 74),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2930 121),Z6947,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6258,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7205 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z781,Z4420,Z781,Z781⟩,⟨(R u27 Z1571 27),Z5470,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2559,Z6564,Z2559,Z2559⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1025 116),Z4676,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1853 108),(R Z5783 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),(R (R Z6792 u80 80) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3595,(R Z7531 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3861,(R Z7809 u104 104),(R Z164 u8 8)⟩,⟨Z1245,(R Z4887 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2259 108),Z6092,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2948 57),(R Z6981 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4168,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1426 91),Z5133,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z6316 u80 80),Z2388,Z2388⟩,⟨(R u94 Z3194 94),(R (R Z7248 u10 10) u74 74),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4492,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1627 u30 30),Z5508,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2582 116),(R Z6621 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3408,(R Z7409 u80 80),Z3408,Z3408⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4751 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z5845,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),Z6842,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3652,(R Z7565 u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7679,(R u1 Z9 1)⟩,⟨Z1137,(R Z4789 u8 8),Z1137,Z1137⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5963 u10 10) u74 74),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6883 u128 128),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R Z294 u69 69),(R Z3980 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1331 u10 10),Z4977,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2284 37),(R (R Z6198 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2999,(R Z7026 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z669 u69 69),Z4280,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1534 94),Z5297,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2430,Z6379,Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R (R Z7281 u10 10) u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z932,Z4572,Z932,Z932⟩,⟨Z1759,(R Z5634 u56 56),Z1759,Z1759⟩,⟨(R u116 Z2675 116),(R (R Z6748 u10 10) u74 74),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3495,(R (R Z7463 u80 80) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7756,Z35⟩,⟨(R u71 Z1184 71),(R (R Z4834 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u108 Z2145 108),(R Z6000 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u116 Z2898 116),Z6930,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4040 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1381 91),(R Z5052 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R (R Z6224 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3105,(R (R Z7186 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z728,Z4364,Z728,Z728⟩,⟨(R u94 Z1550 94),Z5402,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2458 u44 44),Z6481,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3287,Z7333,Z3287,Z3287⟩⟩,⟨⟨Z989,Z4640,Z989,Z989⟩,⟨Z1817,(R Z5748 u56 56),Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z6770,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3569,(R Z7504 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3824,Z7785,(R Z113 u7 7)⟩,⟨Z1230,(R Z4869 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2203 108),Z6046,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2934 121),Z6953,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z5095,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,(R Z6293 u80 80),Z2368,Z2368⟩,⟨Z3158,(R (R Z7210 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z793,Z4436,Z793,Z793⟩,⟨(R u91 Z1586 91),Z5475,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z6578,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3352,(R Z7375 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z1029,Z4692,Z1029,Z1029⟩,⟨(R u116 Z1860 116),Z5788,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u101 Z2740 101),Z6800,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3619,Z7537,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z187,Z3866,(R (R Z7816 u104 104) u128 128),Z187⟩,⟨Z1250,(R (R Z4894 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u108 Z2263 108),(R Z6098 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2952 57),Z6998,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4184,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),Z5162,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,(R Z6341 u80 80),Z2398,Z2398⟩,⟨(R u94 Z3204 94),(R (R Z7254 u10 10) u74 74),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z892,Z4512,Z892,Z892⟩,⟨(R (R Z1657 u80 80) u128 128),Z5549,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2586,(R (R Z6626 u104 104) u128 128),Z2586,Z2586⟩,⟨Z3439,(R (R Z7426 u80 80) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z1111,(R Z4756 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1937 101),Z5850,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2792,Z6850,Z2792,Z2792⟩,⟨Z3663,Z7646,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R Z7686 u128 128),(R u1 Z18 1)⟩,⟨(R u94 Z1141 94),(R Z4801 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2096 121),(R Z5970 u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2840,(R (R Z6905 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨(R Z298 u69 69),(R Z3992 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1357 u74 74),Z4993,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7034,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z675,Z4296,Z675,Z675⟩,⟨(R u94 Z1538 94),Z5340,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2434,Z6396,Z2434,Z2434⟩,⟨Z3263,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z936,Z4588,Z936,Z936⟩,⟨Z1763,Z5684,Z1763,Z1763⟩,⟨(R u116 Z2679 116),(R (R Z6754 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3512,(R Z7474 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7761,(R u1 Z41 1)⟩,⟨(R u71 Z1193 71),(R Z4847 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2157 108),Z6012,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2917 57),(R Z6936 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4060,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1385 91),Z5056,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,(R (R (R Z6232 u10 10) u74 74) u128 128),Z2336,Z2336⟩,⟨(R u57 Z3112 57),(R (R (R Z7193 u10 10) u74 74) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z761 71),Z4384,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1554 27),(R Z5414 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),Z6535,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3317,Z7340,Z3317,Z3317⟩⟩,⟨⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1825,Z5752,Z1825,Z1825⟩,⟨(R u116 Z2697 116),(R Z6779 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3575,(R Z7511 u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R Z7790 u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z4876 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2250 108),Z6064,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2940 121),(R Z6958 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4132,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z5103,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R Z6302 u80 80),Z2376,Z2376⟩,⟨Z3170,(R (R Z7228 u10 10) u74 74),Z3170,Z3170⟩⟩,⟨⟨(R Z801 u8 8),Z4452,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5490 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2571 116),Z6590,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3359,(R Z7396 u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u116 Z1034 116),Z4708,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1889 101),Z5805,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R Z6805 u128 128),Z2753,Z2753⟩,⟨Z3635,(R (R Z7545 u104 104) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z191,Z3874,(R Z7836 u128 128),Z191⟩,⟨Z1254,(R Z4901 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2267 108),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2956 57),Z7004,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z630,Z4212,Z630,Z630⟩,⟨(R (R Z1472 u21 21) u30 30),Z5181,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2406 u39 39),Z6354,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3215,(R (R Z7259 u10 10) u74 74),Z3215,Z3215⟩⟩,⟨⟨Z901,Z4528,Z901,Z901⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5568 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,Z6715,Z2606,Z2606⟩,⟨Z3456,(R Z7432 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u85 Z1124 85),(R Z4761 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1941 101),Z5861,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,(R Z6855 u128 128),Z2800,Z2800⟩,⟨Z3690,(R Z7652 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,Z7739,(R u65 Z23 65)⟩,⟨(R Z1170 u21 21),(R Z4805 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2109 121),Z5976,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2854,(R (R Z6911 u10 10) u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z335 71),(R Z4008 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1365 27),Z4999,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),(R (R Z6211 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7174 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4312,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u94 Z1542 94),(R Z5369 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2439,Z6456,Z2439,Z2439⟩,⟨Z3270,Z7308,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z954 27),Z4604,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1787 u39 39),Z5699,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2684 116),(R (R Z6759 u10 10) u74 74),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3539,(R Z7480 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7768 u128 128),(R u65 Z64 65)⟩,⟨Z1203,(R Z4856 u8 8),Z1203,Z1203⟩,⟨Z2181,(R Z6028 u128 128),Z2181,Z2181⟩,⟨(R u57 Z2925 57),(R Z6941 u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z5076,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6240,Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R (R (R Z7199 u10 10) u74 74) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4404,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1564 27),Z5445,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2547,Z6548,Z2547,Z2547⟩,⟨Z3331,Z7360,Z3331,Z3331⟩⟩,⟨⟨(R Z1014 u52 52),Z4664,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1846 108),Z5772,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),(R Z6787 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3589,Z7526,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7803 u104 104),(R u65 Z130 65)⟩,⟨Z1241,(R Z4883 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2255 108),Z6080,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2944 121),Z6976,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4148,Z560,Z560⟩,⟨(R u91 Z1422 91),Z5115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R Z6310 u80 80),Z2380,Z2380⟩,⟨(R Z3181 u30 30),(R (R Z7233 u10 10) u74 74),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z852 u21 21),Z4468,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1614,Z5496,Z1614,Z1614⟩,⟨(R u116 Z2578 116),(R Z6605 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3376,(R (R Z7403 u80 80) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z4720 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z5829,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z6824,Z2771,Z2771⟩,⟨Z3642,Z7558,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3879,Z7846,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4925,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2271 108),(R (R Z6179 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2976 121),(R Z7010 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,Z4244,Z643,Z643⟩,⟨(R u94 Z1483 94),Z5220,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2414,Z6365,Z2414,Z2414⟩,⟨Z3225,(R (R (R Z7264 u10 10) u74 74) u128 128),Z3225,Z3225⟩⟩,⟨⟨Z907,Z4544,Z907,Z907⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5575,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2619 u52 52),Z6721,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3469,(R Z7448 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u85 Z1128 85),(R Z4766 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5871 u56 56),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2804,Z6871,Z2804,Z2804⟩,⟨Z3696,Z7658,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7673,(R u1 Z5 1)⟩,⟨Z1133,(R Z4782 u8 8),Z1133,Z1133⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5956,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z6877 u128 128),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3891,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1328 u10 10) u30 30),Z4967,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2276,(R (R Z6194 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z7022,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4268,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1530 94),Z5276,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2427,(R Z6371 u104 104),Z2427,Z2427⟩,⟨Z3251,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z3251,Z3251⟩⟩,⟨⟨Z929,Z4561,Z929,Z929⟩,⟨(R Z1735 u38 38),Z5596,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2630 116),Z6728,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3483,(R Z7455 u80 80),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7746 u104 104),(R u65 Z32 65)⟩,⟨(R u71 Z1180 71),(R Z4811 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2138 u44 44),Z5994,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 Z2886 116),Z6918,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4024 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1378 91),Z5040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6221 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7182 u10 10) u74 74),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4348,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u94 Z1547 94),(R Z5399 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2450,(R Z6464 u104 104),Z2450,Z2450⟩,⟨Z3280,Z7315,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z977 91),Z4624,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z5736,Z1813,Z1813⟩,⟨(R u116 Z2690 116),Z6765,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3563,(R (R Z7488 u80 80) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R Z7775 u104 104) u128 128),Z88⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4865 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),Z6040,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2931 121),Z6949,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),(R Z6261 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7206 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4424,Z783,Z783⟩,⟨(R u91 Z1580 91),Z5471,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R Z6566 u128 128),Z2560,Z2560⟩,⟨Z3343,(R Z7371 u104 104),Z3343,Z3343⟩⟩,⟨⟨Z1026,(R Z4680 u56 56),Z1026,Z1026⟩,⟨(R u116 Z1854 116),(R Z5784 u56 56),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),Z6794,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z172,Z3862,(R Z7810 u104 104),Z172⟩,⟨Z1246,(R Z4888 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2260 108),Z6093,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2949 57),Z6992,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4172,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),Z5135,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R (R Z6317 u80 80) u104 104),Z2389,Z2389⟩,⟨Z3201,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4500 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1629 u30 30),Z5509,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2583 116),(R Z6622 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3432,(R (R Z7410 u80 80) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1095,(R Z4752 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z5847 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6845,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3656,(R Z7566 u128 128),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z7680,(R u1 Z10 1)⟩,⟨(R u94 Z1138 94),(R (R Z4795 u8 8) u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u57 Z2067 57),(R (R Z5964 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2834,(R (R Z6901 u10 10) u74 74),Z2834,Z2834⟩⟩,⟨⟨(R Z295 u69 69),(R Z3984 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 Z1344 94),Z4979,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u37 Z2285 37),(R (R Z6200 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7028,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4284,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1535 94),(R Z5309 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2431,Z6380,Z2431,Z2431⟩,⟨(R Z3259 u128 128),(R (R (R Z7282 u10 10) u74 74) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z933,(R Z4576 u56 56),Z933,Z933⟩,⟨Z1760,Z5635,Z1760,Z1760⟩,⟨(R u116 Z2676 116),(R (R (R Z6749 u10 10) u74 74) u80 80),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3496,(R (R Z7465 u80 80) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,Z7757,(R u1 Z36 1)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4842 u8 8),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2148,Z6006,Z2148,Z2148⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6931 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z382 71),(R Z4044 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1382 91),(R Z5053 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R (R Z6226 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R (R (R Z7188 u10 10) u74 74) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z731,Z4368,Z731,Z731⟩,⟨(R u94 Z1551 94),Z5406,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u108 Z2462 108),Z6483,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3288 u56 56),Z7334,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨Z1818,(R Z5749 u56 56),Z1818,Z1818⟩,⟨(R u116 Z2694 116),Z6773,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3570,Z7506,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z7786 u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1231,(R Z4870 u8 8),Z1231,Z1231⟩,⟨(R u108 Z2205 108),Z6048,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2936 121),Z6954,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z5099,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,(R Z6295 u80 80),Z2369,Z2369⟩,⟨Z3160,(R (R Z7212 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z796,Z4440,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5478,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2565 u52 52),Z6580,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3353,(R (R Z7376 u104 104) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u116 Z1030 116),(R Z4696 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5796,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6801,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3620,(R Z7541 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z188,Z3868,(R (R Z7817 u104 104) u128 128),Z188⟩,⟨Z1251,(R (R Z4898 u8 8) u56 56),Z1251,Z1251⟩,⟨(R u108 Z2264 108),(R Z6100 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2953 57),Z6999,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4188,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1447,(R Z5174 u56 56),Z1447,Z1447⟩,⟨Z2401,(R Z6343 u80 80),Z2401,Z2401⟩,⟨(R Z3205 u128 128),(R (R Z7255 u10 10) u74 74),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨Z1659,Z5550,Z1659,Z1659⟩,⟨Z2587,(R (R Z6628 u104 104) u128 128),Z2587,Z2587⟩,⟨Z3441,(R Z7428 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z1114,(R Z4757 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1938 101),Z5851,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2794,Z6851,Z2794,Z2794⟩,⟨Z3666,Z7647,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,Z7735,(R u65 Z19 65)⟩,⟨Z1148,(R Z4802 u8 8),Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z5973,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2841,(R (R Z6907 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u71 Z331 71),(R Z3996 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1362 27),Z4995,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2294 37),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7035 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,(R Z4300 u56 56),Z680,Z680⟩,⟨(R u94 Z1539 94),Z5357,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2435,(R Z6397 u128 128),Z2435,Z2435⟩,⟨Z3265,(R (R Z7290 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z938 27),Z4592,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1765,(R Z5689 u56 56),Z1765,Z1765⟩,⟨(R u116 Z2680 116),(R (R Z6755 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3514,(R Z7476 u80 80),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z7762 u128 128),(R u1 Z42 1)⟩,⟨(R u71 Z1194 71),(R Z4849 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2160,Z6018,Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z6937 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,⟨(R u91 Z1387 91),Z5061,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,(R Z6233 u80 80),Z2339,Z2339⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7194 u10 10) u74 74) u80 80) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4388,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1558 27),Z5415,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6536,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,Z7353,Z3321,Z3321⟩⟩,⟨⟨Z1006,(R Z4657 u56 56),Z1006,Z1006⟩,⟨Z1831,Z5760,Z1831,Z1831⟩,⟨(R u116 Z2698 116),(R Z6781 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3577,Z7522,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,Z7794,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1236,(R Z4877 u8 8),Z1236,Z1236⟩,⟨(R u108 Z2252 108),Z6066,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4136,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),Z5109,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R Z6303 u80 80),Z2377,Z2377⟩,⟨Z3172,(R (R Z7229 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R Z802 u8 8),(R Z4456 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),Z5491,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6592,Z2573,Z2573⟩,⟨Z3372,(R Z7399 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1035 116),(R Z4709 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1890 101),Z5814,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,Z6819,Z2758,Z2758⟩,⟨Z3637,Z7552,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z192,Z3875,Z7840,Z192⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4902 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2268 108),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2973 121),Z7006,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z634,Z4220,Z634,Z634⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5190,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2407 u39 39),Z6356,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3219,(R (R Z7260 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z903,Z4532,Z903,Z903⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5569,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,(R Z6716 u80 80),Z2613,Z2613⟩,⟨Z3463,(R (R Z7433 u80 80) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u85 Z1125 85),(R Z4762 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1957 u104 104),Z5862,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2801,(R Z6860 u104 104),Z2801,Z2801⟩,⟨Z3691,Z7654,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R Z7740 u128 128),(R u65 Z25 65)⟩,⟨(R Z1173 u7 7),(R Z4806 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2112,Z5982,Z2112,Z2112⟩,⟨Z2855,(R (R Z6912 u10 10) u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z336 71),(R Z4009 u8 8),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u27 Z1367 27),Z5000,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2310 101),(R (R Z6212 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R (R Z7176 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u94 Z705 94),Z4320,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1543 94),Z5381,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2443,Z6458,Z2443,Z2443⟩,⟨Z3271,Z7310,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z964 91),(R Z4608 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1788 u39 39),Z5705,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2685 116),(R (R Z6761 u10 10) u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3540,(R Z7481 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R Z7770 u104 104),(R u65 Z65 65)⟩,⟨Z1206,(R Z4857 u8 8),Z1206,Z1206⟩,⟨Z2188,(R (R Z6033 u10 10) u74 74),Z2188,Z2188⟩,⟨(R u57 Z2926 57),(R Z6943 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z5079,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6245,Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R (R (R Z7200 u10 10) u74 74) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4408 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1565 27),Z5448,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2548,Z6549,Z2548,Z2548⟩,⟨Z3337,(R Z7361 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1018,Z4668,Z1018,Z1018⟩,⟨(R u116 Z1847 116),Z5773,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2712 37),(R Z6788 u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3591,Z7528,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7805 u104 104),Z141⟩,⟨Z1242,(R Z4884 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2256 108),Z6082,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2945 121),Z6977,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,⟨(R u91 Z1423 91),Z5117,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R Z6311 u80 80),Z2381,Z2381⟩,⟨(R Z3183 u30 30),(R (R Z7235 u10 10) u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z859 65),Z4472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1616,Z5497,Z1616,Z1616⟩,⟨(R u116 Z2579 116),(R Z6606 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3378,(R Z7405 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4724,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z5840,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6826,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z3880,(R Z7847 u128 128),Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4940,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z6180 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2977 121),(R Z7011 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,Z4248,Z645,Z645⟩,⟨(R u85 Z1493 85),Z5221,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2415,Z6366,Z2415,Z2415⟩,⟨Z3226,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z908,Z4548,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5584,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2621 116),Z6722,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3470,(R Z7450 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),(R Z4767 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1998 101),Z5872,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2805,Z6872,Z2805,Z2805⟩,⟨Z3707,(R Z7662 u104 104),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7675,(R u1 Z7 1)⟩,⟨Z1134,(R Z4783 u8 8),Z1134,Z1134⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R Z5961 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R (R Z2829 u39 39) u56 56),Z6881,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z287,Z3930,Z287,Z287⟩,⟨(R Z1329 u30 30),Z4972,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u37 Z2278 37),(R (R Z6196 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7024,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4272,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1532 94),(R Z5288 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2428,(R Z6372 u104 104),Z2428,Z2428⟩,⟨Z3252,(R (R Z7278 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨Z930,Z4564,Z930,Z930⟩,⟨(R Z1737 u38 38),(R Z5613 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,Z6729,Z2646,Z2646⟩,⟨Z3489,(R Z7458 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R (R Z7747 u104 104) u128 128),(R u65 Z33 65)⟩,⟨Z1181,(R Z4812 u8 8),Z1181,Z1181⟩,⟨(R (R Z2140 u10 10) u44 44),Z5996,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2889,(R Z6924 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4028 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1379 91),Z5041,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R Z6222 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7183 u10 10) u74 74),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z724,(R Z4356 u56 56),Z724,Z724⟩,⟨(R u94 Z1548 94),Z5400,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2451,Z6469,Z2451,Z2451⟩,⟨Z3283,Z7318,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,Z5737,Z1814,Z1814⟩,⟨(R u116 Z2691 116),Z6767,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3564,Z7502,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,Z7782,(R u1 Z91 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4866 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R Z6042 u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2932 121),Z6950,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4108 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1396 27),Z5090,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2358,(R Z6264 u104 104),Z2358,Z2358⟩,⟨(R u121 Z3150 121),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z789,Z4428,Z789,Z789⟩,⟨(R u91 Z1584 91),Z5472,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,(R Z6570 u104 104),Z2561,Z2561⟩,⟨Z3347,(R Z7372 u104 104),Z3347,Z3347⟩⟩,⟨⟨Z1027,Z4684,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5785 u56 56),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6796,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3613,Z7534,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z178,Z3863,(R (R Z7811 u104 104) u128 128),Z178⟩,⟨Z1247,(R Z4891 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2261 108),Z6094,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2950 57),Z6995,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4176 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1428 91),Z5154,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z6325 u80 80),Z2392,Z2392⟩,⟨(R u94 Z3202 94),(R (R Z7251 u10 10) u74 74),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨(R u94 Z1634 94),Z5526,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2584,(R Z6623 u104 104),Z2584,Z2584⟩,⟨Z3433,(R Z7424 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z1107,(R Z4753 u8 8),Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5848 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,Z6846,Z2781,Z2781⟩,⟨Z3658,Z7643,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R Z7681 u128 128),(R u1 Z11 1)⟩,⟨(R u94 Z1139 94),(R Z4797 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u57 Z2070 57),Z5965,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2837,(R (R (R Z6902 u10 10) u74 74) u80 80),Z2837,Z2837⟩⟩,⟨⟨(R Z296 u69 69),(R Z3988 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1348,Z4984,Z1348,Z1348⟩,⟨(R u37 Z2287 37),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7029,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨(R u94 Z1536 94),Z5321,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2432,Z6392,Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R (R Z7284 u10 10) u74 74),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z934,Z4580,Z934,Z934⟩,⟨Z1761,Z5637,Z1761,Z1761⟩,⟨(R u116 Z2677 116),(R (R Z6750 u10 10) u74 74),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3508,(R (R Z7466 u80 80) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R Z7758 u128 128),(R u1 Z38 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4843 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z2154 108),Z6008,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2915 57),(R Z6932 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 Z385 71),(R Z4048 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1383 91),Z5054,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,(R (R Z6228 u10 10) u74 74),Z2332,Z2332⟩,⟨(R u57 Z3110 57),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4372,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u94 Z1552 94),(R Z5412 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6533,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨(R Z3289 u56 56),(R Z7335 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z995,Z4648,Z995,Z995⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨(R u116 Z2695 116),Z6774,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3572,Z7507,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7788,(R u65 Z116 65)⟩,⟨Z1232,(R Z4873 u8 8),Z1232,Z1232⟩,⟨Z2207,Z6053,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6956,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4124,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z5100,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R Z6296 u80 80),Z2371,Z2371⟩,⟨Z3161,(R (R Z7213 u10 10) u74 74),Z3161,Z3161⟩⟩,⟨⟨(R Z798 u8 8),Z4444,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z5479,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2568 116),Z6582,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3355,Z7386,Z3355,Z3355⟩⟩,⟨⟨(R u116 Z1031 116),Z4700,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1885 37),(R Z5798 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6803,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3632,(R Z7543 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z189,Z3871,Z7834,Z189⟩,⟨Z1252,(R (R Z4899 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u108 Z2265 108),(R (R Z6170 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2954 57),(R Z7000 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨(R (R Z1469 u21 21) u30 30),Z5176,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2403 u39 39),(R Z6344 u80 80),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3211,(R (R (R Z7256 u10 10) u74 74) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z896,Z4520,Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5557,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,Z6664,Z2592,Z2592⟩,⟨Z3443,(R Z7429 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1122 85),(R Z4758 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1939 101),Z5852,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2795,Z6853,Z2795,Z2795⟩,⟨Z3670,Z7649,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,Z7736,(R u65 Z21 65)⟩,⟨Z1157,(R Z4803 u8 8),Z1157,Z1157⟩,⟨(R u121 Z2102 121),Z5974,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,(R (R Z6908 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),(R Z4000 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1363 27),Z4996,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),(R (R Z6209 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7036 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z686,Z4304,Z686,Z686⟩,⟨(R u94 Z1540 94),Z5360,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2437,(R Z6400 u128 128),Z2437,Z2437⟩,⟨Z3267,(R (R (R Z7291 u10 10) u74 74) u128 128),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,Z5690,Z1773,Z1773⟩,⟨(R u116 Z2681 116),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3515,(R Z7477 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,Z7766,(R u1 Z45 1)⟩,⟨Z1201,(R Z4852 u8 8),Z1201,Z1201⟩,⟨(R Z2168 u74 74),Z6022,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2923 57),(R (R Z6938 u80 80) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4068,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),Z5073,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6237,Z2341,Z2341⟩,⟨Z3129,(R (R (R Z7196 u10 10) u74 74) u80 80),Z3129,Z3129⟩⟩,⟨⟨(R u71 Z765 71),Z4396,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1559 27),Z5416,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,(R Z6538 u104 104),Z2537,Z2537⟩,⟨Z3322,Z7356,Z3322,Z3322⟩⟩,⟨⟨(R Z1011 u52 52),(R Z4659 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5767,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2699 116),(R Z6783 u80 80),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3578,(R Z7523 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R Z7795 u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1237,(R (R Z4879 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u108 Z2253 108),Z6068,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2942 121),Z6973,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4140,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z5112,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R Z6304 u80 80),Z2378,Z2378⟩,⟨Z3175,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z803 u8 8),Z4460,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z5492,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6596,Z2574,Z2574⟩,⟨Z3373,(R Z7401 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z1036,(R Z4712 u56 56),Z1036,Z1036⟩,⟨(R u101 Z1891 101),(R Z5819 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2760,Z6820,Z2760,Z2760⟩,⟨Z3639,Z7554,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z193,Z3876,(R Z7841 u128 128),Z193⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4903 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2974 121),Z7007,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,Z4232,Z640,Z640⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5192,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2411,Z6362,Z2411,Z2411⟩,⟨Z3220,(R (R Z7262 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z904,Z4536,Z904,Z904⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5570,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2616 u52 52),Z6717,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3465,(R (R Z7445 u80 80) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),(R (R Z4764 u8 8) u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1995 101),(R Z5869 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2802,(R (R Z6862 u104 104) u128 128),Z2802,Z2802⟩,⟨Z3692,Z7655,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R Z7742 u104 104),(R u65 Z26 65)⟩,⟨(R u85 Z1176 85),(R Z4807 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2117,Z5990,Z2117,Z2117⟩,⟨Z2856,(R (R Z6914 u10 10) u74 74),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z346 71),(R Z4012 u8 8),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u27 Z1368 27),Z5020,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2311 101),(R (R Z6213 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7178 u10 10) u74 74),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z706,Z4328,Z706,Z706⟩,⟨(R u94 Z1544 94),Z5383,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2444,Z6460,Z2444,Z2444⟩,⟨Z3274,Z7311,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1791 u39 39),(R Z5713 u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2686 116),(R (R Z6762 u10 10) u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3546,(R (R Z7482 u80 80) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7771 u104 104),(R u65 Z67 65)⟩,⟨Z1212,(R Z4858 u8 8),Z1212,Z1212⟩,⟨(R Z2193 u44 44),(R (R Z6034 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2928 57),(R Z6944 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4084,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1392 91),Z5081,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z6254,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7201 u10 10) u74 74) u80 80) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z778,Z4412,Z778,Z778⟩,⟨(R u27 Z1566 27),Z5453,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2551,Z6551,Z2551,Z2551⟩,⟨Z3339,(R Z7362 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1019 116),Z4671,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1848,Z5778,Z1848,Z1848⟩,⟨(R u37 Z2714 37),(R Z6790 u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3593,Z7529,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R Z7806 u104 104),Z161⟩,⟨Z1243,(R (R Z4885 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u108 Z2257 108),Z6084,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨Z570,Z4160,Z570,Z570⟩,⟨(R u91 Z1424 91),(R Z5123 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R Z6312 u80 80),Z2382,Z2382⟩,⟨Z3192,(R (R Z7236 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4476,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1625,Z5498,Z1625,Z1625⟩,⟨(R u116 Z2580 116),(R Z6618 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3380,(R Z7406 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4728,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z5841,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6827,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3645,(R Z7560 u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3881,(R Z7848 u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4959,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2273 108),(R (R Z6185 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2978 121),(R Z7013 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4252,Z647,Z647⟩,⟨(R u94 Z1527 94),Z5235,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2416,Z6368,Z2416,Z2416⟩,⟨Z3227,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z918,Z4552,Z918,Z918⟩,⟨Z1712,Z5590,Z1712,Z1712⟩,⟨(R u116 Z2623 116),(R Z6723 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3472,(R Z7451 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),(R Z4776 u8 8),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5898,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2806,(R Z6873 u128 128),Z2806,Z2806⟩,⟨Z3708,(R Z7664 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34356 ok34356)
