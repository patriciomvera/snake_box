import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 9445804930211334963268) (lf 57349)) (node (lf 88255274378863047984037892) (lf 6641584554839210524696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1112516664463523908) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 7305757407988951777294) (lf 15504023779) (lf 15504023779))) (node (node (lf 13490004101) (lf 3162439) (lf 13490004101) (lf 13490004101)) (node (lf 12550774947) (lf 9150359766565317345310) (lf 12550774947) (lf 12550774947)) (node (lf 12027736550504384708614) (lf 693629114774667272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129196200) (lf 122057602613296) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214797335) (lf 954870333587488792) (lf 2214797335) (lf 2214797335)) (node (lf 11879702697) (lf 9298276011418640646208) (lf 11879702697) (lf 11879702697)) (node (lf 6241820755) (lf 639588118269378572) (lf 6241820755) (lf 6241820755)) (node (lf 2023635) (lf 999883785980477466) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915343) (lf 878307492533633076) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 12617932860) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 8117459182130410602508) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8781496945983028166692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335431) (lf 3162395) (lf 1044957166320730192) (lf 1335431)) (node (lf 8412490009117514285188) (lf 8264925054926368129048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 1071977665580089436) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474179749) (lf 1044913185855504398) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13758734477) (lf 3277145) (lf 13758734477) (lf 13758734477)) (node (lf 4094009381) (lf 9150539916047970631720) (lf 4094009381) (lf 4094009381)) (node (lf 1044945627757707400) (lf 7305649318299359805448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 827437) (lf 127556503011396) (lf 827437) (lf 827437))) (node (node (lf 85231410240267290920763402) (lf 1008913529384468508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568025198314593337380) (lf 12013600776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 140746884644876) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 7231916398394055458848) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191075032088930599054) (lf 109964250579008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 15973376110) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 9445732841830971326476) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 1153011673150914596) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150539907251877609496) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695649) (lf 8559919828922833928200) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 10335420442) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805698697) (lf 3195245) (lf 10805698697) (lf 10805698697)) (node (lf 61026184060943) (lf 9150539918246993887276) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 8560136001704948105224) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 130856648556636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1286173) (lf 878307491728326696) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 806229005090111500) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272724) (lf 8560009903114404757516) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2089207) (lf 8781532972581023940640) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225564) (lf 139651400097918) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714816837451367415836) (lf 87968916832288) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371950412022486253726) (lf 140747018862606) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658083937) (lf 8191345257408394657840) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 6862999529118679597084) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459212463387459588) (lf 87970057289736) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 140748226822176) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 9298023803242437673012) (lf 16040452239) (lf 16040452239)) (node (lf 7449731087) (lf 1152996279988125704) (lf 7449731087) (lf 7449731087)) (node (lf 860209) (lf 8191093043734633545754) (lf 860209) (lf 860209))) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 1152998479011700748) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 8117360102938608271372) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 8781650066171335786528) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454617) (lf 1135030264486920288) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 96765009854512) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 7231862345302922264590) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224555201) (lf 8191246189211708604484) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 1071965570347958342) (lf 155655)) (node (lf 125905424130211) (lf 8412471985918548705304) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 135802974240838) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 882783597659455502) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102266259734690) (lf 1117002669354844190) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023044231) (lf 8781343808202534502408) (lf 127008023044231) (lf 127008023044231)) (node (lf 876643) (lf 107764756545596) (lf 876643) (lf 876643))) (node (node (lf 3825410057) (lf 1035935126880305176) (lf 3825410057) (lf 3825410057)) (node (lf 12953460909) (lf 1117010368754810966) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785989) (lf 84671790792716) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 8781641055673546145818) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 1026927929504596020) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 13289021510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 9445624755439914237964) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224719069) (lf 8191237164420267802660) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597603) (lf 3178785) (lf 1153049056546455632) (lf 1597603)) (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 5239505895649074839560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1044961022799544484) (lf 8781641049076476379150) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9961593097067773902854) (lf 3277149) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685025453) (lf 9298167911833444024360) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 8781388844198808289288) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 120959567364166) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 878294296917508126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134702859460773) (lf 1112479277041090568) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 7231817308207136849932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8191147090228696973344) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 1026927930309902400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 846775146571595802) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 84671925010446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 882802289357127728) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 9150593950447406153752) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545760) (lf 6051171642093026263048) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 130852219371546) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879424137) (lf 3309935) (lf 11879424137) (lf 11879424137)) (node (lf 91277957943850287122137102) (lf 9298167914032467279916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 8560172030501967134728) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712428351662) (lf 140752387571806) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537051025421) (lf 1026927928699289640) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466519) (lf 891789700019830796) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 6936714439023520940044) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 8781541979780278698016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805829789) (lf 1035944475614822484) (lf 10805829789) (lf 10805829789)) (node (lf 106115557187741) (lf 1112497970618089508) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 6051252710184853962766) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658067521) (lf 8560289146082511536176) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 1008916278163537948) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 107761266884616) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608659625) (lf 108862657576996) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 1008916280176803898) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9445723832432693313544) (lf 16040845519) (lf 16040845519)) (node (lf 7047094321) (lf 7305703371390492999706) (lf 7047094321) (lf 7047094321))) (node (node (lf 121508719730829) (lf 1135014320024813612) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825541145) (lf 882803942785318926) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 7231970430594467725324) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 9445804910420125663264) (lf 16980598971) (lf 16980598971))) (node (node (lf 2617548835) (lf 1135032463510175844) (lf 2617548835) (lf 2617548835)) (node (lf 7084401006900703232156) (lf 1112516663121346608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010214945) (lf 8191093037137563779086) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171569856) (lf 990899676335702084) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 9445723866517553774662) (lf 548883)) (node (lf 125905692598437) (lf 7084324427007554584600) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 127550328799283) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 9445615749340171108366) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 128655344124066) (lf 900825489865179176) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466154191170060422) (lf 7231844327605877866504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 122058407919676) (lf 1958123) (lf 1958123))) (node (node (lf 828750302635278472) (lf 878294296783290396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 483379) (lf 9150548947436481200212) (lf 483379) (lf 483379)) (node (lf 134155184283858) (lf 103363488743436) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 6493992592248802672672) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 878307492936286266) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001394393243) (lf 974928) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 1071933684510752780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606975708) (lf 8117459195324550135844) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 9445732885811436437596) (lf 2483101701)) (node (lf 11745435815) (lf 9298023787849274884120) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 6051162634893771505672) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 8781695092272004923406) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671480967) (lf 3211615) (lf 10671480967) (lf 10671480967)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 1679555) (lf 792708306576998408) (lf 1679555) (lf 1679555)) (node (lf 8523735087) (lf 140750776959046) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776339) (lf 1008913529518686238) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476296319140) (lf 891811141637423112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839167513) (lf 8559982881516640485388) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 7231970441589584003104) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793629) (lf 1144021520621748288) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311925) (lf 990890334647713818) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025162911) (lf 103363622961166) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 8781532981377116962864) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 8486258964412544385052) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 565315) (lf 7305550239107557474312) (lf 565315) (lf 565315)) (node (lf 7047274597) (lf 103364830920736) (lf 7047274597) (lf 7047274597))) (node (node (lf 96766553849992) (lf 3482023) (lf 96766553849992) (lf 96766553849992)) (node (lf 16040468655) (lf 1008916279371497518) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (node (lf 909393) (lf 6493974574551758274586) (lf 909393) (lf 909393))) (node (node (lf 51129505521677) (lf 1144021519011135528) (lf 51129505521677) (lf 51129505521677)) (node (lf 1368215) (lf 999897532962947084) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 8117306059743079727116) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 1044923081460154400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15100813471) (lf 1008923970718318603) (lf 15100813471) (lf 15100813471)) (node (lf 103916399599773) (lf 135800692539428) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 720654011073822734) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002361) (lf 8560172059089269456956) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1188972292462395396) (lf 3522881) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 6789194545579406164104) (lf 8486529180390187106332) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7822338331541218279556) (lf 122054918258696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 127554355527716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 963880284305670208) (lf 3288719401) (lf 3288719401)) (node (lf 184724396580942) (lf 9445777875628221857800) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007715) (lf 7305793443383040573466) (lf 1007715) (lf 1007715))) (node (node (lf 8117414157133615939724) (lf 109964250431534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622761) (lf 1112511163281424398) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 8781496932788888633356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 792723699739787300) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1144040762276560998) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 999902483382517820) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345474209) (lf 7231916388498450808846) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 1153029265336959044) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 999920069864292432) (lf 1204357)) (node (lf 125905692565637) (lf 8264916047727113371672) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 135805658841168) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425509) (lf 8560181040999756775438) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9887652997285959254020) (lf 3260753) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 1026930677478359080) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147913) (lf 8781370829800298774536) (lf 128106595147913) (lf 128106595147913)) (node (lf 1024107) (lf 108864805060676) (lf 1024107) (lf 1024107))) (node (node (lf 828750302635278472) (lf 878307490923020316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 9298194964217533874272) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 738678305187987488) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218076303) (lf 1035935129162006586) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 16577708126) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 8781641047976964751372) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153060609204125884) (lf 990882084149657636) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 8781695136252470034526) (lf 4630814725)) (node (lf 15503581351) (lf 1135017067461705752) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 7305541231908302716936) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 96767358402586) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927837191354310790) (lf 3359079) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103915460010125) (lf 9298023798844391161900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 8781442887394336833544) (lf 1794255) (lf 1794255)) (node (lf 131407411994799) (lf 15972810832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981871590655615122) (lf 1144021518340046878) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 1071955126732570632) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 7231844329804901122060) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 7305793446681575456800) (lf 1040503) (lf 1040503))) (node (node (lf 35736342732825) (lf 125357748936804) (lf 35736342732825) (lf 35736342732825)) (node (lf 33538661785629) (lf 1112485875721568288) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 120955809267726) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 990888681219424304) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 7084324429206577840156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 8559928836122088685576) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 120957017227296) (lf 7047274537) (lf 7047274537))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 11745419407) (lf 7084387492795500675124) (lf 11745419407) (lf 11745419407)) (node (lf 7449731143) (lf 990866690986868744) (lf 7449731143) (lf 7449731143)) (node (lf 8657952849) (lf 6493992588950267789338) (lf 8657952849) (lf 8657952849))) (node (node (lf 103914654638235) (lf 878307491996762156) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515577) (lf 1071955127001006092) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 9445471633052583362572) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315186360) (lf 8560280130087163756576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 106115557138589) (lf 1112496871911751728) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838173) (lf 8781370833098833657870) (lf 8657838173) (lf 8657838173)) (node (lf 141304358969537) (lf 8781641074365243818044) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11342520455) (lf 3227973) (lf 11342520455) (lf 11342520455)) (node (lf 8560118009301034123400) (lf 9372080982320913285148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 6051225685288554807304) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 107763951239216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 4362477609) (lf 8265096213702441074752) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8117459189826991996954) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 1116999921649516590) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 12013830180) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 8191237151226128269324) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067549) (lf 7231970443788607258660) (lf 8658067549) (lf 8658067549))) (node (node (lf 29140078370853) (lf 6198808653873847435288) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 891820486345408580) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668512) (lf 8191147080333092323342) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 8560289157077627813956) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 990900775847329862) (lf 155653)) (node (lf 88255274414894044026257412) (lf 6862945483724127797272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 1071964475467087940) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8560136005003482988558) (lf 15772459235) (lf 15772459235))) (node (node (lf 11342651529) (lf 3211591) (lf 11342651529) (lf 11342651529)) (node (lf 15772115117) (lf 963880282023968798) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821735768159698950) (lf 8117261021547782684680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020815994978472) (lf 127555160834096) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1677910025) (lf 963877532842246168) (lf 1677910025) (lf 1677910025)) (node (lf 12953460911) (lf 9372062987713613070400) (lf 12953460911) (lf 12953460911)) (node (lf 51132995625029) (lf 8559928838321111941132) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 1044919782925271066) (lf 2023603) (lf 2023603))) (node (node (lf 52228882882575) (lf 109964250480692) (lf 52228882882575) (lf 52228882882575)) (node (lf 9150449853405299277976) (lf 13154803780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928845) (lf 8191246158425383026700) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304224768221) (lf 7305793448880598712356) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597575) (lf 3195163) (lf 1071978764487606352) (lf 1597575)) (node (lf 8412526037914533249156) (lf 7084360455804573614104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 1071984262045827123) (lf 70922862567457) (lf 70922862567457)) (node (lf 134705543946405) (lf 1071934784022380558) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3020201997) (lf 8265105207707556298792) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 738665111048454152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1024045) (lf 130855037943876) (lf 1024045) (lf 1024045))) (node (node (lf 85232590831888008332066826) (lf 1026927927893983260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11363716799950966136882) (lf 16577003528) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951430) (lf 5903651734897633214476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 7305703374689027883040) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 954870336271843392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 15972884590) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 8781695091172493295628) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 8781641061171104284708) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 8265105198911463276568) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197630113) (lf 8781280757807751200776) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 120956614574106) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879440521) (lf 3244397) (lf 11879440521) (lf 11879440521)) (node (lf 61026049777679) (lf 9298113870836938735660) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053962173398220994) (lf 8781496930589865377800) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1144045712696983726) (lf 140752253354076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143888236557) (lf 109964250382376) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 1112479277309526028) (lf 2023609) (lf 2023609)) (node (lf 1549291054145634328) (lf 8781370831999322030092) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023655) (lf 9445615759235775758368) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516225560) (lf 963886881576763476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899516968988) (lf 882803944261713956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 6493947546356924235790) (lf 1843297) (lf 1843297)) (node (lf 8658083905) (lf 8560280138883256778800) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 7084360458003596869660) (lf 128104984289445) (lf 128104984289445)) (node (lf 1459221259480481796) (lf 90169080578056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 96768029491236) (lf 8121032745) (lf 8121032745))) (node (node (lf 945853788618670227) (lf 3473785) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131403384938639) (lf 9298167918430513791028) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 8191345235418162102280) (lf 14966972615) (lf 14966972615)) (node (lf 1056849) (lf 8781388854094412939290) (lf 1056849) (lf 1056849))) (node (node (lf 103914654638221) (lf 1035935128222482476) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 12013649934) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 8191147079233580695564) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 9445732852826087604256) (lf 17114833147) (lf 17114833147))) (node (node (lf 15101075617) (lf 1144037463741677664) (lf 15101075617) (lf 15101075617)) (node (lf 139100905971885) (lf 135801497845808) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 7305649321597894688782) (lf 8657838161) (lf 8657838161)) (node (lf 141303956119745) (lf 8560181070686570725444) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 1153030364848586822) (lf 286727)) (node (lf 125906229436579) (lf 9150341748868272947224) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 1153030368271532102) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 8117450176030667472910) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 128654538801314) (lf 1135017067864358942) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489772093634) (lf 9445426594857286320136) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 108864268189756) (lf 1007723) (lf 1007723))) (node (node (lf 10330428900450345598984) (lf 1116999920173121560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953460905) (lf 1117015866312949856) (lf 12953460905) (lf 12953460905)) (node (lf 134705007206597) (lf 87970325725196) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 8560289133987883630618) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326811) (lf 1116999922052169780) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819341499) (lf 13288529990) (lf 12819341499) (lf 12819341499)) (node (lf 139103322218653) (lf 990868890010124300) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 8781532974780047196196) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 873787397950718084) (lf 3211553) (lf 1153052355081388112) (lf 873787397950718084)) (node (lf 3154452519) (lf 7084387477402337886232) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 76974940848136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099004218327990436) (lf 8560289127390813863950) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9961593105863866925062) (lf 3293533) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686285) (lf 6862999537914772619308) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 9445471630853560107016) (lf 876635) (lf 876635)) (node (lf 8523735147) (lf 122059079008326) (lf 8523735147) (lf 8523735147))) (node (node (lf 102815008792731) (lf 878307491057238046) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571364) (lf 792708304630841352) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 693631313797922828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 8560081971703559094304) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 1035935129564659776) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 891811142845382682) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 87970459942926) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 8117450194722365145136) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 9298167903037351002136) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595480224) (lf 6493893499862860808200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 140747824168986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587981) (lf 3375473) (lf 11879587981) (lf 11879587981)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 120960037978252) (lf 8781532959386884407304) (lf 120960037978252) (lf 120960037978252)) (node (lf 9372022478413690945710) (lf 130857453863016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069837) (lf 1035935127954047016) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 135799081926668) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 7231862344203410636812) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 9445624766435030515744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677910173) (lf 1117009268907638868) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 90165322604580) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051105) (lf 6493974567954688507918) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658034785) (lf 8781695110963702595632) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521225897) (lf 1026930676673052700) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377215173) (lf 108860778528776) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 11006509092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 1026930678686318650) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972559) (lf 8560289124092278980616) (lf 14966972559) (lf 14966972559)) (node (lf 8657707057) (lf 792718202181648410) (lf 8657707057) (lf 8657707057))) (node (node (lf 846764701413228684) (lf 878300895061114926) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 98415820800014) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 7305757406889440149516) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 6936768495413189017636) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 1144039662764933220) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 1071953475719815216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 8560027918612425900046) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124213952) (lf 999906875724660804) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 8781650087062056714310) (lf 548899)) (node (lf 99517145063557) (lf 900814493674995736) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325179) (lf 127555362160720) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 891790796914212878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1206980094170578948) (lf 3178833) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417261) (lf 7896071247040891846696) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 8117288043145546956808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925347) (lf 127555966140476) (lf 1925347) (lf 1925347))) (node (node (lf 87971199107208) (lf 878297595318222876) (lf 87971199107208) (lf 87971199107208)) (node (lf 417827) (lf 9150593983432754987092) (lf 417827) (lf 417827)) (node (lf 134154714497220) (lf 107761535320076) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131109) (lf 6936714450018637217824) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 109964250529850) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325083) (lf 2023504) (lf 12819325083) (lf 12819325083)) (node (lf 8265136760400524181660) (lf 1152998479011381260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606975676) (lf 8191246171619522560036) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8781695135152958406748) (lf 4630585349)) (node (lf 15503532199) (lf 963880281621315608) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 6493884492663606050824) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 9445777878926756741134) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745222791) (lf 3277151) (lf 11745222791) (lf 11745222791)) (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794253) (lf 8117360100739585015816) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 14764703824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194820755) (lf 1026927928028200990) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098981675319574692) (lf 891787500996575240) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967255) (lf 6051252709085342334988) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 8117414157129253093408) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 116561655914580) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 999897533902471194) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 107761669537806) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 891809488611885104) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678582280) (lf 9150341751067296202780) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 581699) (lf 639585919246123016) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 107762877497376) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96767761825932) (lf 3539313) (lf 96767761825932) (lf 96767761825932)) (node (lf 131403519221927) (lf 1117002670428586030) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 8560181037701221892104) (lf 7449747535) (lf 7449747535)) (node (lf 909361) (lf 6936696432321592819738) (lf 909361) (lf 909361))) (node (node (lf 51131384602653) (lf 878297596391964716) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023591) (lf 999876091076919308) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 8191093036038052151308) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 1071944679627030560) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813401) (lf 1008923977362178134) (lf 10805813401) (lf 10805813401)) (node (lf 139100906021037) (lf 999897534573559844) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 8117288046444081840142) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002337) (lf 8781532987974186729532) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8560118009301034123428) (lf 9150611967044938924060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 127552476479496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 130852890460196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 4362477615) (lf 1008916280579457088) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 9445804897225986129928) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 882790194729222170) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282853224588) (lf 954870335063883822) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416622745) (lf 1112519959374577678) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 7305793435686459179020) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 8117360116132747804708) (lf 16846119099) (lf 16846119099))) (node (node (lf 1859747) (lf 1135043458626453624) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 1112519962461585468) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 7305703364793423233038) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 8191345268403510935620) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1044956066809086032) (lf 1335429)) (node (lf 125906229436549) (lf 9150359763266782461976) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 140746078945331) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 8781541969884674048014) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11610988677) (lf 3342673) (lf 11610988677) (lf 11610988677)) (node (lf 4094042157) (lf 1117002670025932840) (lf 4094042157) (lf 4094042157)) (node (lf 128106595131529) (lf 9445453616455050592264) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389484645) (lf 13153992772) (lf 8389484645) (lf 8389484645))) (node (node (lf 101165808427144) (lf 109964250284060) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466531) (lf 9298276029010826690656) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 122055186694156) (lf 6376054855) (lf 6376054855)) (node (lf 8389566517) (lf 8117306070738196004896) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218043535) (lf 1116999922454822970) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 15570722920) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 9445723834631716569100) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 999889283538616356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3408169) (lf 9445777922907221852254) (lf 9463472261)) (node (lf 15503515783) (lf 1144024266716463128) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 630578719991365640) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777063) (lf 103364428267546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722761) (lf 3408231) (lf 9597722761) (lf 9597722761)) (node (lf 846773498580074636) (lf 1008916279237279788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 7231970428395444469768) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 17180917840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 981886983952629915) (lf 878296496611885096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 806222408020246540) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 720652911562194956) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 8117450185926272122912) (lf 974951) (lf 974951))) (node (node (lf 53328528777241) (lf 126457260564582) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 882793492458659872) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 122055320911886) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 999895880608383024) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 8264916049926136627228) (lf 128104984289447) (lf 128104984289447)) (node (lf 1859779) (lf 8781289765007005958152) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 122056528871456) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10109185075051814371347) (lf 3375481) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16040452263) (lf 8264979113515059462196) (lf 16040452263) (lf 16040452263)) (node (lf 5302181903) (lf 999873890375827464) (lf 5302181903) (lf 5302181903)) (node (lf 7449747505) (lf 7231862351899992031258) (lf 7449747505) (lf 7449747505))) (node (node (lf 121506840682651) (lf 109964250415148) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 1071933685114978316) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 7231916387398939181068) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 8781641058972081029152) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454621) (lf 1144031966183538774) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 891809487940640816) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321697) (lf 9445453619753585475598) (lf 6510321697) (lf 6510321697)) (node (lf 141304358772929) (lf 8781695117560772362300) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001325703) (lf 3260741) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7822194193255813709854) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504854511682) (lf 6936669400828223897608) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 108863462883376) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429642887) (lf 878296495538143256) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 9150593972437638709312) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 6493893502061884063756) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8191246166121964421146) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 1135014320159031342) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 16577232932) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 8560172032700990390284) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067517) (lf 7305757420083579682852) (lf 8658067517) (lf 8658067517))) (node (node (lf 55528357437477) (lf 7084252369413516525592) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 107764152664132) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652128) (lf 8560081961807954444302) (lf 140752589652128) (lf 140752589652128)) (node (lf 3383707) (lf 8781650085962545086532) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 999907975236288582) (lf 548869)) (node (lf 88255274414894044227608580) (lf 7084306412609045069848) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 1112519962998456388) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 8781496933888400261134) (lf 15369789603) (lf 15369789603))) (node (node (lf 13490135177) (lf 3227975) (lf 13490135177) (lf 13490135177)) (node (lf 15772016803) (lf 1008916278297755678) (lf 15772016803) (lf 15772016803)) (node (lf 127008023060679) (lf 8191047997842755108872) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 130853695766576) (lf 1925227) (lf 1925227))) (node (node (lf 2214797321) (lf 1008913529116033048) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 1008923977697722454) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 8781289767206029213708) (lf 6241820741) (lf 6241820741)) (node (lf 2056403) (lf 1071941381092147226) (lf 2056403) (lf 2056403))) (node (node (lf 52231030431759) (lf 954870335466537012) (lf 52231030431759) (lf 52231030431759)) (node (lf 1531963) (lf 16577495108) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8560181039900245147660) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768189) (lf 882795692287361060) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1335443) (lf 3277083) (lf 1153043558988234832) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862469153) (lf 1071984262649856104) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099005867797004484) (lf 1152999578523009038) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 4094009357) (lf 9150548923247225389096) (lf 4094009357) (lf 4094009357)) (node (lf 127556839325832) (lf 8117306057544056471560) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389435437) (lf 140750642741316) (lf 8389435437) (lf 8389435437))) (node (node (lf 85232590957989897477251082) (lf 1116999920441557020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716797751741530148) (lf 806229004821676040) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553951382) (lf 6051225687487578062860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 792721500716531744) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104910) (lf 963877535526600768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 16577839214) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 9445777877827245113356) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 8781650068370359042084) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 9150548914451132366872) (lf 57727649128485) (lf 57727649128485)) (node (lf 7121298999747529801888) (lf 9445363544462503018504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394310) (lf 122056126218266) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587983) (lf 3309933) (lf 11879587983) (lf 11879587983)) (node (lf 11142112670088899641358) (lf 9150548925446248644652) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738501) (lf 882780299124572168) (lf 14832738501) (lf 14832738501)) (node (lf 1076488969238724782) (lf 127558247841886) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 33537319477275) (lf 954870334661230632) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 891789696731340812) (lf 1564851) (lf 1564851)) (node (lf 12691900407449786155032) (lf 9445453618654073847820) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023639) (lf 891800692518862880) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516209176) (lf 1008922877850550356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187765) (lf 1112496871106445348) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 693632413309550606) (lf 6510338141) (lf 6510338141)) (node (lf 8658067577) (lf 8781641067768174051376) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 7084387479601361141788) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 96766150443016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835916005) (lf 103365099356196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 131404458745999) (lf 8265006138411358617658) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 8560280116893024223240) (lf 16040714439) (lf 16040714439)) (node (lf 1056817) (lf 9445471640749164757018) (lf 1056817) (lf 1056817))) (node (node (lf 121506840682637) (lf 1116987273641484332) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 806241099852414990) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 8560081960708442816524) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8781695102167609573408) (lf 16980599019) (lf 16980599019))) (node (node (lf 8265006124671624773784) (lf 1035953271707844708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 1112510066051481648) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510223393) (lf 738668409583337486) (lf 6510223393) (lf 6510223393)) (node (lf 1157564759124410592) (lf 8781541999571487998020) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 8191345269503022563398) (lf 548871)) (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 1153057307581481030) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8560172033800502018062) (lf 1876069) (lf 1876069))) (node (node (lf 122891) (lf 3195211) (lf 122891) (lf 122891)) (node (lf 128655344124076) (lf 9298167906335885885470) (lf 128655344124076) (lf 128655344124076)) (node (lf 7896134315035445444742) (lf 6051252706886319079432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 12617121852) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520954929289) (lf 1135014318682636312) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 1117018065336205412) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364932) (lf 90169349013516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 8781650062872800903194) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 1135014320561684532) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107355) (lf 655411) (lf 12685107355) (lf 12685107355)) (node (lf 121510330736797) (lf 999876089399083020) (lf 121510330736797) (lf 121510330736797)) (node (lf 141304224522429) (lf 9445615761434799013924) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3244321) (lf 8560289170271767347292) (lf 1089541)) (node (lf 6912548903) (lf 900825488791437336) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 5682227753418909384712) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099005867796758692) (lf 8781650056275731136526) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9961593105864873598986) (lf 3342685) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684992677) (lf 7084360466799689891884) (lf 12684992677) (lf 12684992677)) (node (lf 12175328519692063621130) (lf 7231916385199915925512) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8523735143) (lf 127556637229126) (lf 8523735143) (lf 8523735143))) (node (node (lf 120407194837147) (lf 109964250300446) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759972) (lf 882803942382665736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272597) (lf 8117261023746805940236) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 8781442900588476366880) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 1116999922857476160) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 98416626106394) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424395685918) (lf 90169483231246) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824383) (lf 8191237171017337569328) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933327044768) (lf 6936615357632695353352) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 90170691190816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587977) (lf 3441009) (lf 11879587977) (lf 11879587977)) (node (lf 12819243183) (lf 954873083842953262) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 9445615746041636225032) (lf 1695823) (lf 1695823)) (node (lf 909417) (lf 140753058660456) (lf 909417) (lf 909417))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 1112510063635562508) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 7305649320498383061004) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283577) (lf 990879885126402080) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805829785) (lf 1135023667417153620) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665309) (lf 98417297195044) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 6936696425724523053070) (lf 6510338129) (lf 6510338129)) (node (lf 8658034753) (lf 9445777897618454413360) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 1135017067730141212) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 9127460872) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 120957285662756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 3288719405) (lf 1135017069743407162) (lf 3288719405) (lf 3288719405)) (node (lf 16040714383) (lf 8781650052977196253192) (lf 16040714383) (lf 16040714383)) (node (lf 13577380159482652917808) (lf 8560081968405024210970) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 990879889489084556) (lf 878304193596047406) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639513) (lf 135799216144398) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 8117414146134136815628) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 7231916400593078714404) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351843) (lf 1117019164512288870) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401697948) (lf 1071953476324278320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025212065) (lf 8781388847497343172622) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564758855778496) (lf 1044942872669454404) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 8781695123058330501190) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 7822194189957278826520) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 127551335628880) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 8117459183229922230286) (lf 6778560549) (lf 6778560549))) (node (node (lf 1206988890263601156) (lf 3211601) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 963880282695057448) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 8191075019440519381000) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 130854501072956) (lf 2056427) (lf 2056427))) (node (node (lf 101165808427158) (lf 878300893853155356) (lf 101165808427158) (lf 101165808427158)) (node (lf 417811) (lf 8412724221582542372950) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 108861046964236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131093) (lf 7231862355198526914592) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 954870335869190202) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845856923) (lf 14765416540) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811344028) (lf 8191345237617185357836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606779068) (lf 8781541981979301953572) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 9445777921807710224476) (lf 2483134469)) (node (lf 11745419427) (lf 1008916277895102488) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 6936606350433440595976) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 87971265249306) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11745353871) (lf 3318163) (lf 11745353871) (lf 11745353871)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925325) (lf 8191147077034557440008) (lf 1925325) (lf 1925325)) (node (lf 110621361574202983892762670) (lf 14898937936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120409073901723) (lf 1116999920575774750) (lf 120409073901723) (lf 120409073901723)) (node (lf 466983) (lf 1044909887320383496) (lf 466983) (lf 466983)) (node (lf 6510272537) (lf 6493974566855176880140) (lf 6510272537) (lf 6510272537)) (node (lf 9298276040562678857908) (lf 8560136014899087638560) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793625) (lf 117661167542358) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 1071955127940530202) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 108861181181966) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881518900173848766) (lf 8117459201921619902512) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678565896) (lf 6641602571436743295004) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1614019) (lf 8117206978352254140424) (lf 1614019) (lf 1614019)) (node (lf 57731273498665) (lf 108862389141536) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96767761825928) (lf 3391859) (lf 96767761825928) (lf 96767761825928)) (node (lf 131404458762415) (lf 9150593962542034059310) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465167) (lf 8781541966586139164680) (lf 5436465167) (lf 5436465167)) (node (lf 7449944145) (lf 8117288053041151606810) (lf 7449944145) (lf 7449944145))) (node (node (lf 51131384569869) (lf 878300894926897196) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023575) (lf 1112516660705427468) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 8560027917512914272268) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 1153009474127659040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677893785) (lf 1026938375871692886) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021021) (lf 1071946879254511652) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 8191075022739054264334) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002305) (lf 8117459208518689669180) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188972293469052932) (lf 3178821) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8560081976655523119240) (lf 9298185919634883772444) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 130851011411976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 140748495257636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 3288703017) (lf 1026930679088971840) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8560172040397571784730) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1026927929101942830) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 12013748250) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 882782498147827724) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 8191147092427720228900) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 891820483057057843) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095008) (lf 792711605111881742) (lf 123709958095008) (lf 123709958095008)) (node (lf 3252619) (lf 8560280149878373056580) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 1071977664975962192) (lf 1597573)) (node (lf 6641602578041397330052) (lf 9297933715856727310360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260897) (lf 140746079264848) (lf 35738356260897) (lf 35738356260897)) (node (lf 134705812644037) (lf 9445624756539425865742) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11611119757) (lf 3211609) (lf 11611119757) (lf 11611119757)) (node (lf 3288702989) (lf 7896161319033439420456) (lf 3288702989) (lf 3288702989)) (node (lf 127556839325892) (lf 6493992579054663139336) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389484589) (lf 120959433146436) (lf 8389484589) (lf 8389484589))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 9372063005305799114848) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 127552744914956) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8191093047033168429088) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 1135014320964337722) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 16577790056) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 8560289126291302236172) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 1044925280483409956) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 7896161310237346398232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728417) (lf 8117197971152999383048) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608413863) (lf 107762474844186) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805698701) (lf 3424615) (lf 10805698701) (lf 10805698701)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 7305757404690416893960) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983818403986) (lf 878297596123529256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 12013633548) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 8117288045344570212364) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 8191237162221244547104) (lf 974935) (lf 974935))) (node (node (lf 10625612834976808796184) (lf 136352865214584) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 882793495881351200) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 127552879132686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658083965) (lf 1044931877553176624) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 9150359765465805717532) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 9445372551661757775880) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 127554087092256) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 9297996781644673400884) (lf 12819226767) (lf 12819226767)) (node (lf 7449862223) (lf 1044909887320621064) (lf 7449862223) (lf 7449862223)) (node (lf 1056873) (lf 7305649328194964455450) (lf 1056873) (lf 1056873))) (node (node (lf 103914386186381) (lf 954870334929666092) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 1112519959240359948) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 7305703363693911605260) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 9445723845626832846880) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329817) (lf 1026943873429831776) (lf 12953329817) (lf 12953329817)) (node (lf 106115557073053) (lf 891809491229130800) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 6493992582353198022670) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751841) (lf 891820483728162884) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468579) (lf 8264916051025648255006) (lf 11745468579) (lf 11745468579)) (node (lf 12027664488512300269574) (lf 7231817306008113594376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1049465172316979368) (lf 11811815472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 9298167925027583557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 7231763265011608305676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 8560181047596826542106) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 1144021519413788718) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 12013928496) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 9445615748240659480588) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566557) (lf 8117414159328276348964) (lf 8389566557) (lf 8389566557))) (node (node (lf 55528894308389) (lf 6346391613663047041048) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 999906881429028932) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 8781442890692871716878) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 8781695121958818873412) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 1044943972181082182) (lf 90119)) (node (lf 95119098552483) (lf 900812294651707416) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 108863664291910) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 7305793436785970806798) (lf 15772475619) (lf 15772475619))) (node (node (lf 13490266249) (lf 3260743) (lf 13490266249) (lf 13490266249)) (node (lf 15772115119) (lf 1026930676807270430) (lf 15772115119) (lf 15772115119)) (node (lf 118210990497927) (lf 8559982879317617229832) (lf 118210990497927) (lf 118210990497927)) (node (lf 909419) (lf 140749300564016) (lf 909419) (lf 909419))) (node (node (lf 3825475609) (lf 1026927927625547800) (lf 3825475609) (lf 3825475609)) (node (lf 11879686313) (lf 1026938376207237206) (lf 11879686313) (lf 11879686313)) (node (lf 7852499029) (lf 9445372553860781031436) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 8560280126788628873242) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 963877534721294388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11585104751533025091634) (lf 13288128563) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 8781541968785162420236) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 8117450188125295378468) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1071984262045827152) (lf 1597587)) (node (lf 8412526040113757855876) (lf 9150395792063801491480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288241712) (lf 1112519965414375528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099005867797004452) (lf 8560280120191559106574) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9961448981879698046982) (lf 3244381) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879686309) (lf 9150593959243499175976) (lf 11879686309) (lf 11879686309)) (node (lf 127556839309448) (lf 8191093033839028895752) (lf 127556839309448) (lf 127556839309448)) (node (lf 1639378441198141484) (lf 13288210502) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447589) (lf 806234502379896840) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 6936669403027247153164) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 8117360113933724549152) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 1008913531800387648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 806234503587856410) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 9445804899425009385484) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887615) (lf 7305793455477668479024) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 882795696314450053) (lf 3457327) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 31338833158153) (lf 8412724187497681911832) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595545776) (lf 78074452492296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 127553684439066) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805682313) (lf 3285391) (lf 10805682313) (lf 10805682313)) (node (lf 11142328850567662002214) (lf 9150593961442522431532) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 8191237149027105013768) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696787118) (lf 130856782774366) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129505521691) (lf 963877533915988008) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 891811141905858572) (lf 1466535) (lf 1466535)) (node (lf 1549304248956272664) (lf 6493992581253686394892) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2039929) (lf 8117459193125526880288) (lf 2039929) (lf 2039929))) (node (node (lf 88521357631641) (lf 1026937276360065108) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187757) (lf 891811143516471332) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 9445426598155821203470) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067553) (lf 9445723854422925869104) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 9150422815860589019164) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 103363220307976) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 107763145932836) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 9298023806540972556346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 8781641045777941495816) (lf 13893165199) (lf 13893165199)) (node (lf 663601) (lf 7231916395095520575514) (lf 663601) (lf 663601))) (node (node (lf 121508719763613) (lf 1116999921515298860) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120705081) (lf 846775145766289422) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 8781442889593360089100) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 9445777888822361391136) (lf 16980599003) (lf 16980599003))) (node (node (lf 1335331) (lf 1117018065000661092) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 999897535378866224) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838113) (lf 8117306060842591354894) (lf 8657838113) (lf 8657838113)) (node (lf 1157564759124410560) (lf 9445624786226239815748) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8560280150977884684358) (lf 286739)) (node (lf 95119098552453) (lf 6862963498122637312024) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 122057803939920) (lf 12819325103) (lf 12819325103)) (node (lf 7047258181) (lf 8781532962685419290638) (lf 7047258181) (lf 7047258181))) (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 128655344107682) (lf 8486276985408123666472) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486430125394151096454) (lf 6936696422425988169736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 120958896275516) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349897) (lf 878288799225069596) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 8265105231896812109908) (lf 434227) (lf 434227)) (node (lf 120960574963908) (lf 96766418878476) (lf 120960574963908) (lf 120960574963908)) (node (lf 2007157) (lf 9445777885523826507802) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845873339) (lf 1466448) (lf 16845873339) (lf 16845873339)) (node (lf 139103053717661) (lf 1044912086343876620) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 891802891542118436) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3277089) (lf 8781650099156684619868) (lf 872488965)) (node (lf 6912598055) (lf 8265006119719660945432) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 5903588682303826657288) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 9445732842930482954254) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044522893318) (lf 3162463) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611185293) (lf 8264952087519248678956) (lf 11611185293) (lf 11611185293)) (node (lf 1695949) (lf 7305703361494888349704) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 130855172161606) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073885339) (lf 963877533244899358) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098981675520925874) (lf 891787497708085256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120885333) (lf 8191048000041778364428) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 9445525687243228184608) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 1135014321366990912) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 135800021450778) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 96766553096206) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8560172052492199690288) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3473717) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582308) (lf 8412471988117571960860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 7231763262812585050120) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 96767761055776) (lf 1908841) (lf 1908841))) (node (node (lf 87970460827784) (lf 3457393) (lf 87970460827784) (lf 87970460827784)) (node (lf 11879702671) (lf 963880283097710638) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 891787498379329544) (lf 5436465223) (lf 5436465223)) (node (lf 1056879) (lf 140753461313646) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477261) (lf 1135014319756378152) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 999876089398845452) (lf 2023615) (lf 2023615)) (node (lf 6376087579) (lf 738667310071709708) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 999887084515360800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953329823) (lf 1144030866671910996) (lf 12953329823) (lf 12953329823)) (node (lf 139100906021045) (lf 90167940087844) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 7231844330904412749838) (lf 6510338081) (lf 6510338081)) (node (lf 8657838145) (lf 7305793462074738245692) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188963496369373188) (lf 3473729) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128105521160329) (lf 9298122869240100470812) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 120955406614536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608430249) (lf 122056797306916) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 9298167921729048674362) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223439) (lf 8781695088973470040072) (lf 6510223439) (lf 6510223439)) (node (lf 958563) (lf 8117414153830718210074) (lf 958563) (lf 958563))) (node (node (lf 990895282853224602) (lf 878307492130979886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526453) (lf 999897533097164814) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 8560136003903971360780) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 7305703376888051138596) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 1135033563021803622) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 1112519961656279088) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490593) (lf 9445471634152094990350) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157563659344150720) (lf 1071964470836330564) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 9445804931310846591046) (lf 1106053)) (node (lf 125906229502117) (lf 7895981166252251250712) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 130853897093200) (lf 17114325167) (lf 17114325167)) (node (lf 128108474425541) (lf 8191246159524894654478) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1206988891270258698) (lf 3244369) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288703013) (lf 1008916278968844328) (lf 3288703013) (lf 3288703013)) (node (lf 110514274869385) (lf 8560009900915381501960) (lf 110514274869385) (lf 110514274869385)) (node (lf 876645) (lf 140750105870396) (lf 876645) (lf 876645))) (node (node (lf 101165338640520) (lf 878304192388087836) (lf 101165338640520) (lf 101165338640520)) (node (lf 1482931) (lf 9150593984532266614870) (lf 1482931) (lf 1482931)) (node (lf 134155184283844) (lf 9395896332) (lf 134155184283844) (lf 134155184283844)) (node (lf 8121131061) (lf 7305649331493499338784) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 1026927929907249210) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 14899634270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 8560280119092047478796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139548161054572732) (lf 9445624768634053771300) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9445804943405474496604) (lf 4630618117)) (node (lf 15503515811) (lf 1117002668952191000) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 7231754255613330292744) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608643271) (lf 90170288537626) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 13892968591) (lf 3342687) (lf 13892968591) (lf 13892968591)) (node (lf 103915728511117) (lf 8265006130714777223212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695939) (lf 8560081958509419560968) (lf 1695939) (lf 1695939)) (node (lf 140203773485287) (lf 15570108496) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 837756402579759250) (lf 1135014319085289502) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516135) (lf 1044909888327450632) (lf 516135) (lf 516135)) (node (lf 8120885273) (lf 6936696424625011425292) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 8781496943784004911136) (lf 991351) (lf 991351))) (node (node (lf 53330676293663) (lf 123158725681248) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 1112519960179884058) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 9530114062) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 8781541988576371720240) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 6862963500321660567580) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 8190993954647226564616) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 10738073632) (lf 8121032807) (lf 8121032807))) (node (node (lf 96767761809544) (lf 3424627) (lf 96767761809544) (lf 96767761809544)) (node (lf 131403519221903) (lf 9298167915131978907694) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 9445624753240890982408) (lf 6375989319) (lf 6375989319)) (node (lf 7449944113) (lf 8560009910810986151962) (lf 7449944113) (lf 7449944113))) (node (node (lf 88521223397517) (lf 878304193461829676) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 1071933684510515212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8781388846397831544844) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 8191345248612301635616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953329821) (lf 1117010368419266646) (lf 12953329821) (lf 12953329821)) (node (lf 106115557138605) (lf 882803945067020336) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321745) (lf 8560009904213916385294) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969569) (lf 8781541995173441486908) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10268778631) (lf 3195205) (lf 10268778631) (lf 10268778631)) (node (lf 8560118005452542083208) (lf 9150620974244193681436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 140746616209416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 103365904662576) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 4362477613) (lf 1117002671636545600) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 5903597691702104670220) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 891797393983979546) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 1035935128356700206) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 12013797408) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 8117450174931155845132) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 8781442902787499622436) (lf 2072701) (lf 2072701))) (node (node (lf 55528088969251) (lf 1144052856904466556) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 891820490371940420) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 8117360104038119899150) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 8781641078763290329156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1153042459476590672) (lf 1204359)) (node (lf 8412526040113757855906) (lf 900815593186639896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 999920075568562268) (lf 35738222010401) (lf 35738222010401)) (node (lf 134705812644005) (lf 990869989521752078) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13758603405) (lf 3227993) (lf 13758603405) (lf 13758603405)) (node (lf 33538124849165) (lf 8265096200508301541416) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514207752328) (lf 7231862342004387381256) (lf 110514207752328) (lf 110514207752328)) (node (lf 1024101) (lf 122058944790596) (lf 1024101) (lf 1024101))) (node (node (lf 32437673631771) (lf 963877533110681628) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 806221308240166920) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 130851279847436) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 8781388857392947822624) (lf 7852433461) (lf 7852433461))) (node (node (lf 7010483411371519295630) (lf 1144021520219095098) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 15972810803) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 8781650055176219508748) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711701987074490430) (lf 1071946878650286116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 8190984947447971807240) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 108861986488346) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879440525) (lf 3539303) (lf 11879440525) (lf 11879440525)) (node (lf 26941189316623) (lf 8265096202707324796972) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925315) (lf 8117414143935113560072) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 127558113624156) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981886983952621714) (lf 878300894658461736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 16577036300) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 8191075021639542636556) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 8560172043696106668064) (lf 2040055) (lf 2040055))) (node (node (lf 10625756950164884652056) (lf 138551888470140) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899919622172) (lf 87966299349024) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918370892693662) (lf 130851414065166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083961) (lf 1071953475720052784) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 9297942725255005323292) (lf 101716705222821) (lf 101716705222821)) (node (lf 1459221260487139394) (lf 84671522357256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258153) (lf 130852622024736) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8265006135112823734324) (lf 16040583343) (lf 16040583343)) (node (lf 6375989263) (lf 1071931485487497224) (lf 6375989263) (lf 6375989263)) (node (lf 860241) (lf 738675006653104154) (lf 860241) (lf 860241))) (node (node (lf 121506572230797) (lf 963877534184423468) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 1152998479011143692) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 792710505600253964) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 8560289137286418513952) (lf 8389615675) (lf 8389615675))) (node (node (lf 15100813465) (lf 1117015865977405536) (lf 15100813465) (lf 15100813465)) (node (lf 139101174472877) (lf 96762392371248) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 6936714440123032567822) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751809) (lf 8117459212916736180292) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11342520453) (lf 3342661) (lf 11342520453) (lf 11342520453)) (node (lf 12550791341) (lf 8412490003615593103390) (lf 12550791341) (lf 12550791341)) (node (lf 12027736546106338197510) (lf 7305604282303086018568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150634525732254580904) (lf 120958090969136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 109964250251288) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 9371954901322555981888) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 990876586591518746) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165839) (lf 878304193998700596) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622825) (lf 16577331248) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 891789697402585100) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389369917) (lf 8560136017098110894116) (lf 8389369917) (lf 8389369917))) (node (node (lf 55528894341157) (lf 6346436649659320827928) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 1044942877702815812) (lf 8523341883) (lf 8523341883)) (node (lf 7181492323) (lf 7231970431693979353102) (lf 7181492323) (lf 7181492323)) (node (lf 3211529) (lf 9445777908613570691140) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p33285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b203ac4c5236501ce03a800100e546e628290f0a36f0d3422251b388aa46cc2c851b58a1614248d151b38a1614248d250ef8e8a43ba8d8c1ed044546be22d8693098546b634a91a8a35707cc01551a98d261c32410c82111ce20a28d3c2e122dd44262a891089063219c41851a5a346130a876c74521d9468e347868d0e1946860c8913ca33f10840e0519d8522008405c519ba25e0d5c3a787eea333404c80484dd2009404e26984d1202543462a8916521a216f28cbc5d90add46562ae813aa32707cc148513d8bde44f23d7c7af0b7946463d286c6a31f1c843cb5177808245da8c6c45b0e19462e3489186a31315448b65187855e42b28c2c1ed0511460e0f6821c90c723a4431518186f211128bfc5c90ae545f600c813ca2f71304148516b808207b48b551798aba04fa408c867102145de15780a2a2eb1e843635173918e20ba8a1c6910522450c146517191d222928b7c6910d8d45b634884c2a2d70abc10e51698aa216f28b2c5510f4a45928b3c55122cb17ac2de516385c21a4485651618e561e4a8afc455098e010c3108472a2bb0e148adc691052145662ae8138a2af00bc04a51558e8a1d042e051538e8a1d042db5151833a105c05c514f83da00aa8a6c4b5095e452e31c86c4a293024c403880911ce23a441087ff0246002403851278322449a8a3c02f00e145161c6813a904b231c412514383da0aea8a0c1ed052144fe2f28d38a27b1e942de513b807e022289cc7850f161c3289bc05f092e123a89ac725214944ce156913183da0882455c8c5115544be219844106ad44b618e831b005544ae2eb85e51ead44a631c8495091d449e17080b8909322d44245125831204e2891c1910b71448644d88ad09e212a42b8511f845a17f2462c8b51189447626380a2a237011423a45bf86fa04622ddc5bf097216ea88cc4bb098216e288bc0f50a49214e3a0841310a51ece3a087b2a22b0f4c3b48792a2270dfc13c51118eba1ce43de86b10f39443e18b8373065d443603788139026239c3fe510b86820cf40d451098bda165a448c8910959441e43b8894a20b00dc881c095220313c486ac81110ce226a860c40d088d145e39f85169003236440047598e7e1d62477d0d511dd230647488c0a0db1cfc8364389a1820c8a188c311023e0e2287fc86921fb23c447750fb8a9e060409150f9869a113287bd0e9012943d640a887791d221da879d05b100d43c622890eb806e43ac04945178cee145a877c0f921db13d429350eb88c243a6408886710fd439e44288d9102d2176478885ca1cb052c71e50e384661922870c1431c91437e0d28322a1bb1cfc3398752a1b7105c3625065849e0ce4832883886470c3c19150d9862e0f6c1b7872d065d435e0c08e34a1ab23c446d48d1a19e094a41fc8d1107d42de2d990b6a1a721b446fc8e111bd0cce18b8332a1a31d8c3c950cf907e234447150cd862e0dbc19741a5909a23720d0c1a1069a0692865c1bf2193202471dc8e9105521c671d814b1d1d1fe63fc8870a18f103422650c59e0e365c0a18f58a187180432450c190d62136476884c90a71dbc3d947fb8ff6214c19c50bf90da20f6470883c917323c445c48cf91a2233a85ec1511c6942ee3b1870ca17318ec1ab50b781fa0d5a40fc14b028639623fbc7f7103d42d618c87410ede1c32196c31706590cc618b8330a1671d7c1c3c311070d42c645c88f1107142be3b187b0a15b07b414550ab81d6045a854ca1b0a722852523ca190d42291a853c1eb0479429627a85128f33155c09c432b862e0caa3cac7990dee1e52851c74501e213d429250a18e7e1c8c52150998e7e426284fc72b0f2d42761fb842b21370ce48328868953f1cfc54f462d8e8608dc30486468c531bdc3828510889f18a437c862c823714146dc411382360d04089444b889e0cf4225509986fe1c943ab5097867a0d2c13b50958e5e1892849c37d04f1413e21f843106ad230e461887991b221e2552c37b0eb1227643b88e911392a8e021904e948b0b24423c339108a238442b448f88ae123a28bc37f0eb1143e28786fb0a2d192e468884684f708cc325427584ea0cfc13d4a4386fe1d5a520ca43148229142968a4895430e043ac4a9f87021d5a54eca9d154a2a9c2968aa0953b2a74551852f153d2a7629985391539290e51e8a430a5e28fa51ec5330a7228f2848c2390c02191a847c7230ea1423607c85b50832149438287b2a1170b44362508988a2183c01984628feb025440587f510f2118a843c36f089142164069083918e22a2840c4510c2a118a83fc4510c2a00e4231507d80620924038507b90fa20de45a8836a0f315643865077858241aa83ac55d098520d601a8835012b022c04a5073807241c6121906f80a201c2836c7210ea941ae04680aaa0d30de4226488191ce2202833c339109641964788852a0c7015c055505988321d8c82c5061900e417e4738812a0bb04341ab505b91ce208241ac2011016236441a50598e8216cc3e987b2a0af13a436450558e8608cc1ab505388261dbc1cb505189da02e2827c4c708e541361fc81b70855412e3a086bd209308e432650478466191a822c35b061e07fc1d68320a08703c4292504184d6096c1ab503f80ce124a81ec35b0736109a2fec5fd0c65081e103820f0055289e1ad8365144d2b2e39b873b1595) (ReplayFast.packedGroup 6 0x22cc443528f910647d4049528d91c21e94931528b8f4a16da944c773072d4a1e1ab928581e603dc015528382ea21d4940d05f015120964128819015149fe3bb86a6a4fb0aac908527b8c72122a83ac4e920e949e623892778e5e189a93ac5c50ae149ce02f802aa4e31304470526fa1461232936c031048601c2935d23308c549a628d87fd110211f2933c8a30ae149960259076a4c7130436051eb83de47aa44fc89f1175498611582c690d71d1c07f854490bf217c435525f8d9616ec317925d8a32120a92dc50508c149660f5802a91ef1534092486190c223da92bc4ab0ae5495630d86230e19494e2ae88e0a4a31c8c33286010c4d493e24d8474a49b1e943f5524b8c5e120a923d05b0a9a491c0915249903a23ca093d05b0a9a049c923c01110a9491611f8070a48700bc049524186e60d5a91fc691229713948a5523d809602a291dc29d22ad486e272848ca3d7186431a860aa38f012c03751b9809641aa8d3c4e700ca02e28d0c63b0479466602b91758a3611f28b2c2c120c5235e0c088d7227b002405451298c72123a88fc06510e543ee02b847ca1e3131491c50eb80be115c91550d189da467281ec02f2435404e27490d0947b022c87548f1811646e2476c451238d23ae04590f08feb11443fa48e989da47aa473c68f22e92386274913c91b313b48d047af89d21eba46bc08f21f5235639d911e918f1ccc28947498a7e28f22fec73b0bf918ce39d863288c31144230446588a2119222fc45108bd118e22884628e6f1cdc3a4479f8e721e7a3cec7390f39120e22984828253023c0944121811e0482093c08f024d0496047812488f7114c23d448188a6120223fc45308fd048e0478122815b02340564321861e0c82192c30f0649029e04680a6815f023405740a9811a02a223ec45308f922d61fa903c8127022c04940978116025a04cc08b013122864509198915f13b48d348a1899e404a439c4e52251219e274916490c321cc430484190e62102379c8e10de52076470881c9037219c40d485791d2215a00ac8e9002920ce4748832913f23b446a40db91da036a447c8ed11d5217e476885e908723c44214865916a2192446c8c71141222e46c889e910b2364442485591ce21523f8c8e70fe1216647388ae8de7235c37944ad911e12b242bc88d0959215644584ac8673216419c481d90ae0ce23f9c8550671036e40e80da802b1fcc00a47f18fe20052831c4db011a418a91cc03f08e544462019110a1c71d0c871511789f6445a857c741215d43761bf90dca237115488d50c38e86430a846c74121192a8639f8aa0a11f1cfc8474aa58e7e2a92521c73f148542463a1909084f71d0c13d449388ae124a245c457091540fe22b903e944f0d9c51347b78e821eda3d8c7410f6113f622c84fc8eaf1cfc3ab47538e7e1d4a3a8c73f0ea111c622a84708f6b1d043da40e3863a038a3aac73f0ea90cbe18b832e8c931d0c32450498e864122326c7430c9919163a18644a08b1c7482250478e86411a323c7430c8d124622b8490891b115c246460b88b6182a237c45508dd11de22a847688eb115423a447388aa11ca821c7452085148e3a285228a571d1429545258e8a1492294c7450a5148be22a922ea14319cc8504aa388aa2a8a91bc4ff0b2522ce46388b2a46b0a9c856523390ee1ffa918c2a7044134b613182209013025440488e91a5948be02284c50a16188c23b522d89ca130a900c555240148ae01e914ea4530e5438652278c0a00aa912c51b095a11f444688e91105232645a88c8a447185c30e870ca24713ac2a885ed2245488627680e785ae1b12055c057011a114c3ff8815110601bc03880a9015611f407384010456486a3fac037054618543fa521f8ed20a3a90ec05b00ba0d5a90dd14700de0da483252198672215c4708845058d485e27485510bda16e2858d0b1049d4856298806e900b219c402521382b61e62908c69105a20a2a907c4a9241b1dfc2b9520b80a2451a904c1050bb60712903c05123c1089e1338356843f089c00d821ea40b1ca43cb5203832a0d5a900c5530e1947fe01b87f4a3fb173c8cf5199a332135c26c9022915722ac353426f84de0d5a42dc33910e6216a8c7c7eb231e1fb2417d053234d208e47488229007200c41751fb855e458a8fcc3770889464e34991929c770d5c03182d90171229671d88a49e671a0c34086010c993bbe3a587ee9da71c843c94d279da634dc69381471ad93b4e769814302a23bba769cf3302963b4a8fbc7ff23eb23a440451f388aa011423951d1805e47428f8c29120a70c6482948a99152231c43d476d8eda1eca8a4c02f229147be19e8116a3db0b741ab51eb8f4e0b943634d2d8ffe01ba1cbc31908220e5a691cd23029e05140a98d2c9dab0b848284d239daa05540a68d229dab34f40a48ed4a3d317842b951e786320e5a8f2c2e10d220a2a293c7450a4d478e40488e90ffe4786082806ea3bf1a543864aed823e2bb28eec2af23b707b414751d98e9e1fb245ec8e11179475e348828ca3ab345c0aa8eb2a3a713d438651d1849641ba8e7c2bb05c21a448a048d591aa1bca8e6c0210441467617086912339472e8d7870ca39305147204803918e200a8e3c0370c1e1fd28e2c5db0ae1470e0828072a38305e48dfc5cf237b04140df51bba2e222528d9c455098a)) (q (ReplayFast.packedGroup 6 0x418aa01c6df0dc239f258bc6df1d192c4e36f86e11f752c468ad919306364802587c6bd0fc929060f284c1097215f43c487df0faa1b04a01874994821d2458785350a622c4a587cb110a762c5a3a4c53d0e9214dc5875405a0c62e22586c4bd004a008400d80fd04692c1e90e808895370aec13480d095332a6432f866316192a6654d865d15312a5632784a304f22c2458386611529500e3a185530aa214941a492010c7e148aa00c5550aae12e417080c528024a2405e9142a80307943c0919ca7ff1a6442a53fd82ea16e29fdd13d02454fe60a5854d02454fde8428570a7eb152c2688856a7e7015c23f459b8b9a13c22cac5950966166a9f8c5d709e14f968fa905f27ca024a9f7c037272d4fb64518572a7d7216443a44ad8d3e1a5c25653e988c222a42b853e7805e012c8dc80a9228e01bc20080e505d608ac81e53e5800202a29f1c4b509660e3409e8025051d4f86282856ea7bf014423e53dd8bae1414278910708c14f6e0a593d9806e024a85fc363217d4f5e1c6813ca7ab1bdc3aa53d38cee290a9e8c2390c8d08d6015912d046a0d5a85fc2530ecf42fc21547658eca1d9c26153cf870204629e6c4030f394f2e24c805f22514f2622a84c509854f1e26481650b254266850909908e94f163f687eb0e42290a8ffc45123fd4f0e3489234a7831d8c3e987908f03101c8f347198e3215b43c041db83b60f6422453bf8eba1e729dec71906ca0ec4191442987f210a2380c6f50e02144a9ddc12b072d4ee63b187b2a2ff152c8bf5365811a06042a79365015142c640591f510f242048588462a76f154427484c29a5b01140f686211a594ed601a82a301294ece0008092a56f025400592b6a7630a8c3088834a0af1e9482b53afa512456a9d6c2a703da13042ab8555215a0a3c16691e6a7570ad4051537782a24ddc3f953a988321eda44fc89f0c6542c602887ff110601bc038847f06d242c2427c83f109d4e9e2a89374a74b056c9d1c5570b254e8639b90d3084d4e7e2f5928aa73b4e649cdd0d50fe54e66017939782a2024a9cac801240d4e4e06d84f0a723155c09e51198f4a17ec88c528b89d24a2a940d2810ff912b625690830add4e3e39f867aa71b01143108476a71705d44335389a3ea4e2444a84f0a7130144403880b1102200423e853500dd4e1e9408892a70b177c0bb938389aa4dfc27853819036226a9bfc89320be48f29bec17701511fce2ef84f081b7201444d4015802a036c3f9537b8f4a16ea9bcc885112d4dde86a8092a37746ec2bb537589d616e29b9c54d10ad181622b86050c0200ac248848f09c6445a9b8c5eb0b2d4dbe27190a2a69f115c9a7536d89c6123a9b5d05f26b54da600f8088a6cf15740d3525b8066496a9b2c81b112143d687a8462a6ab1cc49aa52cd8d224b329b1c00b00e141ce0199072a68f153408281bf105620b441188010246000c9a353618ed2479a9afc03126494d7683d8200a6b320140385073a6b241ca99ec55b2679119601c861508c94d6e02b84db01514d663ff861510ee118a9abc81b25ed4d5610b832ca60b041498253538bb606fa9a8c5a90a3212329a7c4e523494d3616080aca0ef138483b534b86c21cda9a4c5970b261cac3b2870ca68f002403753458ede104c3d85343872a1dd284dd09b084d4d0694d92f7267f206c456533d8d2a130a99dc52d08f94ce60bb923ca60b012c9825337898e45da99ac2ab0145471628291c4a667146c2d453318a7a26b244ec0f90a5109be230889d0a85097612e826ea4cf153498c85cb20b6499a997c4dd10a94cb627e870c85c70b8c1728356a3db05d41c2812085b30b648f6532b833606741ab532989f6149a94dc5cb25354c9e9919206a29f115c032914ea64b481c028926989ae49a2991c7ff23ea490a28fc51f09f94c8628e84fca63f03fc0df531d841600aa98dd2cb0e194c660bc854f02454c5e030806306ad4c5602284b30ac2157c92a8476a407065c90150b1845a42c446a48218a9a05dc0918821037d4c4e02591e2a62320048f0530f8a9a05dc4128122a61b1fec41c8252947b13fc51e530b8f4a17ea984c64b058d4c1e0bf81bea60b05fc2e79303a5ee4c060df92ffa2e6206297ec0a5019d4bee3fe905f25ed4be601e808904c2034a97bc4df02fe02a297ac05709b605dc0a192f381524184049523183da48c2837c24920dd4bc608291c6a5df00dc30792d9a5b2024a976c69120e944a62729128a5d70a2c00d80a2a5d3204c03852e7852a0252972c1f30c154b8e39392c4a5c30a4c89852df85960a2a96ec4df030202b296dc4f90a214b668748462a5af1cc419952d588fe4b4e15e862f0d89229e44288a6a5a30b7405c52cf9016200490552cd85c20a42965c561072a04f2964c4df23714ab626f92aca58f07bc31b860aa58b0dd43aa52c3804a0882957c29504864abc90552c186ea0cba95fc47f21ce418a95ec5550aae479a95dc29504864ae68ab92b7a3ee451a95ac18901714ace2af870ca56347dc04a52afa3ee455a956c18101514aae8309062a55320548fa8096a54f012c03852a5839202e2951c4130ede1eda950c6010c8d4a7e27a8524a4cb1384932529d86e20cba94dc54b0ae14176087905ca4eb152c93a52999022024a94bc88110e9184e3098462a52b220423f5293881e479a948c5a9110f) (ReplayFast.packedGroup 6 0x47ac9729113161d01e60c6882f05a2011c0b2816709822c2c14782bb0b0229ac03c8aea96170c6c0f9920095d707b401e822294d7433419783750fdd290e01e85530aae12f425c805f21d644b407180f514d6480203cc2690982011c01e818d105e160403c92e514862c3a03cc4bd240201e4896482f84322c420c6c5570aaa011c0b3858120a61e043f5407f85c24a94010882f22b5011e03f940100fe02042a98557097a10f43c682ad056207942ca80c10162063457587330a160fb40718047050200aa575c2a905c20864588831924022baca014b05894a3374675941319a52bae26084b90c6a1b12543c6e71d6d10ce2528d9d1b0a146ca088d8e8433130425c82138e861d04365408185c2154c2ab84c105160a34010831b03e641440e792890f1a0fc42ca8733240242d439f87e880ff155c2a884332216020403f8a87251210f43c683f1043216541098ae98e660cc2543c07f010215442ab843322161304147828d063607b40f881f305a20b7c13981a906aa48043c4874b150d03de07b941f15370a941518f6a81ef507c687407f810215442ab843301ee01fc5748b0480ff15442ab8433010203dc885801b041e456c16d82d100fe09c207bd10b097a4a242088281055a0aa40d4835101ee03cc138807f0055020621985570aa212f40408aeb15361044140928503512a6e575808108662c143c48a9b0b292c162ab8551097a2a640d4835501ee03cc588827d00552a6e219857d15352bae04084330aae1544260821925120a3c146831b03e60b7c0d4835524022ba63c4859515371c94543c1cf0fdd08662ab8551097a10f43c683f107de165418b8733082206a41aa80f701e646ac90040818aa2155c219910b0982006c0409211051e4a2421e878d07e216543998a8715360cc2040c01b0866155c04082a905a24eba040c09b086615442ab801b15d606a407c82190f1a1654582855301a202045748512961318546aa4ae98e4a28ca10cc09b04322ba421985510aae006c57581a901f20d541a484c109724a248ad86bd057640fc972803d008a48043c485950e4a19ec2508a32843310cc2a8855700362bac0d483550692442c26084b904322bb490086010d8a0b4413f8be7087a1e3419883ec960b010c01f80d095db1e24397859495d310cc2a8855700362bac0d483550692130425c86c705a22bb43c68ae8814f012c0534aed898212e436085510aae442c2ca87e50e4a502c9004aeb882a10448ad4a3787ee0bbc11590be946728cc5758a350a6628da575c5370a6a2c2a519cb05146614fc5844ae981360aec54dc03d01a12a661a7841516212a2e26a80ac950f1304259917701360cc414783f1251102be02b84db015d29ae31f903e948310f43f74441a20e117a219ca410b2a2ba439787250dfa1bd40f285570aaa10f43c08443086611042a985510fca2a6c35e915b2286009401081ed03e2031c1ab827101fa148c31c848515325024545869f14d62a1c08f8aea95172a2c5768a6c953729042ca8ae90e5e1c940f284430882130425984b90d8a0b6c54d9177018e09c433d940295371304520859515d21cbc392850b0dea13fc0f285570aaa10f43c084430866110458681ed051e508c54d86e12839508e0f285570aaa10f43c084c1088210cc2218a4115d21bd42ca850b161a07b4147829309fe343ca0dd0f71cf12c3626084b90d8a07942ab85550f02154c2a882bb051e2c3429180d12796165427f941d28461b84a0d86111cc5508ea0f8e791a1e50863fa8e62a83f0a7414b829b1a9150767418d1d1d420a7487b534b8e2e4d2a466c8df119943de01b90f708c1505e26084b9281b1d0c3a086c0a0e7130425980a300360a3a5d9c149012d019e033848e95d307945748bb3148216542ab8555087a1e0422184330882154c26084b309721f943628741057a0b6ca068b0d051e41cc8ee94170c164804a0e8a9b953619eaa0ec3170a2601141118473010e09e2a0bc1e51766130425c86c5057a110421987e50e822c3483985950aaa110c2a98211282e49542ca85530a25506e6879419a3fe39e2a0bd4190d02505aa0cc46b0a2541ce3f287410b2a079421e8443088212e415d80c7013609c4839903f091644bc384941908d618aaa0cc67b282f2df43708b9aa0e71304a0a920120e6182aa0ac4bd069201ac89650738b2a480430684ff20e6185ca015073a0e61b9c73d8daf20c6205443b845f1cf141ce6368e9b1d4e39ac8398e7ca81b2ecc3f287410aae155421e87810886154c2a884c1097a5034295834901f603d490081f3051e182c015821917cd50365d987e50e8216542ab8555087a1e0422185530aa2130425e84b9281a445c292834901f6480424781f3051e182c015846b0432113aa06c5530aa2130425e91170a4a0d2407d920103e647ac147802b17cf026c15d4bb3898212e43ec86c095d329040f285570aaa10f43c084410aa615443a18b11161e2ba429186390ead2ba60f284411482155c2aa843d0f021d0c5888b0f281e0af431784430aa2503490087570c722ecc5748c0716d6303c83184db00ae146c40b888509052ba657485cd0dce2f9a574ca69150a047c5744bb397662eb45d594138a3650462e68b04a81f19ac3ab540d8e862c44587940b8c6a1d5aa01d4031d6e1b9c74154099dda1b9c7815407a0be))) (q (q (ReplayFast.packedGroup 6 0x155c2a89289153220bc1708af080ef043403b80e3148510ae03e878d0f12121c04d85550aae130415d842b282e2c2a243c557098212e41688a6b105d10ae243828a84fb1cf454e8a8304560d8c17780e916564272126c22b049a092c21582c70c9621ba08bcaf715ea1984548410f959a2b4c2978ace8137031c03e878d008e15542ab809b23ce0d348f7409b80fa1e240c68047105e026c35e81dd0fd9026e2a88557008e01f43c4882f0b0241cc13e84b3031a032c8bb80c70afa01e403d85530982045c90092e50c1a026c0878c6d16a31b9c632410f821e27f41be9043097a038c015804901fe2d445448b678dce39e25a8ca891f523e141218a9c95e303b40d44a89806649ac5a8411786aa0d0c08b4a83950a2a242998a8283ab2bcc57b853315e101e603c857d00fb063402381dd0fdd01e60ea807d00f6063402385530aa212cc2c0878916ce01e4065917704ea410c5438e830dbe3dc4658824915392a1e3708a869623155c26084b916222da682986ca821f12f4075c0ef01d600aa03cc07b0f122d9c3f485530aaa155c26084b3097201e423b810f282e49525b3c4c104f229eea0b920080f31e242aa8557098212e400d804500f21d0c2438b1114d7414c363448785a20b7c15d91e7051d043e31381f30c0201e636086c520a601e203ec0470aa6155c25984bd021a00fc071810f08ee11c403e849b148600ac0f981d50f12189a0eac18d008e16540ea87ee821f155c2a98047021a038c01f810f00f606342be850b0fca12f43a087a716164874015407b808e12f418e831b00f629ac01f8077005501ee37e831900f6183441782e105a20af402380ff0aae15442438b6717f62dac6078bad0066012c53d4b6796ce1354025906b102e20045a886e717ad2d9e5b48b6f006613442e68463220e13c25a8c03300dd2cee1588e8c890f1bf418d84c106320a3c384807b0c4a0a4c41782e1057a154c2ab85511642031c9e585130fd22dd45a88b8317ce2dd459d848716cd2d465ba8b5117e2121e0a4848697cf4b7440a91f5167a2a6e01b809480f71bf418c882f05a20c6c260828f06760d2418b831d008e045c2a9807b15352d9626a906a961f012c886906a9537031c15d85130fd129ae535804694f701bc40992dc94d70cec1a4811693fb0b6c16f83568fd3059c3c685948c6b059c21e878d07d906360c6804707021cfc2a984c10eae18d40b3843d0f1a1fac2ca851304f2480485a831707d909e630b82788c6b063402383810e7e2c2c2aa8557097a18d40b280c7022e42ac1a680ef23ce00ac04d90728c6b0e043ab85530aa2410c39f8b0b0aae130425c86350ce21994362848b0d820b44829828f05c20a4c26084b90cca1b043e886c5057a1cfc2a982bb0c4229ac28981410b2918d61978b0b098209e4900831d06320d24417828f022e0b4403d82ba84f318d4972407b948601ec575418d808e1e2439281d30b2901fe36f8ea080f30a3c16882ba808f01e437c84b90982155c2aa804702ce059403f85810aa615440c682e904f20a744fe914320a6479c3f486cb069a0d2c068874b0c92038c292805f1486123424b8a9a93fb011c0a08279031a01e425c84c10aae15540b3807f0b0215fc2a882df23ce2f9c4fe8a7b161e1b9c3708b651d6d29ee14e874b0dce29ea4fecbe7008e059c2ab8279031a0a7403c84b900fe16044fe874b15352f9e02381670aae155416f91e7031a0ba403c81650b0215fc26084b3245e0aec147801b08ee1c8c4fe4b6583da187c147867b041a1cd213cc18d008e059413c4a43897a48aa13cc6e71a2d063603c84b9096613042ab804702ce059403f85810afe05042a8818d14861d2c3a6872704f2110c16893ad0fd6414c146915b0526006c23b8a9b1a2e2c4e36f8d1c953705042ab8551012e202c43c8a7b0dbe39c4750803521012a0636f8dbc94f729ec70492ef1c4129ee04b88071d6e29ec46b92ef1fd5235e82d905f09be235a53dd2ef1de509e673e8daf1a1e29ec1498a9b03da42b4112821f05b600f413c4a7b812e47d444a8a7b16263f2253dc4d50b35290e023858113fb075c3f7418d8aae12e4023816702ca01fc2c080790e46290c0c6857f13f91fa682987810fd127f62ab85511b5e3a0471c8d0f1cee1c8c30689fd054a48bca0c49fd83020aec54d89fc9487110c3f749fd950229ec29e89fc831b072c3f74079808e15fc0c68078840b118c83d8204831b1d1439f874880f3063441782d1008e05940b384c116160a3c15d807905260af425c855700fe05040688a4314d6500a586c03725b129ae26091eb0c42480459e8487890e00dc5c1420f81ea00aa03cc18d105e0b44023816502ce1304585828f05760a4c2c08a6b057a12e42ab807f0afe050403c820f0446005c0168045161a47ac972863f16ca34743708d0e96cb155c2a88099100e417c5b290631d4e13548dc80ad18fe06046684b6596ca37ec9778e7896cb1b843738e20961b0af40b28581028248045868b0f167a0264403905f17ce2dac3738b6497cf15441a48553097250142928492961b0cec2a985510eae0d242928be70c722c325f3c4b909262c3659e84878132201c82f940516c5083e16882db0aa6154426084bd0972083c586920106920ceca0a912d04f218e424386770a4a122a243c679090e1d22586c2d105b6) (ReplayFast.packedGroup 6 0x436c360544f807a513aa51c6010cd2411aa50c5510bda164a88dc6212235527e15e90aca23b010c88e549d892e48e2a4dc4cf210152662ab81610b31525e0c5949687170aa41c582cd0511525e2ae8159027152562e7851b09ae16a2a49c3810ea9524602b933aa91f13549f8548d8d2e215290ac4e3098511f690a847ca917137c15e91b8a91321d443f905f100a4f9aa43c06f080208ac072903ca90b13442e384f0a8b31344a2c548380964bdaa40c54b0ae551fe14e88eca31b11648c652fb80964bec8f0535984964d64844547d80664f723a8c7250ea15046a089062a34b48ac3fe457988aa14242bc91a4a8f7133c01793890129422e348908aa3a300bc8e891f720f551e6229854b09ae2152a3bc5b30f6551d6400889727e151ce44b8634a8e301448ba546f80a2201c4409174a8db137c85f546b807e125c238537f89aa4dfc3f94acf89922b3a944c13525114d769ae8462a8b3174c27848b782fe137c2e5854b116d4ec626a87f2a6b34d6443f532f89ea148a981c54b265d4ade9d882a3006a4ada430c29501311b260bf930287ff0ffc3b0838710c21e72361c6c909761b0a0d2d459034a4d2a92cc45700d249628bac4d722e94f0e07881148d7f1aec35f84c29a4f0b449e14d239a46349a887c733221d51a6389866128cf0dac39b41a981f206a2a32c58b07d1518e1b186630e2e1f349d054618e4a4f4aa2fc7110cc61cdaa2ec22b049d516e38d8322a8b31c5c190545786de5156396832ca8a7162c2fd545182ce512aa27c2610441513687e879ca1ff43fc21452998bda0792879c54d253243cc04b544b8f1a165aa24c02f00964c8c03854438e4e510aa23c40b08911d9e1b18767049d5116314909ea8870dd43ab544186ea1c9c196522b89b648aa866c733219950fe41e824ea87b413c3f3543b88ae116452c54398fa241b2860c37b0fb24302a1bc725153d50d611c82e6a8671ea40c985bca8630d3429248b7916e16a2a17c3dd089550b68558892a667152c999542b82a2025aa14c03d064e099410e542785620ea2a12c1692809508e0af80a2a7ef4fdc2a152e7806a4b9aa0fc63d214d4f5e2ab93d6a83b1e3c38652e9a5d249928a2c55702c2451216cc35705b20e2c144541982ea029aa0ac0650055504e19382670439504615e918a87e7137c1f9540b88ae4622a02c0412809502615880a2a80b0ae4051540386a209c2a00c6910d954ff628c8492a7ef222c44b405380a605ec05453af8e4e443a940d28100dd4e8e0ba80ff03c9473600b91cca6db0084316848ea0df00c4837535789b242029a8c03d24614b763008644916f22dc40d80a8a5b30a24012813c824b15340bb8124948b0fdc52252d5827e0094144432b86e20caa952c065225107ae12b81eb04394a660a58122a10b421404b527b807e11d2916c38d051942ae26d90aa948717940828a42a457015c82f888125aa41aa8f9d19900ae4d5c44451ef8a9a051c09151ab82a6172c2a5920ca33b053c04c511380661182886c5e309e143ee24d9238a17f152c42c905f0b964bdc0bf804926a142ae440905f00ae43ec054851927f9424e0f6838d051d4206028847ea0f70a7404a4a47948e3ae27b5c02f02a24c9a777c461115215ba6aac573253222b2669c55d0a3a2f9e07084fc960b43cc0494a4789aa36fc5828d1f148e2cac5f38c0f854639ca5f8c43506192f9e5f382a51d292f9e14e8e8504c60a4c3718ecf08760b3c1864b2b8dbe3b2a582c4d51b7e02fc5824a4789aa36fc5238b2b18e92dbe0a88af7a7ee025a523caf7148e2dbc72f4af79d462dbc57b4bd7892a47ca57bc06d099e3abc26a8dbf00ca134457b84cd0226397c2f281050dce1b7c7428ecb059e125405c848d16eb16c451a4b6f89aa36fc0628b058dce3a12523c4d115ee2dbc58290f70a0a3b0401b8095101621e4231860d0356179408281130dce1fd43718e851ce63b3c15385eb148d2dbe26a8dbf16571b9c0618e8496231b7c3668eb8960b31b42698c7495ef3ad42698ec695eb00bc5214af1898e11c2567c15f27452b3604185be958f066409f4abf83ba02140894ab98aa2138c2db4ab58292235a559c04308ed2ac6563853d157d2ab68d882ba95570c0c1454a9989a213c254ac45724592a460a193d895070194273848c94f7139493d4a5981e2149a52bc34d067a046252ac1fb03fa0f0a521c04b09aa4e4c037480980962022437c4c508ed20be0ba90508c970c242254641899e18d62f284f08b030094111457d898a121e01f84768867136c87d442b89aa13c21f9c18124790ee614f80988767131423743a9899205a4051427d8a4e4db4292424d8a4a1d2210cd255031b011423b411787660ee41d48ad8810302040878a5507362962087c081073e0e9455640ef80964a04038409b89a2166a040ca5715560ebc559407d86320c5c31a407b8f123bba03cc16707dd01de03b8ab915620e6c55a407780ee2acc1d38aac80ef0e841d88aaa808f130403d807d0f1210ac02391eb14f5011e02381dd008e01f43c687890c9610ac243809b0b0215f403c807b031a03fc2a985550aae154425c81ab0f721aa403b80d105c202048ce8219162202e414991e724021904300863f009203bc19e83f3212614ac250810f0866045c54a8a9d049a09f2219c433160a202601788088c97)) (q (ReplayFast.packedGroup 6 0x9a40f68aeb04420c7c15683c31d1955e63078eb6aaef0a748ff5575828606faa40c5cb290155ce26885cd220955c62f284cf22094d8e27f93630d4d55be0ad94eea3db469c8f6828887870a740a78421078555b6ab291feaad7480c8d353198da61b848134b0582862c1498c5567aace0a2aab4c45b03de00aaab3c38d0575559630a860f1f390f0e34f83c2aac7050c75a81991c8155862ab813ea633050c98c53ffa7fe15caaafc7290c5523a64748356aabb133c858555b8d2a0a2a0c4c1890275556643b907eaaaf18348ff554b86320c6c8ad426f84de02f4aa5555590ea496aaa5d54b1a2d1ebe2f685510f5d554e2758191017104ee849838d02b2130409d55518d22456c14582ad20a622ba35ec6bd0cf5553e3688e84aa9b1b8c74346978d2e118aaa5c26f017a53e2aa4c6e70da232e2aa3c5270b8155169bc9174aa871d143a085baaa832254a42553f85c21b12a9dc19110cd47662f787a5225e4762446c2e103da22348b1512789d6449aa9cc7d5215d54760c492129e230fc413f83ec8b2b443c197872d0b2915063c687ee84df54741378f110a81549600491e0aa47106c1df4f119e2239f2461c46311861a9aa8ac88128e14c0e3439302a6c71ddc2ca526390464c627e3d0731c813c4663686ff1e2239aa7bad25b1d653cbea9284629e2347ec0944b698d0e136442a46ff806641fc30a8297048621fc37f880526c522361568b6922b5150668b826faa3a53e413794cd0dce09bc2a0888d1da31b44796488daa2a18d22a0c6e71c9e3194a91863484df1b9c13785411e5213448fd8f1120fe21e444b859a8a831b9c5a8826f23f615042688e808a8300cc2a094d10c2a398a2a0d4731ee909be5a884ed0dce11748fd926300ca09bc788907f10f6223484182e1234e066476895370a3216c42da953b1e4e14142eb854d0a8215bc37187470eee1f94797426f80ca00cc276845d2a6e1464a9c85e50dc60414137850522ba3f1aa9cc45709da54e2a9ec2bd0d85498e276953d1e463c44267907f10ea21e4440889727be420428c862f099e13c437185c31e5e1e94931553daa7a41fc43c88970c6a133c73d553daa6a3dba931d263251551ce83f887928e554ee22b953989924622a9bc48d092618e425355358bca00cc2679533a726481aa98c87724b554be92d8f90a99713b417088af299602e2a96c4b5230d54ae0f7860aaa4700cc44a887708c61834039c89710020414a918072aa330414a8c482f809220baa94c5c719294dc62a89370aa4f18e424955258c1a44c2a91c23f226301041579130aa4317ac2c8540189da1d043a182e12801547605d951c82531b4c75c40d9804a0364094551daa3a345aa8fc00320b647baa8ec0bb29f1546e30a86feaa33141413755178f4a17ac3f65515912a21dc83f8e62aa27433c39b5511862e0c6c111550f8bbe3f02a86c00323dd542e01c93dc84cb016476a425784ca095c1ab5509a0fe21e444b8640a2fb146c8be54eb81da0d5a94ac89300024a52079c0f329d5541e1569162aa0b1b7c79555038dce540636f8d65279653fe3688d66a20f441c83f54fd912a21dc83f8d0c9f971b7c3688fca9f9b1b7c3718fcca9f703e40d154f98dce343a8cfc145233d537627394dca2bb1e944574129a2ba04a2a7ac54d29e922960e288a50aed4bae3cd88ae82d313240b482b125d553de264815f22ed53d60a38570a9e7007c0af80b10f31508e2649422a34307c48d050a783da53ca12cd203016a429a113c259044d037606e813ea9e70e341568288a2fb05e42a785a8a0e70ac41c6815d27c641cc8be80a2a9e3057ca77c557027553b69a484c2a9d7104409881a2a9d3054c2e591ab114a467aa59c4c92965539e21181c0a17b053c72b481f903e42f4721531d84364c72961c0192585539602492452399538e0a781551e9953862a6814b0ae5537e21c83f0a9bb1d0c3a280650925394672c81551ca1536e79b81551eb543a604c90e908c132162a6854b1909536626984cf19a9535e2828b949ec7133c2688cd08bbb171c2ee8f62a9ab1d0c24954d382a24a6aa68d4b128b15306268854f10a9097e12f94c0a99f0c7418c813ca99b134c52350318ba617a481854cb82ea1e6c2d546318c624d5a959c56125654a4e14792930515532626893dca98f009409b54c5803a00a410e54c389d602e2a60c327043d52fe2fc8596a97b1d1407c8356a71f1d0c9c7544786de511aa31c46326bb441ca4246ff80724d72302c6ff0c094d9626f9364a61f051c9874821828e2082093c08f024d491e0479246a3e70be4a3150f3829643ca08bc4db23e5043e08b810ea977133c3f95267828e499a946c4e9251952e601991e0834b0d840d24125828e0492a19c5ef2865517e3e2945ea333136c8cc519d805e46725d9c2a51765011e2f8804683b70dbc0ed41eb807a07aa9f9c4db27e5424e1569092a81f1c94a0742798d2609e23f4c5f10fd134b61538d2ca4a7062c92948d58caa23528a8c4eb22a150962649424a19b0f64866545787b6515a578c04315e12ace2638ab2a5cb1a4c9724ae986e62ba2a5bc0f121d947ae34691eaa22f1d1488b50dd8e464372a5ac32f043d52ce2ab8a94a963441c23154af8aae056c2cb54ad88120b9aa55c8952953179421554a78e621892916c2d12459529626a93dca1b7) (q (ReplayFast.packedGroup 6 0x3b4c2cc4c77819a31dcac9c0cd0dc631b2ac8c2a505463992ac7c6e31d1956262828ea8983b1b8c60e50b1806e42c299dc09509aa015c403910521ee220499d55859a4e36faab6c4630c1a48c2655ccab2abb1fd4735548789d2422a655c037012a135440591050fea43dc3718801195614ec8e352458dc649128a7c0a7229e36da858c4db21614c0e8ab91f7238d40f675d8d27183b1b3c75c4c1b99c2306c60e902b207a455a922c037012a202c40084d5220a43dc29d91c718ed453e3718dc09f3b1cfc3a087ec814f033405346b5a9be55b2053c6b5290e5574053914f006e5594231887f100a204443a905f0886012c8ab87f500e20a4c7ce823f2b120c342f782bd25923e6a0c5c18b02b20e348ca4a4789c2291a81ec4e10096201c405905f100202a4835903d00dd029e35a94872aba3adc307803708c621fc40288750886022c22892450ac623b414982a51d1a563c0538d272605029e01b80a6a48b3adc307803708c621fc40284432b0a0a4c1528e8d2b2217c466c80a79a4e012c92280a6ab23110cac7d5891a4e1b3466f55898c1e00dc231887f100a21d482f804b00de4bbc03880ff028208fc0f29589061956164768eb6aabb36dca43d4870d6a537e36f948d8fea39c2a43d48d0d6a349ca4386df088643d4677c6d119dd521e35a948d1a4e07d401b86df05d202544058801100e417c26a86d1173e33bc612804b237202a4a438070a91b1ad49ed87f50dbe37aa9edcd272b151ad606686b490fb1b447394567811621f443a887f118a215440886a70ace0262981c5ef0be2337c66d930319b144a627286392252019cac290409bbf22048cc46b58d6a377c8cdc7f518c51ad61318ddf08861174a4686b505260a94066830d1a4e0b34165919b275a3a328cdc5f100f6059c3c687e900fa1fbc3f583ef0e7e4a8c8cd90a50aa244240c784af0b714eb63688cc28d6b033435a48c9902e22148cc46b59bbe4f6ca468d270be2110c03d8263006e47fc04a90f70c1a203c27f938f11921fa415393ad061a087c15e82cd05960c5c19783410e9e466c3f686830cf61e0c3cd862f0f6e537c66f868709c21ad2a6fc095100e417c83184d50da202b466a817509c612142dc548da7b6377c01b80cd18de52946365489a50633629edcd271b6e377c06686d118b53dd69d481e49bcf560439486829bbf377c3278443006e3dd46f387f527b60a4c15290f51d1a3e645e58bcf291a3e7c270850529121182a46c2d10d220c34916823f1dbe50660a59448a7b71fd4025803722ae43dc40591f510022254037957b0a0a3e626f3cf751bce0a8c6d64de79eea377c3fa90f70a0a379a7bacd271ee94cb604584d529193dd61318ddf08865634a0c8293054a43d474680a7861a0af401b8f75265a46e4053846109c205d443f901d027620449ed8f049eeb205443b8f74a833563402582631bbe110c01b915721ee201c40591f520be200444a806f2af64cb6aae850520394a0e28290f69bbf4cb415282a3052617c422180371bbe012ca0c90f51d1a4a0c02381670f1a0b442cb87ef061a12bc336908aa1eb012c149803721ea0af4186823f00e21a8493552838be2110c7468f9f02ce1e343f494df09c213fc574846125060792a0cc2a5052617c4221807b006e098c18682bd21ea3a346939418a1eb00dc26a91b90d4243d2a0cc5f1088611740b3878d0fd201e43f584ff08261dbc3db90a508c215448848875095e417ca0c85b89bbf4cb415282a3052617c4221807b2b1a349c6ef81670f1a537c3f7874f066156366db958b8da236fa894c4e50c7244a4340806700d21d3c1ab958585aa1e9c36155818d061a04300862aa65b00dc04a87f521ee4cb4ac28d27006e202c400804b00de47d444a9580ab1305d4ac3c2bd014d56164058801006e012c03787f523ea225422195712b0355ec735503d81ca1004161903caae300dc4058801009601c411f806f23ea225440395712af714ec2155571a0be3ae4aaec4e123720af4ab8532d8fea4cb46d654b5806e5572996d0f709fe1fa48ff860d0be2110c03d8263265a1a0c3a7957123fe183417f94b4a65b098c221932d2ae30a9c186532d84c647fc30682ff043e0c5c961938f21ee13fc3f485f1088601ec036845d093e0b349d682cb065e0d043a7919b0cf61e0c31b848526595456272863921155086a8a8874a3d3019424651df8ef247a2874c0370b22165c27f814121d111f6028847c87870a448c991de84df0f0c13794212af60f0cab8829322c6553aab8d5712af60f0c13790f72ae61b442828e811d0a39fca9d954caae309bc1e1957b2ae20a4c01b95812b071a842315581a2c621e444b94cd09e217947685571812255c4ac0806d01ad560647686d11d0a3a0c9e58c64aae3393cab88e7aaafb14d49ef557b9cfa0f0eabe86e7078631b4aa8c6ff1cd5453e3fa8ca287871b9cabe957b09da09bc14e83c308ba5604ac180652a6e445c87b85051d66453c00d82e1222e5474aa8558398da455c4038ea7110251c475a558187861b9cabe957b04de00dc83d880b10f231b47ba953b0dca3aeaabfd05321a155f606083c384de0f0c04880d6aaf71b9c0945577809247821e1c26f078655daabcc5cf22f90f0e37383c30c2a39aa1e1c26f053a47fc3738e5704de00dc83d880f10ca183401e86e72af2) (ReplayFast.packedGroup 6 0x297e91e81b5085528f6168916e879b097c1e686df1a4e1a963688eca883b1b7c72e43cd84be537a194d2110042414212fcbc718da00dcac98ca104be47fc30680951016200420e8bc706520b3c91a84bb054e0b3ca7280b886530f341318037012a203c43290f709fe47fc30680a7054e0b3c91a81ed0512087c25a84c10d2a0e1418f83291d1a4eec0a783c10eee1dfc2cc8eb286530a9c131959d06510f361318037012a201c82d90f709fe47fc30681990b3a05d415382cf246a07b4144821f09821a541c283972ac60f347208cab11ee3aca20ecca1006e097c04a880b10021fd45e39593059e107411f825b04d6482c35291a71f1d1076ac98bc71942097c16787f5006e02544058801083a469c9038f8e883b05d465087f5178e2f3c5e5803704be025440691731016200432782e9147a3a340a781052972470c0de804d009e0d8c20e9064947b564c5e382cf0fea2f445e682a92b3a3e8451e84ed21161a4445792e50c760a3421a932b10a528f63fa86cf1f3d097e3fa8bc704be098c73546a597a22f34045817524064cac76f8f9b0286153c8a4425f978e0a9474682932b2655743528d2704bd1a96167923503da12ec14480b90632005c031806128262e4c16c425fab262f1c650955d054a3a3414980a721c2567412f86a5065348d40f690a7096a1304349869507160a240d180f306aa03e4194821f0c1a2c340a18e4086530c642288329079a0f3c38694bf09fa207c51e46a5833a16741528e8d052600dc91a81ed0d2a0a24ab187b1161a024c30686a5100e087c44083cd079e297c53c8ea71d721acc9ab425f85262f1c1528e8d21c2564c650955d014e5374032941f04be139c0f690a707160a240d180f923d240fc333830d078a087a12fc59d03da0a24ab18319161a4cac306825ea1c30b3cac950c99102201a7cad0c9012532865e38bc897a70b3c8d34bc9814e395a5e3d593178e3e545e990e10fea2f2401b809523ea22546938641194143865e486d1014e5364abd91049e6f1a845864bc99e6e2f227cacbc72a2a3d263688c749e6f1fd401b82a518c60b3cac180930286319c8538c5e97a72f1c5e4c0a718c12f1e79b95930fea00dc36882e90c9e0254a5a8bd31e9247d444a86e328b22f1c6938037012a0ba432786d1296a3aba5e3c037012a202c43c8f951f260b3c7cb87a50d8618ec5e388672a5d2f1e5e38bc9033a066c1ab904f0e9e545ca974f4997a600dc79b809505d2193c36894b50fea029c78b8d271e912f4e79b91ff0c1a564c22e84e729ba01948708bd304c60b3ca0f91a7299a18e4a9b86c30cf603e420c85b5211a1d3c292870b06ad53362f294cd22092f4e01b8f37012a47d444a90e128b2564c03294dd09ce20348b9880b11161b448ff860d0fea117416791a72b4618e4a9b86c30a3203e420c85b517a604142f290410a8e1d1c33d55a382ea3e940cc81050bca55d477150e1ab263cdc36887f5014e4384acfcd271cbd438603284e708ba3c7c16b863920a254dc36195730b6a3c7279bd5930526567c79b90e10da254d48b18eaea1c30a4c36880a722c6397a79bd59f2b263cdc69386d1054a3a5416786d1006e429c8709583901621e4ac150e1a1c2490aad0c7dd25c53cdeac9959f054a0a4c053845d059e1b44ad091631e6d56868d3806509ce098c72f8639061a54dc361843b2119567eacf95992a6a1fd4734559faa2a566aacec43b0619566e36887f51ce556663fa9597814e3932acad0f70a764412ac9c091014e033aabdc5e5193155c63688ca8814f031405352458dbe49129edc62b0cf14d460aa81491dfd097e159825e918718544614bb78c7229ec03386c121b6149438287b2976b2ed45db8356a65b0acc18652e585a20aa4186519b855248428a7c05f092143d615e90a69d9b1c143c84b17879e0a3a588c63725c9029e58888ed014d15961309350814f15940538eb70dc63b32588c565162243d41528b16a1eb0a9474940af857a02ba588d19b21ea349c58850f5a29e159475b843921ea033463952819a4e38c28cdc56523361ad2922c6dd1d75453630a914ca337537c1518e6aa29b183c73850b180964a02856c7410d8540f62a5856e983b1b7c73845658aca1fd46d68c1d0aca4f6a60ecdb70acb15940538c1c9da7417c40093e698ef0f3c09e4a479a4e291a60ec0cd183a55748cd8c77087243d260ec0cd207a31dc21c90f5183932ae0f690ad051212d41e78598983b1b443718c1c98ef0a9460dc6e31d2d15968a780cd014e32ac06680a70aca10e41598c1a983b349c6794c1b84c647fc306821f25c649141318037012a201c82f91ff0c1a31b422e830d0d0619ec15e849f0c7246e42708eb88acb00dc04a91f5112a201c87b91ff0fea033432780a705d2114463b8c1d1a4e306c26a86d109e24cb42b29036983b349c60e4c7784c600dc04a91f5112a43dc8ff860d0fea033432780a705d2117463b821f25c61a0c33d849f0c723b4c9818c1d2af6306a769c0cd2b2633843688cf298ef00dc04a91f5112a43dc3fa80cd0c9e029c17482ff18ee4c0c858957b1da6306a858c0a705fe31dc1848037012a43dc37195711da700dc63b826321ee13fc8ff860d012a193c17486a921623a9c2728639229a565433d86c503b213043478ed321d156562728639229a19ec36284c10d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac58f4b3181862ce426c8b30972b2df406195a7172a521444a91f52b6202fc59e55c181862c825a3cb4709b22d64adfc2d722b556c69cc8b20ab570c0c1f555a78186558c0a0815f0ba613445908b3d22034404921527386360c7422b9272ab47016489655638aae533a96cc09d02e54a2694491a69df3050c77c407b8a42147431b863d00f549fe306927f0b2148de0a995a2a17b4e640a895628f531fbc3f5874f0f520d5a03dd04f0bd601ec38687a3217947a624a92dc835b1b440d64b758aa214642d892370a85181e2738b7523d106b60d686cd1d6d13763038646835b030c63681ad09b2030c7538d17005e1374089810525b254f475980932ac7176c40691732b554b6603284e7092a47a428e85210b3a123c31b863d25b24b7473582a3012a20348b982cf234e05d4ab181bea5b32e3c5c985c30bce3aec82795a700f656c48b344dd89b23a9c273849523d214640178eb509ba4b64a9e8eb30126172c2a586cf100e203475d88592106169c8d594810f363a343bb843b0bea1faa96cd5bf1e2e050c96c8e40ab7f13647538eb50b9e00bc049880d22e656f608295abab5606faadcc7310e19569e827819d0b6a4104ad355ab82ea2f4aad3c3570e9e1a0c3f383830c42187489c8332a5bb1884ad541ad8da206b296cc2cf0c630aa496c41ad9a2e06b474d427b84f64b74316822089b302fc26c86311a2d16561b985948c63136431895a6ab5f12942385591833202e2318c02f00a2564426c95af1d6e18c40dd8888ab5f1b347a85591835a5642ad5c045098a11caac8d5ab09b234b474d44d9ab22136406195b92b5e30baadcc4d92a6a564468553758aba06649ba5591835a136626c959109b256ac6968d1289b356ac06195b909b256b40618d2d18d1136626c95bb805e54caadcd5ab0daa39746968e52ab6b17ac28755afaa6a30aa2a0c43b0a8106b606181acab5756ac73580c318c6343426c802f2a663932ad5d5af2b6a56acadc82a31a1556e6685803127120252ad5c0312b5556d6ada8e56aa431544a9055b7859e0aa41c68288ab6b56bc9248d16ab67480426285eb0b221fac28495b18f461c32ad7c6d12b4d56b636a8c72ab571364a99c5e52a6556a62ae81990271569e0618c6c877f1dec1df524980624922ad2c36b049d568e3bf8576a5b3155c0b092d8a5630b547295249a40e0a8c958441f883e4922acdd1f5112a026aaccc0bf1a85565e05f8d1ea98347d444a9458a25b115401f912c8d57153c0bc81430116137458280930022201c42c94c10d5616aaac9c0350771564636a8d1cab1b452404a558792aa07f44b055838e0a1e4aabdc0f10a5155b615282a31ef1559601e8a46aabb177c2e38d3e9c87134c2688d9e90e321c40a481551c8550762d885248f0f1e1ca0e50318bbe40c22f0c5e12031555e72a81431c7d54f60a88eb2aa6f0aa414543bf88460efa961d367027947be317908a98ef087c9618c76a27b05dc89e91eeaa5f1a449db54e5867e0452a6fc4cf09e13a3e0a88e8ea9b3141475954bfa54e0af411f94bea5b30e3496c51a982ea45123c7c55702ce0e3403c813d0f0e1e3c01280e123520a3a057c175015d53360a588d6a97f078c18654b9a90a315a6e2c1791b894e262679388a96b134c716533b806e4ceaa55c1f1052152461319230a83f193433d53d789be42c29abc879112e52a28e3c499091945268fa88950c6943868fa94aa837720148f041b1836206ec8584f7f90860b1a6f5d2cb0f6628f235ac17f26b50b560d680c31efe0b5435a81ad006e45246f58e8d029e0264405887908c618342b295649bd745247bf82d5006e23b43fa809523ea225487094a91bd545267bf90e12b313dfe35a82a51d1a0a8c15282d50d6a452436f8f7ea2930a943688d270dbe3f6a16ac1ad05aa00f413686b5014e00dc8e38f171d1a0a948a453038c5e54f28f1c52d0865471e16a90e1054a0b5435a8d2722df1b4474a51498132202c43c956ca1c343840d650bd8f061faa16ac1ad01860b54aae4f17a17a3a3216ad149035a3c5c3fa86d11ce64f2c2f28037012a47d444a91050856133c6f142d385a60b5278bd149035a029c8ff80370c2a372404a84d521ee1b4440391051e3e22049e594911e2d4526ac886b5835a030c35a487d82c204f41e994988d6b1ad40d6887d21c3555c2b24bc98e861cfc34046b590fa1ad4acc955d10fa00dc04a91f5112a1fd40d6826d05521b8cacd82d12b3a52a46f7487d835a030c43e4a47862e0c6c10e487d90fa43848a481ad052600dc69385650c1a118c58688750286054482f916f148e39045e48eb2a2df00dc586815102860504a6886e30da23b3c7248ec71d821e349f19370a293349cac650e190fa029c8708e569793429c5e49144a1c3029c79bc6d12b3d2f260ba82bd01590b5616a835690fb0a8c870887d17923cda43ec2a31cd60a8c1498f370282050c71b8557071a04f4012921110f943861519596a1134ec486a93eea0cb05849eb503fa0c61abc9f94caba0da1d5439285989793054473643cd85a2456a12fd1e3012506b61e68c6d04be422443f880510ea417c1e680370fea4bbc47682a51d1a2f240a18e6b035a390416790a6835b36dc72091c7214e06b4ac3425f879a097c75b4ca18dbe31ca5e3c7a5147929e604a91f5112a201c82f84d52606) (ReplayFast.packedGroup 6 0x2bf244ec5b1113923068b888c11605230e01c88c2919b233439b48f58cda438a467c6ad119d122688b802b091203ec29448cf8f3a1bb446788f4960b07f4738427186960cf4138482180664d62401c147104205dc00181bf10064bc2475c4d51609158647591f50ac257e2afdd35b2702537aafcc89529bd502e271940aabef00d4afac2a322054a3e017928f27e555068fa9540abe7051c8e055f189a251f2af7c14311ae201c5485325805e4c92af6d0ab23c713049154561a3c6201a172c2e520a1157e2b0855f2445233646686ecabd70dc4a2a53ff84624ffa859c31706e20d5a56cc3fd21650eae1dd83ab15b157a60f1844487870e541e150df8e2e437c9a54add873a0ed41d68adcabcf015caf155e591265162af1d45927024bda60fc03f183d41c60189070aa3f00fc24b805f0111517e121824b1ce14f1e0d584d886530b8419453198dce4c62994c6e71f95468616d91a09f9b1b9c7e645dd8bbe1772530c5ed278d1ebe38f8a608327064c3d7522d8d2248b292fc36b28bd03d607a93288157136c055458389d2497a2bcc5830af14d262609348a76720548fa92e695ef176c57b51c582ee176c282854d238a4fa4a8f88a2a6274c4c9cc50bf807e18841348475043e443c89d48b7a17e22dc40393b2abc31e8436055dfa3ea22549f855dda93a576e3978510a9671a44a5955d98302153c2e68a64abaf00bc9c49242aa67133ca9953c78aa24f1a8f1c88123c557562d08e90aba7015c3d284e9257f1b1c36082bd0c5e4afa91fc2bd247d4d9e26a9366aba3135c028936b8b9a4daaae7c4df011a417c42a800d25ed2da62298b68a48f052c2708177248e201c9cb800100064c3a86ad0d5291d573617081991755572e24b805f04d2188489d926fa93a49ec257926eab93126c8af4a4d82ee2932ae3c16522ed571605f826e9e5f08fc43b8f2ea253125489455c3857a461aae0c2d504dd56fe0179388ab7700c452147078e0e189aad8c2970401569e36090db0ed954c6a988814aacb0a4c87b46f98e0e1be4288534d89c24d32033c067253d558e01984cf27b948b6154922ca3b70ab48ed554b82aa564aaa2c54d0b8a0604532469b8d36117aa61c3c9051d43968728e9ca5574aac9735415882a0b9a9ffc41529791c2e1a4870b0a492c263078b08a7cb0a8c14e8f6c8d731ae411c84dca75720449cb53938562447260fd49d092e017c3028c1ea6d755142784887a2ea221ca4a53678b9a13c49bc9198a59b183455952918bca4e4c8f052578066290a8bcc03f247211c43979178a49b13a4362521584de03428dac173232946462ae8457242945ee40a8883207d45e63498626978f13a45e351018bde49320ddd25b0066012c0dd887ea1df46d45d04c1fa93a49dca354bb58296490a5d8c15d28092eae02c94c28c1308dc3048648975305dc9ad4b1d812e203c40688c521062c0e92b86a694cb137c28d92910865298e1bd87230fc61d52128c321109e0942530c35f0649043e38586fd0a190206040810f14ca29841ce8a6294cb0eb41d18a6495ff2bfc5818afb0f862c72581c7c10f9e2c0a57fc7cd0f961efc57f4ba78aa24a2c87788669743115426293b697371d841c34b958296024a27dc4fb01ea038a5c4c04127552de6392875496ef10342038774879b1b441e68ba096c70194273848e96b313548dc4b2d89d2464218dc31b063a115ca0a4b2782b6558a592c0c304dd282e18c831d14152c8615e954a9417056409b470986360c6496641718f6e1f92096c12d02e1044625493e880d71b9c5be811116ee01ac5b14703900241f2035c4d5166201ac0bb8143295209de44a93e5112508d6870809680d72cc4590845300ae01ac13b8a79046a2c9213bc06b166243845c480970282282a11ac4d5011a0c6418e8a0b0282025c403880d20be420c05492f702ea2e5409f8ba70e1101ae590847916622d6414982a300d609dc5bc406b868e0d1419d831b0e060d2418c831d00d60b545938b2d0512011422a823496b3024403680ce96432cc45ac8b21164a2e5e0178a4296432d645988a0b172e201c82f8b9b14f22c825d3c5490bbe4ffa53cc02f14f12e6e1498b2109aa0c6c18c91b9057a0a225cbc14124862c825c4d3b5174e09dc15982931752053c04b4b5997122d645984b9586320c74ab04b5980be44b416a8b82968f45ec09f4b05960a224c9d84b41807649ca59ed17109aa02342ef81470a9a215c34c857296632cc418d927d0da22e82598cb31079b0c6c18c83cc96631b445ac4b05a0be416c89e4a0b868a0d2418c831d026e4d9ca674a09a6d6201a384c319063a2ec48bc8c1e8d5700cca5246078a6a13c213bc2612ac904465bb8b7d01861aac5828b311642115418d831d167a0194015810501860d2419d8111008a1c2437e83470c0e1d5c13b862716822de41248a0b0cba28225a0cb9b0c0f2e5c061834906762cf408884950bca04143038bd2967b2e24ae08b3d1673133cadd4b31960a2df45c182d516792c7e2f29100960b02fc5be46ab96fa2e5405f8345069216740d184d101860c6c18e8b1f160a2ce459886ab08ae0194016802a96730c6c18c95be960b0c6c18c825f168e469c16b81ad16b1097e0178b050286002412f4b1f81862c945a0802f068e0d1419d8349035a2ed416b91a72a662eaa355c5d31672)) (q (ReplayFast.packedGroup 6 0x472aac1c6fb2b055a56013813907a204fa0f5c33f065e07aa6b6c443019d213e6b6884f2d27053c0a98d18ad2313a436054d9a9b23a6a0d3c355034d5866b0c8dfaa44f116c913562bac5604f2a89c49514f5516e16a8c30a8531d8c39087d10f25072e20581cb08891eee3dd875d0e311c4e1b3871321a7434cb44518188120c0c854c1dd23013a3e15c911c9ca307b415694289adb39446854d378ed21e5a688d0a90a7614fc560484f909e3a3c6888d6c909f394469b4255aa260952190c71b03f20c84427945aa9271f8ca49568f8f920be4213541d81f2507293bcaf10df249dab46c58f213d5a2e095841126c108361f1820c860b0ddc1828444ad130fdc213566b8cc607e40d243d786de0f5c222545d86f2460422683992cd5516e175945c94df14d453751d19d7e34646378e7f23a23aa298bd31701710d7e1af945a9247244448a81fd12451c7638e81fd04a15a1e012915aad0b0d7c191568386f61d52b40c1dd20d108e636082390d8d34460a98d10acff28f4316429f806a0a7c04a51cba67a472ab3ec6090c92116c015530d87ee08ac1b1930cacf7349c137544b85a254da885c5f1289507960f287570182442a847c4c528d61424285949d00be125c01f84b90aaa59e493986050e191d46847875110dd41de262803f093643ec23886170c3a142490087870b2d003682f868710aa003483b54ed8a124804a7656798e8a1d0c245460b8a121c349118b1088df13142a98555244611bc28584b90982480431b860b0042123a9d1d3a3015154ae31f952aacef4804b3ac50923464f22b39c341067a069a321c2a3006a025440588010c220924321529d855e07b494e9130abc312fc22d8459096e187c33395e10e1947e613891f8a5d3090c01892e882bb05748b0c2b722391d963b29160ace31324051566f84560bc4ad246b3892a14241d945fd845e1acc2fe54518aa25142b36c4d501524e049d8538789aa52949f88001270d59ae3dc81a4aa6700c4a9951e389d221d48f19662a93f0a4ca4f449980be12640445669852e39dab33c7a51d212d1e1c982cd168d59963ec87b0acc721d443c90ab112e170ca6f566182c24e428edc695071e476ab2fc72d065d4a7694e8224a4d700cc935482180962082935d26b254d190e41a800b228d01a60348643091d5976276857ea5d3012c974565b8bae440ab2cc0eb02294b7624d92dcacaf10ec3f3457f8b0e15fc2c78074acab098c8985653a76a4f9ab28c2a322ad15e62858578ac9f012c83e564d80a24694038469d8a9a052c2eb808b08a613c444a91f522e2215c04b869d29c155a6ab4870cac97101c3f083cb089110a63e893b8835f06bc214564986f61d4aa75c37b0fc62de23b6c40d0ed94a1e20a9286a88f1054a7543d987b2511a96cc1d925b14b0639392c0ac8f04ac05a81a0841f1c9c1ba833081f703ec107427d89ea09f29b0c3d526c14b3627f92cca7c312ac2e293e0ac8b13542698d04ac87110c88056418b0a1432b1fc68709c22242b1ec263043d2b1e82f9338863b0c6418e855d158d58ee5be83cd879a2e3a598cb31171d58e627585ed032245a2b1bc84111ca519a86fc36121bd58d659295a317f558ce2da841901f21ecc382852aac6321cc00b849514f612d4347847108e613d491147fb880203943fd562f80962a22b14c46b0a1d3ca679496291e4d415622d9054ab03116422a84b10b2e1452a9ec77523194316ac0844ea0ab11543154f4788120c0c2264ef99e8e3be46c04d77881a1eca684c40d0fb2113240fc81f1a123462526c147149935466bb86151aa1342668581471a113b5e06b8b2501a509de0bb827694ef1a0c82a867894e3155c2a980e294a300ec1d443fda18a0ff469881511dad0ff61fe90c4923754f472b43fd828e052c6a0431187fa0c42330c91b0055194e3298a7714e5194e3308a4f0ca62942330c65b0cc229c2b16c6b1279958ae0128290ac53172c2e38f24ac4f155c2c856258b9a44aab11c1dd2c215886746814d1c81587e25784b30b79587670882d51a0d586e0618d032c330b5470652c3896212f42c9487190e24b0c6885617895e123a60dcc1b1d1958568a7848d09ca18b2b09c40b026f04dc0cf560d8c1a1974b06561186e60452ab0c1732ac205aa961c8711a12053468c4a7794ee19545294137a58604dab07c029052158364a6865f13cd15ae2b6856b1389582e152877f163958260179102ac0f39dca0ac6e71d193ec6a0a8fb10da23ea2a0ac6e70da63fbaa01c6c525452b3611880b528290df61be8acd0106500a9bcd37908654c4e017931294cb05fc2e5854b14c94eae9d588acac0b00d4881560380725292b00c8ad106206fa9fbc50527ee4fc2affc699290157f62ec877929c145fe3bc917eabf306648d3552f88aa1324a9748b789be22da9ebc17f27ad4afe02b84db257d2cf600d927c802313540bb930f0152004459e8814a69b05fc9a655eb89aa21d443c905f1102225c9ad84330b4213c29accd271fa5475e16891d6841b0834af548ef8b0a143a389c7130cba1cda3cfc6b10f7e100c39b88ef0f3d0446282811127b94a5e11882e6908f495410c870d0e660892162c847058946ee2ef91bb0fe5498e2c583e10f2945f63b992929163466494b907e910f173c2a7817909ae45f444388b10012498a581cae30736) (ReplayFast.packedGroup 6 0x10bc28b837b05fa4f54b3242fd897e5af417e960f01ce0c948338029268a0c2490850678f8e278a28bc5170f8a039a761c1e303ae248228bc0e7181a26b40f18ec2864b039c1928516954b14f44864a63897e12f41a784072a7922ee22a8459118d1ef60f1844c8a2f1efc3de89f2864b039c83393bd0e3a22ec9718517131a1c7c5528a63064a26fa28bc7bd01cd0c9628b866b064922ee3de89cc864b039c3de89e9131a253c4f7835d03fa1ab446a88bb109a0c929dec7bd0f822782833cc0d01ce1ef44d74c0d8836039c8338c0c933b42d44ce5067ad92419c4df86712d5d419eb6480e713d226fcb5785170c9e19ac4a792e313de0d8c17c822d131a07f412796c710711c7622a84592d7d195632a822d07361c72187c9c712ea24cc4f28989120e0fdc39d822f061e0d6c9de80e520cd5b1622a84590b0e5b12a3bc41928ed5b3622a84590e661452b65d6cd2d955b66b6689a6adaf039c22a86e31d3532ae19d8caaadab083ca0292c0ada737bc073560d897a009c09e960d02715b46395845508b21432b67c4551705529e22d8455294d5b363e787c313c54006014801d20020892230c7cf08c15b2e3e089b0a59f116422b92cead931f2407343d587ce00a41ea56c791721b3c46a56c58e4a1432b61c45b08aa1c8c31556c188b61154312862b0ce65312b5fc7250a2556063958512a10f12f43929580925700a400e872912550f6e1ed9086ad7b00a490856bb8d3e2582b5cc4b1003a0c2405156b792d21f144b3569d89620074b4e56b588aa3a6ab06c5b310a55246b069490a1cb439468956b3878a0a3ab53c45508ae127ab4ec1d701455a6e60680e6ab0f01b424f41fbab0e07e40fd8988ad2b14bc4e95641a16a0a3ab0ec72b2c815026a04894eab2b268c29789a4aacb101c14854098f8a2532967c5af0a4546764f6865d13c943a63a087632319437622a8457202f021c2505001a1ba08724bcc9790f8a25ea3a9c33b0dfa1d4a7a5c9bd0cc6250a772d40d18092dde25f84bd06f62ddc2244ec39d86277c3e289e09d871f1c3e589f29c9726dc3e389be9bdf37bc3e187cd13e937be4d887bf1359303660689af0f8a26b2606c7cd0f9227ca230c7cd13bd039e22a8ea52d6a0b54073940908c2035a073c4571d623aecb5a969d01ce133c6068e87053a256caca808511f53036b4e82d52d69302e4de8533136921f647f853f1379039ea048d2101ce12f425880271816303427f887d181a3b0cb4e4c0daaca5a72605ce4b2c3a050c605940908c2303406b90011d7530366058b252d39302eb4e80e7052612f4258845b08b2115c6f78c0b181a387480584d51dca40443c391050b8643a2772c4571bde3874805961d05265a7454d91f5112a4ec26f7cee52d3a039c15687f51bdd3b96b0e82932d3a2a6c403905f006e039c97a935b02ea3d2c15687f51dc93d2e25e96949c23417c440903e961f00bc5874da785aa3ffa6bec6570cb22532683d2cf233906d6119864c81cf502422a845701ce5a9c74381b51b120b547f341b59d76039ca048293036a5a9c7438e9708aa341c6be8e11029e08d2683c461281212fc22a84b705aa341c3688da72456224cb4d842a92571cb411141b5a812118422a84571a8a3d2c7a1933b1b55039e2308ebb05261154b5a81b51e862a6c40388812d66118422b8f4b097e12dc06184d919363da4073949a836b3aecb5a846128123a5c1498457029e025c8fa889520023a1c225842101ae1b6cb5b80b5125606d4a6f82e1202d06d60da89a1010a23f2b5bc42112de0bc44a08087134140061498097100e220425f8455096e115c06182d51fce33349e3949b2002039e31780e6ad6b502469056a7a812118417480d2a813502475d43d587aa0a3ab26c733066558762308e60ab8726041d38990a923252433189e6a8131b9c743802924fa1b447675407a80e25641d18980a80f0e741cd89549b4326b447e853713493566258801d2811338690f918c8c1f0bd44ac4561a456224a230c5611d0e183c23080bd0dce3892230c4610ac25a74307826f1a0d183e2b08e870dce183c2b08e8708c25a7425f84b708ae402c6c9902b018e33840198d591f42090cb264d59ad3a11846c980c719c200cc22b900b097e368440a881710ee200423192a70c1a08fc6ac4da1ab86418a6acc4612262364a307c0a50ac23a1cb4e84b10c1e01b4974926501a2205443b86db1f42496cae3901e8c1f158474384610db633840638d928ac31184b4e801d019603340628d93188a341c6d0803308c618343078da520fe52446ac446188c20b54b4e4461ad4e5874743969d0ac200dc23090f710ea0bb4a034561ad3a5874b538ebb0ac2050425e84b109fe3b0c9b385930bda3b222b0c56127b15876b4e80912c3a389406080c52429587604884552d660314b0e56b38dce3a1a6d0c4571b1212f425b95eb2cc63682b58c2d51a415abe22b845509395ab64d7898d07362672b55c9b70a5a14ecb54c9b5287623fab53c4571d615a9629a853312155a8e4e289cb2d43116422b853f0a66240452c89c2ad3f11542874ec38a0a3b0ab4ec4551d495a6eb4d85e51e860b546a2569b9b260b547f8410b81ca06cc08550f9868243e28e3c05f238d576e01f84b30ab248e4aed8470ad3339c415182a11add45e625a9178ad2f154422a850b0a12))) (q (q (ReplayFast.packedGroup 6 0x743a3866306461a0c4dc8e4b137e235407387cd0f7e26844e081e3081a0f6c4c18223160923563dc87d328d2270498c88db11aa26ea191c32301ce076c3e687bf137e26844e0872903c61034874833b0e3358ec174844c8647250c3a387b9064626843f087db137e270492f875d11b6237487e888f222225c42048303137e078c014801d0046009c61386a31dae256c04e90c50cc21cbc38c89b2a18b115415790c4984f078c00e8023073242a4044825086471ee44a1836b0cc6116c22c82f92c760c8c4df87290fa627041fd899911ca1fe42138c270e1a1e0c1cc87292af2260c8348d3712b60e744c94c27897e12dc3a1940d1792309c35689baaaf30e64394839b1a6e264a4ccc7370e2a524c4d9432388360dac3a3845b08b21ddc92f90f90fce2374472884d0ff226644c9876f216a4674397898313660ec419153d58a5e14f4b54498b924a0ebc4c5494b8c9e116c22b86fd0e524f544a554398e4243a419d94388c93116c22b8648aa7b0c5c396870c92af0eb44ab544da6925b443af543b873622d474688690da251324d3cd37051d2626350898892bf259c4ae852f12bd118623089a70f9626b25dbcbb72db10f5625f83d48a73240cb51943b0a725a52691c45b08b244e4691870caa7321c448e4d23897a009c3b48783027a348aa49c45508b2587285dc72b21d1252e22d8459129652443a193190e5242ea98cc45b08ae502432246af8d621aba963d32926323ef232dc36b045a196cb1b8252926f16742d1859f126e4b1c4ec48d591721ab446a54778d3e2732834c217121507860f09068a8a3412c1484bd797ae253a4a5cd7d1296198c4f6499b93365ab2217c42f1afa252aa25d42f03fa1a7c4c6542f8d3e253aa04c4bf003a008c25b802708ae08e4b3e86c0a7ab438c5bb519d88b6116418b95b892b325641d889549337266cae150f98e7e1d043f3505593ce241c29b89d496ef4674328c6510cae279a4e1c26f1f61242e3989054920b19cc87c41b588b6115c0da4649846619bc3244903ad46240c29e853b13bd240e4828b7712151d7e4e189030ebe24024e1c9c30ebe14d44e249c393a614ec4e153bda692442e9de910b13a614fc4eb53bd920a242c2998902a69312f422c84b708ae148c29380f90b794b1e22c845701f214aa931c45908ae148a8e2c36d06ca26b2885c5370a6a277a3afc5310a5a24121c3c75f07ea0e841c34fa98c2a3ea2606cc0d03b626ba192c1db064a27da87cc45b08aa1c8c31250bfa10e5aec4b450878d461a844f4500183b61ee44de899313060e9c86f49db8b42276a4f8c36b20011abe35789f0a0cf1ab44bb499b87620e844bf433786c6419c4368999066e266c800c253219e497a4ccc36320010cde1b18337045a5a3c1d08998935726b44d588d186d6497c11688d0a0cf237c41e925f04a608b44f6500187ea0e84b474f338cca392e34f89b89a130fd41d0842697af24fc1d88940885f198c2174a63881a298a5dbc5c32d952e9e39196c096ef14e4b504acd82ce442a191c71f064507260e496469543198cb3749b18bd651424cfc05f2c290eae1da83aa92f3135cabc4961806e118a49ac619258d24863108bd691eb0c04566484b8fc2498a034c4e500d120ee206953883b71ddc0ed40ab805e02aa3d4cf9d0f51096605882588f1f136cae9451789ca2eda216cb270f1d0f6625a934886bb2f247994311893642fa0ffc147238907e62f58ba6835b06ac0d641df88b6115c47a41db81ce1f1421680e7064a076c0ff840d03be07e44bc83d9089a0cfc1bb842f06220d72217c45b08ae193c6be864913d90c460ef83112dad0f660fc842d06bf12fc014832083f310b418181df2dae07e4188c06d04a3035cae280d483f3076c21680e7064a07fc20681df089a0dbc4c5871b08ae116c82589ed06ee50241168379121635f41ac844b073243e4013825103f25adca1783c7124a266c3af835f109621741888935016a584a1aec1db085a039c19281ff081a077c226836f13160de4485837728120d64225839905e208ac129883b109a0d7a190c309051507fe3e289f483b710b41bd873f03be0c940ed8b7708920d14206918d0e460c820edc42d06f6077c19284bf0052076cb5786710eaa1bdc190840d1a12512cb3241fb83f6252449f81ff12750c8634f89ea83b70c944e08399085e10b41bd81df01ce1034684830b06ba5ae404e81db1e8e1b74190435d83be10b4217839906f63424185835d03be10b41bd8d09085e1c7425e84b1004612dc7a380cf061202e42d994770bee1bdc2cc964907b2193c190c95b12e2250c190898286bb0dec00e80230112524c9718aa11e8e0c24391864f0d3e25d44a4896113120c861ae8320885f039c725842d06f62de407384bd096216443e387790d3e1b744ee86711d7d10b6b4d8c0d13425abc33884078d3e26a217ec53711f9077e60682fd01ce077c3e389a683bf0bf460685170e3a0c944d892cf134a077c4d1853111f90bf60f18517064a12f422c84b708ae0bf41a68345081a102c2038a63085a278c4cf89390b7a1c9c295898f13b60e9caea42fd85fa145c1bd8447085e12fc01496b301ce145c80096c3124110be17e851706f6111c07384bd09620f742cb9087085d24863e3856b8d3e2772217c7c7124215ac75986eb1cfd0bf6073832520ce) (ReplayFast.packedGroup 6 0x551a358d5951359198633086b1129a14bc4a346b185e20be44b74661928a268c17789728caf0cfc1a595e88bfb1154380435f86be27ca2d2c4bd096216644928d59103d167e13784b11dae0354a0282b904d2167a2d1c33b068a1c622cfc3e5298915a60fd8e70888f11843f680e6882f105c4f189db1271105e20b89310b3e24ba20bc5a30b4a274a204c3c901450f6e4a690df127d0ede25e84b7269216da1ced42f12910e263de8c0c86fb116c22c953c86c30bccb44435f8d46259a191c31f07762562176d04b05150846180828a83bf1c441b390d30e6d06de0ec9452835f1ca487441a5816a0a2a08fc11f134206bc4db84bf096e1f3c07381a50fd627043f683fb04220be417982f7128625c44ad81df076e09fc10686c11326260c47a8761073a0d6c496879d036e43fa108c1af136e047c4d087cf01ce06943f587ed0e4227041fd8f9d08b61164b1d91390e1a1d6c3b48783132650ec4c193af28990696108811f035e26dc4d087cf01ce06943f789bf08b6115422c82ed120a1c8c31296c3128642d4327866503ea0d8c4c989bb1a1208b4a1f886c85db0694118ce4b137d08460d28211023e06bc4db89a10f9e039c3f78f9d08b6116417482f905e6250c4b8841704de4a5c3d0870d0e4a5aac4d94211823e06bc4db89a10f9e039c3f789bf2c760be41c48942834b0844b1d82e90349084608f89a1035e26dc3e780e70fa226f41b38f9d08b600a400e84590046009c87491390e521cb44a589b913064d2c46e88e5109a1fe4822895b036a264c13f897105e61c4c82683af125a5a2c33041b5a69623943fc839b282a22d20d2c1af136e047c4d087cf01ce1f444de845b08aa115c18b831906760d1c37e963b1306264c17c82f30736250c4b8837d209606940fa93db04e5047e0d789b7005200740118027042208540da840d0faa039c1188319067658ec4c9844d088e1bac0e781d714162eb4496811f0cc106d64e08215042206bc4db87c101ce1f7c4de8361036a0d14854853f11fd06d610889c1035e26dc3e080e70fbe26f425f84b706460d7c4b886c70d620bc4176894312b60df40da820d1376260c117934b11b622e487e86330de258b21afc211042a06bc4db87c101ce0d843ef835e86c312c400e83e107be10f40518ed6864708444e081af136e08541918361076f116c22b86a90d5a41244dd43618f82039c3ef84bf08b6116425b835f227250345f7435fa30221f2191c211138206bc4db87c101ce1f7c25b8739042a12fc22d845508b225c436386b117de3efc5f5913904de37f49948323047e06d433c860d0e5249ac315826919710c8e4de845508ae250c1ae8de704560dac19f834b03ea11148548aa1039e23fc41c87fb12590c86181832084631f5487480e70e421f2c4de421184220856181835e842308444df81db042a116422b82310f4a148a118c9bf03b6085419189710fb226f422b845b209626ec32b836104621a04963436184de52b2191c9bf03b608543ec840d035e26dc19190a910f90c8e4df81db042a1f640d789b7087a21f410889bf03b608543ec89bd035e12c420689b7097a115c07f94b701e20c8c4d985912c46250c7a5856913060bc41158fb528ba07f44f88051151108464df81db042a1f640d7821086470c2c04181dd04a108560d784bd096e4d242db89b5042a26ec4e089b70b3e12fc25b86c10d5a408c29a85e511fe07747b04215a69226fc1088f332631084660589b6835f0c8c1ed89bd035e08441b3836d06c2268447f89831176588c4d980f10a5e26d2108c9bd13821efc073837d0422268418581e30fc20ddc4df87110e6e236c87e911112e2102422286a312b60f5c1e39000842326f44e087bf01ce0df425f841b0fce266446d88e5117221743fc821107320e744c983190ed20edc4c1837128aa08541809234876f0e744c987690732270425f8029003a008c25b8027075e0eb4330895b0b1609fc90286c712e226e40da85fd137508564de837d08b611643968371041a5154386895b042a0d541a782f714ee2fa21cec39b073a260c106895a84230fec3df842705e60bdc4b8895b04fe2e6c4c941af86460f6c4de837d0e361ee43e987db137e268438883670e6e23943fc875d042200a400e8023004e07640e88661125a0edc0d7475d85d20c1c180895b12e20ed4b44437d88b6115c327865721c626ea108c75d06460f6c4de871b0fa626fc72586a312b608441be475d87b626f4191871b0fa626fc3ae89b30f86392c1ed89bd06461c6c3e989bf0e221f6c4d083670f72193c39b88e50ff2116c22c872f216a264c68482f712b641a480047c3937e116c22a869f212a26e23aec8ff0a7a26f238dc0e70f9a268418581e306ee431a1edc32306fe0f6c4df87dd20d90f6e1918389920a392a191c5c308ae250c19189bd07b626fc0ed87b90fc61f5c4d089c106c60be43ae83fb07124c64a0489bb0d5a196411688cf277e4054a6f88f3112a20f443b907f049d0e2619189bd07b626fc0ed87e313421f5c4e083fb0eba250c1b187b907125a3c43490fd0f3a1ab479989ba8713250c1ed89bf064626f40ed87e313421f5c4e083fb0712260c1cc83b52882256c10b8e4a87130d8c38d83b107125a3a1edc323137a12fc01487dd01ce50e44e087c31342078c1bd8f472c960a42191c9430052)) (q (ReplayFast.packedGroup 6 0x227448f41a5826e0694258801d05da0c0407387850f0621c405182ab069f38e473b814d1cfd0c06176811f026e1da437b81b7021e1b8c3dc84bf08aa12dc22b8e7d06020c1c17f8def0d8e5abc3388eb90cd6127c3aa86af00da0d644b7893d12ea25b44b5865512ed0c0645a83e91d190bb609b81a50dce0bb437280e685db1e143c196211d6504de09b81b5ac761b9c5c74137836e043c13881372da5069e014801d044622d40fd8e64826f09c40d381b7021e047c25f845b08b212dc3dc8137281a50248c691390c9e1cac3c481b52d4e2c9408dc4bf096e115c08d92bf2b1104de13881a7023e116c22a845908ae0c041a883530696463489c87290f12127c0d2810f023e009c59282ed026e1bac2fa42ed810e1ee41ef80c7081e21c4a1a82ec860309c40db811f08b6115422c84570c9a0c042f785f107be148c24f96d1081e021c0608729231a0d3c5bf82e70cc10c0622d84570c9a09c40d381b708aa0c0439483cb073e0fa42cf862a873f1ca48c685fd0e8a09c40d381b70d620e7c74686d117e50f2e394845b08aa1892180c40f023d069e0d2810f023e12fc22d8029096e115c18c8271034e039c18083cb0d8e0a2c1e991e7069e0d2c8c6864d0e52103e22a8457093a127c043867a87970c6425f845b08b212dc20791e7227209bc1a9940d05cd0c060d281a701ce0c6413881b7021e047c25f84b108b600a400e8459096e115c99a83df147a0f2c17f83010596412494994c5085e44e441e82d5271e2d521e5c4bf00520a2ca9b83ca87bf115422b80cd093d069e18c8271036e043c6f741a5836e043c08f84bd004e533c09e81390ed210440e88271034a09fc1e983cb04de0f7cb6981d10f1217ac0d3918c87bf009c08f84bd0272074408781b7299e04f43b481a504fe0f4c1e582711dae09440428087096245dc41e8d371bde524438782ed03a2115c44e85f51b421674513960710fa0ebc4c7879f12d50f2e13884bf0962115400e8457060e48d499a8def107a039c176884f0f1246349c7849c85db524448a89251222248c489934b219e2a820d2c4bd299e009c09e876904e204e40e884bf0962116c014801d08b2115c05182ed034a0f2c8c691390e521e24112828b2422213c18090490ca6248c33d8e70879712f4013813903a20694258801d01460b5459f41a58962007405184bd004e04e425f802903490bb625e94cf004e04f43b48271036e043cb6941a5834a034a138c73f0e4246320dbc4bf097a00a401381e30fc209c40db813d07960a2c181844a836f078c3f081b704e30f7c32541b783c6170c08f84b108aa007422b80a31dae0c2ca62883d03f606dc061849e836f3b5c22b82ec821f12c4014801d004612dc22b87410ec60df408782710b861f4c82c81b703c6212c2d180a32c1a06bc76b822506160c0c0fd80b905db0b546a78d4d19f2349469981772bf506de13890590fa6043c3a0876306fa009c0db8399116a1e54829858b0f3106de08f827128721f4c3b1810f0ea61d041be84bf08aa00a422b82ed08c21ca40db83e9268a0a2c24f80870d7906de13887d3036d11863a0876306fa116c22c90b528ca4f02176c2710fa6563c0734271821e1d4c3a0876306fa047c2588029003a0bb40438675044a118445d82e904de485406a82710146055cb4e9361116a505245dc461003a043c3a0876306fa00a43a9811f05da19d41128087096222ec1378e77242a035413880a302ae5a749b088b4917712fc0148210916b501c4c8895712fd118608f875305da19dc043810f0e82116c22c88b505d20c2cb1d84612272039a45ac4b1003a09bc90a80d502c6028a176d439021e1d043b1837d298a20f43a984bf08b600a422b82ed0cf520f622d84552abd1fee00e83e7013a2ab2087c7410ec612fc25e8029004612dc22b883d013a043c90a82e9060e0bfcb1d918d12560a44b4580b905aa343468b8cf51a2a41fcb3195eb1a35043e41e810f0ec65a343fd87d10fa622d408f483d821e1fec3e887d3023e115422b883d0e56127c45ac08512050e7e1cd8915073e25fa1cdc3af0736245a43ec98b135906d64c289cb132a06d44d1483d8fa61d8c25e84b108aa11643cb85130b25043e3fd87d10fa61d0408f845b08aa116422b91390f1a127c042810f29ae24044e5853f13891fee3b184bd09621fec390942921d21e441f38caa8ff7039c3a98763023e12fc22d802908ae1fec3e18085010e20f41e983df07ce118482c887d0f221ca4a28867a90fb1d0422d84590f0e0d145c793b9253201aa41ec7410ec60df425f845b0052007422b87930f2a1cac394867b155a412c04e82912586583482947fb81ce047c17483092c7611843a082ff097e116c22a802908b2115c24f80cd0bf61e1c2c5960d23e11f0eb53811e8f83115422b87bf810a127a3a9c7410ec6047c22a84570942021486e87530f7e42ec8c6892b035e45344e389e70a7a241a3dfc01d0046009c22b83472c7659f421786e718251d4e39087d10ea643a23dec4bd096e1e8c2db4761897e00a4b20475d935e0be44a74739897e00a43b48ed70e370bfc14843238e3626bc19189808e371c6c4c683ad12d11c6e1da89588b3f0acc2cf4719889e529ca624409878e1022307c2f90c1d1c4e48882f912311c063f387e52bd21bc61a28a628dd712f422c84b708ae) (q (ReplayFast.packedGroup 6 0x12fc01481db05fa085474642fd83b6039c08d8c0d027a047c33887ef097e00a40f0821587d60fb404e81d91dae0bfca9b41e181ce046c606813d0ce21fbc2e187e721f2085444a887703c22e04af0916e842b039c08d8c0d08ae1b4427894df09a2599c7eb41e1a0fe39920edc11b01ce266a09ec45508ae127408f411b81ce04f408d84bd096211540ed85970a1d076e25f80e702360c94397813d03c208540ed82fd0fca10340148305155600a418281d7097e530c22b90a902de43b4885430583ae007418483dd013a0c1455643258236115422c851285fb1c7408d4215827a046c07384bf097a00a400e84b713c208544f9872506f6047c5bc940f28c21f643ab81e113de253c9a489f70b6e1b04338898d044624dc35689e903fa3e9210ac0e7027a278422c845705fa276452c821485fb04f4073853313c1085629f890c83c312f425890cd0b2e5b3209ec0e7023653ac08f813d03b611543e084590a26143c39785eb24c61a7c82a413d88aa115c3e094eb08b227cc486853713b24b3c29195b50649046e073811b081a04f410a82fd0fb6078496781db060327644f9853712190bf609e8903157e047a176d477138d09c634f890684ab00a4555413d8236039c25f802906421f640ed89cd06f610341c496810279073e22a8718834f10341bd87d90891067e22a94c5089e15a209ec90d0a76278208dc45508ae047c24e811b01ce0c943f1811f0f82078c09e82151dae067c04e81a6833f1f0419287e306be067c35181a592ba14f447d419f954a273209ec11b01ce0c940f184bd096205042cc813d08765ae4427413d897a039c25881410b32046c0f1801d1dae028c2fa813d07ae0d3420586ea827b046c08f81e304a2021c76b916b0236039c19287e3023e078c25e84b1028216642fa8ed7027a1d0c33387351ab2039c37883250fc6078c1378027034a1c048c683412596067c375413d8236039c19287e3023e0504258801d03c63b5c0518251010e09bc25e85990c9e12fc22d8455005212dc20786c10c56073c387813d0cae0954a569564827b046c07383250fc605040f187b9097a009c1cc83c707b604f42d2946721be23744c7898d130a223c3dd42558236078c07385f5097e12dc36084450cae213c1a080bb0dd652b40ba82550d5e25ec2b6897284ab36fc9c38eb8839f039c25e84b1028216647598e7f0db63b0208dc11f0f82046a0d3c92511f214f448e411b81ce12f425885910236240a0b7c341236d046e073832508aa115cb53816f02361d2c24e411b81ce046c0d3837b0e7e12fc25e86f1088a3b5c0e78775036a46320e7c4b1003a10220d3c0e706122e9c85f416f864a12f401380c7087a075c0e7813910e254e4761853b11f1046e39f84bf097a0c5c393918d0eea0f14960410f88b6115c5bb90e32921042e22c84570a725a8c48189df0a5a29644eb40e7821e042c0d3811b176e039a08dc11f021e042c0d384472d4e021c0b7801d0e4206dca8882710f06046a0dbc45b08aa19c4312416f8216043c0d3844704aa047cb538087036e05bc25f802928820a3c41e84bf00521c6c3fd425586321da413841b787aa05ba0d3c1a702de075c08f8087061609420d3c16f03ae0f840d382e908961f7c085810f023e094404293bc834f05bc1f081d70216043c08f84bf08b600a400e84b708ae085422587df1dae0944137809d034e06dc222833f06de087441e8ddd1ede524495f941f1ce108364c48954836f07d441e945703f5069e0428447097a116425b8457069a102c2de852b2215069619d963b05d211120b7c10b08aa11640b79581258505be08f845508ae1efc085810f2899046e042944c8217043c08f84bd08b61154013845702161cb4a4995a102de0f8c0d281b7065e0ccc1a1833f042e0df43b48783027a069c1ef826f093e103c063864d023654e20d3c1b7021656840b783e30e5a0ccc2589177097a009c0db810b023e56840b783e30e5a524c3e0832f06860df43b4813d034a1e0c18b8d23034e54e20dbc10b2b4205bc0ec809d036e0d0c39c837c836f042cad0816f013a0f8c0ec820d0e5a0074196935524623b5a0d2c10b2b4205bc1f1965f01ce042cad0810f06de37ba0b7c11f021e042c0b780270f820074a4990d90962028c39684bd1bde039c0d2832f06860df43b48783027a54e443881a791f214f449241a58216009c0b7811f003a524c86c810f034a37bc07384b101460c5c25e845b08b20f3c3c69139027a1d143a1840f0c1a069c1ef895f05ee2dfa0d3c81f161a2cfa0d2c10b023e1f04a4990d90e5a23f44d181a5258a4cc20d2c7c121b21cb418b845b08b2115c3ee89ad05fa26943a2852722720d04197416f82161cb42c583e5097e00a44d3410b823e115422b810b093d04de18682d12091042e085858b03b2047c3e0810f097a116c22a84b7004e115c0368087093a5b442fd85f50c9e1ee43f087dd026e05bc0b992d9298a069405d813f22aa1bac18c876906a2463441e870f0cf607ec326811b1202272c4d18945238a0be412a41a5823e021c085858b03b2115422b849d0bf604dc96c94c50fc2116cb45955f034d04de22d845907ce531441e938f03f644e40358bcc8217047c3e0845508ae06dc09b81a50ed223bc48e8915123223e438f839b06b65a1442887f72d4e01b40858531121e) (ReplayFast.packedGroup 6 0x524c3e081a48217085c013883d097e48d2013c02701ce5b5c25f802902160c843f7410b823e115422b9587023e1f0401382e91afa085c31780e72dae1ee4085906905fe0c243f390f907064b3c11481b3129a253c5eb894103be24f20d9c62f01ce5b5c3dc81b313e6263438b865a8367076c4d5410b8422259c4b488d11275009e10b82110c5e047c07396d7097e12f4258845b08aa12dc0d9862b12161bd437e872f1f621b0436287a502161f043ed92cf070608b412780270bea034c2cc809d1cf2183c49d402781ce5b5c25e8455004e031c2f881d103b204e487287131cf1093eb53811e845b008c01382e3016a03f20d9cd7d042e0844317811f01ce5b5c22a81f50366259c4b481cf12760bdc92f822d06d6238c41f824f0da609c4af08fb08367047c07396d7097e115425b906903663ec4a0695e106021b1210bc62f042d0c3e39690e9088d0c1686e811e8603047c073845521ba3fb40cf86e705fe3eba138c0e7097e115425b8ee4842f103c08f4211842e0844843426781ce11541128f6d05363de2112c2a12cd1084610b86510c5e094c33d8293097e00a4133822504220c641474211852612fc014821104e10896133829301ce12fc22a8029003a08941318bd905fb487c1be4267852600a400e829b052e0bd411282670e5a0c0419742f581ce5b5c22d845508b22f0c7bc8bc5227109c607396d708b6115422c8bd91eda44e41508e7684a70a4c08f80e72dae116c22a802908b2115c6008bff22723f4414d82a11f5e39c4a2784a0842f09c411f829305fa531417a82530602085c14980e72dae12fc01496b321f10c0614984bf00522c5a17ac2f5052609c411f82f70c5e039cb6b84bf08b6115422c84b706be06bc36089f50d5a301489c8fd285eb0a4c1cc825306be0a4c1cc825304e208fc17e94c505ee18bc07384bf08aa00a425b81af0d8227d43568c05243e4672129c29304e208fc0e782fd0c3e53140fa82f704a608b407396d70f720dac17a8839108222e447287370dde1c543888633060206bc18286ad139d0c16887949327790c0614984bf08b600a422c86ad2c8227da17ac2f5049d0bf61298271045a039cb6b87b908b6115441e862b12161c3c180946711c620fc17e829b0542569217ec2fd06030a4c1af42fd81ce5b5c3dc966b0d46263217bc45b08aa007437e8a470c5509c608f82710cea4372138c2710d46253a138c2930c5e047c07384bf08aa00a400e84b7079620f43948675148e06bc36089510d5a301467042538c9e0a4c08f8455039e021c253423d81ce5ad2118c14f054a025a10bd1db2339085625e84b10b2e078496141b98d5e419c4be411f823e26cc10a811f13665aac07396d7097e12dc3eb87dd138226fc10b823113761b0435681b88463199498c421781ce5b5c3ee8230842b4f544de41e181ce5b5c22a84590e5614543c1918c823f116422a811f0a250726138890c823f1cbc392811e8373039c22a86a31f625b0c4ad83090566085c4d08fd30762260a0d9c0e72d9d047eb4f80e708aa06cc0878c01023d06ceb4f86790e86047e07396d708aa26e434f89bf0e561e0c8c68bfb0dce58ea073c0e70f86021c08f413d93b21a7c4ea411b8f46149c1a4918c81cf1f0c0738085023d039e11e81c901ce42fc09e811b181a07843a5864f21f212fc25e845508b212dc22b81b90a46149c1a480f9231a1e8c8b387750a1a047cb53806d04fe085416a80c91a3206cc282947683670724073811b181a1ee44d4890712ea24cc0d98a36842b072407390bf08b2115c09e811b181a07840dc8527097e12f43a590f90692463429187a30eea12dc3f5811f0cd609fc22a80f922ce14342f784b10052007476b809d2daa088c10a89a9061e27a210ac0e70c2a51dc2828e6c837306e410a81c90236101a10ac1b9047a039c08d8c0d027a07843a581c908b6116410a83fb07ea1a7c4f590b5132d08f60e480e7073908560e481b904e20be409e80e7023630340f0874b0c9e43e40e487b9097e115422c84b708ae58ec8c6875b0d3e275429a8531023e27744e3845f0cd61f5c286887913ca1b044f585eb112e233c45084f083730724073811b181a04f40f0874b0c9e1ee44d7894f0eba24344f489d9042a08f430a85350a621d9c4f089cd03725b14493423d88b611641fd83f5133a27da10ac0e7129e078409e822d13de19ac08f41e18392039c08d8c0d023e1fbc3f387c1259e415434f80e7023630343f3811f0fde4b3c3e0830083b70be419b41c9839241a422d80e70236303409e811f0ce21f9c22c81c90e621d820e4c0e7023e046c606813d0ce21fbc3f392cf0f82199c33a90f90706076c1148215039209fc19181e0842b039c08d8c0d21f204f408f86750cce19c43f787e70f824b3c1c181db045209fc191821483c3047c0f08e8c8453104c18c84bf0052008c25b80270d8a08f485b92a28393104c3b780e7259e046c60690f9097e12dc3db86c50452072478842298632047c3e08023004e03f44fe421588b6039c08d8c0d027a047c33887e708b2076c85a870f08260c643f787c10cea0e0c967866721f2193c3dc84550052008c01384570b66127c07e806d06ae3684114823d144e09fc1af873711c6239441f87f9042a183c17b893a842b094c21383f91251076e073811f0236303409e86710fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c27885cd1cb50bf617e8315856e2cf41d442fd855649f416891d70036508c82986c30c5e526c441887720fe394a17bc0510aa2219c2f58317251503be129830f052200c472a8051099e0bdc17e8315056e057488e8e351b56475c1e492e5047e1b8c03880ef0ffa060417a8e610f4a396a18cc03100a2114c191431585fa131c35486df006201442678453062a023415591d70632085c190832391260844074432189e2521489540e9912603a4440873b2935085e00e821725da414a18cc6910dc63d743c793671ead0c5e0ba85190152439c9ef431585fa010c263803100a2133c6e98dcd0efe0a849f88895112e218c400807105560b448eb9335047e0e140a0952306190bf635486df05a21a4418a83171e762ef45dd80e90dc6521417e4317a0fe478caf58e5a862b374c6e7907f10f21b8c44b8ddb290a2cb46ea43138e8642b2187c6d11cbd0c1615b83a8860747bca4d4301894a2bc217fc5a127bd061e9f880e9811a00c402884cf08a62254449889720be2204400906326b6526c9ef8071045e10040748247103a216c41388bf0c6617fc42b93f50a9a061a17ecf3d0f1e3d0a10ec21d1cbd0bde05f825285eb014482f888116ca4c0ca4d42eda6ce3c72171c6df1a810b1699593168523094c79b8e4c84e3397436a959e84cf4e249da42558aa614245f342538dce393a127c551273d08f6310929c84772a2443a88791102225c30393de846f47ec06a422d8f4a5a42114ce5f0daa3972111c1552419087e00e84c704f245b42aa85532402488c2858ab2843b136472a421789d228f210ac2e11daa1a4486880212acd07be110821f03de1ccc386421186260c543f8420d8e660dc419841fd846619a486141fba4f248e20f0c6c32cfe139430441db8302137c0a592f2839f1cbc8e941c989fe49ea0dccfad04de37e20dbce7f0a0a39e20d9c05709b64c3c00192f4833f007411b823b005505f63e890ae82b31994861413d861647e209bc4c5023f13acb4b411b88a6152c912410f8aa2576a085c14325522ea2073c4db00a64d6c831817d2431021e2ab962a8053100c1624027892e2a0a011c38d02b2531c148401d8052039cb6b8027003a12fc3eb84b7023e115422b849d0cd61b04011851b1fca1b447ee402981ce5b5c013801d097e1f5c25b811f08aa115c24e866b0d821d2c22c80290a1a17ac7fd86d11fd500a60118027023e115422b849d0ce204dc3e081c90a620bb2011c0e72dae009c00e84bf0fae12dc08f845508ae127433586c10e9619c409b873f097a116401190bf00522274291852722ce17bc1a4918d0eea09fc0dc80b91fca3d047078fef1fee4de49d84029804e047c22a8457093a19c40db401d810e04dc013811f01ce5b5c08586710e96046c0cf801d005204f409b810f08aa116429688c728ee06ca0dbc1370279007604380e708aa007422b831717ee54445fe8bc30a36073a0cfc11b004e1cfc07396d7097a115494587bd231a067c601411b804e1cfc07396d708b2115c291811b2691021e013811f08aa115c0438677094500a609b80270e7e047c07396d708aa00a400e84570ce21d2c111918d0f7a06dc7c18f890a3604f20dbc0e72dae009c3a5811f0ce2115422c81cf0a2606da0e7c98713aa07f44a341b7826e512c0d9c9dd0a5a271a0cfc6d32c7504de013811f01ce5b5c25f8455003a12dc3e887dd0e4204dc1db934927a6067c33586c103660c5c1a28347180654445fe81b91786105c0fd80b505fe0b9a0d9c027023e039cb6b87dd0fa24d2439f845508ae07843df875e833f039cb6b80270fba1f449a487210e7e067c3ab875f067607820cfc11f08aa02142534137804e1c840db811e821f15ac4f04027804e047c0ed810f026e19d432489630d42279209bc10f03b6009c08f8029003a04dc33389630d4627bc41e821d21b2076c09b8027021e047c33389630d4627bc014801d107a08744f681b30f82524c484853d139104de0ed90bf03b6043c9c78029097e0bf40ed810f271e0074014822101ce12fc22a81fb178633840ed801d005208840fd82f507320834087867b0c9e116c22b872b033e04dc0ed84bf04a9067e07396d70f7211547b6826712ce24ec4ae934b05e2183c46e8953230221343d788fa821f076c07396d708b6115422b8305039e52440878c01033e42fc32293190f420df2087c02703b6258c0878253210d076e08f845508ae076c24f41dfa93643248ab41db847a0a4c073845508ae076c04e81df1ae6133c1088885112e13c489f86e7019a356a108c23d03b6027422b80e708aa0a4c0ef8d73004e4fcc0d78cfc83bf050408f808501ce115422b8097100e47d444088950da2077c7f282110856381c37380c31f4d084607396d708aa115c2f285cd0bae3ce47f08fdf03ae545a0efc027099e11ecb5284f083b708f414981db0192039c22a8b6683b7009c073845508ae3a6468984cf03b6440c94a84f083b711540738b851706170c2eb82151d3906ce18b80e72dae0c3c3f741af818606963738d5a8217115422b849d023d009e10b811f08aa115c0138675202d009e10b862f01ce12fc22a84b7004e042c0d280e72dae115422c8457035e1f541a48bf72c761b4c2938c030f4a2ff428d894705f226920d2c6c11f61042e10b80270422047c085830305fe259c17b81af088e) (ReplayFast.packedGroup 6 0x2cb42fd942d291d116608b948f1a5e224c274905f110248ac83193f309820af431790ab26161b0a22bc0a501a5104e6b484131af1115602b80111a4a045ca478d53112613a42ae905f110242ac83193f30bf60af431790568893036c223c6d11a3d105e150877f02a62302207c6e729fd101e154838d25a90fd61ca922287c75a1c09f42fd81b633d417e80db0dce030c68742fd81de036c17e8c292a6633e217ec0ef0632177c06d84cf07ea1b9c1f182d705fa1fcc44a8893110221642038c2d081e30fc2a591750092532a207c2d709da066405c804923de11fa203d17108a6051c2a6808f12f2477c3428c3f165a311217ec4ed05fa52ea1fac3f509b2310ca998d5687eb1b9c1f1cc332a66351a19dc6d118850c6606d8d1885eb03fc89d40db81de036c19d8319098e0bd41f183f50dce03248398e7708263f241c4932887eb03bc47586e701923bb21f1c0ef01b60cec18c82f5099e126c57884ff07ea1b9c1f143f591d603243738e3885eb0c6419d80db05ea1b9c06480bb1bf50bd6077849b01760bd43738af109fe133c1f1c0c920e639dc3bf815323750bd624d8af109fe131c87d861d0c2e177c03586e70192370c36894f51bfa228c42c897905ea37e21eac6e30da23ffc5e38ffc863303bc19d80db07aa1b9c1f1960307ea41cc203841301921b8c7d88e8706323eb2203c0c91ced0fd607783d500ae00440648ee687c7032473143d58dce0f5405d83cb019237c21e5c61507950f561a38b251b590d1e6f080c31ed90cee06d80c906231b9c73f42f58d2213a41be831081b703bc17a8e710676036c02b9533068e00446648c87098e33bc02b838907a9036e73880db18e50d1e8a683ca81b703bc06d8dbd017e3a0a19dc2f51ce203bca998ce485eb03bc1a383f5080e0bd41f1840f082e1b44052842f098e03bc2ef844705421dfc3738c75071217d422482ab23ae2b241ca8d37213e0cea224c1171969111e2638cc30712579c74844458efe010c2638af108e613fc30688ab246d10be0ae80d4882f015c0088c5e881f1b4407786e7195a015c0088c7d19961a4416890731976103c5968cc708271ad499f91aa881f1b8c66643e3993e55c402b801118f2131c1c48117194d0bd6368953300ae52ec449937f02ea578c9c2840f1ce639bc2ae84e907c60bd2207c4cf11024f7c28c8ee31dc213a417a91192455101e07783f5080e1b9c207441185ae0c4a207cc47017e3192205c73b0e7a11ea203d533080d102605f8db2880f101c20484d91b591026a5d88931102526c317840928e202fca438de8881302fc6f644078dce398a1fdc4e9282e454a1face6d01de54cc637434781de0d1ca5d889510ee54d483f8c62868f03bca84834687cf00649b443d5abc633aa1e5d4bb007252c21e1d2071c221ff21a9d53518c50d1ea9a8ca4864b13b41e5431189d2503483c835e81b752ec06d907084f3054c0a38c7a811f023c9b94271a39a0c42129c4e906f903be72a827904a609c407742eda6161702148c2b32b3903be12980ef018609e4148822905c60bb436f8e71006a0a8c9b383d71ebd0bb636f8dd684f3094c1878d2704a60c3c1a980ef093609b45e480c3007e0c94148806b0d2209e41a384c521e22e8423883d50c3a1424900922305da4ed4151880720be0f9c02b935b02ea0f0c71a92ad1cb50f0e1688691245a0f0c1ca80252ac258aa1f3c4cf1baa0f962e6910285db0bb46e443478d220fd41fd8035276a0f948fa834707cd0fee6e48f1b05da523c274856087eb133c14982a3054a475c78d8f13071a1a7471a43e7a6ce0f5c7ab43e5899e596c6e943d789d2133c04a9103100e170caf640ef84a60c3c69380ef064a323401a830f06a6133c34882a307ae440c5d085cd19290c96148825301de30bc0618cf706a60c3c9b38d3f09d21a445d0922b064a34f21f1c7a50bf642aa1f0c5d72bed0f7e274839a87bb1d0c39f867e87b705d415e858287af133c6468c930bae58121eac0351c990f3e26281f908e10f2e0fe953e803b00748e543c9803a1d921e3c01d25090f1600e928681f7007407d43b7803a5962075c01d01d50ea600e8488873f007498e439d803a1afa1cdc01d22d90e2600e92ec870700749db437d803a4cf21b8c01d20e90d7e00e84c2840f0074103402b803a00aa1a9c35f25620d7c7298353053a393a1a9c26f26760d4a1b7c5dd1eb90dae43b896086bf0a4468543538dce372a1a3c895291d0d163688f408687142c19dc61d15650cde30696548523094c06482908663478c83f432da91e224c82f9410864b224ca47432391ae224a190ce8706331a443c7428fa2fa0a3a18bc82511ed0c0e2a585c70ae50a460778c6084cf007491784c509da11cc238861b2cba15e4a7641df8c5e4882077c29100623954077830f03be099c36f84cf19ee1b8c6a283031a7a0bdc9b38d3e8607023435484cf04770c649f841df9caa094c148830f09da08ec15181de847739540778051099e0c5c00e80ef1caa094c148830f04760c0c69e84c509da4622181c4ed099e0c0a18bd36b1a7d0c0e9f882fd85fa224a11dc03104ce01442678d3920fe185411d41dfa3de077a17ec881060503be14882531caa0c3c07782fd00860c14129830f01de395414882fd0086132426782ab05a2475ca11821720a61b0c317949b110a)) (q (ReplayFast.packedGroup 6 0x494c74040e98dbe03a40488479097e01ca074c09108f214ac06586df0dce14541908e7f1cc61b440d580a501d10c8637385151cfe1aa40d5853285fb48bc8f586212cee11da11bc6df08f212dc1a78321019615ac03682fd0ae208dc7234571896e349c19044b78dbe12da2b5c32105fa032462f44b78642024423c80cb00210c863738e3905fb0d3c25b856b064205ec17e80bf00da06ac23c8d271b7e1b5411b8dbc864315ac03684b703561b9c1a7847902f60c846d791fb1d0a1b542b8432180da06ac190456b8ad60bf405f80c9188d05ee0d5847901221b7c0bd4571846e3a0a2b5c2fd0dce15ac63242fd85fa12da2b6d15321dd14e60238acc896f11e407784b7097f1b9c0658538896f11e407780cb0dce553c3738b7f2c7611e4077834f096e39e4aec8e8121de298225bc6a9069e031c3738c6502ca132426784b7097e3a04a128a6109d20bdc1e49108893b146463a921718e10d3e0488479069e14aa204c6d51d810d3e065830106210a3e274839b0d220a3a180c09108f20d3c2b880ef00e6032405f8301099e1fcc449905f0ada1b54693849c86030d3c2048571099e11e407787f3112a45c404880730c9e177c06483008a4702fc6264409869e148c23c857101de38f447584088ae3032c1a7456d98be54cc71b456982c63a3a2b0c5df01dd14fe73b8163272514d634891a4869f1b7c29a8523099e1b9c73c8e391d06131c2a68621031a175c9f884ff112a45c42b88141280a0d3a29ac09108f214d429f80ef00e615842b4856b817636ba2b4c09108f21ba40394561899e1fcc44b88010dd2398c8378c648a7f14d429dc6e70a7302f46d74535812211e429a80ef00e623ac3748e388a6b1b7c0638b510da206ac3738533811a08ee267823b1cc5148e04884790a4614ae36f80728a4714ac29985230da2349c76045338a460c42295c5230a560c42296c0c518a914ae73686d120fe3b040628db92bd60cc475e4523aac6032c28ac6e7018e3192289cc63018636b2286cbc71ce9130e137821e897f398c74283311d0112f61378c46896f00cc02884532bd61a5c9b244b1a2ee3272251d1e32bd632d205bc2af03da461c14780b706bd0c06a7a84ff06011286625826f195908f6a96917681d32e7c3738dfd01d2523a11bc041284a08dc917823c893b36fc5d48e48865b13acac84237846e01041319425246245ac30f861925820cbc19f864d093e1a02190c0a501a908de4e180d480e700440398d27002201cca7c8321065a08da22dc4c7071108de693845b046e57248fd8dbc88b708dc373845b164a36ba22dd1fb1be10c86077845b1a4e015caf186e70dc60c847e0445b88b6127425080bf1b711286ae48236893b47ec713445b9a4e116c8fd8e0a88b709bc3738df680e70044039845b088d11ee3688d9888b71a94077845b2b9234b406a445b8da2116c37380c91d09116e751953518e90f2e3688ec086a700cca6840738022111c03984c7017e270a10ac26f1cf106be3688ea280e703bc03980bf265101ce26781af0c4257240c684ff0bca13c444a917100e631bca7a923718be2ec46334073899e179403984f0835f02fcae28b668023133c077801102f60d4c1e585e509e2224c82f8859035e39c46bd9533098a310410a8d03022e2ea46ce83891a61085626284ed00b21a441cd8ed5174215240ba94951b3906be077801102f60d4c1e581af042a33d408b8d1a842b03bc2f284cf09e2224c2a884e9236613a467e83f5096a48aa0d7c0ef0bca133c008817b06a613c4449885911020f2c03584ed035e0854262847b08b600fc24d90fb08e2185c30e94012ced116ea9984ed0bca133c278889310b230fc4bc845b185911ee2628b431aa651c44bc8c311a4a00fc24d90fb0aae11c430e9674842b13b42f284cf09e2224c42c88811a9635e4a99851b12f230dc23d8d29018618bc34882e1042a1b2c244c1750f3616b20d7c4ed0aa246cc0778d4b2a6606bc61b446189da0e6a22fc4ed08b3131422443cba9fa19021a9c44702f70044077806b07960d4c209817b08be116408b953318e2045c76284c90686126c87d8af10c2e1424a54889320be4d6c0ba8ba9022e2e64722870d072a53c222fc1171cdd05ee0bd80bb0192087e3738dae82f703bc0bd953306a6104c22f8c73188e13b4a99806b1646087a22fc45f017636ca22fc5e5099e13c444988592a6613246638c4f12f213b463e845b8aae0e6a0bdc41306a603bc738845b02f6179426784f111262204230806b18922ca422f4461a8e239ba22fc4ed043d116e2678de11f1217942788893110251c405d8c9e88b3045c74f435381de0d4c209950900ae578c737435381de54246d68b2506a603ba22ac66d21b60972224c5510735104e26483f58d220e0a1e5c0110da203bc1e5806b082639cca998c751d460bf42648e4902be155ca54889320be4d6c0ba94ef027203847658ba507e90bf617e94a887eb0fd487d441381de39cca998c75017636fa1e5c6d12a1239ca1e1c0c918c50c6601883c285fb4e045d4417b817636b206dc55109d60d7a008c0ef01b60bf402b83190bbe00442248455079654cc22b845908b617d4168922d0826045cb368c3f16a62d3c748817b0542367424d8ad105d209b424d8a9715764c341848af288b7015c008845708b213a42ae869105a2) (ReplayFast.packedGroup 6 0x5548998e768b3f1884134849b007a44cc2cf8aea8b47168c2d684c30022188487d84b525ba1b9c73f948f034a004444a889323ea417c04b949f20c5168e37385a3018236ba2d1c5ad098600443108269007a0694267847901de45242d145ad8dce169636f8e828477130411d44c396ce130c00886df0dce3a0c13481a50dce4cec1528e77002200f4899860d0da2258474295eb23c63a02261c6e7098639e2138c62104e1168e97080968b431b54750427784ee52a22cfd2c10d0516760a8814f1fb1160e0aa8e888b0307b401545138dc6348217ec4c5008a0bf2221c0c300b200f40f682652a0e458c01580f3239d0b4e0c984431f3a093c4339517031e1d3c16994bd0c76415a190cd27002106960d280111a4e0c82220c50508810cc63488330897f171c81e433189da2232190c0e9088d0bde00c858083d7310c0618d0481b318242a680d90055004636f8010830f32a40618dec82af030c6d9407388320b92008c0e906421b44039833103d611e40ab801103560bdc25f86e301d2133c5af8b61030e366a25fc15708f200440d581eb00e61b4419882f701d2133c2f784bf0722224c9f88d18897f03a42678b5716b6061c6cc439189d257b217bc5ed0aa203a426782f71a42443444990ab09d2347a17bc0e9099e0bdc68f407388f2055c008807301d2031467a42ffa0be220417f935a8663055c0748d1b2ba207ae07481eb0643055c68641eb864211e40ab801100e607ac25f80e90da2310c1988390897f03a461f80e920fe57ac1c8c0c518510c86039847902ae0044062815700e603a40f58c3718524d9c61f8321187a13142a883df01d20cea190c0e926ce30fca47889311024fcc31786d1290e310a0f5c47902ae0c84008415782ae0b54039415783d62ce40f585e5099e13c4449905f112a47d403981571cce144c9b3906326b62ea40ba8c63057a08c40d5806b1ce2126c1c88e6f2bb638dc2038e648723126c01f84c521e211c45bd8e6f1c6e3994284816124460e448ca41eb82ae022c03982e9099e114c23c80ef2c7607ac25f80570b0600bca3d859d1cda4fc4449889720be2204108880121021cec9f3459d898a00bc9c4809302824d9c73785510bda164c284850b16f6007436884e91ce5160e039847901de0334631456b91020844840873b015512fe039847901de055c1f0c0c51b5907ae733815782ae12fc0f580350ad507ae1f082a308f203bc01a807305d20c842c18095100e417c9ad888123ea45ec0f58ce68b33071407f8b068a7743849cb452d847e506225fc15700e612fc2cc83e1018600d423c82a30a7614b407745998b320f8626783e08b3300d423c8c55054614ec2c5c0cd01dd09ae275825b04d60b122b5c2a30a75055e151815708f215ac077449d9efe232a0abc157054601cc1748035099e025488183210b06201c708905f11024d6c21981750b4212722c1c057006a022c229809510124ae44038e11048e090482f88810422418c9ad93f30802039439d921886430334039415780e6031403984bf006a033415186d10dc60c8462d8c5d178e315a039c6e702ae1b9c0398e628af314146fb40738fea01ca2b8d57f115d01ce37380732a9d15ae01a853b899e5632299c633090514ae399851080e7133c23c81a50dce01cc2998f6d006a14ac7d593e50ad6440c2f280c101dd14ce73185330ad615c401a84cf08f20a8c19091031f9a3f242f2853a8ae300fc5be849b16fe0f5a2b5c035099e11e4151947b0642440c3718cb50bca3a1c29dd53b01dd14ce73184cf08f214cc01a80c101de1794afa4533806a133c25f8515196512fe151947a879f00fc24d83d680e71b9c0d28073099e11e46f88ddd1bf600d4151947b0642440c6258df90bc6175c01f849b1d0e0f3c6fb43f5a8020f5e26284ed08e211cc28586172ced0c8626783e4834b1b9c0abc0e91a1d01ce0398157034a4f949b386e71eda3eb401a83d6834b13149b386e707ea3a020abc07301d206949b384c507ea03a468d40738642055c0398fc31ce200d414a936707ae40b2039c157064201cc25f8fab1f0e00d414a936707ae3fca25fc057099e1b9c5be8be51ee64ed4403905f110241ac9ad82bd02ea4d9c3718fc1097e3a1a0abc6e702ae0c82295c3e11ed914562eb95f482af055c73144bf89d21e9447386c3044218bc92e85c0896f1e94348823a87b749c4596434f893649ec2af8be724450c86074847900221b9c6b093671ac6523c449905f11024d6c9f981750c5e4a34aa6423b80ae417c440906b07b64d6a0e4c60d039108862598559244643ea0f5c4cf22060f5c21985a119c5055e86a93b480e72d44267847902ae06ac039939d14f21b9c1518f7282af1aa404686e7047639fa074c0e902ae088402081ea85cf132411bcb3d266908860488479069e032c0ab41eb856a508c11b417b83da0abc01d8269044245ac30f832f03d60cf4173955b23ce46120abc23708f2055c077832102f5055e0ab853a85fb13b413382fd09490d3e36f8010864353dc0744311a4d241c20abc15706031b9caa7415781d208dc26483890dce4d9c74040e9812211e40748301019601cc0ab8d2708110c06188815782ae024423c80cb0a55055e04884790a5603a418080bd043e015c0ab84cf06420af411e4321a0d6417c36886e30dce224c7438e85290a))) (q (q (ReplayFast.packedGroup 6 0x3ad2325c4c5093600fc238850921f6187484794dd09ce19268d693c88c8b0a7494143a9a6da0ea2023c4e5008e0e6a2e8c81b0ba10c860bf948325fe0c82320c03729910ce66888338844f00bc01b8cc4840f089c03082068c675374ab5461f8972569a0d2c147034908862ad8220851f0e24147459d8b3a536a0e7c745039d147e2ac9320873f133c1cf41f58ab2147a008c1f5002117a602288468bc343e4ad9400d811a0032102c4c52d2d00e601c820485df0bbc986446f892a11ba2eec04125391746046963e8223175c088451f81be147a295c52b05ed078e0778f4483af075c0f185968b9317347d6436fa7fa169a19ccab114310c9e1b785d10b9217847a742eb85d637146e8421b822a1d22034c4e500be184c034905d0111082e193820b04360ce22eac7c70c3d17262ea85c91e9917462f485dd0ba23d5a315cf290ba6543a1b7c36f1d750826272805f0c2600f4044921b041203ec12b408181023a32312d1d51d19187e3e587cf1601186630c8b1b0f9a2bf230cc7c90f8e1f1457d42e5832e0b92309c74529a910562f185d720690e861d08b0315dd0e861d083b1074e2b921d0cadb07422b7a0d4d4bd035216d411c431186223a321d5c419082a1b1a188d3510622362a1d1c7a50bde1fb208ec11d0cc6197c53940778c2601dc1d58ae107462b9a1ddcda71b490ed630c83b515c60eb457e43b587760ed456f4619955e2b241d88ab68c27106c56e807686df40c41b7460f8096137c953881320d50da61b494848307012caf1401583060052304cc8711d6325a303c15318c117fe2ef95288bfb10649dc45b7a4b648cc93645b39016200495345a39db20fcc6ee456b8b5e17da281c5b509250bee3cd93eb0b5507de124803109aa51d4953418588360bea0c1c1810b8e4e0a00ac4510062012c04685c7290a4e0c44a88970306061443b88012226118c9538503048e09040fb80148acb05dc526809d14f9140641588291046417c9fd4121824200249be4323a8b2051419144c380124bca25fc50b2ced128e01c84a2896f55049ec44a3a6ba184a250c5e52c09102e7da88eb1dd11026787840902923a5a204cf0f11ae40ea1e3d51f04e60d04292439f89a2135470b4369912a45c425f4339878e0d5a197c5070a021bca190c5d529cd069626d805703490c5e01a8e6a8623053469542ff80a20c42175c17f21ad09ee0a48e40846b015c11a427197262e3c386423591924ab20d8cb95272e38d20d2c177062d055e0a58e40823f054457b40e9a9123312055c0ab01d2337208eca4f0cba294a074c0ab1962091465140aba8be3ef41248f7080ff0474008807f01d2055c05580a51a5a0342055c11d0022055c6968011023a011405581570c4221bc26281b10dce58ec6d78b7f2ba2047c7404157843e004469385ac8157004408e81571a5a1b9c0558e7e82af02ac03f801101d211e48e88d27015603962048ebe815706c426780ab099e06940d886e702ae05540a58479273a03bc08e801101ca34b40c4ce771b5e062471c40e581ca087e36f86a481cb06c426780ab034a06c4373815702aa00446938e772a0e36ba055c0ab01ca4fc20d8c21f036204740088d2d00fe56b463a421f864206c2108c2a5053a39da0d8c07f16a1047603f81a5002203a408e821f046a455c10882a5014a1b44068935908f203a403f811d043e069411a8211014a039436f84cf0dc600bc92184f1036203bc06885c30da2004421c82710ffa417c17f9063096e0af4131932c84e303a403f811d034a08d48ab8211014a0394267802f09e203441498051228e01bc11f830d057a418c40b88852af908d60d295bf02390846108821f16ce03146d94211834a047423c8b3901dd02ae0d2802f00a2022c00881f5099e114c403880b23ea417c44082111002418c2059081228e0bc432c80aa81cb06948ab802f00a2022c00881f5099e114c449889720be2204108880120c64d6c205914700de0bac11580e508024f9c1b483390daa4c2210fc1a5023a00bc028808b002207d426784530dbe1b9c10f933b0d42258443a88770ad5087e0d282d52b82087a08ec11d00fe069416a9549034a08d416a807f26761b9c35084a312c108d60d2807f05aa1b9c2504157abae069208ecc6900ff01fc00884c304c20694074847902ae047413d92dd04e203344278293046a03ba13dc4c308f2162c08e8157034a130c16a85a31d1109de2f882d282af0044261807f1a5a0044261807f034a0b542b2861f0c320acc130803d230639448ed81ed07160ba4b1d8b85243a1c341cf80df06ae0b2cace86e31d49047600884c300fe34b40ab407f898611e40d2807f023a1b7c2c5814f1d25047626184790b161b7c03f81a50286047472340e7a73608c203fc5b300fe0044261826105d200f40d2847901de16dc13b86df1a4e0a9c2b2918304f6188c960832f06b23a4c15282310da22b2c4038b9f20be039c831822f04562a3a13bc47901de1b7c08e85b7034a133c13b8e46823b004426182b304c200f48c18e5123b607b41c5856500fe0ba4b1d811d173a391c92a921d01c20e7a2dbc4c3018636f426180c300221b54ac245b3819a130a03fc1a509860b5403f45a3a1c208c20abc1a509860b540ab44b79c1a3ffc7fc84b71ff9130e2d6801104d2130c31092dd0dce168c01e81a51cfe) (ReplayFast.packedGroup 6 0xffc137800d000e193406382b105e63a3401d86e11d6e09a424c81ed1ca20eda179c6791b6d0ac66db80c705e6152c32e93cb0ba20a5c3698f530bea17140bf90730562068453e45d188a23c647cf85d12699197606382f30dc219ca179cdb71d1a0bcc3698f5327961b847a843ff9d660ffc75342f98a0a119445482f887ff1934137800d0cba36dc26b854b08a2015c33086791d1a395c2e5817f25ee206445985ab07fe06947e3467985e6395a206c7ef081a1f92339c44f229a39c47a882b120e60a5c0bf81a114fd1976063800c8237015c04684d72332046c45393e08c8b01fc74c400d8dce0034326865704de19146bf8d0100ae137c0468d8b0cba21d4451850502361a6c9f046618ba2459232ecd011bbe35fa322c29d0cae09bc006864d1536201c44086610c8a195e0038e9a801b1b9c0064653a79603a2006c00d044f03f40fe40e98dc23fb2006c657000e193432e800d08a203a461d8d8b2aaa362c2a58d010096137c046905f0da621548358d910d0a194a074c00d053a089c83d8807101621e4339925b01d119ce82f8cd91c3e1b4c26f91b9247e4072006cd751fd23314704822720f6152c26f880720be00348dc923f1fdd1976003826f1d35195e0038eb71d3651fc68b45f3ab36455a2d4c4c528d6142424b92390e5e423c2729679269d001e37380068b3f010c263946b092e120caee456980fe3aa2299c2450c2256c228bc6d31ce513e6b188516895b01fc68a448380be13e427a899f005511b6257946a800f001c0fe439789ca01941cb4455a5460fb21fac15507e90f1e32b819f892e017c01f8c1f095e123489b9117033e0f1c27a832524f50f1e82183c687eb421411143d78be21e3452043258df61c1a17fc3ed1e22500a179c17f29d10afe7c781171bc907f63708eb681030fa4040400783fa001c24a8af100ce04a2086c6d319bd02d63698e2280b75374273831b08de0432003c1fd098e016c32682f3016a571c75384c70c42063427f80b5000e15a47469471110645c417c8eb2800f15a474684c7199e001cae38cd8800f152c2e2877f0ade228c440919922ea314c00382be816b188405a8343284a177205ac4c7031a4cbc2fa8ea7098e063427f851b01690be62a585c50efe15ba05ac4d708a63acc2a585c501690bce02d864d18da39ac17f8ea6823f152c08f41fd9a2e07f432682f300b631b2179d23b100e417c24a86d31d7229ec95287450e1658c46db948b22950afe2e2854b0a36135c42c8b690b4e4bac66f427190b2220482f851b09ae152c2e2947916d2169c2d4868b0d12337c3cd84050f3a22bc4798c53117a015c83182bf0a6507f602d864d18da345c753946f2475016e02d80fda79604a202dc05b018e126c02d8af109fe193405d81fd1b6e395c0bf94e91d1a03f4839800900ae499c77b41fd80b602ec3698db71d663a9c02d849b15e21424551861d0c2e193472b817f26b620644598eb90d222e3c5c98ebb04e225e490087830f424d0c72041d185260a6c5288e8c821b46b41af40fda68205040a98b3b223902d658a89d10959016e2cf86d300b601769e58eb880b7345c07e80b500b60434326812901823a9c6db805705e601748d040fd8c9a02d409480c103fa016c086831720f6201c440905f05f20744753405b8936193405a8129018207f417c80fd007e022402d805d00920bce32d80c105f219740fe849b062e3a9c83d84d7100e417c440851b1b6e120c835862f05e60bc4340867d15261874897968285f30c4c5e88b6d18120af495541fd96d62f346038b21255503f632d80b50cba03f417c8eba81fb02d4326865b0252030418b907b100e417c4408ea703a2016c07e41d189ae09746db851b00ae418c24182bd0c5e1b0c3d38eba81fb220482f865d018203f487d84af096a36dc26f851b00ae418c969848281fb126c01f86170c3a19cc0fe8a330be6074407e80df0a22468c38684710f4212bc36042f9893643c42f88324816b02d4094849b01062f2417c80d3007e126cb1a83d685f3034c05a81290936020cabd963500b20fd4236845505f217d408a837903ab0e040ea446d89362f2487d867d24f61a0c25a863b0e4a0e04474875488ab02d4041845487571b141d590b888ab187424d812900b20fd427685f52af604541bc83810d022a7423685111d7613dc3f686b706bd0fd60768ed4816b02d406943258ce628ca05ac03f093658d409483f509da126c01f8059011217d4192932f14661cfc850866d0e4a43ec25a84550d8a02d496d80fc864b126c01f8059011211c423a84b5064919de00788348ccb03e413246638936198ca8f86692146471c8a784af0cca43ea334c03f28d611d42579251226d198e02f849b214219b4b0b90fa8cbb126c385865c8cc3400c8cc8e1e8cbb00fc3a2957b265e14a488b847506820d3402d860d160e00ac11f81e7106a39aa106cae9041a022232dc297053a353a1cbd1632a0e22bc1708ed5239e1e8495a83968cb3468ca954657892e017c01f90eb24e6445c90d914f091a1d0c25784bb08e611c4300862321224a8427c870d22820d441ca80e28cab0a0c13f928906bd0ea624b803f004e139c1d48b628ca70af48a5407d898a01f4566843d1f3a11ba033c4950c72139403395128ca3010c24a831b15462bc454186170c52073a326ce810dce)) (q (ReplayFast.packedGroup 6 0x2fac02a8e7720e60684542418983120352128c07f1be603bc5ed8bdd00aa39dc839840a83bb023401c80070c9a2f845ef8f251f7237d42e5854b00aa3a342fa90731dd606840a3856511ae1a8c9f6405d800e39e43268007011a39f472785cd03ba09bc6d7817f00ba4e0c63240ad80664bea02ac4df0b96152c8d5805511461a1cae7405582fe152c8d58153114622b482f88592b9e20c497b8053015a16ac34581c100aa4f34201841e811b00e40038e871cfa023412882b12a9d0afe3688dfc856303f426380471cfd09463268007007239f404681dd0422125457884ff06d21dfc29f42118b4a39f20eec0fd1cf9023632680071d0e00e40ee8e791cfa02341088e7d04de13442cd8033112a224c44b887720be200483f911308c613fc306825100820abc898823f254e37dc0b2967084a33dcc2d185f1159d084665985cd02ca132426884f1112a21dc83f84b0811b39e413795f108a2312c0468505290a0da444a869927e907760638039800e19340fe84d10072077469a85d303ca30cc03f8d5d04a208446ad425184de060c67d41e580fe54046ae41dd807219340fe800703ba03f40f28e4f04a20a5e36886df1d0a447c741425198ca2e5c6d741e58b9a13440f28a99042a224c82f8c65290636ba0f2cf2109e2441444a86a106d507760fe800700f1062636f8f2b00fb4f2c768407981fa01760e885a48073001c68781dd00ba19340fe84d10072001c743818901a209bc03c878d087a17c43f583d70fd2059c262807d159a50dc2aa85391ee901e63c6843d0be21fac65685c9005e440c14993e500f20e5c951418980ba07f43268039000e39fc26883990b8e07940528c65005e026c8818895054647d47318bb5031107962e384d118ca00bc04d9103112636bc151905f299a012c7318b6521ea38e20eec1fd000e03f202ec64d03fa00e40038e871a1e58ec0ee81e5087a1e3402e83d70fd203f427f8167226a471ca2183f10526506a0f2c7e907ae1c9421e878d21f2059c2f884c520ee52bca1b81e483bb077412842718d465382128ce790c8239fa11ac2a30cee43ca0fec0071cf9017625784b9159900e60038e870c9a017401c8e7d03fa08d406b421189e2224c82f9483042233ea11ace772c7601fc11a827104a23572138c5a901a6192c1d4425180fe3c8ca608230846b01fc7d382279f621b7c9e58fae84231b7c207911f1ac907f60fe80391cfa089c68785f1042208d412891e9092a0aec2e68aba84a3084426885cd0dbe582465b4235842201fc2f98cae844f356c65682110be507f673e8e7903bb03f41e381d1a796553a0dbc743092103f603f8e7a812b3ed436886df03a100e604a80fd036e35846ad807f1aba00e488f840e807301fc6ae84d119f64fc4449905f10b200e420741b7812a06dc1088e7703ba17cc65941b781fa02543278e7700fe07747da86d103a103f604a8d0f1cee077436f8fc2812b357c1088e771f72152c2e283f480bb001c326826f00ba39f403f81b71a6a33ec6ae85d302fe4e0ca808c3280bb001c326805d036e343a02ec64d000e3a1c07e92151cee09bc6fa8d5f012a3bac0ad82111536202c43c880f118a201c2f881fd11da3ef49e58fbf0d0e089c7b8803d00ba0432113c45d1f524d8c23241fd910246647d940fd800e03f20eec211039907467e193cb1f8907362a585c707e906de108957281fb39dc07e82a51a1d03f622e81b721ee343a055c4ed00ca18e48d384930d861064a7d40078dce001a04acab5100e2eca003c6570dce001a02ec05f02b617c42ca8b27007a0734042808303ba484cab782f71f3a038457686052451001e02e82510c9a001c02e826f1b6e09bc76b809529ee0bac11380aa816b137c2a7814501f902aea128e8d09be074405a80aa83a338d411a81e2821b09a424c40b58a9e02d207ec501233d02d60a2850123f902ae08b8ef6812b07f407e8ed704de074404a817f09be0afc83f887520be4bdc056800b05e2546a04acf191162078a02ecebb016a001c02e864d012a13240b291770992554465188b1199e011c0864095a42a0176055864d047a09bc369805d1b6e00dc14e8095100e22048cc8ea6847b031c68b411b818e196c8a686e123fe363a055c0c71a2e51fc75b40398a96171c2688691229618e427282bd0d822d943cd804906dd001e3738006801b1394a934007800e3a6c01c82b104de193466c800d0236387c05582bd0582462c80e411b99b21bfc7cc40398562094401c80b584de36da01cc0390c9a0ac40068c6d0066152c05585050b8a0af49f48141047902ae025803309be41ac3078f2f102900e6326826f056200340558c531c4a37941218297016a09c408d863909ca09bc6f2861518a600cc2a586910d820be47468163087a14142e280391dde0c7c3bb82fe85f309bc17c8de484e31b84710411b84de37946298e13284241fa055c2b1001a02ac08d8e8d0c9a09c483982fb19463b7ca9883f285f7193436982fb009616da17dc4df0a96337c64086910c72139428285c503021b0417d846484e341cc1388f8f2a8a3b7a138c64f011a41fc43a86ff04e2333a08dc64d056202ac26f86d302360be46518f9f00961a448a582bd2a6241aa08dc77f05f2046c7c740ab81564534370926b19b90ac60038e9b05623aca179c6e10da6406c9e5901c8563) (q (ReplayFast.packedGroup 6 0xbc03f83e1276a0a8c4069103210612a411186e31b6236f46da84e9092a21ccb3c801f2252525c6e34369854a0fd21a1cd271bc50c866938d4c862348b46b742ff9a4e343217dc2b1019d0bde1fa84a922050ac606582b12c760bdc9c28e5f270a03bc160841c85f3349c72642f79b7e01fc6da963b05822a02175ce2b178e38ca158c2b100fe38fc71a8da90dbe3924a8a82d1231656ec73842b1898e58ec0ae807f056203bc6da8e8b170e2e2c1758eaf07123aaa175c15306420152158c2b10dbe397472f82c1892a2a8c30b8af1098e544c0338253039d0ac626385df0582012c17581530dbe0ac47658d2d092a39cc57882a109fe11149a0868523223b1a175c15d05623a52160cdbf0563131c158412f8556475c11b812f07350ac6155869123ae08dc0978a94853f39c4a8a8dec824f1b440938c688533152cae74127824e032c14c41e1a0a6078214cc127017e0a64018829f05623d0214fc6df053e03bca8a8f3e853f049c05f82992b7601fc7038185aa2a061214ccea304fb349c7334127824e344a12fc4070982008a105c6df2a2a35ea09dc6390a061b0a093c12704be04ec64f8cbb02aa564c8fa88950416523c627420b806a082c66584d304f9082e0aa9593101a420c3bf8303198e1b8c5e38ccc82771b4412f81270276082c9da880d23ea420c44a93f109aa37fc2c18298841755b4160413b84be049c17b80c5053e4e64406917302a20bac09d82d72732203484181510bbe01fc17c820b1f9d0be6276939923ea2254406908302a2177c03291a70c721b0c249939d28b216d49078e9082774e648fa8895101a420c0a8813b0bbe483c9f8429f9e62055414f880d23ea420c44a829927e10bde03f802f1f163e0c7bc82d7018a05548d38f152ada1dfc2ef81cd1aaa3e242a681991db5097e12f8c6884fb03149bb8c9084bf1b4412f807f024e09f47c182f31c0d09f612f812704fa54547078f8b05e74354b28427d84fa30749da880720be1b8c91686df1c1a3ffc77a8bc707e63fe2160d15723ea2254a478de084bf049c36882c1273220348b9815105d60b0403f82f30dc63f9c5e3922d1fc2097c77842f3858254549cc91f5112a1b7c3718fff178e51647fc42eb8bbe01fcade8fe48583031478a8f41276a47d444a86e31e860b0416fc6df1e7d0b0616b80ef0c72415ca428f3c8563290c707429989de483a105d20f273904ee36f8fd0824f344c093829918d2134c2c195df2485049e689963b024e04ec6348b971b6504eeb1d81271a4e06b475141279a2631a409382991ca607b41c582b3087216841318b851b660ac45da92431c7a0504849813b071a429c1f783e909820b2c1058c768563201c82f8b590db20af4ace8ea4824f0a6426981ed0566158cadb82cf21ca48d48c28685070a0ac40938807176a31a2158c0c51c690a666938ea284fb1b7c7fe42578ee60d7a128c7b9007108ee26289b084730604094421180fe36020fec49700be44dc8a7827d08d90776271837c83a3159c23241a989a637f2046c4d10119068627a8590833f17347fd419380fe36d20c7c07f1a99062603f8e6882af135467f406982ae1b8c03441858dbe38320c1c07f0dbe3f8a0abce7d0dca01a20a4c43d1ced01e603f8eae80d3052403c806882931b9c0344129829643cc00184c280d3031c0348e7c8237131493f886e80d301a468b40e9840a11c2034cebb025203a401c815700d210f4880878d05e501a67468039053a494c034880f04f6025a034c0e90072055c7468069053a494c3d285ef07f613a4424865300be44b40c24069a7960a7401c925300d205244768f0280d34f2c01c87a50bde0fec27492ef1826406c433824f0326046c0c7803d04ae01a424286910d81055e0ab843d22021e347594157818206246db818302ad0626746925304f5060e14e92530f4a17bc1fd84e90306301c8018867049e064c0c78691047247640d441579d1a0a7492985ef0312055c13d829d09d2060c22c900282af0a749298fdd02ae3bca0c4ca9b100e23b41c8900682af05240c140e980721e942f781572796062421e83a322024f143c58a9f2a3e0a7494180e8830b4f2c348817104720af416f905d2a3e08fc0c293c483133a3414c85630072494c1888097101a420c3bf81572796017c3d285ef09d205c416f81890a9a15d427f850501d200fc24b946b225a486c034961f27fe0ddc9e241898dc23c0a0abc18902ae3a9a0c4c0c11b6d055e14e925302ae060e3d285ef09b6016c04b8175100e08ec47041718d2229ac8a14095806a2182046c4d529690176206817080b7282404b40398072017402184c7000e02540468e7d01fa016c003821080b70d0c24a8af10a12016a046c0950072017404680070c9a07f40c181890ca216920c4c07f09a23ed405d8caf27e2225444d9171106246acaf98e7720e63ba20c1c0ef0ca2541204ac03900ba0234003864d012a36bc73e818901aa05fc2e684c701fa51ac0cf81d10305067e0af809d0b0e163c0d08a7d0d462a320c4d63b01aa2ee407784c728d6423c284850b269e3b420c1d337033d025604680070c9a077403f81891e4e37dc04a818319650626003808d03ba00e432682510312035436f8dfb27960afa0c4c08d01aa077404685f50c9a001c31586d100720174128818902fe125c2cf93cb17da) (ReplayFast.packedGroup 6 0x1b8c11f84e5147a0e6c023876d0aae4b94204436f89aa2d641b7923c8417082c693802f0dbe389c8168e7109aa0fd2105cd270dbe00bc7138e7109aa0a8c8818bc70829038600d80e100fe082c6b942d98dbe361214bc4c503ef155c23040e1895a58ec0fb4025803e009407086130bd107de1b58b12838f1314a0541af8dbe365a00dc01b035d013e21c83fa8037071c00d80c501de01fc026c1ad1d5d006e0e380a90796006c10f40298f0e05aa00dd63b03ee00a406284e729ba11bc9e48685092a2d8c31e8a8323d213145e9869501f24ea429285090d6611c430692512946006c368804d22ae203c46286a70eee1644a1e85f8809b0b3c1498297061a10d416c402983ee03140898e432c76031427394dd08de4f2424a8a8316c647a426280a5059e2f4c34a80f92752149428486b308e2528c016840116ae2d6c6ab9599020a4a445038a3b143e013c0268247005110060d68d0a83ef58eca6e8402838f10040fb80a9038d10360178a431eb1071e0e3840d1b7108168a98204881b58ec3688b730dbe100c71841c7881a58ec1e5840f019e48bc2a884e30bda454c0e3440f805e103c368840b083a0a8c5218f1e883b1b7c53c8f64881f087c2a884e30bda454c20141c78bda154426284e3040a0df400e94a10b2214740b387930b722ae4a1981c702fa1d22206cd192c761b445ae86df0806368a205c4e3092a59e4201c495098a138c102837d08e20ecc00c851f244507de0fb840180fe0ffe3688eae87c30a8c1528f7a87bb290c07741f7815207da14bc2a3054a3e020fbd58b088e58ec0fb82970da23b1a14bc08d052e1b44371804b2bc60f747b44297811a0f8421c81670b9a0a5a1f0c02f011a0f741f08c1a87bb00bc04d85cd07b90fee154842c87d311bc26285970b261e0c30541f787d2023468c802f01ca1b440fb902f1f460fd62e695f487df0a8c1528f7c87d3023468c86d1005e3f6481783e1854a0f920dbc745036d0a5e017910309e20a4c449889720be20045ac94bf052d0f768818293112e2004449905f005e2d6495382bd047e35b4186429780964e8c57a40a981520a5c6324219a1da086214bc0a9052e03f21bbc2a31da50a5e14b80a91cf10a5e054829706ed05360a9814d1c690dde05483dd1b5e0344b1d837707c20b0436f8f2b270a3bb21f0c0d1098e0e240d4437781a258ec16081a9009613547e6948f1126417c1bb906a87bb02a4aa741a98dc600e2093c4d5035102a6054812703010f6e3718054862301fc66a418180fe31aa093c12701520604188911f19410f5e8fa88232a1a4e5a1e3d541276a0ea636f82f2862302a47a44217835a30ba0c0d63b0da2060462380cb18ea0dac10b842f0dbe182210bc0cb18ea0dac26386df0dc60c4459a8b37192e015467582ab042e475a1b1c4c7025d0bde3518d5484e357fc14c4181ac761b4417b836318ea0dac1d4836b0dbe1b8c6788181178e33aa0c0c6df09aa171c9168c870302533409488a304e10bde18883630dbe1b8c63a836b05ee2f1c67843a98dbe31621b1cc4306d60b1a188ccc30dbe0dac66042f7854a1b7c0e68cea858f1b7c62042578c0e319a054c6d10151088e3b882568363129493b8aa2831356ec0c440a9824e02a40d882232b2e03140178e5f0bbe4e640a8880b101a1b8c40091730dbe0bdc6128c23020a470c8f09209058e06fc1b1804f009a0fe484d42f7818a397c24a8a830a324e6436f880d22e6202c4458801005e054437188110bbe04148e19209058e44842a381bf06c60fe428393a0858f0a9417b422380f206c609380a9018a0b5c111911f234e02fc0ba81b1058e0c441d486df0bbe158c69883fd268d0ea60cc8d1a86230b1c16b91a702ea02fc88f856309a21fcc44d883106221b7c1fe91be8623134405f87f3112a45c48d586df06210b1e05f911f05c506c616b802f0362177c16341b1a23e06c41d486e30dbe2f1c7b343a98dbe3d7a1d1c1991cb506c601785c70a9655041b493b50362349c9168f1285e7349c73842238152088c1794391820a06fc17dc82b105a208c400952502450bce05f84ac844702a406280ef27320b5c2b0880b100200bc0a88222858f05449cc82b190162004111c80d22e604148f0882f037d02a609382b104460bcc5cf8d1f015234b459541f7924212d449a862104c612541ee911b095e0accb1e91cd0c52123439991d2815302a40fb8e72815300bc02584d50bae523c8818af51126225c081810920be20048dc80a9228e10041638bd527cd0b1e12082c7108a2e8c40e42f39a4e0bec017807f009658ec36f82f307520e8c5e3839087530e5c1d1d0d522ad0e5e03f82a30dc63e5a179c36b05e639c21b5c39706d50e4615282a31ef63e4c91681db1db90bee15882fb00fe58ec36f8d1506d634721c5c6e31b110dae27284952cf20daa17dc07f0096135417d82b12c761b7c1c88397291e1b8c4498d8920be0e2a1cbc4e9092a544c31c96790a421474b1886c121b61eac82092230cf90e4602584d5291e224c371905f1b4a0e2e5b2837781520dbe15e817507b5088e09382fb056236fcb1d8cf50dbe088c693807f0bae00bc1b78de3073e14521b7c02f053e440c2688e2b16e21b8c8948e2e853f0a8c14f436b892a44a427c4223805e349c2eb82230a9a052c3718d550eee590c6e042238bae))))) (q (q (q (ReplayFast.packedGroup 6 0x7e61cd8dbe83c3064c36880cb002a1544264801b07be00cc5218e5e838f41fc73940a9899205948848a610bda15442749153079202a40fc419380360b54055cb130da212b4a8a8d1e802b005405f80aa830718541a940ab830602ac54095150325060e00d86ab03050626af18f92830702ac00a801b1b72032c72c818309aa185483f962f10ea21e482f889714bd02ae1e5801b0156071c6df40ab80361aac1e5401580360b5400d81892c7600540f080ab0426093c0628216849f01fc0198d8328c608a630a8320842f5574276803300ca18e42498519042e00cca8c4217a99234fa055c07f05ae00cc22e80c5169a34f46c08d9500ca469ca6886df0c1a35446cb82630c7202ac12c914b0cf61b0c172868f0e9e1eca0f0c21700fe0b640f08217018a0b5c8d381990066044436f83fc842f04ec03f820b978e0e2a09dc4ed05ae019409d91a683c301fc27682d71b0201948d3813b035d00560c4801b0416078400a821380661b7c6ce94631a4e453200ac07f2a2a33fc5a48b451b060054190420b8312006c105845d178e1b8c36f83ba8417078403f8189003600cca8a94a519fd07860c482110dbe54546cb41c789a651f20c4c01b05aa111a054c4c907061a34272816514c217b488483d907921474127401b8152006c73c4185892a139c262847308e2187428481888153006c05481850d222e840d4418581fa06140d44189892a59e42378648830b58ec2058fca80cf13144399513092a005c3a2847121de019a0b4c167294104be3688fb68153006c0548e7e803704bc00d8c6882b74294246413989b231aa097c01b025e0602012c4e3098e4644490804306fa1a4c0f680250bd2496437d851d19a613742ee9629091504be00d812f2c760dac650412f80363d2204dc15b013618742f883e88137125426286b307662c44239850b00324c6a023cc29042e310a00dc0a90036011c322809b00fe02fc6da409b813615a2023c0a90036011c09c81c7030a139426482ab05a249f4348812f23ae05a40f04185aa2a011a09cd63b017e04e402183050196131c27282ab05a249f434882370736475c5d082130afe154c585857b257a044c5598723069a093209cc1390307349c73641398062032c6dc8a431cb1011e00d80bf003602a402386450ad201fc6da809b819603bc0218305098e026c0af8b890311026e03f8e3f1d16051426a807f1c7e179409c4047803602a4023809a82730414070c17726024ce204dce9d1b66032c729809b00820ad4a1184d52952224c5638e3c8137032c7298a430062399a023c0430136011c07081830da204e415a9423030904e66df804b1486578c0188fa481c312548af813901960c3a023c0e5092a457c07080468137010cb1d809b01ca060c09c82b528461b440c2cdbf09aa52a44498ac71c9104e63688139006239ca0c1c0cb0451026e27184952cf2100c04d4139948636fa04dc49522be026c070c6d11c5256ec7d1409b8816011e0658e588037026c322801b01c2011c04d80c50272545416f85e52a2a060c151827c830700bc88184d10dbe3fe209cc01b008e026c16b91a7018a0194276813b094e2a0c28e941d05be179408981051469026e00d804701c202a4062809b05ae01fc09c8183030a134414b900c830b0a5c0179625030a440a0c1c0ef00fe00bc2f281830952134477d81430722490c0ba880b20a22004abb418381de01fc31a889523ea555c921413981de00bc0c181990aba414400f8049027247840a093228307117c077807f005e3be42f282b12485026e00d804705ae469c0ba911f01520384062809b0306082c25484d10dbe00bc7af85e5052e3c2c0a183908417447c36f820a84ef349c71b420b85e600bc9da82a323ea440c44a85cd0c6a3d7a0c1c6df03050616693922d07dd060e88f8ebe8137117c16b91a7033205d488f802f013612a436f8f5907fa3c1c2f2839081371b7c7ac83fd163d011e02380e100fe00bc04d818507ba381a04dc0a900360384023820b00fe58ec0c28e070306135403f8bf917ea00bc32782771fc2026c2e68893112e0ddc88142778bda0b4c3718fe6830b006c023818500360384023951504ee0d0c15183a88687135401783e51d3d09de6938bc709aa09dc15186e31f1909de01786df2206178c1dd420b80fe3f7c0e3d5150dbe3fd2023c0e100fe006c0548047038e03bc10584c5172e09dc151834284ef17940179103099a11241cf420b80fe00bc5218e14838f02a400d80e1008e071c03f86df1d59071e054801b01c2011c0e3807f2c76082c13b889523ea4ed41a1427780fe1b8c04d8e1d04ee385a105c01b0152038402381c7098a082c693807f07c214e41cb420b89aa01fc017915722061b8c40385cd20be3aac03f836f1d61071e03f8e15038e0a8c6938f90838f01fc26a802f22ae440c37188070b9a404482f836f2019011eb1d836b008e071c105836b098a1b7c3548dd707ea4a0414f43f5820a179401791572206202c40684d1111645cc71586e31c66219c127817516ea05040df420bac760dac02381c72c760dac36f82f309aa00bc9da82a3100e29e4881905f0dc6173491e8f6727163d7a0e3c6df081a389a023d63b06d6082c0e386df2c760dac179963b06d64ed48fa8895008e026c7154047a76a201c4058801098a58ec1b5802f254e) (ReplayFast.packedGroup 6 0x217439b8ad914ba0a045334181883604740a48ece82670054035811d004e034c0a686d1004e00dc14982b30b3a025c8fa88950266523c6ec4133804e00dc149814d0da20acc2ce80971016222c36f81331c623f6c26a80e68267177c310813282b7125c3a3866909fe15120a6c6d1002a01ac08e8d1e8293125c02f913b036e0884271848d0a3a148408a874f0d06187491191ad072a1e8c3ba87ed0f0a16c48da4145802a01ac08e80d28267005424b927b00be138c246851d0a3244dc01f82610a5600ac09a862c806f005424b805f09c61234290913700d6047413092f9006e180431094e50c8d00de24b805f09c6123428e81b7007e49ec31481ee804f005406181a9002a030c373802709a63a12013c6d1002a030c03586e71f8a3cb400a80c30176359c0738e77004e1474290849716c6017c0db86e326523a1c31e8637227204cc01b8356826b125c01f82690c42446c086868309fe21aa099c19d05ba469a097c5d70bca34f208ec49700be138c246851d226e06dc2638aa315e21804397837d0e1904462de85bb0ab2156c10c401d8636007202ac041055e07b4088802a8037010c18d8054802b0054373801a8223508c27d40b189ce195202ac043030900de21b874f0f5216bc3f340158dce005401b812f02220c5402a401583c200dc08880150da2326402a94250da202c49ab81c68223005463786e7022200dc097813301620054916811d1a4e4ec447588952ab231e2099c6e703c10446368801518e902c600a80b105d212f2058c015025e015405f8c46808f13241cd40158dce005201bc015030200dc02a84c9025e011c0af82370161033e9ab907e816358ec00d8015025e078401b804700aa4eb4264815f17124cd40168c6101620f0c368861529a233b2058c5570992057c5c4933500324e44155801708ba138c8c891af0c261a1414380cf0bd64dc456783d90f1214740ad8493094e19bc05840cf87860a8436888c30ef633ca058c5eb26e20f64186851d0faa2ae202ac07f025e005400d8055016204bc00a80cf0035011e03f81e1025e00540238111026604d465e86df2a2a330209ac0bf00fe04d40778c7f18a20c8c668413589ca0b4434882ab042e0a32099c111006e104c023412d8b221e2400e404780fe078409780150036011c05881f9019e03bc63f8c3918a257bc66840b18036005409782d50675011e03f81e1025e005400d80470306033c0778c7f187233447b18a910a9e174c40388590ae202c4a6540cfaa2a0b54163405585aa30e2023c12f002a02940f0804705aa006a01bc01518de00dc0f0812f002a006c08880cf017e319c096807f00aa31445978b3307b6334202ac12d188e545436f86e319d62cdc59a8054825b3254693814909463232067c01b002a04bc0f080cf006e04442ae84e9178e0e6c3ca825718ce349c03f877f025a54543718cd6825b11748a6844f013e29d208ec6df0291044600a8f48806f04bc00a801b006e0b5461e4037819e07840978015003658ec08e8037191e30d48448c4c806f00dc0a988f1185500de61780370221047603f845d028a177c0a6967b0d2213b426583710736047461a8cbd1d2254541e3411d8a92054c08e8369187104762a484ed28021a441678bd32a2a065c09a812d0266113c8eb919329560c1c95986331bd61d3408e8369188105360a280a5008e4fbc0a68bd32a8206640d68cec829b06b41884145985e323c077815517a6066410940cf802a0784097801b029a033c05f81448293325ca8a80ee828b05140a485ff190a06e43bf85732106226421594b88373323c63d88eb0a4505266498c8319c60524af240cf819e029416a8c3d187e011caae84d10371084e61784b71929053600a81e1025e07e405f82ab029a084c27491d7042f414c51e4213842e1b8c109414d978e08a20a2c14d197e324c0a28c82829b053413c8c8e845302fc11486d119cd08a63688c5b191223ac64c421799ce1b646744213993631744758c8a83f304bc00a801b03070b540c141e1825e032c0f0415b89c6056a0f0c01b025e00540538c2a83071b440c141b989e2225443b907f1a4e516a0c1cc43178e1b8c622414999c6235c62a412f98ca005600a954d002a006c13780d50f72005400d8149030600e40b284c90be209bc22e963b0aa229844d8910909fe02a43c49113024e04bc43a84e320be42942dc8175247a0afa0c1c01b002a4852097c07f025d05260a48015003600cc13781831e4e290c6fb418384de00cca528dae8293060c0a48015003600cc22e81b927b9052600a801b00660784a3e826f095213542bc85d71dde1b8c3bb877f1d0e052488041e184de00cc09393dc8373135426881b88307005473f411182aa044200ac015017e005400d818303c207e403f82d5035a360c6c3822906a507e600d80150306078416a8b1305aa019468d84d128b2174c449885903f20b5c0068639234e146424486c283f306b416a8d1e83c30b540628d0a8307006c0c1801505aa06b468f8bc70a25064e16a8d0a8307005400d80c501de0b540c1813b05c5060e16a80c50da2350a00ac01b032600540f081f9030636ec1a983371501060e0fc8dbb030636b20fcc0cb1b55078600d925703261b440658e5f0dbe032c07795151cb9005600a819303c21b442a884c900fe07e427484e31c35)) (q (ReplayFast.packedGroup 6 0x5403c80050026053402f849724364f2c0948132829b004c000801500f200149e5915d1f9904d60348e4e826719942924129892e00fc192848324f5044602f8497036e4f2c01f826701c901ae19788f28027005403c800500260004034806b02210486276819905da4dd2088c0d301cf139489b863f00be125c90d93cb007e131c5518af1039e120c12990a328620822046c221073501e6373807f000239ea029d61f022100de0f682af051d004e002801509ca44dc31f93cb092e0004034803f03f6131c069401182ee55d2000c0010022024400a80c3000a349c154922d2336475c01083850dbe004c24b93cb243603947388519019a00d41fe809323ea225401b8dd728b2039a01bc015279602441fe8d271ce200d4049880720b6417c27284d5006e1b8c029913d116e3c3c5e38f0a80a738d47b388d700a500de7838f5902ee0482009c6df000200540618013028a01fc01b8e1880271b7c0028001233607cc9168d270022135403f814501de00dc7388efd00260a8c0bb8128806f03bc03f8005233600849168d270022005424d826d22764b942f280ff0836555c0998f950389004e00a803f1ce2403c15184c5002607ea000c6df006e00540028001279600440618d2700f2380c04681550efe2034841830301cf1b8c175407980221b7c00a800500024f2c6938e71006a00dc0a280790a763cd203cc145006e004436f8015000a00049e58d2701225a6437184d501ce07347b38053978e3d7a01bc6df000a000400a93cb1a4e039475f400180fe000400880150186001469380371c02378c0aa9593019a203407785612106483c0734037802201fc0028d270002024400a803700f20334403880d01de1b8c84181511d2e09c45e38e90806f004426a801501ce162a009c01509361284738400180fe00540618db50dbe00440a280ef00fe001469380150002403c7c88fd5093609b49da85e50dc6053c403880d2022417c8b98bc7201a05fc02992f68003004403f80051a4e0f843488ba10bca135403f9103000200d40c44011802a0014009801101920f341b5807f002a09b415482d12b3a0e2a009c015002203240a280c3000a48b400986df1a82340c4758d30802700540648037035d00460088d27000900460a28037002a0f3406180050192004c1b580ef0422004403f8b45169233fc1ed820b1b05004e0098005006e051400a8135092e06bc3bf812f109e05cc5368a690f2a2f1c2fa413580fe0b62008cd49002235aa01bc0051a4e001400a80372796039206ec4c509d215440b485ed0ad900de00a80c90959004e36f8d6e800b0c043688005002a051403f86df002600541e68037000a1b4403f86df026a0ffc37180dd1d9d00de00a80c900fe05143688005002a1b7c01b8013a5ba09840099014806f1b7c368807f002a0f340618005098a00fc09a849b04da43ec30b84710c3a142468f8eaf00be06dc9118dbf0da23a5400a86d100fe3abca8f80ff00be06dc0a28015007e00141e686d11cbe08c40a785e50dc620347679173006e1e0c0df85e102fe3b1a009c4c528d65274a8f861b002505160668014826b039480a4133806a39a2009c497007e04cc00993c301e20cfc32381fc8027004c8a74133a6da4dbc4cf40e5898a307a06ec4c5293a51ac284849700be06dc9118783007e4b7410686170a1610ec2f086630a82595c2c38454811b380caa58e7080f335ac9da8f7a800b1b44002807880a706fc02482f4806f106c218843f0b3100160058004804f047430e90430a2211b48e34013a5420cfc1db400b802a03340344005806e06a4013801500be125c06480050da2002c0098fa28017001401b86d1205e3d6c0138e2902fe174c6108015019236645cf808d00be125c03693b50546201c406905f22e61b7c072805325ee2a2c136800b227603fc08e81c30c1a0bbc41a4013a5f20a9c09a4005804e00dc3688e5f173e001400a849700be032497c80dd2b96051400940dd802a03240368d9f03d6350c5ad83db029a35c2002c06b0266397c002801305463072009c1512856201c40686df210640e41388e30800b177c0a8801500be125c327826d227603fc00282a3053e3e94364854b00020bda002c015092e017c136913b01fe0474306808d01ce177c0a8808b036e01b4a158b1d101e201c40688110eee1a6441b905f20b645cc84181bf038a05d420d83f901ba152c0bf929b112238140c384ff002600141548669106a080c8f9896481bb38b4748913d05523c34186855f071a0b3416580dd24820faa0a6c2b302690516149813584c200fc075c1ed230603acb084133802a032468f411d80be125c9374037802a125c02f84e3091a1464035811d004e1b9c36881331f8a36647ad85e5028a00dc1598fd90462202c44581350dbe40ca0a2c6d102663d6c00a85e5004e38a4035811d1b321b9c7e2849700be138c246851d0a42146489b81b71f464ed4405880d0dc6222c8b980e5206e18f4136904f227603fc0ad86830c3a488c3d187ed0fce16c43c28d370b3a46d40df81771e1104ce01381450da2397c099814d0da2303c10f814d285620348b986df0dc6177c0a886d1002a125c02f84e3091a1484035811d0dce00fc136913b01fe06fc0e2818103070fe427d816d022a00ac1ac83810d06183458e877d0efe109c436886911be) (q (ReplayFast.packedGroup 6 0x294027825686fb0c4c1d54111ab460442162c4d726650b0ead183ce81cf2d04073400785d2001a155c4c10c3d099e0f892de84bf13ac1624247808a099a11dc2d5002908162a88204809f013c1b741d180d201e2027c04f013734b41a5407d8a0a114401a8687054618540e8404f80260044027806901de005403c93b324c9013e008804f09c200f407780cd00f21a1cb28880720be1b3c8dc923d04620af4161817500fa0aa412f959d0a5a080a03ec0ef2ca2202c400880f10ca2314151804b007a093c11382e9062e0cec17b877f0d4e51241238a55213a040c037404f809e0aac077807925d20052027c07d04b201f4155834b00f203bc00982292ca2201c82f809b05ee013c10183f3047a08ec36782308137220482f822900260ba4b1d86cf046240fc0cf840b01360dc611e820304f6235a1a1c2a310110aae155806900250aae066801284b30b5412b40a7814e09620b2c2a5013100b60b2801106e20aac1b88343035603541bb84e102be132499a8019005a1e640ba90b100f10dde082807885570aac1b7437181920dbe369801486a713245c4815f0687138412b807904060414019834286971b3416e434780f24c1411e43458dc204ba155c4e100860aaca1180ef00f2080c0828031068705dc858433fa88642848c140afa28a02bc3184165807a01f6009807d002201fc03c81650992032c00a917725d203ba000c00129b10206000808086770004312427b800209ea18bc001062d0cde00091c8865f000448d4323800258d2190c00111990c460008f16861f0004a7143058002409a181c00118290c060008bae85ef000474642f580023642179c001182d0bbe0008bca85db00045df42eb80022f3a172c00117810b8e0008d3a85bf00046c942dd80023ada16cc00118310b4e00086ec859b00047dc42cb80022f82163c00117bd0afe0008be2856700046c542b18002406a150c001203d0a7e0009018851f00046c6427d8002409213cc0011e9d09c60008cda84d300047ee426380023faa130c0011fe109660008fec84af000474d424f80022e4211ec0011d6908de0008eb88463000475d422980022e4a113c001171908860009022843f000466f42198002407210bc0012055084e0008fba84230004781420b80023d52104c0011e99080e0008e4083fb000478241fb80023b7a0fcc0011e0107ce0008efe83df000464041eb80023bda0f2c0011dd507860008fbc83bb000466e41cd800240820e3c0011ea1070e00090288373000460841af800240220d4c0012009067e0008ea6831f0004667418980023e3a0c3c001200d06160008d7e83030004801417b80023eca0adc0011811055e000900a82ab000466c414d800232c20a2c0011f0904ce0008f9a825f00047b8412980023e82093c001194504360008f1881fb00047cc40ef800239aa075c0011a9d034e0008f9e819f00046af40c78002363a055c001169501fe0008db680fb000411e407b8002031c6364079800231b201ec0011d6500560008e7c8027000472b40118002345a005c0ff00210016271848f00f61232000c6e7000a00f403e8015164a002c048800100f201fc00980d280ff01fc16a8df28003001401e8015164a002c00086df2c3101e6002803d00160b543fa807880fb00540538068807b1b9c01e8001002a030c73c403d80fa002e3738005014a024400a800b00d2034a005c00505aa002a009c03d021a033413082a701d5002e00586d11a4e04ca005c00b002a004c03480ab0dbe033c9e586d10299033ea46800481570054009800b0002089a009c00505aa004a023c63120ca451416583e72ce6511a009c00b000a004c06780ab008e00d426a9103002a4f2c00086d1033d011e03f86d1008d02ae0028013019e13540008c1d006a1b7c1f28ff88027004c067800509aa1794b0280aa8027002c0098015279600040a28344819f001415180ab8002399a005c0fd000a0b540944005800a002c0d4407d800236ca03cc001002a0d1c5928ddc808f000400a8f8327963e2a005c0150192001405581a8800b1b9c03e8005001604bc03c826f0bca39fc07780fd1b5e138c00a91c70a3200ec067810d01fe011c9d840cf802a09bc9e58127019e398a077c00503ca005203ec005025e1b9c00a806900fa03ba097c0050b5901e63738078800b0014064801482530004322401380021b7c1ea4005802600140a2800b162634640978015007a030c25684e32796471c08696450a3203fc9fb4047912e222c2828542802700140a2800b0026011a067d1070fe5004e09780cf002a030c00993cb2c8a53f4278401380fe004a067c07f002a36049e5847a808f00140a2800b161204bc0d78047088210aa023c01500021b7cb0d40138026542c6a64013899e055a005c551002613a4023800b00fe033c3738d5c819f002ca8180148017005406480131a4e0054009800b0002001409493cb05c61b7c60e80cf2c3504a6002818f01de0054061907f10f2225c03f94a919fd004e0058013088e1b9c0aa86d1026609bc00a807f02523eda0aac6d102661b9c0a6c26f1e5a3ddc0939472826700047514129855e00eca1184e300be5094264855103da07740bd8055235e124c9e8864705120d2c8f34079800239e2009c0150192111a002cd13000300540008069000a004c05d814d0886) (ReplayFast.packedGroup 6 0x143c00582e9007a00042ed81ff04061b8405a8027071212d43c785fb0462109404f80a115f24f8c22540b5833e4f2c16e403b80be002c01d84c90d22509c1c182f7047a173c0bf80c9016a080a064c1172966067a02fc00b05d2115a018d47f05b9002e00a810f0062002c209803100160324073831500be0bda073c15f05cd026e2f3861880bf0cdc1a34031802a00c404d803d004a06ec63a805f0a0a176c22e81130a1e0ddc2fa8a3e80bf14142ed845d0226143c1bb805e806300c400a40e1898e039c9e58c1e806300c404dc0c9001501f6564830915f9002e00580108063043c018825680bf28fc5e385fa806301e401e810500be01f4274963b0bb600c425292fd098e2bc4551825309fe1cbc08981b10df2144451a82b51712073c27b85fb142605043d285c10d4605d4b0085768063176c082805f00fa002c018809b033e136c070409b82ba0bdc696809b01dd00c60c2811d00620bfa08ec4e90a6a481a02fc07d001600b402f807881cb349c093405f807a0044263804301ca050402f40e588b60394085cd2701dd03962ed81050096080c0bb81bf05ba1c0c41640af8c2241f420b87fe80fb002c2fa807d01ca0a7c13880af0bb6041427284a5022628d2072c07900964c14a418141102e200407282b10566131c5c4907d01f90396982814102a60bdc8b08010815f0a3c14f82710bb604141b1880303f101f6005802d047a01f40aa8a65031d01f698294830282205c4429471030a0604263804300bf028c0a982b705ed01763088234808f432c04b402dac760daa005c23b00fa095c00a805f062e58ec023805d00160394085400bac76017c023805d062e042c18b9397101a420c403905b0122158c0b681510bb6125c18c9179015e44dca3682f700160b4415491d7070a04940fd81f905462cb42fd8a5a8017158c01f802d0015017618b802500ba042e0cf92f50405002e012800b03f9011e02f963b0216043c916804701ca043c18b82f706220594403905f033e015c97b869102390396072803c821758ec02f8047062e4e5c087810b022b48b417b4047822a011c08783170d2248b417b831102ca201c82f819f00ae4bdc08ec23d174200f2023c02506d6034c0238218822b126c18b9397101a420c05782f7245a043e0128236801705dc01285db03660f5c0d7882b0016547a085c80d210605442ed960b246e042c30684ff096a121a085c80d2106201c0a885db015e582c91b84970c1a13fc24384af245606243088186815f053c2ed960b039248da02fc05f00fb00540128d27046d017e03c8377068603ba02ec36b046d013eb2891f72c9d009e11e8a65007900963698015004e0e7c0828025005e13848588177040600941cf810509c2013c02e8b0f057a00bc97887ff23ea18c417b831102c901761cf802509c201742708025073e017c2ae8105005e2c3c8588809057a05d4152840705ed017e082802f26264f5c14f405d820a00bc98983532161016e2f385db0541009e013834b004a0b546968256804f01e4057802701de0094270803d00fa095a013c34b0d9a02bc012839f01de4ed440788c5100e0a8c343826d009e1aa402f85f500b6547c331811d004e183438286a70d9e1ddc02e82a1053209f202dc04f004a0e7c19793b5100e0a8c343805b053208f202dc181053e05fc02d405f809e0094077803f093609b4174963b0122042c02f951f09c6471c290811506f2043c36781490461043e01e80ff009e00941cf832f276a20348b982a301220ba42ed86cf037e060c0e2410b809e00941cf832f0216126c08793b5101a420c403905f05460ba4b1d8091007a08a40cf85db00b6418c0ba82bd080e0bdc0b991b5246e45641ca84ff01ea0d3a085c025073e1a1c9da880720be080c5d49247030102be01282d504ae00941cf80ef009e02bc0858079008f00d4174963b014a00fc072849700be09b420581b70112011c07f83110666203411e91730b9e4c1a085c079098a0ba4b1d803f01ca125c02f949d28d6185c30e840b036e0834284870d235a042c1548787071e56ac146410b806a0bdc1998371100d02be012839f01de042c0a1814f05ee080c0cf80af20c24ed2085c6cd01de01e4012839f072e042c262803f093611c428490fb0c1a187413682a9006a0ba4b1d86a90126203c34382a3118a1a9c3bb8bc9235a488c133838f06ba0a3410795aa8217061c151805b2352042a1cbc04f004a00d419988071102417c81f819e8217061c085821086a705dc0f9433385ee0c441dc402da08e528c0164319895e307a016c6f908e900961cb839f004a00b40dd8256805b0e5c1cf8025002201b4052803d06a600b204dc77f02a6176c01892f10ffe45c420b92cd0aed00961cb839f020a00442638b3100da013c05286a90226026c2b18319056a2e240a09305066610bc17b877f1a5a0e6c114802504790e6e2528af1288a28e218cc5db0ac6013c0368113020a1a1c0528333085e0bdc0a9877f06320d2c24a8af11546111427f862925ae229484f83ad14510c660778319033d0cce27081050bb6038607082028137026c1cd4147a5ae0ccc3998ab281c3051c070439f809e004a1cdc0a5005a00f2047c08f102a4df21cbc079019200421c8c6e5000d0e36065801487171534101404f8da60054065804f00220b541b7404f8356)))) (q (q (ReplayFast.packedGroup 6 0x31c0e68151019100b600080a500fe023c06f800100fe00b4052808f01060d441a0803f018601a42fa86650e920214850924f04e5021600080a500fe030c03485f5011e199404187490682038424d82510eb1020e042808301c30d541a683412b4600fc58380ed04c900b600080a5011e00b403f80df83360992016c07f018601a401684c7088500b603f802d06aa0d441a080a52b4600fc061806928d611dc86186230bea1d5c06f93150661037e03f84ed06aa0d341a080c300d201641af91a301be13f407c9051073a00e43dc844d15fd029601f84c50afa51ac238849b01c2039c1a0807f018601a41a6844d007e1d441a890c306aa1314ad180ef021613ac2a8825f27920a140cd80fb0149042e03f80c300d21ed42fc8aff03863a1c36b821681df01fc26295a304ca0d541a8834126560aac23040e780fe1ee406180ef0f7203841aa84c500fe568c061803909d615440fa812c81c301fc061805901c2042c128803f098a11c424d875100fe030c073946b00b203840858529067a01a410d410b89d6067496840ef8bd600e2073c0e70bd603bc08740e781de042a070c03f098a11c424d807f0186039c070810b023a01fc0618069007213140cc85510bd6164c05d816a823b042c01f84c508e2126ca35857d00fe016408784eb0aa22eac2f593c90b220294301878901ea1604313411788420052087c07f018600e2085c07f01863a1c01f84c508e2126c37081c281c30384077807f098a030c03482310f1a5264a9081a281df01fc262803f08e2126c06180e78dba1b940f040e1807e1314a35807f00b20384275855117560d7c05280f5050a00aa072c0130022050c10140a589d615441af93a70b8217ac35d80a50f61038601f84c508e2126c2be946b00fe568c02c852901ca0384042874881c3131439f87510e461e342c88a71244e4802067c07f0186033c0f2813502860382072c07f018601a412885f881c301fc06181e5042604d4443817a81bb033c21282de81a307f426c81ea80bf4e64406917300bd03361c3885f1a11032e13c81ad04410326045806b013102d6170869109ae146c2e284ed0a96220442c82c50b4e05d43cd80b90d960124925406b89ae146c2e2854b100e203442c947921060b142d386890d1649d48bf8573080a01ac9df407f800201fa054c001011d02962ad876b06bd027e344868b113d023e03f8071807a00c405f8070811b0b8c0d682f480e300c406280710022030c03c80c3011a0ddc85e408d818a004a038c21d00e201ec17a84d9030901c6061807080f700bc9cc880b272a067a038c139043d019e13c8221278e06a202fc5db2379012e0a58202808301e40cf80ef26be08f201dc377002500ce12180ee80630dbc11b402d8936446a005c14f077d000e17b8225053604ba000c10f001600c400080030d222a1c01681b50582067a016c6e50f1e08c2001c00b071a000a000c001005a002c001838d05d200ec12b400184ae00b403d804b0006002c01881b500ce00f402f82f70efe0a6c28780410066000492d887f100a01c411f8691055e47748c1913115861da4398879680bf000c0058031005a01ec0da808d02c650142599425007a0ae4020818b231607b410182db2826153412b803d0002496c43d822921060f1402f88e10461023612b882105b901ee693801480cf509405440318062019c00a40318062002a027c77b0efe0a8201dc0150dfe03ba018c0cb000500b6005807b0005002e005800300d20294068400b8076013c01882e9005a027c008800b011a023c01882e9005a013c274819f0406422c0a5862f251d023e005803c811b00bc0019253011a0bdc19d8165100e202c40688811002420c01e877f0462067c2ec84db08fa15da046c18b0005002e01782e9005a000cb1d84e90aa217b48a9800b01ba0bdc13d8165100e42ac0cf403b811a023c00882dd00760052056c6fb1d990236001808f00d2023437081dc811f013c5e3924505b90236034814c809f013c00a804f00cf1b9401c400b964e002a027c0110062013c00180cd05d258ec1b5864f0119013e11e801100ce152c2e2808f009600bc0ed836905ee48b4108804f04ed023e03380110006033404784df015a08e40f740ad8b8a152c1b4811480cf00f4008800305d258ec01880ad0c9e019c066808d80f2093c113823d033e137ca388883111247d4402881b011902b604f82dd009e042a053c2a50229027e03c80cd0005023e15180e4801713149d2800b0d1a12fa046d65322ad017e3bc91968063095c02f8011011a1a44017804b002a0a7483d803121ee2024403880b0a6222044008433228e067c31c808f045a1b94118408f805e005483d880720be08f417892c8811b017c008800305aa1a446938145009e594405388072a2a22041349199245613a4131405f80ae0744001405784b2004201dc02f2476092c2d94027910647d4012d3b505f1002e2ab835e8007004c0128237004e002c17480a504ae017c01d952f007a035426380e1033e114c26d8057011a0b741c48203034a023c5d4930f070a1a1440a800f00064774419853301dd023627484c7036a08a4046403b847a009c12b805f00160ba405280d501c2045c0cf40378b9e176c14f4027804e017c0058079037602b437f803d047a03bc2649425006d009e22e805f0076) (ReplayFast.packedGroup 6 0x53ccad4813f02820584059808101b6088c02b8089043a041409b8b47050611dc1359223061a095420d904f0046170c0e2808d105a00bc988408988c201fa040c07f29e6131402b407780fe0cb416b80a880df01fc0618065093d01060a8805e807f02fc03f4023ab06068200ec07f0082007401184eb00de00fc2a885ed22464f24262876b0f620d348a880650a4e43b42c881692b0501be03780c5042901be174801d04de1b941304041804658e4054401d803a008cb1d86d305e5007600e81910bde550c01184eb008202a42a880bd2866031403782bb01ee01dca2080812c9a0ce2040c0f106e638ea03bc081003a13ac0c88023015202f4062806f01ee0aec13782f70aa250cc2f7916900ee414ca8e801f2aa60a1c9e4825680ef01dc054408189d6064401180a9018a09bc2a885ef22d220ec0eb84c51f6101de040807703a605f42c7833880df064401180a9008200740b3878d087a1fa494c8ae9296e0fc41f6827f234d01a60348afb06da28ba034c36506ce292200ec089008200740c885ef2a8613ac022803f22d248bc3d1805306360812029c4f501ea43b41a480612ad1007602081910bde008c0608089008a550c27580a90aa248bc262803d0a3a0072020c5ef03224e9c01fc0a9004702f4011403da71a56ba011c089224e0184032819109d650043848023007a17bc029403d80d2449c01091e5004603040c890d1070a0224030806300ca005c00f84eb007a15741c48393224a07642dc82ad06760bdc03c82930e120b84348940121da00fc2528467040e46c418f8011005e02644078865009e0f0201fd11b08ea430c926403da24e00848f28023055a0b8406284eb02e1008e060806905c201e4893802123ca0a4c0c890d10d2201840328049018a0aec01183d307a2025c2ac8527011e004401e802f013200fc020880b0ef2200404a8a6f00dd025e03482e103221a4406291270042479415d8023018201e4032804911b2010401f87790bb2025601e8011005e0e2c6aa408f8bde4dea044c0c504de095a034c0c504de095c89185ed0aa2449c03080650322131429390ed0df605a4809859080971c843c8403d8022012c01e40538f4a014a020c15705be04a49578e86807f0acc16692bb01f900b6016806d01aa02840898399065604f408b802d00da04141cc89fb1446054c19b83a5007a53cc51580b104fe0cb40204007873201fc05d81132b8a095c05f8003002601e40da8229002a04141218421007e0274034844b23f21ee44fc8153007a04dc0034069845206d41cc964d13f6288c0a983bd007a28c42c2813700d228ba01fc9ff027a2842018d3ab29a500b603c807f005a00c4592825701120a5c03f8089007e003c27f803d053a047cae6823c811300fc1148089001e13fc01e82030bb6153414e8b6e811301fc592825702220c8c00790ef035602440728089012e201c42c8203033e25e411e403180f201fc0618030805b01e401680108113024414e80ce8107091c276922f0a1212fc235865905f901cea6e815a80d71e94457807e80bb017403c40698b9e08f202ec07f164a095c01f86e10da60b7411482c3046d01665078781142100060008a44808f0004164403f80fe030c00a400f80fe2c940078256805b02ec03f400f80fe02ec03f802d09da003c06180690886541c17095cd02e100d617185cb051d00b600080a5011d003e03f80bb00020294047801100fe09940ba80e10d5201cc05280c30116003c24b802d02a200d416382cb03c204bc0bd8611276a0a8c2ed8b1d100e203403580470ef2416c8b980dd020e070406688f6806b00b40a8808b00fe09940ba80590d220b84354803f006a0bbc1758189053a50ac403806b20b604cc0cc924d01b207ea01ac02d02a20254403905b052a00d403f826502ea1a4417086a9007e016437080830332493406c8210805b01fc1328175018601a409a81c7021a078c973824500ba201c71a80b50745003e03f8073018601a400781350dc2071a007c0ab00e600fc23a832501c200fc23a807f00b203242ed807f00b200d49cb880d210645cc407883702a200fc23a860d04ca05d4170802d037e03fc044823f001e534ca7a80dd052a08040f3802b22b604c407140dd80fe030c109819903c9003e000807f00b2054401a9397101a45cc1328175037e03fc044823f03820d94407883705c21aa4061800f058e0b2c151853d0202080456981e91489003e03f8059006a4e5c1328175100e416c407883705c20a54100800f03ce4fe4015915b0262080a055c07f00e6030c1a28e7080e7038401680a500fe568c01f80c300d2126c23884af096a01cc086812f01d6054414e8097101a45cc07380de80e70004077808f093601fc06180692b4600fc05582e300b20b84132911f0d8e01cc076825d01ba58cc04491a10bf65a040ea835681df126c03f95a3007e030c02c803501de0afc09a8151272e20348b980a905c20994363817500e603b412e8e870112176498f40ef80024b9c4069173011e039e03f80c300d20164170826528021b1c0ba841904ba022407f80ed01ce1b9410540ed8f4a0942073c15126a50386052803c81bf145c09740c9807e42643918a9f011102160428a17158a14f455e4085810a285429b8ac0810b14c42978a1a810701fc061806905620c0c0dc81c7030e)) (q (ReplayFast.packedGroup 6 0x8400b802b838e0be4011c07f0022030c3218078802f005c03f40218002080a00fc07f018601e4008802f02864c9a00bc0110286030c03c802f0a9e47040bc82fa801b011401e400b80fe0344000c03f00160004063802b0dba0b7a005c25900fe031403f800b098a155c01f8461011d002e015800b002e0c9a005c07f007e022c17b80010056030c03c8021035a002c15081c3042e0b7c1b4801f05ae152c0ab95f904f9002e0158001011600fc3ca800b0dba031a005c07f01160bdc06180790056000401f80210846013c006802f054a0594407880d10ca45cc00581c1070a05d48da85f700f9008610586dd038d0036187969305c5000603f80c500fe0034000821d018601e400b8067007e00c4992808c800301fc0068001150612540248256800301fc167807f002e445c01585f909ce0034010800105d258ec02b91a70a4a4a7c0cb9041008e18f431980232c4e0124262825680471c1437d802b0f26008c5f8404780fe2d8c24a804704ad012601f8088808f00fc006808880471c1437d8793222a5982006c07f00560b5c01180650c72469c006908d0d85008e03f82d7005600042ab8017004622bc42985fd07c5008e03f801705d258ec16b831309da015c00080bf0d52155c327802b0186012c0248023009a12d426286c72442095c429866b07c60df41ba837b03260ddc2fc8a2d0f9e011a026c07f03ee0002025c07f000202fc025829704ad012603f80010aae118403f8017009a0b5c18984ed0002155c01584b50d8e214c6bb83e3009258cc1bc8063010e16343a4406380fe12d416b85570b1258aa026c02b0bf2175430c404b80565ac2000c01700fe00040384021804201fa000c07f000222bc01588530612475a024c07f0ed60ba4b1d84ed24421eb431d8048806301fc026821c804701fc061838100460ba4b1d84ed00ae0462000c07f00560c9c2fb864f05d258ec06180a90d5213b416b831300ae00c4971804b00024f3c023400180fe00ac05482d70062012c06185f7064e0ba4b1d831309da015c97180630d5201e4082810305da0b94104820b0ef22b5c57e8001045608bc554866d1631011e5108a2f144a011c525404b80fe13b40258763012d011e1fb83b10f92011a031c07906b2042408c8a2f06b62892018c07f05d258ec05482d7062613b402b802b064e17dc32780c300c600c41ac811900d1018e30c8aff015a4ee43b1852514ae1e443958748806301fc05482d70d5200ac19385f7018601e417482a104163b24169854b020a232c421803106421df4283856f115a20449cc80bf05bd00c603f80c305d2292457d8ad50b7e0fdc9308aa6805701fc174963b0f72005c0308077015217d435484ed05ae0c4c02b80810116026c015864f0062413c8c787a7208201241ac874f012a1fbc294909f0f2e2a74387832115f62b541fb822b093a0b4a018c07f04b6018c8d0402b80fe01dc05482d70136026404582f7002e018404082e92c760c4c27680570bea030c01585bf212e0c1c18580310466422a018c057009242cc1bf83b5213e1e5c37d824c805701fc03b80a901160184174963b05ae0c4c2768057002e027c34880310186026c2fa802b2956413c3f7909f0f2e1bec089824c813f01fc16b831305d258ec186904f03e24842018c07f00ee02a416b808b00c200c418681a7013d00c603f808b01325104030807701520bdc00b808109da17d451e87a7034e10a41d0802b80fe00fc045807701520a04149801700c2020416b85f50062019405891a7099604ac079802b067611a4534403180fe026401f80770152018400b80c3006201e204fc07f115e02a204dc07f09da239a04cc0771a4e02a204bc68f0d8d025603f84ed11ce18e43a7867b240a1fba023c2d31196234c42187f9008e0cd41b0408b80ee48b405440418562031c02081c6810300dc10485c504f10136026807e80ef01dc12b82d5002300fc008407780fe0a5c030806f807e023a030c0c500fd00d601a807e80af01fc1a0834d032a4c5a01ac1ad060900c601a807f0d52030c03c808b00ae455c403880d1102420c018813301fa0624a3c805109ae11fc34281de80632204017808b049209040e382b103720c0c0e6818702a200c4a40947900a2135c23f93df0efa13cc04f403585660b8c0c280c7006a03ac02880af0229015e03f80c300f2029c8ab880b1002482c0c392b70311012603f9203262d008e03f807309b2104416c402180e6136416c401f82a60a94683865f2c15005e03f855d033213ac00e80c300f2008c03b801f002e012403280612b52050403882d7017e048428c852721da0084252806f00ae16bc3d280ad0652422c184862f0cd6020202bc6c70d8612d43338476804301fc011807700c2019400e855d00e2048429384eb05ae43b428c80bf003e56a40a080630092008400b80c300f2015c2388475096a1b1c9108b2d0ad618bc0ac80ad05160c24040c081005e024c403880b1102200404a848103c5025604d920702ad0206171809b05bd015e03f802300e2157405f84cb08c1008e03f80bf0046030c275855d0332455418e80950172469c00b8081094a03a402b4095859e01fa047c07f002606b411b408980fe0b54046402380fe008c167832c804701fc061807909d615740cc9155063a007400f801700420124032806300c2) (q (ReplayFast.packedGroup 5 0x509c00182f7002a017401c80130842002c01a8018801702745084009813a007402e80390d2a009412b8043284e0014001814705ee00c40168af115660214338803a800b007401282570086509c262805d006248bc8bb82af0bba057c310833f00561a54002800d0076003c2c38a32800b1314021942722ee057c157802b097607b400480550016008c0028288801747a4005401d803a00f2005c6b90015004600e801906f600840138010807701b4252401f80da007a018c06d0225005e0368016805b0e6401d400f8e8a00b2006c00f0019006e00d8030802300448b3403d87220052005c0090016124a01dc09d02be163c50e8a0d074e0ec402c403980da00ea01bc0db00fd00b6029807e8003000401640038002000a01ac00104a1006e00d807e8063194403f402f800200e2015c0b700fd00a6000816e804f00040e5402580fe00041374023a34e01fa010c0012181007e00080d6802b000400a40198002112a00bc00104e90046275807e8017139c03f400980ca01fa002c2232775000603f80c500fe0044005800103c60b5412b806f223e00aa000c07f001601cc00b80110122007c00080cb00620b5412b82cf00fe02a403280c300f20414008802f0286024c4069173012206b4174963b234e05d40df85e7042e00240698023006a1254002400980fe00440618079005e050c049880b1002201c82d91e1001207b415391ec800301fc00882d504ae002c00b80010352006422f8180803301fc00880c300f601e2000c07f018601e4082801105aa095c16b802f003e050c049880d22e6024488f91a702ea017c0df81bd0b86106c000803700b6010404d87a500464f148c7829101f9000603f8011018601e4017801f0286024c4069173020a0b5c8d38175037e179c2e182d504ae447c276880f118a002c03982e92c76024400084c50042009401e8551070643bc01380750b261a3400c851f005100f600b81cd004604ca013c4c50aa20e0c87786850235009600b801105461434099402180fe13140088143018601e40178093101a45cc08281bd083606fc2e182d710162004403905b101e2314174963b008a020c917818d23c2470c30d8009047e480409184ab02360a4c186401f80fe004404881ad0016005c00081f903fa07ac09d8211004609da005c07f05d258ec0088001018601e423c82d504ae007c1808e3500163dac92481f305fa07ea00fc07f08f2007c10e8011003e009403f801105aa095c00f801704f22f1c105880d210657f422f8208802f01fc0618079007e0144030803d0042004400b9175004e087201fc19f007b01fc062806f00fe004416a8257223e) (ReplayFast.packedGroup 3 0xc00080348007000c1184001800608c4000806b0151000e37280148003007402e801f00ba007401c802504ae00c400a8043284e00140a3800300120004019800a8003007401282570012000c0028043284e0bdc02e8001002e04340038af10cea2aca005c2f7004a095c2628a0113f20ebc1d28a051406006414187b9006e00ba004c09d0007007401282570086509c002800300ba00e42628031002a028c004801b002e517c4ff4009803a009412b8043284e001400182f700ba00c400a80090072004c210800b0052006429490ed0bd6004404e83388013001400e802504ae131402e8031001200dc01282570086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33285 : (runProg 6 (evenMask 217) (s33285,get4 s33285 0) p33285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h56 h72 h74 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7768,(R u1 Z3 1)⟩,⟨Z906,Z4939,Z906,Z906⟩,⟨(R u27 Z1570 27),Z6556,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z7119,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z180 72),Z3642,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u85 Z1073 85),Z5219,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1789 u36 36),(R Z6771 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7233 u10 10) u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u44 Z572 44),Z4088,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u72 Z1233 72),Z5750,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2118 44),(R Z6893 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2937 121),(R Z7372 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z739,Z4428,Z739,Z739⟩,⟨(R u91 Z1430 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,Z7003,Z2365,Z2365⟩,⟨Z3181,Z7520,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R Z7808 u104 104),(R u65 Z26 65)⟩,⟨Z932,Z4972,Z932,Z932⟩,⟨Z1620,Z6667,Z1620,Z1620⟩,⟨Z2583,(R Z7148 u104 104),Z2583,Z2583⟩⟩,⟨⟨(R u72 Z289 72),Z3729,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u54 Z1113 54),Z5387,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1867 u104 104),Z6797,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u54 Z2766 54) 56),(R (R Z7253 u10 10) u74 74),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z639,Z4164,Z639,Z639⟩,⟨Z1329,(R (R Z5962 u10 10) u74 74),Z1329,Z1329⟩,⟨Z2214,(R (R Z6916 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z7424,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z772,(R Z4516 u36 36),Z772,Z772⟩,⟨Z1504,(R (R Z6226 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2389,Z7030,Z2389,Z2389⟩,⟨Z3239,(R Z7545 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5026,Z992,Z992⟩,⟨Z1651,Z6727,Z1651,Z1651⟩,⟨Z2633,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2633,Z2633⟩⟩,⟨⟨(R u72 Z384 72),Z3811,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1158,Z5478,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z6835,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),(R (R Z7281 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z671,Z4272,Z671,Z671⟩,⟨(R u91 Z1381 91),Z6038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6942,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7451,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4588 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1525,(R Z6319 u104 104),Z1525,Z1525⟩,⟨Z2434,(R (R Z7052 u10 10) u74 74),Z2434,Z2434⟩,⟨(R u56 Z3272 56),Z7673,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,Z5115,Z1027,Z1027⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6749 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,(R (R Z7201 u10 10) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z5606,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1974 37),(R Z6862 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u54 Z2872 54) 56),Z7315,(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨(R u27 Z1398 27),Z6099,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6976,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z7481,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z822,Z4668,Z822,Z822⟩,⟨Z1542,(R Z6463 u104 104),Z1542,Z1542⟩,⟨Z2451,Z7085,Z2451,Z2451⟩,⟨Z3306,Z7736,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z7774 u104 104),(R u1 Z9 1)⟩,⟨Z913,Z4946,Z913,Z913⟩,⟨(R u91 Z1584 91),(R Z6572 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R Z7129 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z191,Z3651,Z191,Z191⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5274 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1811,Z6777,Z1811,Z1811⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z7238 u10 10) u74 74),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u44 Z585 44),Z4104,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u72 Z1241 72),(R Z5765 u36 36),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2148,(R (R Z6901 u10 10) u74 74),Z2148,Z2148⟩,⟨(R u121 Z2943 121),Z7386,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z752,Z4448,Z752,Z752⟩,⟨Z1470,(R (R Z6198 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2370,Z7008,Z2370,Z2370⟩,⟨Z3196,Z7526,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R Z7814 u104 104),(R u65 Z33 65)⟩,⟨Z936,Z4989,Z936,Z936⟩,⟨Z1629,Z6713,Z1629,Z1629⟩,⟨(R Z2590 u118 118),Z7161,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R Z322 u8 8),Z3746,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1123 85),Z5401,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1879 37),Z6804,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,(R (R Z7259 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z644,Z4192,Z644,Z644⟩,⟨Z1351,Z5976,Z1351,Z1351⟩,⟨(R Z2221 u108 108),Z6922,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z7429,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4532,Z776,Z776⟩,⟨Z1508,Z6250,Z1508,Z1508⟩,⟨Z2404,(R (R Z7037 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3247,(R Z7644 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z1005,Z5039,Z1005,Z1005⟩,⟨Z1655,Z6734,Z1655,Z1655⟩,⟨Z2644,(R (R Z7186 u10 10) u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z391 72),Z3824,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1173,Z5492,Z1173,Z1173⟩,⟨(R u101 Z1940 101),Z6844,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2857 u120 120),(R (R Z7286 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z679,Z4292,Z679,Z679⟩,⟨(R u91 Z1385 91),Z6067,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6948,Z2276,Z2276⟩,⟨Z3074,Z7459,Z3074,Z3074⟩⟩,⟨⟨(R u72 Z805 72),Z4604,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1529,Z6368,Z1529,Z1529⟩,⟨Z2438,Z7068,Z2438,Z2438⟩,⟨(R u56 Z3279 56),Z7678,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R Z5150 u36 36),Z1031,Z1031⟩,⟨Z1751,(R (R Z6754 u10 10) u74 74),Z1751,Z1751⟩,⟨Z2677,(R (R Z7206 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,(R Z5665 u36 36),Z1201,Z1201⟩,⟨(R u101 Z1998 101),Z6873,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2878 56),Z7334,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z717,Z4364,Z717,Z717⟩,⟨(R u27 Z1402 27),Z6130,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,Z6982,Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7488,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4688,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1547,Z6480,Z1547,Z1547⟩,⟨Z2455,Z7090,Z2455,Z2455⟩,⟨Z3313,(R Z7742 u104 104),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,Z7786,(R u1 Z16 1)⟩,⟨Z922,Z4955,Z922,Z922⟩,⟨(R u91 Z1591 91),(R Z6613 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 Z2554 54),Z7136,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5363 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1815,Z6783,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7243 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z612 u74 74),Z4128,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5793,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6906 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2947 57),Z7399,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z4472,Z759,Z759⟩,⟨Z1483,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1483,Z1483⟩,⟨Z2376,(R Z7014 u104 104),Z2376,Z2376⟩,⟨(R Z3205 u118 118),Z7533,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7836,(R u1 Z38 1)⟩,⟨(R u91 Z967 91),Z5010,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z6717,Z1641,Z1641⟩,⟨Z2600,Z7168,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z331 72),Z3752,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u85 Z1129 85),Z5441,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1890 101),(R Z6821 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2815 56),(R (R Z7264 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z656,Z4228,Z656,Z656⟩,⟨(R Z1357 u74 74),Z5994,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2227 44),Z6928,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2981 121),Z7434,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z781,Z4552,Z781,Z781⟩,⟨Z1513,Z6270,Z1513,Z1513⟩,⟨Z2415,(R (R Z7042 u10 10) u74 74),Z2415,Z2415⟩,⟨Z3259,Z7650,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1013,Z5083,Z1013,Z1013⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6739,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2648 56),(R (R Z7191 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3830,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u85 Z1178 85),(R Z5544 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z6851,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7295,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z686,Z4312,Z686,Z686⟩,⟨(R u91 Z1390 91),Z6082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z6953,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),(R Z7464 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z812 72),Z4621,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1534,(R Z6372 u104 104),Z1534,Z1534⟩,⟨Z2443,(R Z7074 u104 104),Z2443,Z2443⟩,⟨Z3291,Z7693,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3619,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1036,Z5178,Z1036,Z1036⟩,⟨Z1760,(R (R Z6759 u10 10) u74 74),Z1760,Z1760⟩,⟨Z2687,(R (R Z7211 u10 10) u74 74),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1208 56),(R Z5709 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6880,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2923 57),Z7353,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z721,(R Z4384 u36 36),Z721,Z721⟩,⟨(R u91 Z1422 91),Z6152,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z6990,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7504 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4708,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z6514,Z1552,Z1552⟩,⟨Z2477,Z7108,Z2477,Z2477⟩,⟨Z3317,(R Z7747 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R Z7803 u104 104),(R u65 Z21 65)⟩,⟨Z928,Z4959,Z928,Z928⟩,⟨(R u91 Z1598 91),(R Z6624 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2571,Z7141,Z2571,Z2571⟩⟩,⟨⟨(R Z272 u38 38),Z3692,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1109,(R Z5376 u36 36),Z1109,Z1109⟩,⟨Z1854,Z6791,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2755 54) 56),(R (R Z7248 u10 10) u74 74),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R Z616 u108 108),Z4148,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5845,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R Z6911 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R Z7403 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z765,Z4496,Z765,Z765⟩,⟨Z1500,(R (R Z6216 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2380,Z7025,Z2380,Z2380⟩,⟨(R Z3210 u118 118),(R Z7540 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,Z7844,(R u1 Z45 1)⟩,⟨(R u91 Z980 91),(R Z5019 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z6722,Z1646,Z1646⟩,⟨Z2626,(R (R Z7176 u10 10) u74 74),Z2626,Z2626⟩⟩,⟨⟨(R Z352 u69 69),Z3784,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1138,Z5462,Z1138,Z1138⟩,⟨(R u101 Z1895 101),Z6827,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2845,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z666 u69 69),Z4252,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z6022,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),Z6936,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7444,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z789,(R Z4568 u36 36),Z789,Z789⟩,⟨Z1517,Z6304,Z1517,Z1517⟩,⟨Z2430,(R (R Z7047 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3264,(R Z7661 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z5091,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6744,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2654 56),(R (R Z7196 u10 10) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u85 Z1186 85),Z5587,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1970 37),(R Z6857 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2867 56),Z7308,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z700,Z4328,Z700,Z700⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z6958,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3103 u108 108),Z7475,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u72 Z818 72),Z4644,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1538,Z6456,Z1538,Z1538⟩,⟨(R u44 Z2447 44),Z7080,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3297,Z7721,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3635,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1040,Z5192,Z1040,Z1040⟩,⟨Z1765,Z6765,Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R (R Z7228 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1219 56),Z5718,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2100 121),Z6887,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7364,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,Z4412,Z728,Z728⟩,⟨(R u91 Z1426 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z6996,Z2356,Z2356⟩,⟨(R u54 Z3172 54),Z7512,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z894,Z4905,Z894,Z894⟩,⟨(R u27 Z1559 27),Z6535,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7113,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3339,Z7759,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z7770 u104 104),(R u1 Z5 1)⟩,⟨Z908,Z4940,Z908,Z908⟩,⟨(R u27 Z1571 27),Z6562,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z7124,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z184 72),Z3644,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1077 85),(R Z5269 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1791,Z6773,Z1791,Z1791⟩,⟨(R Z2699 u120 120),(R (R Z7234 u10 10) u74 74),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4092,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u72 Z1235 72),Z5751,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2122,Z6897,Z2122,Z2122⟩,⟨(R u121 Z2938 121),(R Z7373 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z742,(R Z4432 u36 36),Z742,Z742⟩,⟨Z1446,(R (R Z6194 u10 10) u74 74),Z1446,Z1446⟩,⟨Z2366,Z7004,Z2366,Z2366⟩,⟨Z3187,Z7522,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨Z933,Z4980,Z933,Z933⟩,⟨Z1622,Z6693,Z1622,Z1622⟩,⟨Z2587,(R Z7150 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u54 Z1114 54),Z5390,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1868 u108 108),(R Z6798 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u54 Z2768 54) 56),(R (R Z7255 u10 10) u74 74),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z640,Z4168,Z640,Z640⟩,⟨(R Z1330 u10 10),(R (R Z5964 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2217 u108 108),Z6917,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z7425,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4520,Z773,Z773⟩,⟨Z1505,(R (R Z6227 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2392,Z7032,Z2392,Z2392⟩,⟨Z3240,Z7555,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z5029,Z1001,Z1001⟩,⟨Z1652,Z6729,Z1652,Z1652⟩,⟨Z2639,(R (R Z7182 u10 10) u74 74),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z385 72),Z3813,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1167,Z5479,Z1167,Z1167⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6837,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2854 u120 120),(R (R Z7282 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z673,(R Z4276 u36 36),Z673,Z673⟩,⟨(R u91 Z1382 91),Z6048,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6944,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7452,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4592,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1526,Z6362,Z1526,Z1526⟩,⟨Z2435,Z7056,Z2435,Z2435⟩,⟨(R u56 Z3273 56),Z7674,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,Z5116,Z1028,Z1028⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6750 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),(R (R Z7203 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3862,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1193,Z5636,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z6869,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7318,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z711,Z4352,Z711,Z711⟩,⟨(R u27 Z1399 27),(R (R Z6102 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6977,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7482,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4672,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1544,(R Z6464 u104 104),Z1544,Z1544⟩,⟨(R u44 Z2452 44),Z7086,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3309,Z7737,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R Z7775 u104 104),(R u1 Z10 1)⟩,⟨Z918,Z4949,Z918,Z918⟩,⟨(R u91 Z1585 91),Z6598,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z7131,Z2537,Z2537⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5275 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1812,Z6778,Z1812,Z1812⟩,⟨(R u54 (R u37 Z2708 37) 54),(R (R Z7239 u10 10) u74 74),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R Z586 u10 10),Z4112,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u72 Z1244 72),(R Z5771 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2160,(R (R Z6902 u10 10) u74 74),Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z7388,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z754,Z4460,Z754,Z754⟩,⟨(R u85 Z1475 85),(R (R Z6199 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2371,(R Z7010 u104 104),Z2371,Z2371⟩,⟨Z3197,Z7529,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R Z7817 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z941 27),Z4991,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,(R (R Z6714 u10 10) u74 74),Z1631,Z1631⟩,⟨(R Z2592 u118 118),Z7163,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z323 u8 8),Z3747,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1124 85),Z5431,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),Z6805,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2808 56),(R (R Z7260 u10 10) u74 74),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z647,Z4212,Z647,Z647⟩,⟨(R Z1354 u74 74),Z5981,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2222,(R Z6924 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z7430,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,Z4536,Z777,Z777⟩,⟨Z1509,Z6258,Z1509,Z1509⟩,⟨Z2406,(R (R Z7038 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3251,Z7646,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5040,Z1008,Z1008⟩,⟨Z1656,Z6736,Z1656,Z1656⟩,⟨Z2645,(R (R Z7187 u10 10) u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z393 72),Z3826,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1175 85),Z5500,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1957 u104 104) u118 118),Z6846,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨Z2858,(R (R Z7288 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z680,Z4296,Z680,Z680⟩,⟨(R u91 Z1387 91),(R Z6072 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z6949,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,Z7460,Z3089,Z3089⟩⟩,⟨⟨Z806,Z4612,Z806,Z806⟩,⟨Z1530,(R Z6369 u104 104),Z1530,Z1530⟩,⟨Z2439,Z7070,Z2439,Z2439⟩,⟨(R u56 Z3281 56),Z7683,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z1033,(R Z5151 u36 36),Z1033,Z1033⟩,⟨Z1752,(R (R Z6755 u10 10) u74 74),Z1752,Z1752⟩,⟨Z2681,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z541 91),Z3874,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,(R Z5666 u36 36),Z1202,Z1202⟩,⟨(R u101 Z1999 101),Z6874,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2879 56),(R Z7335 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z718 u74 74),Z4372,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),(R Z6138 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z6983,Z2345,Z2345⟩,⟨(R u121 Z3142 121),Z7501,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4692,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z6485,Z1548,Z1548⟩,⟨Z2464,Z7091,Z2464,Z2464⟩,⟨(R Z3314 u120 120),(R Z7743 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7789,(R u1 Z17 1)⟩,⟨Z923,(R Z4956 u36 36),Z923,Z923⟩,⟨(R u91 Z1592 91),(R Z6614 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2557,(R Z7137 u104 104),Z2557,Z2557⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3689,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1095,Z5365,Z1095,Z1095⟩,⟨Z1817,Z6787,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7244 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4136,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5799,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6907 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2948 57),Z7400,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,(R Z4476 u36 36),Z760,Z760⟩,⟨(R u85 Z1487 85),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2377,(R Z7015 u104 104),Z2377,Z2377⟩,⟨(R Z3206 u118 118),Z7534,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7838,(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z5013 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z6719,Z1642,Z1642⟩,⟨Z2616,Z7169,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z332 72),Z3754,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1132,Z5443,Z1132,Z1132⟩,⟨(R u101 Z1891 101),Z6823,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z657,Z4232,Z657,Z657⟩,⟨(R Z1358 u74 74),Z5995,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2229 44),Z6932,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2982 121),Z7438,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,(R Z4556 u36 36),Z783,Z783⟩,⟨Z1514,Z6274,Z1514,Z1514⟩,⟨Z2418,(R (R Z7043 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3260,(R Z7652 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1014,Z5085,Z1014,Z1014⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6740 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R (R Z7192 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3832,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1181,(R Z5548 u36 36),Z1181,Z1181⟩,⟨(R u37 Z1961 37),Z6852,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7296,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z687,Z4316,Z687,Z687⟩,⟨(R u91 Z1391 91),Z6083,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z6954,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R Z7466 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u72 Z814 72),Z4624,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1535,Z6382,Z1535,Z1535⟩,⟨Z2444,Z7076,Z2444,Z2444⟩,⟨Z3293,Z7695,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1037,Z5180,Z1037,Z1037⟩,⟨Z1761,(R (R Z6760 u10 10) u74 74),Z1761,Z1761⟩,⟨Z2688,(R (R Z7213 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1210 56),(R Z5710 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2067 57),Z6883,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),(R Z7354 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4388,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1423 91),Z6164,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),Z6992,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),Z7506,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4724,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,Z6528,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),Z7109,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R Z7804 u104 104),(R u65 Z22 65)⟩,⟨Z929,Z4963,Z929,Z929⟩,⟨Z1606,(R Z6625 u104 104),Z1606,Z1606⟩,⟨Z2577,Z7143,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z285 72),Z3696,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u54 Z1110 54),(R Z5379 u36 36),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1860,Z6792,Z1860,Z1860⟩,⟨(R u54 Z2758 54),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4152 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5850,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),(R (R Z6912 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2953 57),Z7405,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z768,Z4504,Z768,Z768⟩,⟨Z1501,(R (R Z6218 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2381,Z7026,Z2381,Z2381⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,Z7845,(R u65 Z62 65)⟩,⟨(R u91 Z982 91),(R Z5020 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,(R Z6723 u104 104),Z1647,Z1647⟩,⟨Z2627,(R (R Z7177 u10 10) u74 74),Z2627,Z2627⟩⟩,⟨⟨(R u72 Z380 72),Z3786,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1147 u118 118),(R Z5466 u36 36),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1896 101),Z6829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z668 u69 69),Z4256,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),Z6030,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z6938 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7447,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z790,(R Z4572 u36 36),Z790,Z790⟩,⟨Z1518,Z6309,Z1518,Z1518⟩,⟨Z2431,(R (R Z7048 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3265,(R Z7662 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,Z5095,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6746,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,(R (R Z7197 u10 10) u74 74),Z2656,Z2656⟩⟩,⟨⟨(R Z429 u10 10),Z3858,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1187 85),Z5591,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1971 37),(R Z6858 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2869 56),Z7310,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z701,(R Z4332 u36 36),Z701,Z701⟩,⟨(R u27 Z1395 27),Z6095,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z6972,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z7477,Z3105,Z3105⟩⟩,⟨⟨Z819,Z4648,Z819,Z819⟩,⟨Z1539,Z6457,Z1539,Z1539⟩,⟨(R u44 Z2448 44),Z7081,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3300,Z7728,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z175,Z3637,Z175,Z175⟩,⟨Z1041,Z5213,Z1041,Z1041⟩,⟨(R Z1786 u36 36),Z6768,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),(R (R Z7229 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4064,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),Z5735,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),Z6889,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7365,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z729,Z4416,Z729,Z729⟩,⟨(R u91 Z1427 91),(R (R Z6180 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,Z6997,Z2359,Z2359⟩,⟨(R u54 Z3173 54),Z7513,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z896,Z4910,Z896,Z896⟩,⟨(R u27 Z1560 27),(R Z6538 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7114,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3341,Z7761,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R Z7771 u104 104),(R u1 Z7 1)⟩,⟨Z909,Z4941,Z909,Z909⟩,⟨(R u27 Z1572 27),Z6564,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z7126,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z185 72),Z3645,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u85 Z1081 85),(R Z5270 u36 36),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1799,Z6774,Z1799,Z1799⟩,⟨Z2700,(R (R Z7236 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u44 Z583 44),Z4096,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1238,(R Z5761 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2128 44),Z6899,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2940 121),(R Z7375 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z744,Z4436,Z744,Z744⟩,⟨Z1447,(R (R Z6196 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2367,Z7005,Z2367,Z2367⟩,⟨Z3188,(R Z7523 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,(R Z7811 u104 104),(R u65 Z31 65)⟩,⟨Z934,Z4984,Z934,Z934⟩,⟨Z1626,Z6695,Z1626,Z1626⟩,⟨(R Z2588 u118 118),(R Z7151 u104 104),(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,⟨(R u54 Z1115 54),Z5394,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6800,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u54 Z2771 54),(R (R Z7256 u10 10) u74 74),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z642,Z4180,Z642,Z642⟩,⟨(R Z1331 u10 10),Z5966,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2219 u108 108),Z6918,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7426 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z774,Z4524,Z774,Z774⟩,⟨Z1506,(R (R Z6228 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2401,Z7033,Z2401,Z2401⟩,⟨Z3245,Z7559,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z5033,Z1002,Z1002⟩,⟨Z1653,Z6730,Z1653,Z1653⟩,⟨Z2641,(R (R Z7183 u10 10) u74 74),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z387 72),Z3816,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1169 u21 21),Z5485,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1936 101),(R Z6840 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2855 u120 120),(R (R Z7283 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z674,Z4280,Z674,Z674⟩,⟨(R u91 Z1383 91),Z6065,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2246 44),Z6945,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7453 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4596,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1527,Z6364,Z1527,Z1527⟩,⟨(R u44 Z2436 44),(R Z7060 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u56 Z3275 56),Z7676,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z5127,Z1029,Z1029⟩,⟨(R Z1737 u38 38),(R (R Z6752 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2675,(R (R Z7204 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1194,Z5656,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z6870,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7319,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z712,Z4359,Z712,Z712⟩,⟨(R u27 Z1400 27),Z6122,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6978,Z2330,Z2330⟩,⟨(R u121 Z3136 121),Z7484,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z826,Z4676,Z826,Z826⟩,⟨Z1545,Z6472,Z1545,Z1545⟩,⟨(R u44 Z2453 44),(R Z7087 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3311 u120 120),Z7739,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z7782,(R u1 Z11 1)⟩,⟨Z920,Z4953,Z920,Z920⟩,⟨(R u91 Z1586 91),Z6600,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7133,Z2541,Z2541⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5296,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1813,Z6779,Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,⟨(R Z1249 u120 120),(R Z5776 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2164 u108 108),(R (R Z6903 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z7390,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,Z4464,Z755,Z755⟩,⟨(R u85 Z1481 85),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2373,(R Z7011 u104 104),Z2373,Z2373⟩,⟨Z3200,Z7530,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z7833,Z35⟩,⟨(R u27 Z945 27),(R Z5002 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,Z6715,Z1635,Z1635⟩,⟨(R Z2593 u118 118),Z7165,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R Z324 u8 8),Z3749,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1126 85),Z5432,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6819,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2811 56),(R (R Z7261 u10 10) u74 74),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z648,(R Z4216 u36 36),Z648,Z648⟩,⟨Z1355,Z5990,Z1355,Z1355⟩,⟨(R u44 Z2224 44),Z6926,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2979 121),Z7432,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4544,Z778,Z778⟩,⟨Z1511,(R Z6262 u104 104),Z1511,Z1511⟩,⟨Z2407,(R (R Z7039 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3252,Z7647,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,Z5066,Z1009,Z1009⟩,⟨Z1657,Z6737,Z1657,Z1657⟩,⟨Z2646,(R (R Z7188 u10 10) u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z396 72),Z3828,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u85 Z1176 85),(R Z5542 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,Z6847,Z1958,Z1958⟩,⟨(R u56 (R u54 Z2860 54) 56),(R (R Z7289 u10 10) u74 74),(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨(R u91 Z1388 91),Z6080,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),Z6950,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3091,(R Z7462 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u72 Z808 72),Z4616,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1532,(R Z6370 u104 104),Z1532,Z1532⟩,⟨(R u44 Z2440 44),Z7071,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u56 Z3282 56),Z7684,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1034,(R Z5155 u36 36),Z1034,Z1034⟩,⟨Z1755,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1755,Z1755⟩,⟨Z2682,(R (R Z7209 u10 10) u74 74),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1205 56),(R Z5670 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z2000 101),Z6876,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2884 56),Z7339,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z719 u74 74),Z4376,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1404 27),(R Z6140 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z6986,Z2348,Z2348⟩,⟨(R u121 Z3143 121),Z7502,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4700,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1549,Z6487,Z1549,Z1549⟩,⟨Z2465,Z7093,Z2465,Z2465⟩,⟨(R Z3315 u120 120),(R Z7744 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7792,(R u1 Z18 1)⟩,⟨Z924,Z4957,Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z6615 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2560 54),Z7139,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3690,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R Z5374 u36 36),Z1107,Z1107⟩,⟨Z1847,Z6788,Z1847,Z1847⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7246 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4140,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5817,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2168 u74 74),(R (R Z6908 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2949 57),Z7401,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,Z4480,Z761,Z761⟩,⟨(R u85 Z1493 85),(R (R Z6210 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2378,Z7022,Z2378,Z2378⟩,⟨(R Z3208 u118 118),Z7537,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7839,(R u1 Z41 1)⟩,⟨(R u91 Z973 91),(R Z5014 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z6720,Z1643,Z1643⟩,⟨Z2621,(R (R Z7173 u10 10) u74 74),Z2621,Z2621⟩⟩,⟨⟨(R u72 Z334 72),Z3756,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1133,Z5452,Z1133,Z1133⟩,⟨(R u101 Z1892 101),Z6824,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2832,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2832,Z2832⟩⟩,⟨⟨Z660,Z4244,Z660,Z660⟩,⟨(R u27 Z1364 27),Z6013,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2230 44),Z6934,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2998,Z7440,Z2998,Z2998⟩⟩,⟨⟨Z784,(R Z4560 u36 36),Z784,Z784⟩,⟨Z1515,Z6286,Z1515,Z1515⟩,⟨Z2427,(R (R Z7044 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3262,Z7654,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1015,Z5089,Z1015,Z1015⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6742,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2651,(R (R Z7193 u10 10) u74 74),Z2651,Z2651⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3835,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1183,Z5569,Z1183,Z1183⟩,⟨(R u37 Z1962 37),Z6854,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2865 56),Z7301,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z691,Z4320,Z691,Z691⟩,⟨(R u91 Z1392 91),Z6088,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z6955,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R Z7467 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z815,Z4628,Z815,Z815⟩,⟨Z1536,Z6395,Z1536,Z1536⟩,⟨Z2445,Z7077,Z2445,Z2445⟩,⟨Z3294,Z7699,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3632,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1038,Z5181,Z1038,Z1038⟩,⟨Z1762,(R (R Z6762 u10 10) u74 74),Z1762,Z1762⟩,⟨Z2689,(R (R Z7214 u10 10) u74 74),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z554 91),Z3884,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1214 56),(R Z5711 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2093 121),(R (R Z6884 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7358,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z724,Z4400,Z724,Z724⟩,⟨(R u91 Z1424 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R Z6993 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,Z7507,Z3155,Z3155⟩⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨(R u27 Z1554 27),Z6533,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7110 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3322,Z7755,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R Z7806 u104 104),(R u65 Z23 65)⟩,⟨Z930,Z4964,Z930,Z930⟩,⟨Z1609,(R Z6627 u104 104),Z1609,Z1609⟩,⟨Z2581,Z7144,Z2581,Z2581⟩⟩,⟨⟨(R u72 Z287 72),Z3726,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u54 Z1111 54),Z5382,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6794,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u54 Z2762 54),(R (R Z7251 u10 10) u74 74),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5851,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,(R (R Z6913 u10 10) u74 74),Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7406,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z770,Z4508,Z770,Z770⟩,⟨Z1502,(R (R Z6220 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2382,Z7027,Z2382,Z2382⟩,⟨Z3233,(R Z7542 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5021,Z985,Z985⟩,⟨Z1648,Z6725,Z1648,Z1648⟩,⟨Z2630,(R (R Z7178 u10 10) u74 74),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z381 72),Z3787,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1148,Z5473,Z1148,Z1148⟩,⟨(R u101 Z1898 101),Z6830,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R (R Z7278 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R Z669 u69 69),Z4260,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),Z6940,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7448,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4580 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,Z6311,Z1519,Z1519⟩,⟨Z2432,(R (R Z7049 u10 10) u74 74),Z2432,Z2432⟩,⟨(R u56 Z3266 56),(R Z7663 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z5099,Z1025,Z1025⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,⟨(R u56 Z2658 56),(R (R Z7198 u10 10) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z5596,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1972 37),(R Z6859 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7311,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z705,Z4336,Z705,Z705⟩,⟨(R u27 Z1396 27),Z6096,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6973,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z7478,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4652,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1540,Z6459,Z1540,Z1540⟩,⟨Z2449,Z7083,Z2449,Z2449⟩,⟨Z3302,(R Z7733 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z176,Z3639,Z176,Z176⟩,⟨(R u85 Z1069 85),Z5215,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1787 u36 36),Z6769,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u120 120),(R (R (R Z7230 u10 10) u74 74) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,⟨Z1229,Z5736,Z1229,Z1229⟩,⟨Z2112,Z6891,Z2112,Z2112⟩,⟨(R u121 Z2934 121),Z7366,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z732,Z4420,Z732,Z732⟩,⟨(R u91 Z1428 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z7000,Z2361,Z2361⟩,⟨(R u54 Z3175 54),Z7516,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z898,Z4922,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6550,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z7116,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,Z7764,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R Z7772 u104 104),(R u1 Z8 1)⟩,⟨Z910,(R Z4942 u36 36),Z910,Z910⟩,⟨(R u91 Z1580 91),(R Z6570 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z7128,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z186 72),Z3647,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u85 Z1083 85),(R Z5271 u36 36),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1800,Z6775,Z1800,Z1800⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7237 u10 10) u74 74),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u44 Z584 44),Z4100,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u72 Z1239 72),(R Z5762 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2129 44),Z6900,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2942 121),Z7384,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,Z4440,Z747,Z747⟩,⟨(R Z1469 u21 21),(R (R Z6197 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,Z7007,Z2368,Z2368⟩,⟨Z3194,Z7525,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7813 u104 104),(R u65 Z32 65)⟩,⟨Z935,Z4988,Z935,Z935⟩,⟨Z1628,Z6696,Z1628,Z1628⟩,⟨(R Z2589 u118 118),Z7159,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R Z321 u8 8),Z3745,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1122 85),Z5400,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6801,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z643,Z4184,Z643,Z643⟩,⟨Z1344,Z5974,Z1344,Z1344⟩,⟨(R Z2220 u108 108),Z6921,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),Z7428,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z775,Z4528,Z775,Z775⟩,⟨Z1507,Z6238,Z1507,Z1507⟩,⟨Z2403,Z7036,Z2403,Z2403⟩,⟨Z3246,Z7643,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3540,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1003,Z5036,Z1003,Z1003⟩,⟨Z1654,(R (R Z6731 u10 10) u74 74),Z1654,Z1654⟩,⟨Z2642,(R (R Z7184 u10 10) u74 74),Z2642,Z2642⟩⟩,⟨⟨(R u72 Z390 72),Z3823,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1170 u21 21),Z5491,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z6843,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2856 u120 120),(R (R Z7285 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z675,Z4284,Z675,Z675⟩,⟨(R u91 Z1384 91),Z6066,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6947,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3052,Z7455,Z3052,Z3052⟩⟩,⟨⟨Z804,Z4600,Z804,Z804⟩,⟨Z1528,Z6366,Z1528,Z1528⟩,⟨Z2437,Z7067,Z2437,Z2437⟩,⟨(R u56 Z3278 56),Z7677,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,Z5135,Z1030,Z1030⟩,⟨Z1750,(R (R Z6753 u10 10) u74 74),Z1750,Z1750⟩,⟨Z2676,(R (R Z7205 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,Z5661,Z1199,Z1199⟩,⟨(R u101 Z1997 101),Z6872,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7333,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z713,Z4360,Z713,Z713⟩,⟨(R u27 Z1401 27),Z6126,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,⟨(R u121 Z3137 121),Z7485,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z830,Z4684,Z830,Z830⟩,⟨Z1546,Z6474,Z1546,Z1546⟩,⟨(R u44 Z2454 44),Z7089,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3312 u120 120),Z7740,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7783,(R u1 Z15 1)⟩,⟨Z921,Z4954,Z921,Z921⟩,⟨(R u91 Z1590 91),(R Z6610 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2553 54),Z7135,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5322,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1814,Z6782,Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R (R Z7242 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z608,Z4124,Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5789,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6905 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2946,Z7394,Z2946,Z2946⟩⟩,⟨⟨Z757,Z4468,Z757,Z757⟩,⟨(R u85 Z1482 85),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2374,(R Z7012 u104 104),Z2374,Z2374⟩,⟨Z3203,(R Z7531 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,Z7835,(R u1 Z36 1)⟩,⟨(R u27 Z954 27),Z5005,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z6716,Z1640,Z1640⟩,⟨Z2594,Z7166,Z2594,Z2594⟩⟩,⟨⟨Z326,Z3750,Z326,Z326⟩,⟨(R u85 Z1127 85),Z5436,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1889 101),Z6820,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2813 56),(R (R Z7263 u10 10) u74 74),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z654,Z4224,Z654,Z654⟩,⟨(R Z1356 u74 74),Z5993,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2226 44),Z6927,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2980 121),Z7433,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,Z4548,Z780,Z780⟩,⟨Z1512,(R Z6264 u104 104),Z1512,Z1512⟩,⟨Z2414,(R (R Z7041 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3257,Z7648,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1011,Z5082,Z1011,Z1011⟩,⟨Z1658,Z6738,Z1658,Z1658⟩,⟨Z2647,(R (R Z7190 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3829,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u85 Z1177 85),(R Z5543 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),(R Z6848 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R Z7292 u10 10) u74 74),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z685,Z4308,Z685,Z685⟩,⟨(R u91 Z1389 91),Z6081,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2291 37),(R Z6951 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,(R Z7463 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z811 72),Z4620,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1533,(R Z6371 u104 104),Z1533,Z1533⟩,⟨(R u44 Z2442 44),Z7072,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3284 56),Z7688,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3617,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1035,Z5170,Z1035,Z1035⟩,⟨Z1759,(R (R Z6758 u10 10) u74 74),Z1759,Z1759⟩,⟨Z2683,(R (R Z7210 u10 10) u74 74),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5691,Z1206,Z1206⟩,⟨(R u56 Z2019 56),Z6879,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2916 57),Z7347,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4380,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1421 91),Z6150,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z6988,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),Z7503,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4704,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z6488,Z1550,Z1550⟩,⟨Z2471,Z7094,Z2471,Z2471⟩,⟨(R Z3316 u120 120),(R Z7746 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7796,(R u65 Z19 65)⟩,⟨Z927,Z4958,Z927,Z927⟩,⟨(R u91 Z1597 91),(R Z6622 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2570,Z7140,Z2570,Z2570⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3691,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u54 Z1108 54),(R Z5375 u36 36),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1848,Z6789,Z1848,Z1848⟩,⟨(R u56 (R u54 Z2754 54) 56),(R (R Z7247 u10 10) u74 74),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4144,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5820,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R (R Z6909 u10 10) u74 74) u104 104),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u57 Z2950 57),Z7402,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,Z4492,Z764,Z764⟩,⟨Z1496,(R (R Z6214 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2379,Z7023,Z2379,Z2379⟩,⟨(R Z3209 u118 118),Z7538,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7842,(R u1 Z42 1)⟩,⟨(R u91 Z977 91),(R Z5018 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,Z6721,Z1645,Z1645⟩,⟨Z2623,(R (R Z7174 u10 10) u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z336 72),Z3757,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1135,Z5457,Z1135,Z1135⟩,⟨(R u101 Z1894 101),Z6825,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2843,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z665 u69 69),Z4248,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1371 27),Z6015,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2233 44),Z6935,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7442,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z787,(R Z4564 u36 36),Z787,Z787⟩,⟨Z1516,Z6288,Z1516,Z1516⟩,⟨Z2429,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2429,Z2429⟩,⟨Z3263,Z7658,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z5090,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6743,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2652 56),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3837,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1184,Z5570,Z1184,Z1184⟩,⟨(R u37 Z1969 37),Z6855,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2866 56),Z7303,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z699,Z4324,Z699,Z699⟩,⟨(R u91 Z1393 91),Z6093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6957,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),Z7474,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u72 Z817 72),Z4640,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1537,Z6454,Z1537,Z1537⟩,⟨(R u44 Z2446 44),Z7078,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3296,Z7703,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3633,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1039,Z5184,Z1039,Z1039⟩,⟨Z1763,(R (R Z6763 u10 10) u74 74),Z1763,Z1763⟩,⟨Z2693,(R (R Z7227 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z555 91),Z3886,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1216 56),(R Z5714 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2096 121),Z6886,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),(R Z7362 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4404,Z726,Z726⟩,⟨(R u91 Z1425 91),(R (R Z6174 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z6995,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩,⟨⟨Z887,Z4732,Z887,Z887⟩,⟨(R u27 Z1558 27),Z6534,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2485 u104 104),Z7112,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z7807 u104 104),(R u65 Z25 65)⟩,⟨Z931,(R Z4969 u36 36),Z931,Z931⟩,⟨Z1618,Z6654,Z1618,Z1618⟩,⟨Z2582,(R Z7146 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u72 Z288 72),Z3727,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1112,Z5383,Z1112,Z1112⟩,⟨(R (R Z1866 u104 104) u108 108),Z6796,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 (R u54 Z2764 54) 56),(R (R Z7252 u10 10) u74 74),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨Z2209,(R (R Z6915 u10 10) u74 74),Z2209,Z2209⟩,⟨(R u57 Z2956 57),Z7409,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z771,Z4512,Z771,Z771⟩,⟨Z1503,(R (R Z6225 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2388,Z7029,Z2388,Z2388⟩,⟨Z3236,(R Z7544 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5022,Z989,Z989⟩,⟨Z1650,Z6726,Z1650,Z1650⟩,⟨Z2632,(R (R Z7179 u10 10) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z382 72),Z3792,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨(R u101 Z1899 101),Z6833,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,(R (R Z7279 u10 10) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R Z670 u69 69),Z4264,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6036 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),Z6941,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7449,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4584 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1524,(R Z6317 u104 104),Z1524,Z1524⟩,⟨Z2433,(R (R Z7051 u10 10) u74 74),Z2433,Z2433⟩,⟨(R u56 Z3269 56),(R Z7665 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,Z5113,Z1026,Z1026⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6748 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),(R (R Z7200 u10 10) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1189 85),Z5601,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1973 37),(R Z6861 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u54 Z2871 54) 56),(R Z7312 u104 104),(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z706,Z4340,Z706,Z706⟩,⟨(R u27 Z1397 27),Z6097,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z6974 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7479,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u72 Z821 72),Z4664,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1541,(R Z6461 u104 104),Z1541,Z1541⟩,⟨Z2450,Z7084,Z2450,Z2450⟩,⟨Z3303,Z7735,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3641,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u85 Z1070 85),Z5216,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1788 u36 36),Z6770,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2697,(R (R Z7232 u10 10) u74 74),Z2697,Z2697⟩⟩,⟨⟨Z565,(R Z4084 u36 36),Z565,Z565⟩,⟨(R u72 Z1230 72),Z5737,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2117,Z6892,Z2117,Z2117⟩,⟨(R u121 Z2936 121),(R Z7371 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,Z4424,Z733,Z733⟩,⟨(R u91 Z1429 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R Z7001 u104 104),Z2362,Z2362⟩,⟨(R u54 Z3178 54),Z7518,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z901,Z4937,Z901,Z901⟩,⟨(R u27 Z1566 27),Z6554,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2499 57),Z7118,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3352,Z7765,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33285 ok33285)
