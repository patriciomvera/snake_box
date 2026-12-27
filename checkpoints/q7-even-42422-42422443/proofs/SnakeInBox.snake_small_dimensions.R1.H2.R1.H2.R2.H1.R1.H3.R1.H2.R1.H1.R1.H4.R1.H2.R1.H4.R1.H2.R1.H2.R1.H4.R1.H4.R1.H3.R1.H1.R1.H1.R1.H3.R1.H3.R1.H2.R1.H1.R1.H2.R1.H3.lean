import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 136352865214584) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 1144037464077221984) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890896033) (lf 127553684439066) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9887652997285959254020) (lf 3359023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104984289417) (lf 900815593186639896) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027736550504384708614) (lf 15570108467) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 108862657576996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 3288719401) (lf 7896071240443822080028) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322191048) (lf 8707754990291166740488) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023669) (lf 129757136912476) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853224602) (lf 878304193193394216) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622761) (lf 954873083708735532) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 8191291194421656813580) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9372081034554964132026))) (node (node (node (lf 1597575) (lf 1157563659344150720) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 1026943873429831776) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575611) (lf 806221308240166920) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 1062934181837635610) (lf 1876069) (lf 1876069))) (node (node (lf 11879440525) (lf 3391803) (lf 11879440525) (lf 11879440525)) (node (lf 33538393350181) (lf 1008916277895102488) (lf 33538393350181) (lf 33538393350181)) (node (lf 127557309112456) (lf 140754065293422) (lf 127557309112456) (lf 127557309112456)) (node (lf 8389501029) (lf 1153011673151160356) (lf 8389501029) (lf 8389501029))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 434227) (lf 9150620974244193681436) (lf 434227) (lf 434227)) (node (lf 16376307922) (lf 7674485122781442850828) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 936857581526843462) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326811) (lf 109964250415148) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845873339) (lf 1008916279371497518) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 1152998479011627020) (lf 1826911) (lf 1826911)) (lf 139105067180221))) (node (node (node (lf 1543577607) (lf 3293453) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855876) (lf 6346382606463792283672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288241712) (lf 1153057303689166860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099005867797004452) (lf 122056528871456) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14027202697) (lf 3342663) (lf 14027202697) (lf 14027202697)) (node (lf 15906218149) (lf 8264852999531353325596) (lf 15906218149) (lf 15906218149)) (node (lf 1053962173398220994) (lf 8191047997842755108872) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8523735147) (lf 8707854091473201627184) (lf 8523735147) (lf 8523735147))) (node (node (lf 2214830107) (lf 109964250251288) (lf 2214830107) (lf 2214830107)) (node (lf 9002857885867424759972) (lf 8264925063722461151272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885273) (lf 8707583855704349605900) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 1062963868651585616) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793625) (lf 878307492533633076) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 1008916279774150708) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 127552879132686) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9335178535360133824700))) (node (node (node (lf 9740061028098481635332) (lf 3359007) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197630113) (lf 11812134960) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 8707908125872637149216) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5704491033) (lf 3162463) (lf 5704491033) (lf 5704491033)) (node (lf 61026049777679) (lf 9297933718055750565916) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 8560081958509419560968) (lf 6375989263) (lf 6375989263)) (node (lf 8657936489) (lf 990895279497248828) (lf 8657936489) (lf 8657936489))) (node (node (lf 4093878285) (lf 963877533110681628) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 9150593959243499175976) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 8560136003903971360780) (lf 14832853147) (lf 14832853147)) (lf 9445854497302812360888)) (node (node (lf 123705863954585) (lf 1144021520219095098) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 9150593972437638709312) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 90170288537626) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841377)))) (node (node (node (node (lf 155655) (lf 141304358969569) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 1008922877850550356) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 1144040762612105318) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1013431976714698912) (lf 7674737332057157451802) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9961593097067773902854) (lf 3211569) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118009301034123400) (lf 7822257240352062128152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7896134315035445444742) (lf 15839158380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 127554355527716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 204823) (lf 3391859) (lf 204823) (lf 204823)) (node (lf 4362477613) (lf 9371810766343270563868) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 936823496666382344) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 129757271130206) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 963877533915988008) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9150539918246993887276) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 9445669791436188024844) (lf 139103053766813) (lf 139103053766813)) (lf 70926889492541))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 1144037463741677664) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 9127780360) (lf 12819325103) (lf 12819325103)) (node (lf 13134568226422340206628) (lf 8117306070738196004896) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 14026924169) (lf 3195197) (lf 14026924169) (lf 14026924169)) (node (lf 59927477755949) (lf 7896161310237346398232) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 7674476113383164837896) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 114361021104176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85232590957988797898440714) (lf 3359103) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 7084306415907579953182) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 84671790792716) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 9445777909713082318918) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218076303) (lf 1035935128222482476) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 1135017068938100782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 87970459942926) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719037))) (node (node (node (lf 2617368583) (lf 3244303) (lf 2617368583) (lf 2617368583)) (node (lf 6912598055) (lf 900805697581842456) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228420168508112928) (lf 16577151002) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029942616135) (lf 140748226822176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 936845489046913160) (lf 3342667) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103915728511141) (lf 6420223628153316507676) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906611405) (lf 87970057289736) (lf 15906611405) (lf 15906611405)) (node (lf 8523735087) (lf 8707908134668730171440) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946378253) (lf 1008889885857701912) (lf 1946378253) (lf 1946378253)) (node (lf 516153) (lf 9371810772940340330536) (lf 516153) (lf 516153)) (node (lf 8120967193) (lf 7305649320498383061004) (lf 8120967193) (lf 8120967193)) (node (lf 1040503) (lf 9445777921807710224476) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293661) (lf 1008913530995081268) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 8265006138411358617658) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 8117504219226196017166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966))) (node (node (node (lf 11342651529) (lf 3244321) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 8264898033328603856920) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933595480224) (lf 13289021510) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032805) (lf 6936768495413189017636) (lf 8121032805) (lf 8121032805))) (node (node (lf 10182981046451145162756) (lf 3318163) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11142328850567594819598) (lf 7822203199355556839452) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448463) (lf 8560136001704948105224) (lf 14027448463) (lf 14027448463)) (node (lf 8657936433) (lf 127556637229126) (lf 8657936433) (lf 8657936433))) (node (node (lf 88521223397517) (lf 1116999920441557020) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 8264925065921484406828) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 120955675049996) (lf 14698569883) (lf 14698569883)) (lf 2056315)) (node (node (lf 10805813401) (lf 1008913531800387648) (lf 10805813401) (lf 10805813401)) (node (lf 103916399599773) (lf 9298194946625347829824) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555735073) (lf 8560081968405024210970) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808577)))) (node (node (node (node (lf 548883) (lf 141304224751809) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 9150548947436481200212) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 936833392271032346) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10671480967) (lf 3424565) (lf 10671480967) (lf 10671480967)) (node (lf 15772115117) (lf 900825488791437336) (lf 15772115117) (lf 15772115117)) (node (lf 128107132035271) (lf 974958) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 7674737337554715590692) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214797321) (lf 3408249) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783081) (lf 8265096193911231774748) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 8707863076682223829000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 15570157672) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1116999921246863400) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 9445723834631716569100) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658419772))) (node (node (node (lf 2483101701) (lf 3227913) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1117019164512288870) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1112485874379390988) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 7674638256163890004000) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10805682313) (lf 3408193) (lf 10805682313) (lf 10805682313)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 9445363544462503018504) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 8707556834106585333772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 990906274613526608) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191075032088930599054) (lf 878300895061114926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026781) (lf 7084387492795500675124) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424395685918) (lf 738668411596603406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527069))) (node (node (node (lf 11208302727) (lf 3178773) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 8412417942723020161048) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 16577200160) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 8560226086891635212320) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3260753) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 8264898035527627112476) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 6493992579054663139336) (lf 5436465223) (lf 5436465223)) (node (lf 7449976913) (lf 114361826410556) (lf 7449976913) (lf 7449976913))) (node (node (lf 51129237069837) (lf 1116999920173121560) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 1035937876733116456) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 6936768482219049484300) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 1153043558988365918) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225564) (lf 1135014320561684532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 954873085050912832) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 6936696432321592819738) (lf 53332690051153) (lf 53332690051153)) (lf 1153061709118619870))) (node (node (node (lf 7379454317793297612932) (lf 3195173) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 6862963498122637312024) (lf 128104984289447) (lf 128104984289447)) (node (lf 811075) (lf 13959618640) (lf 811075) (lf 811075)) (node (lf 136904835916005) (lf 8117360116132747804708) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (node (lf 11745419407) (lf 900818891990007836) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378695822) (lf 120955406614536) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7047094321) (lf 120960238452816) (lf 7047094321) (lf 7047094321))) (node (node (lf 121506572230797) (lf 878307491057238046) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 9396142092) (lf 68725987057749) (lf 68725987057749)) (lf 17114833147)) (node (node (lf 15100813469) (lf 1135014321366990912) (lf 15100813469) (lf 15100813469)) (node (lf 106115557138589) (lf 1008922878186094676) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838113) (lf 8117414153830718210074) (lf 8657838113) (lf 8657838113)) (lf 8658067577)))) (node (node (node (node (lf 1335429) (lf 1157564759124410560) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1035945575126450262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 9298276029010826690656) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 9445723842328297963546) (lf 15504023779) (lf 15504023779))) (node (node (lf 13892968591) (lf 3424567) (lf 13892968591) (lf 13892968591)) (node (lf 128655344124076) (lf 9298023787849274884120) (lf 128655344124076) (lf 128655344124076)) (node (lf 127557309112518) (lf 1112510067527876678) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941739) (lf 8707854084876131860516) (lf 1941739) (lf 1941739))) (node (node (lf 101165338640520) (lf 3539321) (lf 101165338640520) (lf 101165338640520)) (node (lf 11879686313) (lf 8486511165991677591580) (lf 11879686313) (lf 11879686313)) (node (lf 761941) (lf 1062924286232985608) (lf 761941) (lf 761941)) (node (lf 1728691) (lf 17180917870) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572614550798358) (lf 878300894926897196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 900822191732899886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 8707908114877520871436) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768237))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 1044933529236733964) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081079461) (lf 8707709967489032486944) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14027071629) (lf 3162439) (lf 14027071629) (lf 14027071629)) (node (lf 11879686285) (lf 9298167903037351002136) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 8707502788712033533960) (lf 1925327) (lf 1925327)) (node (lf 1135037413930401964) (lf 8191291214212866113584) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 981886983952629915) (lf 878296495538143256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 1008916278297755678) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885333) (lf 87970325725196) (lf 8120885333) (lf 8120885333)) (node (lf 16712114357) (lf 999913473868283984) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1035935128356700206) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 7822284277342989189172) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 108861181181966) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131228))) (node (node (node (lf 13355835527) (lf 3326229) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 6346391613663047041048) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728433) (lf 11006828580) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076843046387410583718) (lf 8191345248612301635616) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884109) (lf 6641602571436743295004) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 8707601867903835865096) (lf 6375989319) (lf 6375989319)) (node (lf 7449944113) (lf 129754989428796) (lf 7449944113) (lf 7449944113))) (node (node (lf 6241394717) (lf 878300893853155356) (lf 6241394717) (lf 6241394717)) (node (lf 1564851) (lf 8265096200508301541416) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 8707655913298387664908) (lf 8255135771) (lf 8255135771)) (lf 141303956283625)) (node (node (lf 10805829789) (lf 954870335869190202) (lf 10805829789) (lf 10805829789)) (node (lf 95509714830349899516968988) (lf 1117002671636545600) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838175) (lf 8117288053041151606810) (lf 8657838175) (lf 8657838175)) (lf 1148555360443547838))) (node (node (node (lf 1155085) (lf 3375401) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 8264916047727113371672) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 14764925020) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 103365099356196) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671562903) (lf 3408231) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206735) (lf 9127706632) (lf 15101206735) (lf 15101206735)) (node (lf 13577380158383141290032) (lf 13959544912) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 121508719763613) (lf 1144021518340046878) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120705081) (lf 8265006130714777223212) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 8707754992490189996044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816747)) (node (node (lf 1335331) (lf 123158724870211) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 1117010368754810966) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490641) (lf 108861986488346) (lf 141302345490641) (lf 141302345490641)) (lf 8658067521))))) (node (node (node (node (node (lf 155653) (lf 8657838145) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 138551888470140) (lf 1368227) (lf 1368227)) (node (lf 7084401006900703232156) (lf 1117018065336205412) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474209) (lf 129752707727386) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11611119757) (lf 3440943) (lf 11611119757) (lf 11611119757)) (node (lf 6789194545579406164104) (lf 7822203197156533583896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 15570722920) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 114360215797796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3441009) (lf 14429642887) (lf 14429642887)) (node (lf 4362477615) (lf 8265006121918684200988) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 8191291192222633558024) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 14764851292) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939724) (lf 878307491728326696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 1035937877001551916) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 8560226075896518934540) (lf 139103322218715) (lf 139103322218715)) (lf 2072701))) (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 1035951072684589152) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 1112466082901360648) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 1153006175593021466) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14026924173) (lf 3440955) (lf 14026924173) (lf 14026924173)) (node (lf 26941055082509) (lf 1026930676404617240) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 6051162634893771505672) (lf 745551) (lf 745551)) (node (lf 7315693613) (lf 103365904662576) (lf 7315693613) (lf 7315693613))) (node (node (lf 85231410240267290920763402) (lf 3416479) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 9298275991627431346204) (lf 483379) (lf 483379)) (node (lf 134155184283858) (lf 8559928838321111941132) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 9445669823322025230406) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 954870334929666092) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001394393243) (lf 1026930677881012270) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 6493947546356924235790) (lf 69825498701911) (lf 69825498701911)) (lf 139105067049149))) (node (node (node (lf 2617319431) (lf 3326221) (lf 2617319431) (lf 2617319431)) (node (lf 3154452519) (lf 6420169582758764707864) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 12013649934) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008066820260004) (lf 127554087092256) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14027202721) (lf 3162443) (lf 14027202721) (lf 14027202721)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 14832771277) (lf 8559982879317617229832) (lf 14832771277) (lf 14832771277)) (node (lf 7449960495) (lf 990888682427482160) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143888236557) (lf 954846689523949592) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675520925874) (lf 900825489865179176) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967253) (lf 6493992581253686394892) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 8560289170271767347292) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293663) (lf 109964250480692) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 1144024268595511348) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 129751902421006) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872510601273245884))) (node (node (node (lf 1188963496369373188) (lf 3490079) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339370061833) (lf 900812294651707416) (lf 31339370061833) (lf 31339370061833)) (node (lf 7121298999747529801888) (lf 16577331248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032807) (lf 1044923081863004192) (lf 8121032807) (lf 8121032807))) (node (node (lf 5704687641) (lf 3211615) (lf 5704687641) (lf 5704687641)) (node (lf 61027123585039) (lf 9371720694350722990108) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 8707655911099364409352) (lf 7449731087) (lf 7449731087)) (node (lf 7315726417) (lf 114362497499206) (lf 7315726417) (lf 7315726417))) (node (node (lf 6241361933) (lf 1008913529384468508) (lf 6241361933) (lf 6241361933)) (node (lf 2023615) (lf 9371954888128416448552) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 846753703142064140) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284664)) (node (node (lf 12953329823) (lf 109964250579008) (lf 12953329823) (lf 12953329823)) (node (lf 103916399665325) (lf 9298167925027583557696) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 7674584209669826576410) (lf 6510321745) (lf 6510321745)) (lf 70927023841345)))) (node (node (node (node (lf 286727) (lf 141304358969537) (lf 286727) (lf 286727)) (node (lf 24741763391493) (lf 1026937276360065108) (lf 24741763391493) (lf 24741763391493)) (node (lf 9298010295745849426076) (lf 1144050658216755320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564941984) (lf 8117504225823265783834) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9961593105863866925062) (lf 3309873) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560118009301034107016) (lf 7896044216647034552344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486430125394151096454) (lf 16577822828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 129753378816036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214797321) (lf 3539315) (lf 2214797321) (lf 2214797321)) (node (lf 4362477609) (lf 954873082634993692) (lf 4362477609) (lf 4362477609)) (node (lf 14698602707) (lf 9445669789237164769288) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 14899069022) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 1008913530189774888) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 8191345237617185357836) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 1035953271707844708) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 16577003528) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777316) (lf 8191093047033168429088) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 11879587983) (lf 3309885) (lf 11879587983) (lf 11879587983)) (node (lf 59926672416781) (lf 8265096191712208519192) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 8190984947447971807240) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127639781) (lf 120958090969136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85232590957989897410068490) (lf 3383707) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532083) (lf 900812295054360606) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 7674539165976971395084) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1153030364848832582) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218043535) (lf 1116999921515298860) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1144024268192858158) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 7674566188674247294990) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533))) (node (node (node (lf 4764852231) (lf 3260687) (lf 4764852231) (lf 4764852231)) (node (lf 11342766243) (lf 7822122132363240767512) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421857) (lf 1112479278651703328) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798918) (lf 8117459193125526880288) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 936845490254889100) (lf 3178833) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 97318390243469) (lf 7084306414808068325404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 7674566185375712411656) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 1044931877956026416) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4093878299) (lf 1008913529116033048) (lf 4093878299) (lf 4093878299)) (node (lf 516135) (lf 954873083440300072) (lf 516135) (lf 516135)) (node (lf 1549291054145634328) (lf 8191093036038052151308) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 974951) (lf 1062970465721352284) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 1026927929504596020) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 8191291195521168441358) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711701987074490430))) (node (node (node (lf 13490135177) (lf 3277089) (lf 13490135177) (lf 13490135177)) (node (lf 89464347826477860678582280) (lf 8486258962213521129496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933327044768) (lf 16577511494) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258153) (lf 96768029491236) (lf 7047258153) (lf 7047258153))) (node (node (lf 10182981059645553180690) (lf 3342687) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 8264925057125391384604) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 846751504118808584) (lf 14966972615) (lf 14966972615)) (node (lf 7315529777) (lf 129755660517446) (lf 7315529777) (lf 7315529777))) (node (node (lf 103914654638235) (lf 1135014318951071772) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 122055186694156) (lf 16846119067) (lf 16846119067)) (lf 8523849851)) (node (node (lf 106113677893785) (lf 1026927930309902400) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 9298276011418640646208) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 8707655920994969059354) (lf 70925010313249) (lf 70925010313249)) (lf 8658083937)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224555201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9150593983432754987092) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 9445669799132769419290) (lf 1859683) (lf 1859683))) (node (node (lf 11745222791) (lf 3473717) (lf 11745222791) (lf 11745222791)) (node (lf 15772115119) (lf 7822284261949826400280) (lf 15772115119) (lf 15772115119)) (node (lf 114912455614601) (lf 2023534) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255283307) (lf 8117504231320823922724) (lf 8255283307) (lf 8255283307))) (node (node (lf 828750302635278472) (lf 3424633) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11879702697) (lf 8265105201110486532124) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 999873891449683976) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 140753058660456) (lf 2056371) (lf 2056371))) (node (node (lf 52231030448159) (lf 1135014319756378152) (lf 52231030448159) (lf 52231030448159)) (node (lf 9150449853405299277976) (lf 9371954890327439704108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053717661) (lf 8707863078881247084556) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658288700))) (node (node (node (lf 106501) (lf 3260681) (lf 106501) (lf 106501)) (node (lf 125906229502117) (lf 1135033563021803622) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 103364830920736) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11879424137) (lf 3440961) (lf 11879424137) (lf 11879424137)) (node (lf 59927477723149) (lf 8265105198911463276568) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 5682236760618164142088) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598604) (lf 11812061232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 120409073901723) (lf 878287699444989976) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286629) (lf 900825489194090526) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108003719927611542) (lf 693631315811188748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980582645) (lf 9445723872015111913552) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 878307492130979886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 8264979113515059462196) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 96766553096206) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527037))) (node (node (node (lf 13355786375) (lf 3195157) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 9150287705672744402968) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 936847139521822752) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 8707800039481580060704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 188435) (lf 3342673) (lf 188435) (lf 188435)) (node (lf 103915460010125) (lf 8486258964412544385052) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 6936714436824497684488) (lf 6376005711) (lf 6376005711)) (node (lf 7449976881) (lf 120958896275516) (lf 7449976881) (lf 7449976881))) (node (node (lf 51131384569883) (lf 1135014318682636312) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515687) (lf 1117002670025932840) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 96766418878476) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 1153051255569760364) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516225560) (lf 1144021519816441908) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95507501207548606221221916) (lf 1008916280579457088) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 87971265249306) (lf 70925010329693) (lf 70925010329693)) (lf 1153061709118619838))) (node (node (node (lf 106507) (lf 3227941) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 7084324427007554584600) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 16577593424) (lf 1630403) (lf 1630403)) (node (lf 128108608659657) (lf 8191147092427720228900) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5838675991) (lf 3424613) (lf 5838675991) (lf 5838675991)) (node (lf 12819226767) (lf 7822230220953321111580) (lf 12819226767) (lf 12819226767)) (node (lf 1712209) (lf 122054918258696) (lf 1712209) (lf 1712209)) (node (lf 8657707057) (lf 122059750096976) (lf 8657707057) (lf 8657707057))) (node (node (lf 121508719730843) (lf 954870333990141982) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 7084387488397454164012) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 140746884644876) (lf 53332555767837) (lf 53332555767837)) (lf 16980599019)) (node (node (lf 12953329817) (lf 1144021520621748288) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472885) (lf 1117009269243183188) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 8560136011600552755226) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590881)))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 9372063005305799114848) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 999883787054333978) (lf 15772475619) (lf 15772475619))) (node (node (lf 927837191354310790) (lf 3473719) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344107682) (lf 9371810764144247308312) (lf 128655344107682) (lf 128655344107682)) (node (lf 114362699792520) (lf 1153057307581481030) (lf 114362699792520) (lf 114362699792520)) (node (lf 1925347) (lf 990882085357715492) (lf 1925347) (lf 1925347))) (node (node (lf 828750302635278472) (lf 3187075) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953460909) (lf 9150593952646429409308) (lf 12953460909) (lf 12953460909)) (node (lf 134155184283858) (lf 9445795890026731372552) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 8117504250012521594950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572614550765582) (lf 878304193461829676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11585104751532957909018) (lf 900825490267832366) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811278492) (lf 9445777877827245113356) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221))) (node (node (node (lf 11074084997) (lf 3195149) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1112516660705427468) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 108862389141536) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 14027202701) (lf 3211591) (lf 14027202701) (lf 14027202701)) (node (lf 15906250925) (lf 9150620972045170425880) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 6493947543058389352456) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 8560226095687728234544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983818403986) (lf 878300893584719896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702591025317) (lf 1144024267119116318) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 7674566187574735667212) (lf 5839167513) (lf 5839167513)) (node (lf 16980549861) (lf 9445732879214366670928) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 1116999921649516590) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064438813) (lf 8265006135112823734324) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 114358739402766) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131196))) (node (node (node (lf 13355901063) (lf 3162395) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 7084261376612771282968) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728417) (lf 16577232932) (lf 141300197728417) (lf 141300197728417)) (node (lf 1108012517094375590) (lf 8560280130087163756576) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3244381) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 6862963500321660567580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 96766150443016) (lf 7449731143) (lf 7449731143)) (node (lf 8657952849) (lf 12617367612) (lf 8657952849) (lf 8657952849))) (node (node (lf 33537319477261) (lf 878304192388087836) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 9150539916047970631720) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 9445525676248111906828) (lf 14967087323) (lf 14967087323)) (lf 141303956283577)) (node (node (lf 106113677910173) (lf 1008913531397734458) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 1135017070146060352) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338081) (lf 8560009910810986151962) (lf 6510338081) (lf 6510338081)) (lf 2105473))) (node (node (node (lf 1206980094170578948) (lf 3424553) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128105521160357) (lf 8412490000317058220056) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504854511682) (lf 16577691740) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608430249) (lf 8117414159328276348964) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 3424615) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432137) (lf 140746616209416) (lf 14027432137) (lf 14027432137)) (node (lf 1007733) (lf 140751448047696) (lf 1007733) (lf 1007733))) (node (node (lf 121508719730829) (lf 878296496611885096) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825541145) (lf 9150449846254446313516) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 891789699415851020) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816731)) (node (node (lf 10699552943005363372067) (lf 123158725681248) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 103915996946589) (lf 1144031966519083094) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025113761) (lf 114359544709146) (lf 123710025113761) (lf 123710025113761)) (lf 70926889394241))))) (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 139651400097918) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697964) (lf 1144039663100477540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345375905) (lf 10335666202) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 918828892453707908) (lf 3457327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560118009301034123428) (lf 7084360455804573614104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044231) (lf 15570231400) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 120957285662756) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 9150449837458353291292) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 8560226073697495678984) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 140752253354076) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873420) (lf 109964250382376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622837) (lf 1144024268058640428) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 8707800028486463782924) (lf 139103053766869) (lf 139103053766869)) (lf 68727731888189))) (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1117015865977405536) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 9127223304) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777378) (lf 90170691190816) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 10805698697) (lf 3506491) (lf 10805698697) (lf 10805698697)) (node (lf 59926672416805) (lf 1117002668952191000) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 76974940848136) (lf 876623) (lf 876623)) (node (lf 8389500973) (lf 8707709976285125509168) (lf 8389500973) (lf 8389500973))) (node (node (lf 85232590831888008332066826) (lf 3441021) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 9372062967922403770396) (lf 417827) (lf 417827)) (node (lf 16376365269) (lf 5903651734897633214476) (lf 16376365269) (lf 16376365269)) (node (lf 8121131061) (lf 8560280150977884684358) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421577519247) (lf 1008913530458210348) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 1035937877135769646) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 84671925010446) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085))) (node (node (node (lf 4764803079) (lf 3162383) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 6641530511643681980440) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288176160) (lf 16577052686) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008067021611172) (lf 129753110380576) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 792721504878035080) (lf 3195211) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 15906349229) (lf 9371657643955939688476) (lf 15906349229) (lf 15906349229)) (node (lf 15906513101) (lf 8707556831907562078216) (lf 15906513101) (lf 15906513101)) (node (lf 8523735143) (lf 8560289146082511536176) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537319477275) (lf 954870333587488792) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098979476296319140) (lf 7822284270745919422504) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510256153) (lf 6936714439023520940044) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 9445732885811436437596) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 954870335466537012) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 9298167918430513791028) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 9530359822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087))) (node (node (node (lf 1188972292462395396) (lf 3178785) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 7822176175558769311768) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595545776) (lf 12617932860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274537) (lf 1062937480372518944) (lf 7047274537) (lf 7047274537))) (node (node (lf 5704687645) (lf 3244383) (lf 5704687645) (lf 5704687645)) (node (lf 11142112670088899641358) (lf 7084333436405832597532) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 792708308590264328) (lf 14027448519) (lf 14027448519)) (node (lf 7315726385) (lf 120959567364166) (lf 7315726385) (lf 7315726385))) (node (node (lf 6241624093) (lf 1026927927893983260) (lf 6241624093) (lf 6241624093)) (node (lf 1368215) (lf 9372080988917983051816) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 108861046964236) (lf 16846151899) (lf 16846151899)) (lf 1121531563521933496)) (node (node (lf 15100813471) (lf 954870336271843392) (lf 15100813471) (lf 15100813471)) (node (lf 103916399665309) (lf 9371954901322555981888) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838173) (lf 96767358402586) (lf 8657838173) (lf 8657838173)) (lf 8658083961)))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 1035944475614822484) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 1144052857240010876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9445746397716005126304) (lf 8560226083593100328986) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9961593105864873598986) (lf 3375413) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 8264979098121896673304) (lf 12550791341) (lf 12550791341)) (node (lf 8486466154191170060422) (lf 901171) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020815994978472) (lf 11006754852) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 270361) (lf 3252619) (lf 270361) (lf 270361)) (node (lf 11215908654132681343016) (lf 1117002669220626460) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 990866692194926600) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 140752387571806) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165851) (lf 1026927928699289640) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416524441) (lf 9371909854331165917228) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 8560280119092047478796) (lf 123709890928797) (lf 123709890928797)) (lf 68726792364093))) (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1117018065000661092) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 806222408020246540) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132963) (lf 9445471644047699640352) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14027071631) (lf 3350935) (lf 14027071631) (lf 14027071631)) (node (lf 33538124849165) (lf 9150539907251877609496) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 8559919828922833928200) (lf 1695949) (lf 1695949)) (node (lf 139104127639725) (lf 122057602613296) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 7895981169550786134046) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8117261023746805940236) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 8191345275000580702288) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592719) (lf 1135014320024813612) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 8265096203806836424750) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 6493992582353198022670) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653501))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9597689991) (lf 9597689991)) (node (lf 11745435815) (lf 7895909108658213191704) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744829) (lf 1112492472791433248) (lf 141300197744829) (lf 141300197744829)) (node (lf 108203214782563847118798886) (lf 8117504229121800667168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 936845490254889096) (lf 3211601) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 130304007577765) (lf 900812294920142876) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 8560009900915381501960) (lf 15906480269) (lf 15906480269)) (node (lf 7449976937) (lf 1062946276465541168) (lf 7449976937) (lf 7449976937))) (node (node (lf 6241361947) (lf 1026927927625547800) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123072213014) (lf 1008916278968844328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549304248956256280) (lf 8707601870102859120652) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 9445777922907221852254) (lf 974935) (lf 974935))) (node (node (lf 10625612834976808796184) (lf 1035935128759353396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33538661785629) (lf 1144024268998164538) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 936826795201265678) (lf 1843297) (lf 1843297)) (lf 141304358985951))) (node (node (node (lf 13490266249) (lf 3326241) (lf 13490266249) (lf 13490266249)) (node (lf 97318121824421) (lf 9150341748868272947224) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602263833815416992) (lf 13959299123) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 7305703376888051138596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981059645553131524) (lf 3514795) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819243183) (lf 6862999529118679597084) (lf 12819243183) (lf 12819243183)) (node (lf 13893165199) (lf 108860778528776) (lf 13893165199) (lf 13893165199)) (node (lf 8657903697) (lf 13288456262) (lf 8657903697) (lf 8657903697))) (node (node (lf 121506840682651) (lf 1144021518205829148) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 127552744914956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615675)) (node (node (lf 123705863938201) (lf 1035935129564659776) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021021) (lf 9372062987713613070400) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838161) (lf 792718204194914330) (lf 8657838161) (lf 8657838161)) (lf 8658083905)))) (node (node (node (node (lf 1106053) (lf 141303956119745) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9298167936022699835476) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 8560280126788628873242) (lf 6913040483) (lf 6913040483))) (node (node (lf 11745353871) (lf 3359031) (lf 11745353871) (lf 11745353871)) (node (lf 102266259734690) (lf 8265006119719660945432) (lf 102266259734690) (lf 102266259734690)) (node (lf 128106595147913) (lf 17181335680) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 936838889829171236) (lf 15906726115) (lf 15906726115))) (node (node (lf 87971199107208) (lf 3449251) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953460911) (lf 9371909845535072895004) (lf 12953460911) (lf 12953460911)) (node (lf 6241820755) (lf 9445732839631948070920) (lf 6241820755) (lf 6241820755)) (node (lf 1859795) (lf 15838593132) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915343) (lf 1144021519011135528) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344076) (lf 999876090472939532) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672121417788))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1144040762276560998) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 8117414157129253093408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026907785) (lf 3522881) (lf 14026907785) (lf 14026907785)) (node (lf 11879686309) (lf 9150548914451132366872) (lf 11879686309) (lf 11879686309)) (node (lf 1695939) (lf 78074452492296) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598572) (lf 140749300564016) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 837756402579759250) (lf 878288798956634136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094074917) (lf 8265006123018195828766) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553853078) (lf 9445426597056309575692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 8560289163674697580624) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104910) (lf 109964250431534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 7674638246268285353998) (lf 123710025162911) (lf 123710025162911)) (lf 139104664395965))) (node (node (node (lf 10134610055) (lf 3227925) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 9371648634557661675544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 11006271524) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108013067185963206) (lf 936836690805915680) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 221203) (lf 3227993) (lf 221203) (lf 221203)) (node (lf 130304812884133) (lf 9150341751067296202780) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 90169080578056) (lf 7449747535) (lf 7449747535)) (node (lf 8657952873) (lf 122058407919676) (lf 8657952873) (lf 8657952873))) (node (node (lf 2214830093) (lf 878294296783290396) (lf 2214830093) (lf 2214830093)) (node (lf 1515671) (lf 1144024267790204968) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 7305703363693911605260) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 10625756967207516209176) (lf 878307492936286266) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919687708) (lf 1026930679088971840) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690051105) (lf 7305631313796454940698) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099733975230))) (node (node (node (lf 122891) (lf 3260709) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 900814493674995736) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728707) (lf 14764703795) (lf 1728707) (lf 1728707)) (node (lf 128108608659625) (lf 8707655926492527198244) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (node (lf 855780697969049742) (lf 8264952078723155656732) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 127552476479496) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380159482921549872) (lf 127557308317776) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 103914654638221) (lf 963877533244899358) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 9297996777246626889772) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 7674737324360576057356) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 15101075617) (lf 116561655914580) (lf 15101075617) (lf 15101075617)) (node (lf 106115557073053) (lf 1144030867007455316) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490653) (lf 8707709964190497603610) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)))) (node (node (node (node (lf 1204359) (lf 1157564759124213952) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1135024766928781398) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 9372081019704308629600) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 8707908122574102265882) (lf 15504007331) (lf 15504007331))) (node (node (lf 9597722761) (lf 3522871) (lf 9597722761) (lf 9597722761)) (node (lf 128655344124066) (lf 954873082366558232) (lf 128655344124066) (lf 128655344124066)) (node (lf 1044949476249747592) (lf 1153057308252569680) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056427) (lf 999889284612472868) (lf 2056427) (lf 2056427))) (node (node (lf 101165808427144) (lf 3219847) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953460905) (lf 9298167905236374257692) (lf 12953460905) (lf 12953460905)) (node (lf 14765695186) (lf 6493893502061884063756) (lf 14765695186) (lf 14765695186)) (node (lf 2007157) (lf 8191291226307494019142) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615255) (lf 878307491996762156) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819341499) (lf 7822284274044454305838) (lf 12819341499) (lf 12819341499)) (node (lf 9298154428528259072156) (lf 1062926485256241164) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768189))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 5829873772398985314328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 1062947927746248716) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074085041039229092) (lf 114359947362336) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879587977) (lf 3227975) (lf 11879587977) (lf 11879587977)) (node (lf 12684992677) (lf 7822131141761518780444) (lf 12684992677) (lf 12684992677)) (node (lf 1925315) (lf 84671522357256) (lf 1925315) (lf 1925315)) (node (lf 1135037413527748780) (lf 8707800048277673082928) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 981886983952621714) (lf 878304192119652376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702859460773) (lf 6641602578033813061672) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 8117288045344570212364) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 1044949470142070864) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 1144021519413788718) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 9298023803242437673012) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 120955809267726) (lf 140202699579599) (lf 140202699579599)) (lf 9445872513900345000124))) (node (node (node (lf 13356032135) (lf 3195163) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 900806797093486616) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 11811577904) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 8707854082677108604960) (lf 1908841) (lf 1908841))) (node (node (lf 945853788618670227) (lf 3277149) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 7674638242969750470664) (lf 5302181903) (lf 5302181903)) (node (lf 8657952817) (lf 140750105870396) (lf 8657952817) (lf 8657952817))) (node (node (lf 51129505521677) (lf 878307490923020316) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 8265105207707556298792) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 103363488743436) (lf 14832853203) (lf 14832853203)) (lf 141303956185273)) (node (node (lf 10805829785) (lf 1035935129162006586) (lf 10805829785) (lf 10805829785)) (node (lf 106115557187757) (lf 1144024269400817728) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 8707583863400931000346) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401))) (node (node (node (lf 1206988890263601156) (lf 3457321) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104447385737) (lf 9150359763266782461976) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027664488512300269574) (lf 14899634270) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 8707709969688055742500) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659287) (lf 3539303) (lf 14429659287) (lf 14429659287)) (node (lf 3288719405) (lf 900825489059872796) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 7674737322161552801800) (lf 15101206733) (lf 15101206733)) (node (lf 958563) (lf 122060555403356) (lf 958563) (lf 958563))) (node (node (lf 846764701413228684) (lf 878297596123529256) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 9298023798844391161900) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 9445624755439914237964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816699)) (node (node (lf 11208532131) (lf 125357748936804) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1117015866312949856) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 120956614574106) (lf 141302345490593) (lf 141302345490593)) (lf 8658034785))))) (node (node (node (node (node (lf 548869) (lf 141304359002305) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 1117019164847833190) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564942032) (lf 140747824168986) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3522863) (lf 1171471) (lf 1171471)) (node (lf 8560081976655523119240) (lf 900818891721572376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466157489772093634) (lf 16577790056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425576) (lf 122056797306916) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 9298023790048298139676) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 8707800026287440527368) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 127558247841886) (lf 2007251) (lf 2007251))) (node (node (lf 990895282853224588) (lf 954870334661230632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953526441) (lf 8265096202707324796972) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 936825695689637900) (lf 121510733455517) (lf 121510733455517)) (lf 70926889492573))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1135030264486920288) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 12013600776) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 7674584212968361459744) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879440521) (lf 3522875) (lf 11879440521) (lf 11879440521)) (node (lf 33538393350157) (lf 1144024266716463128) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 7305541231908302716936) (lf 647179) (lf 647179)) (node (lf 68726792429613) (lf 108863462883376) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897477251082) (lf 3539325) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 9372080982320913285148) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 6936669403027247153164) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 999907976310145094) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014032031887) (lf 1026927928967725100) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 1117002670428586030) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701855) (lf 7674539167076483022862) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719069))) (node (node (node (lf 1543626759) (lf 3211535) (lf 1543626759) (lf 1543626759)) (node (lf 6912532515) (lf 7084252369413516525592) (lf 6912532515) (lf 6912532515)) (node (lf 96718788228421268019740704) (lf 12013748250) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 10738319392) (lf 1892455) (lf 1892455))) (node (node (lf 936836692953890952) (lf 3260747) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 15906218125) (lf 6346436651858344083484) (lf 15906218125) (lf 15906218125)) (node (lf 14027432077) (lf 693629116787933192) (lf 14027432077) (lf 14027432077)) (node (lf 7449927727) (lf 999895881682239536) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521691) (lf 963877532842246168) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675319574692) (lf 8265006128515753967656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120868889) (lf 90169349013516) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 1044956067211837532) (lf 991351) (lf 991351))) (node (node (lf 53328528777241) (lf 963877534721294388) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221912093) (lf 900825491073138746) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 140747018862606) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023726687))) (node (node (node (lf 1188972293469052932) (lf 3211553) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 89464347826477860678582308) (lf 7895963151853741735960) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595545760) (lf 16577429564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 1153009474127904800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182836931263069306884) (lf 3277151) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11142328850567662002214) (lf 900815593455075356) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966989007) (lf 103363220307976) (lf 14966989007) (lf 14966989007)) (node (lf 8657936465) (lf 122059079008326) (lf 8657936465) (lf 8657936465))) (node (node (lf 51131384569869) (lf 1035935127148740636) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023591) (lf 900815594528817196) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 114358605185036) (lf 14967070875) (lf 14967070875)) (lf 1153058410315186360)) (node (node (lf 123708011454623) (lf 963877535526600768) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 9298185939426093072448) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321697) (lf 7674638252865355120666) (lf 6510321697) (lf 6510321697)) (lf 70927023808609)))) (node (node (node (node (lf 286739) (lf 141304224751841) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1117009268907638868) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 8265105231896812109908) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 8707800036183045177370) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81605370723245044522893318) (lf 3391797) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772016813) (lf 9150422813661565763608) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489704943750) (lf 1466478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 140748495257636) (lf 1925227) (lf 1925227))) (node (node (lf 204809) (lf 3375481) (lf 204809) (lf 204809)) (node (lf 11879702701) (lf 1144024266984898588) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 8560289124092278980616) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 129757942218856) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 1035935127954047016) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 9150593961442522431532) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 990868891218182156) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658419804))) (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 125905424130181) (lf 1135032463510175844) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 806229005090111500) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 96767761055776) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14027202703) (lf 3375425) (lf 14027202703) (lf 14027202703)) (node (lf 59927477723173) (lf 9298113859841822457880) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679555) (lf 8707493781512778776584) (lf 1679555) (lf 1679555)) (node (lf 139104127590605) (lf 127555160834096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466515) (lf 8264916051025648255006) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 8559982881516640485388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564533) (lf 8707854109065387671632) (lf 7852564533) (lf 7852564533))) (node (node (lf 7010483411371519295630) (lf 1144021519279570988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026797) (lf 8265105211006091182126) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 90169483231246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224522429))) (node (node (node (lf 10134560903) (lf 3326223) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 8264843990133075312664) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 12013797408) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 8191291205416773091360) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 936845490254872712) (lf 3244369) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 130304812916909) (lf 7822176177757792567324) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 8707583853505326350344) (lf 1695823) (lf 1695823)) (node (lf 8657952877) (lf 108864268189756) (lf 8657952877) (lf 8657952877))) (node (node (lf 33537051025421) (lf 1035935126880305176) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515699) (lf 1026930677478359080) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 9445471633052583362572) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 1062971565232980062) (lf 2040055) (lf 2040055))) (node (node (lf 10625756950164884652056) (lf 1116999922052169780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 9298167921729048674362) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338141) (lf 9445777878926756741134) (lf 6510338141) (lf 6510338141)) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3522851) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 6641602569237720039448) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 13960110160) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 7674638258362913259556) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981059645553180676) (lf 3375461) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11879702671) (lf 7084360458003596869660) (lf 11879702671) (lf 11879702671)) (node (lf 14966972559) (lf 114358336749576) (lf 14966972559) (lf 14966972559)) (node (lf 8657903665) (lf 140750776959046) (lf 8657903665) (lf 8657903665))) (node (node (lf 103914386186381) (lf 878300893987373086) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (lf 8523833403)) (node (node (lf 12953329821) (lf 1116999922857476160) (lf 12953329821) (lf 12953329821)) (node (lf 106115557138605) (lf 9372081002112122585152) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510223393) (lf 103364428267546) (lf 6510223393) (lf 6510223393)) (lf 70927023611969)))) (node (node (node (node (lf 1204357) (lf 1157564759124410592) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1026938375871692886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 9150593984532266614870) (lf 8523358271) (lf 8523358271)) (node (lf 6913024035) (lf 990876587799576602) (lf 6913024035) (lf 6913024035))) (node (node (lf 13892837519) (lf 3408183) (lf 13892837519) (lf 13892837519)) (node (lf 128654538801314) (lf 9150449835259330035736) (lf 128654538801314) (lf 128654538801314)) (node (lf 128107132035209) (lf 17181892736) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 9445669804630327558180) (lf 16846266603) (lf 16846266603))) (node (node (lf 101165808427158) (lf 3473785) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751766697) (lf 8412724189696705167388) (lf 106114751766697) (lf 106114751766697)) (node (lf 7852499029) (lf 8707908112678497615880) (lf 7852499029) (lf 7852499029)) (node (lf 1859763) (lf 140753327095916) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 878297596391964716) (lf 52228882882575) (lf 52228882882575)) (node (lf 11585104751533025091634) (lf 900818893197967406) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265136760400524181660) (lf 9445732841830971326476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792886373586534460))) (node (node (node (lf 303109) (lf 3326217) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 999897532962947084) (lf 35738222010401) (lf 35738222010401)) (node (lf 134705812644005) (lf 8560136014899087638560) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879587981) (lf 3547567) (lf 11879587981) (lf 11879587981)) (node (lf 12685025453) (lf 9150593950447406153752) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 7674485120582419595272) (lf 1794255) (lf 1794255)) (node (lf 1067481769849749676) (lf 8560181059691454447664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 981871590655615122) (lf 878294296514854936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337380) (lf 9298023791147809767454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 6936696424625011425292) (lf 6510272597) (lf 6510272597)) (node (lf 16712114389) (lf 8707863116264642429008) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843072142) (lf 1026927929101942830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504349) (lf 900825490670485556) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025097375) (lf 103363622961166) (lf 123710025097375) (lf 123710025097375)) (lf 139104127525053))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 12013830180) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108013067185963174) (lf 9445669802431304302624) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 6420241642551826022428) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 7674584199774221926408) (lf 5436465167) (lf 5436465167)) (node (lf 7449944145) (lf 127555966140476) (lf 7449944145) (lf 7449944145))) (node (node (lf 4093911069) (lf 878297595318222876) (lf 4093911069) (lf 4093911069)) (node (lf 2023609) (lf 7896161319033439420456) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 8191147079233580695564) (lf 6376087579) (lf 6376087579)) (lf 113643749955258445950943288)) (node (node (lf 88521357631641) (lf 109963645575226) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899919622172) (lf 1035937878343729216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338129) (lf 7674566195271317061658) (lf 6510338129) (lf 6510338129)) (lf 1153061708849987774))) (node (node (node (lf 221195) (lf 3309861) (lf 221195) (lf 221195)) (node (lf 128104984289445) (lf 7822194189957278826520) (lf 128104984289445) (lf 128104984289445)) (node (lf 1859779) (lf 14765416540) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 792723701753053220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 129751499767816) (lf 14027448521) (lf 14027448521)) (node (lf 13577380159482652917808) (lf 129756331606096) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 121506840682637) (lf 1008913529518686238) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 900825490133614636) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 8191246158425383026700) (lf 68725718556701) (lf 68725718556701)) (lf 16980598971)) (node (node (lf 8265006124671624773784) (lf 117661167542358) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 1008923977697722454) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212065) (lf 846761399723458586) (lf 123710025212065) (lf 123710025212065)) (lf 8658067553)))) (node (node (node (node (lf 1335431) (lf 1157564758855778496) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1144031966183538774) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 1044919783328120858) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805698701) (lf 3359035) (lf 10805698701) (lf 10805698701)) (node (lf 1417261) (lf 963880281621315608) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 1044956071842349148) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 1062939679395774500) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 9371954881531346681884) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134155184283858) (lf 78074720927756) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 8707800060372300988486) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615247) (lf 109962706051116) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107355) (lf 8265006131814288850990) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976408625308) (lf 9445795892225754628108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180253))) (node (node (node (lf 1006706695) (lf 3260685) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 6198808653873847435288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862469153) (lf 98415686828044) (lf 70922862469153) (lf 70922862469153)) (node (lf 1062977070778040484) (lf 120957017227296) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14027071625) (lf 3260743) (lf 14027071625) (lf 14027071625)) (node (lf 11611185293) (lf 7895918118056491204636) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 7674539163777948139528) (lf 1925339) (lf 1925339)) (node (lf 7449960551) (lf 936845486898937904) (lf 7449960551) (lf 7449960551))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 900815594260381736) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272537) (lf 8560009903114404757516) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 9445777915210640457808) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 878304193998700596) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 954873084245606452) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 122055320911886) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513899808129212))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 7822131139562495524888) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695649) (lf 12013928496) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274597) (lf 999887085589217312) (lf 7047274597) (lf 7047274597))) (node (node (lf 3557007385) (lf 3342685) (lf 3557007385) (lf 3557007385)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 8117360100739585015816) (lf 7449862223) (lf 7449862223)) (node (lf 7449747505) (lf 8560280145480326545468) (lf 7449747505) (lf 7449747505))) (node (node (lf 51131384602653) (lf 954870333855924252) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564839) (lf 9150548923247225389096) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 8117414146134136815628) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284712)) (node (node (lf 106113677910169) (lf 1116999922454822970) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 8265096213702441074752) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 6493992588950267789338) (lf 53332689952801) (lf 53332689952801)) (lf 8658083965))) (node (node (node (lf 1206988891270258698) (lf 3522857) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128105521225897) (lf 9297933715856727310360) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736546106338197510) (lf 16577708126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 846766897281597476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 7822284264148849655836) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206729) (lf 8560181037701221892104) (lf 15101206729) (lf 15101206729)) (node (lf 111830139851395718072385586) (lf 127558113624156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084556) (lf 878300894658461736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526453) (lf 9371810775139363586092) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 8117504218126684389388) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846119099)) (node (node (lf 1351843) (lf 126457260564582) (lf 1351843) (lf 1351843)) (node (lf 139100905971869) (lf 1135030264822464608) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 122056126218266) (lf 141302345474257) (lf 141302345474257)) (lf 8658034753))))))
set_option maxRecDepth 524288 in
private def p33593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5746f84dd19c6a05446e850bd84ca019a85dc82f2173247441d50b784560a1a85ac475098142ce02290b1805e426a857ced30f0e3b727b4c32b1ed142b62ad8596a1571dec3ea50a985e60daa853c82f00c5428e21290a3036d0ea6195842b07513496692815b028a057c6964d25a14e059c0a98d24a14f34f40a78dd8a14b0cac1d450a386aa118a299c7550a6542862f38f02a13f21ac0e6485b90b603a448d8850a13b20ec48e882f2137044403150998d3a1c6a84bc2bf212b07fc14d48fb922a23ea849c16102ca35fa848c01511d9423e282871a9213242437f508d8136007409e508b803e08ea476c01f046d218e4768862960315045805089a0d61c6a79cc4d909b63ce2843c5190af542160888066a107050c0c690818bb63dea83fd045119941f62318361023141ee0749079905e214e48e8852906324344188066a0ef0d842315075907e21ac0ea5073821a03a242ac90d10a941c6132906f821e019e0178066a0db07fc11e506b88ee1a6c26050698d3a419e34d871aa0cb042c2539063839a418642d891b10c940362ad900c90db22b44364ff18eaa3fc282fc43903a13c7678e8f2789aa134c793505d821600bc06a80e6a0b7009426050598ace04e282bc2050539411e01e9046a0ab11dc38d5053857e3eaa828c1ff0529413e2ed811103a941360ff823691532474454504b8712118a824c5d30af93c7678e84df1e41410e00b813a9fef00f40ff9042908722b442144a7894e128c7fb5047857e0212435c90110d5409e14e90270531411648e88d8a0870afc11b50418ab6171a81fc55b0bea171a81ec73d0f7540ee2b38136a07300b403e50378eaa1d442e550358eaa1d442e05033835a10c404d503183fe00a2817c02d00c940b61cf8138a053050c814502b89aa3bb2814d01901aa3fd242fc90110bd409e0ff82daa04b07fc14e47a98bde34e23cec79d0f521c6a811c7371f49408655385491815117e0ff823a88a3114422f836a9e8b0cbc196802888ab11541b54f3b89a61354785488b91d2222a0d1c1a30b853cce46988df09ea128c2bd4f2d9e5a3ccc2eb85e31e893cce7968f330b9e3cea796c5d90bda1794796501f802e40762668084a03713247c9501980e600cc0aa807aa02f09147ab48ff91d223fa2e4c38d023517162e484b70b89405625c84bf0b85404e07f8530912b1d4421688948fab1d443ea501186520e0c1a1500f80c62116422891b105940362fb859a91932324255500b80fa402627a9007908622b446945258e9e1492802c0652007243441847678e9e1d9a7c1c74f1f0540061c88f8287330c8c1cc4fff86aa0d440d74929925624a27fec74f071e1d827fdc557032a04927fcc36108d53fde06a81249feb04947f9cf731071149634185249fe314142994fef86ca06ba7f6c8bd121a212245ac8b5116e249a448c9151121227e495889e9fd7093c32c4fe98c5a1c6a7dec74f071e3ef27f3c74f0cfe1d827f2c74f1f793f8e212846a9efb099c1a68f7d10f13f860b28d2c9fbf1d443b887d09fbb0ca41f9837f0e7e0d0a413c82711420e5a7edcfd304d521f6483887c820b16e40824fd99166244e48a89129faf1cec3de434786520d1a7eac7710f753f4e43e8907122d3f46194837f068506d64478910836306c41b081b49f9f05346924fcd839e3f2e41d8fc9923a219a7e3c70f0f713f1639f87bc905320a445a4fc38c3218ea7e0c74f0e720e143b04fbf8c321962447c923111d22563be87d4905720ac44a834c90f7245443d48f7925623da7dec7330ec1241648389049f771d0c1a24fb98ea210c43eb4105820a0daa7dbc32b0ea21df438d434186520d021a2c32906893ed675887871d553ece3b6839786460e5a7d8c8f7125621e27d7c7710fa53eb634c8fab83fe0a5a7d4c38d1f5129f653e854314ed3ea607e81189f4f07f412a48579202215a7d2c5050a411f0e2b08136867f0ca419f47bf8f861c0c3df4b5b8eaa03f428285308c8b1d3c39a8ab48c7f104c30ec447069a3df4457446d8e9e2d6a128c75304a2187432b411d8c7e1c143224115823a0d5408a446988da0d442344fa38e8218ea7d0c80d084e1f5222ec45d089e0daa7cfc35f08c93e761c58766891711cc2454ab78e9e14961c7876685170a2c1b087d68a3b14743838524910b241c442428b8ea214c438887d0850f0a1c1a9828a956b0e3c3b24aad9f3a2ab455a8537156d2d7e1c8876696b70e443b24b5796ae2d7c5b0853716b52d5e5ab8b5d0a722d625abc53d0a862d5a7cecaa9156614e45554aa98a7a150c5544f9b84a6186432b4f998e6a1d7a444c83b123a22227cbc83f11bb240446e4f95806209840324f938d3213027c8c2050e353e3e16386b690ef23a443b4f8d8ac61c6a7c5c04b1f130b7c7c04f6f806a3dbc03ec07300f93e1e12d8f85808a01927c1c7330ec53e0603a808a9eff0e2423548b9923622e27bec92b11293dee08581ce9ef3012c0454b838c922e0a7bbc8391eeb246c4224f739236216a7b8c85d123a211a7b7c2171edb20f4439c90d10e53dae3a9824f06d53da6216877d07513d9e20a81c3088d3d963a88f6384a6196a7b0c24f0cad3d7e32f86150c4d3d7618c808305b53d6e1b7832104220f0419b427f81fa14c2138c27f04e20daa7acc36f075a11027abc6150c993d5610f82290051) (ReplayFast.packedGroup 6 0x73a84ec03f213944162aa818b220a0492442c82b10f209aa173c88505cd41ce28c9072a36706442ed91b1a34e46be0e791ad90d6212a8d5c05d06d5469e27091a6894f062c2538088a353035407451a7832202228d2c04b09ba062c0a191a381123ddc03d50dd83fe43728d0c2611f09467e0889012a33b20bc8cdd0b92031466614b829b049a465e21482f48af3174c2bc5193899a464a8cac4cd05ae00f40425193858e02128c8c07b231f215c41f518d854601f28c5c2050c3d457639c915c92130654484518985d60a5a8c3c4e1032a02328c2c29f0529460e301859aa303136c324847aa2ff42e403e517d8d2e45ee34a871aa2f3132435b51778d3245be48081ff053610a417a8353049a45ba8bac743068d45ce06a8149120d45c61028640a2df08dc11d8639068545b63d586b8a2d720f480190caa2d33c7438d86970981459e2b583a7027545962708ffaa2c70aec35b5161a1e22114030513589c244d28afc63509920b3413b86bd0d1a08e43d887ab22bb0e143b1515b804608ea8acd1131f01455e151825b226f44dc8655155870a0d0a8a9cf7522263de28a8cfed1ef1453e160823aa29b157c2b090a4a29740e48a4d0bb205d43468689038a28f1a6415d82969edf002c7b75145907a400c8375143807e20ea8a0c5690e35189e47c88c50c4d44fe26486b3216b1ec43cf8f1d216a1c6a89ec14921e944ee022883b805a058c087883b00f544e685d807aa26f42ec81c5135832a0222899c2c10d6d44c647185aca25f42e4040512d8f4a1c6a895c4c90f561aca894c847217201fa893c3810e8a0d0a892c7d91039448e410881f0ee21f62890c42d0efa1f627f4c6331fd1447e30c8656a23b141429850f189c643c2802d0051091446e1778900a23315442bd50f98aa243e288bc84300f5445631a86b6a2270b744805111885242927c8c1310ad215ac7c8829aa21f42e403d510d917220b2885c0d5029a0492884c77f0751441e7ba8088a20b217c4258088a207096c0189101807e043c03050ff904620b403250fd85ba3e0287dc7410c7943e62e7857aa1ef00c412d8064a1eb035409250f38a5220b445c847ca1e300fc7c450ef8886228445850ed8aaa049a498c8a7126143ae254857ca1d3186431e50e79ee615548738124925b058c03f486f90de24b2873c011112d43962aa90e381aa04a2870c64908fd4356016807aa0cb155c4845031807e0222814c2ab2071405e1558f56a02700fc0314ffb807e3e027fac4ed00b2026a7acd0b91eaf00cc03e4f2780963936294847c95530b7c7bc492b832a241c491c00901112486025847c923b00fc41c8f751f01246e02984732061245601690d4921b01dc814490b82824192484c0331fe9241e03b8ffa91eb1d2c80b48f38e8a1482145c751051523c62a48aa88f971d2c7ab464b8e96192a326c74b0c990e6e191839a8eaf1d1c3ab47498e921f2a3e4c7490f9104ae03b812a824701dc091412980ee04a2093c077024d11ee237847a890311bc240447f88de11fa092c0770249023603a808c866f0c8419b408f80ea023a044c075011111f6237847c91d310447ac407b80e601ea03fc07300fd02060398080916f39342688f2683f722dc0fd48a7916e229a443c8b7110d21fe45b887e90df245443748ad922a23ca42cc8ad10b1213e456884e9133247444c4013923a004a438c91d10e1238648388f491ab248c48448c792462482462c92311e1228649188a0910324ac440486192562182455c8e91155230e48688d4917b243445e48979236225a411c91b1045226e48d88e08dff242c37f44ab918e12aa44cc8c50955225e46184aa869b226c1a6486f91320d32412c897069907ee43781fa8027209400948239046004a7bcc4dd00ea3de2800c74f20013fae3a98fea9fcf14348094faf8ea23eba7dfc38f1fcd3eb63a98fbe9f431d447d04b5f8e9e2d7a7ccc74f1f313e763a78f9c956b1d3c55a4f9b8ea63e6a247c473091d121e23984868fa31d443e847d98ea21f623e9c7510fa5144623a85108ecb1d3c3b247618e9e1d823afc74f0ebd1f5e3a887d681bb0cbc06e47638e9e1d8a1a1c329068519663a986589ec71d4c7b1465b8ea6196a32ac7530ca93d6e3978f5a9ec31d4c7b046578ea6195a246c4730919122623984888c3f11dc30f427f8eaa09fa297c7550a5d14c63aa85308a6b1d5429a490185823eb2322c67f0c89239e48088e69feb01cc0a480d51fea020286fc2b51f55437615a823aa14f01f441dc83b123a429a78ec55f1e3940c601d9030a1b714a4255847d118a247445d41a3856a08e2079c4ef0ab617dc0d1408b809601d4237882f108e22ec03180650112022c23e80f3083a090c86a50d98eee0a6a86bc04f00a20daa86ad02f00c60dec7be4883869a226448a888305cd433e01790ce9f633ec41334837915a20da869c16d0f85434641d891d105e433e0878062a19b1e342be50cb808a40ba864c1110bce0752863c0452135090618581d48473090400c8238a18b1cec3e04f39834a0daa78ec55d0e35393679c8f1c913b0d3445b889c95c32b840f78b7c90bb247442e4dd79c9a054c0af8dd69c9b39340a28e0aa1870e1c23150578d36415a7e4c36b00ae0bc404d48d99f922362860c759104142fe24d86889ba3374469b8d27028e357a6e8cdd10286)) (q (ReplayFast.packedGroup 6 0x4b9e0ae92e58afa445e88b88dea5c71c543828522a5c3159c29580db0a214b7e26285f90a014b767f9807aa403156c2fa9200a5174a2c03f51ab80b646aa2e4c0690b914b6e0d4813ca5b307742e152d780d607a408a52d5866a0a8456c52d383e64b4603581149057053c4954043808620aa5c3cb8f0a8e2e1a836d06d05b54b3e1048e8aa56f17c40ea48d191a213d25dcc315052d2a1695b8a8501c22ee2966d00900f52ee606f8bb8a59700fc8674a85950a291a964c33514892a1654280e515254b1e02c84ed09114b1607e8532918b2314488505ba0b604ea961c03f09ae4b069118062a57f00fc07d52bd89a24aee2f784f4a573137449052b7948e2bbc0718afea56b135c27a4831906220f2956c195206143060b08e7d855a02022dcc5b908661f5a603c4cb02f602125b9c53111e10eee1e383cd07762ec256dcadb076e2b641d68adc876f2b6c1d883b716d92d466038b530cc62d425b5c03f244201922cfc4d30b3d04a606a80331cfa04a256dcadb16d60f0c5b950a786560ca49564d599cea35625bec7a721812dd60bc840896e3429c5be8b71075a2dd2853d0a716e60ee45b650a787660f145b540fb805a429a07bc0fb01ee00a2959c4d7201f00fc8078f80a5630d3c1ae8118a55f05e43d78598a55b05e422d87af080d4aae31d82c10c8124ae7b98f7509c224aa42fc85f11a1461e3168f1c955b461c5568847000644ba954c03f0096329a953c0ff00514a9619682051e393a9602290ce9cfb217c41f80809aa31d141a24d439a863542734c2b3056239a273ace7d1d4a0ab473a4e7d854e0a8c73e4bf9854235325fbc7a70e821662552c7370ec92a7e54f8bf7154214f45524bf78a8214fc5fe4a9f97ee2a7c2a48bf88c7f0bfc121863ea547135c04652a180961374047529f9de606546dd529d807601b48364d4585560a941548d44a53729fc3508a7aa3db1c948f6491f913e247a603c66f0cca301a94cc4bf0962021400c829aa52f053c03f4d43855e350a60bc55d0a41304606a814b1559303e7ba8f78955b461c483cf71120d23c655688f1181e14fc29d8c12981f30442a28c1691e3151c4788541181d300e86b8070969f2d3c335866f18052d3e5a98669169d4a5628c928ca20f00fc8838838a5271f6c308529182d649ba947c1890b854a360b1926325173e5c2bd5289a0124062943c55109a62262942c5cd0b314a0e4408878a503012c23f459f8bae13d22ccc5990962167a93fc5e309e9475e0a091d6a4fb0e941d387d2a4f71f1c2d752798ace06842e1510b8aaa442a93bc2c724eb1a6414d52738a3243e2938c02d007e3fec044902f00c6107407882f904862452426c841109a01f40008088a4df12cc258839f24db04ec935c023053549a627a9267919a499685c92638066058c03d5261808a11f2253c10b0282035407488511eea3dcc253525f873e04ea92ec2450cc209a255ac7d70fa20d4438187628d7b1a0c55a46b58d6a12cc35e525b84a6195a92cc4831fe20d9432c47738ee61dd426052578722046a92ac1dd012a06da929c41f0f91494600a801f047d493e3b587c8a49b10c47d7524b882e110a924c4150885491e380870d0a4149161ff9010a48704b41d452418ee21f5291fc4c50a0141262a89048a47b00d4158807ca14b0ad40ff84bf0ac2157c7d5829b05da429291dc2cb0109481e0ae9207241948e621987d8a46f1e0c35c5235897240542e084330fa548ce2ad9204a46312fc35b522f8eae3f64220522da452401c906522b90863cca914c02d244f057403d5225a006431a911d20b09e94886883882ca43f1d3c343517b8d7a1adc3b9917aa43b00cc0a480d500f620e441e88b910aa11f48ea853f01d1486e87c8551095548663d586030b36485e25f86b2a42b42e490a88cd09e948560228839107a22e4801847d0a7e018a909c10f01d1484642788d2a41f062c044520d8bd213d2905c83711a5480e2689202a1c300b487052018f5616528bfc4d1005a45fc9005209917a233a903d00700f54806022882f1176480283fd07f0b01481627785c2a407011403d8839107a22e4801920188fe199486551ff8aaa22628fec5f50b3547ee7ba91f6a3e71d0c8f951f98eee42928ecc56523b147de02584dd011147d642791a6a3e708cc1a051d1822247428f8c2df01193e262718f88a3df1e1c2f58580a3db0dcc3ab51e9a3d203a28f5c59b0b2e1cf43b9871aa3d3002403151e781aa44e28f2c77d085a1f4a8f1c561036e10ac09d51e1918e1e428d8c1910baa46c28efc0e910ae20cc03151dd808a00bc79c910d213512ae46e84aaa3b744648d3884f11bd476634e84c0894f00fc25351d7805e00fc84d882f105a21747ba84a6a263217489851d58a6e11f28e9c18b2061474601f91b2a39f0ae404251cd820214d28e5c55b2035472626f889691cb050c2ab818d0b5a238c472885d117a0494004847ca38f216446f514f83fe453a854c2f12151471629d81ce8a1b143429951198baa44628e1c00901d147068de90c6a1e7431c02284d921e546fe2ad8594a37b20bc85c90d4a33b00b48ce90c6a37315448dc51bb844a00a28dcc4df0b591bfe45386fea27306342ab8124a1c3055402bd1392135015602a805706d53ce626d90e0834f069c79c4fb1848a3ec447a51b78aaa062c09291b5a0c2) (q (ReplayFast.packedGroup 6 0x1a64359542989de06a4187809aa84f07fc88854258e8214828a0c56b2281444614d9111052d508e0a4807aa7f71a649fd4135804604d2a10c4b1097e1aeaa0fc01b004e08daa0ec7430681506e381870f0c81487e3a9921ea8331a6414d92ff22e1505e26487b702f24032a06c14902454f8e39d8640a61f03e408b463f86ea18fa882c14722093e4625f8f90a36f051c8db48e589b22392873c07721cd48be185922ea3eb054498748b58fea22d21ddc4dd23e90ede1dd83b6a7bf134490649098aae2422094c149025148662649218a40700b4901539f859a50320dac37303694e563f893949e4f137479352f9805a4be2253c02f094d4a5e15992969cd30aac7345255885e495288ac2cd222907ee19281faa7270b049ef535d858a4f8a988c65f273d4bde1b99392a5bf00ec988528189ba4a02957c4e725bd495e15e92f6a1cb180c95740fd81fa495a47ac14d21c9198633088f4a06713bc8194fd189964d721f8c3f11fa14bfe34c92fea3171a6c8c54d5187063542922c73f2489505607e8ff09fcf1d547f34fbf8e6a3efaa09c4b90d7104ae7b8812aa6e313249b85411868608e2a07c47309814ebe2b08473275d5036140803b0c6a08e411d81fd04021ad43d5940f003e5032a07c4950cb64574343540d80e24004346540b89d611cc8e554098ac205b42cd540788460bd2a02c8cd256b17bc95a54038f6e4f9aa00c4c90f6e4ffe34c86b88b5b15442d653fd831204f27c9c47309ca13147c953fb873e49ac09a53f99072226c2d753f78d9216ba9fac7430c754e2e01d938aa7e7186433a8f60a7e3042c07353ef805a43429f6c5ff0a014fae4079000a7d3134497a53e78ac205cc2ce53e583424f921cec2b7073a0bb414a53e58ace05ac09b53e38d320e7414c53698012219c42980e89f17012c26e93691f154f8634c890108524bfa9efc03b04fa07fc9eec63504754f6e3b187050e6a196c344439187221d8a9ecc4d724fd4eb6272848890bf4eb442f91e6a7af009c14b53d589d613029e9c58309814f4626985d109e94f3e34c9178a75b134c9d653cd807e469a9e5c5510af94f2626293c7859a1a6488a505588ea41528f3c14123cd4f16799883710b247a29e1c10b278305048d453bf8e6e1d7a9dec4d1005a485403e53bb9e724ee64608837219d4ede80188cf24fd4ed60228dd0a7674d1c41e48d191ba2342915c5e324c6058c28c922aa7631a6414b53af89ca406a884c03f21c104ce0999108a75b177c27a53ab830e04e29d4c4d724194e9e2708088a1fb43f414b53a582aa47429a4c03f26923e229d1c5050a5d47262a891c89c9b0a8c040493189d619523b7c41b0ede0e5c49887c8836b4e4c0da91ec9ba3136472647938eda1e4a692cd251ba14e863a29010a73f092436387caa73b1c84336939b86fa1d5a9ccc89f1f654e5e48286f4a45f0dd433787250ffe48ba9cac71f0cde1d5a45ac3790e3e0ecc3b68443116a1e429c9c725066d4e4639f8340a71f20441c58f82a71b05e49c0538b84ea08ea9c4c7330ebd4e1e3b68398a70b1fe42245383956e08f2883c4d7220e43527b6cf6d04354c3e2aa930f1fe601fa9c0c7af0b3546f6016803f237a01929bfc7451f494df61c08743045a0d129bdc2dd063d4de6016912ea6ef1ce41c28764a6eb0e1439c83409fa31d147e853738f5a1ae29b8c7b70d7141f62398475258907ae1c481eb20f94dbe1c48116a6db05cc76c536b84a60bd29b4cfed1e7123ae42788eaa6cf0fd4234536582ba01fa9b1c18b0286023442390b910ba01ec0018122867300ec19c8279046d4d8676c82a71add4d7e1618c06a6bb05ec9a1535b82e202129acc2a702ce01fa462c8c50c49463601a918c9f4f19447d353578ac2497a9aac7b50e35401680290f0a69f156c273934ea6a7050c03d502d8ac205cc816535186d642a41ce8294a0e31b7c78a4043907a400c83840418082010a9a7c5f30b8d4d360b08080a697058476c534990924d1e80190ce9217052c0c584390216242a956c4e125594d0e01e93429217242c0e691ad20614d161618084a6870b4c042534182b23dea1ebc43b07ad4cfe1c3824d05114cf61c68282a6770d94141533987060cfa99bc10d039d4cd61d28294a667012c79c4bf18bc614645f85331808e063c044532f8e724042910d22100c54cb60c4810703ed4cae01f90b0a337466c466508b802a422a994c01f04a2122a8d0c03123414c9e26d92f4a64b00ec86e532389ca124c990c05309154c7e30c8654a63b0a5498dc02302754c6646790032161443609e802305293e160228f85221a3ce21ebc78b07ad4c5e9328846824b0024092419d81ae067409b531587020cfa989c15f20bd4c4613781fd046d4c3e0a88124a61b15f4985cf9700fd4c2616a869925ed4c1e31c86310e3548c62589230a60b1284272849e913b0c8c20c889ca0b70e7c14c43a38ad60e8c82d492189ba2482981c5ef02224b0a980c4c50f6e18040bc86bb0b3618e43188f1ca5ff0b0484a433d867a1c6a8facf27009647d446052fd8aaa051c09252fb82be17542a890cca5f3056c040528f8bda13d2490c8b91eea012c49080890a4e4a3a97bc1ff073e0a6a97ac04508fd4bce155807ca5e310fc95b52ef827e01ea8e0c02d02ba4702976c50525d7040429852e98c6a1ad2531c11114c5) (ReplayFast.packedGroup 6 0x20e485c88b9119a4bd4a1d84f527a21afc29385cd1c82225c277854f0aaa552c2e14f6d89923db4a788e32aacb136ca3cc5ef28f1558e26d80a719de33249448ca4aac31b6c67d555baab638f4aafc6d11c89556e053955b2aba46746b7555da33a1b446b3555b99ee1b4467755598ace06a409b4f6d855a54b48b181f90c423db2aa3c0a1014e359caa38e3c9f0b00c47c25431859e50c27c2c2611f09555e15b905aaaab0e7c0c3555386fa099aaa8c1652a9f1e342c0531d8ac205cc98e554d8e7e0d1aaa5c1a91ba5552628c8a4aaa8f4674677486fa2fa53ca21bc43710dd2d06a7382cd1681551685c88cd0b3d44c62ab913122794af680c90b9119a4af2aa1c163125a55067cb92728b63136c3e385d90a5216c2a19c2bb286550e62ab818d028601cc26f913900f6004441c889b28721b042d7553f806a39f2a9ec6bf08f54aee95d807caa7712e4256916caa73266410789a6aa6f1b3477a5535806e055c19a80e6aa670acc1588e78aa631354944421b866a086aa97c033006e351a944c5ef25113db60b083351eda0202a96c2ef228d4f8e23b84af097a1ae49f186b6aa4b4f9c3a09524aa57217447185aeaa53061c09b55279ac2051469f55258d721ad434a86409be305246f855238286385aa90cfbb0809547e080848ea81b0354a06551d8032451a9aac7b7294d38e62da85309beb1ebca5347a38f464d526eac155029237526eece391bea056c6ee551b9f461c5429053e581a24f9299ac4e3244109b6139826d06d54bf617693349247062c49192fcaa330f7c09e5517a52253f435b53ad80a6124c9d6551586ca0d4c08b4c138fe2304aa89c4d109e952ee06d813aa2b708e48ad923129754c761cf931ca0cf0e7c09e4b75831240b23dac56102f20e7c5ba813b0f461ed401180db20ce0a6aa7ec69929f94a860c492a0aa230544495540fa1b24442982d305281e127aa5cc4e70be652e2a87c7330f79543615d86b8aa171e2c8245509898a458a90ac4d12429541e25f859caa0b080c14e55038ff22f4aa7bc27729ed540632d8686a9ff138491054fd873e1ae43d99418a15b17cc85654fb892a122295dd0b9119a4aeaa02d0b928094d76176935c838f06f40e39220a9f348c42b48fe8a9ef18d486e54f58992458aa79c7b709921aeaa78c699287d53be16e8257063d49ee2718557032a49eaa76cb630fda2d1aa75c19123ed53a63cd881ca9cf0ca41968236a6af05cc9ab54e59ef21b1c940531b873e416c14a84bf2635538e7c187630e6e1672a70c49109ca5292a48c3292921537e2488500a9bb50eca6dc8b910713f2e0a181cf1f9601eaa6cc1730f85535e1778ff4a86b0554a1a54d588b20c7aa69c32b065a0a72a68c167029e382aa67c35f0cb55336164831ea9971c443dc54c98c5e530aa63c01d091153161f3829aa987193c8c5532584ea4c92950c2dd2541530630084c30b3552fe0b08ed0a44300fc91054bd9196233c7ba900324e152ee1f3813aa973156c49054b78e221482a5ad0392176404aa59c74f0ea2207aa58c1a102d60e7c82c491589c600fc41c883d1eea400c0448f81122a018aa57c783104152b68a0813ca957212445e8f26a95352a439d868ca9531a3434586190c852456078841d05c22452a53c56102e6166aa52c4c327d93266a228c98a1330a7482b9098a37f130c2f991bea94714fc93051c58a6e4712a50c143039d527e0ae93cb8baa4f2aa1bc45b103938e60a781431c714b7626c9436a273050c96e9138a93b10fc0ea5139828644e2a4dc6c10b55526639d8642a92f05e42cc54958d3a0a5aa49c19f027152461bf836aa91f043c0a680e88273495c1cf816b097e04e26e8d2091ba117163aa87510b8952364038faea9171d0c1a154898f5e2082a43cfe7091d52162118464a90710ec72b48278f1a2362412c8271049418e0c6906323cd52062448673091d51fe34884db112d51f60869298a8f7109c3eb5479a446431aa3bc4a10915187e25990528403080430f51fd8ab647f247cd18b1e39117e01e82bf08bd189e30a86270c99235646a88f90cc151d61fd823ca8e710941fa8462a8e30f140da546f81ae00a2a36c351022d51ae194832d04790cfe113838107f60cfa5a0c329065a1c2438b863b047911f6000847c84df09e4137836a85f70c1417d8b40a8d303e41b5505f831a417aa33c023046d51960d4902ca0bf051482f544589da5112a31c33507a543d60a090f48af715542bd48d983aa23642c0546182e2411a2bdc1470af54d6e265935aa4df07fc937545f82e215842ce529982ae0752937c39f057a0a5242dc10b23ce050406a885aa0870b0c1cf816f24de4a648218084a86f01dca1b545d873e1022a2dcfe7123551660ad81d0a8af10f40e85455809a00ec7a25453809a016424f4dd9829205540b18dd8a37708d48dd515b802e456aa28c329065a08faa27cf630922195aa26cf970101512e2aa81510af9512622b840ca88f12c425f86b8a88b1d4c3aa8059091d38d60b181611c69510e16787b70d69458e34c91629cb7058c72d54418ea6123aa1fc2cf26e145a62649168a233057488c543d89921acc25f8594a82712b4a09543b89b64982a1cc4d3286f155c44b5435821642c400480e6a8671a641778298a8631a64177905aa85f0ca4195840aa85b0cbc195813aa857)))) (q (q (ReplayFast.packedGroup 6 0x427684e9228a10f178c8435607805e178c961c10f2585581641690ceab7f00b490a90d4a8f31344a3c547f89ae56fa6e8c4d9008a175c6e8400d89c201d47ba8897001a469a8dad1e70bbe050408591b4a20b11bca3f50e782a2138c0c590e71072489c00080032209401e80393d8ac070aec34c9601899245b2affcf89000257f6004907382b241caafdc039232545a63169168abf30b1c35d55f78f56511c8c155f58bd200bc08592c0abe700b490a55f18bd24b0a960c4d125814f1601785e3021e4f12af7c43f1db957b625c86b2abd70e5497f51f189c647c295bc43f02224ada84fd09f1095016e02d80d7091204043e155e98b6a447284ac2bd2129356e6cf8d5b0da63682986c1632619579eaf38f0f1e2e1bbc75855e7abce3abc3708eb4abcf1ba43728f12abcb059ca9f55e387be0a6aaf0c5191d55577e6f28ead032a36caa3ad4750475577621887d29ceb1cec7e386429cd339a473a4a9f8a6a2a7aaedc5191ad1576638c8532abaf10a414d4c1f8ffe307aaeac7e50fda1f7c5f54c1f8ff2307aae9c7dd0fce2f8aae8c35d0e3214c25bdc7e50fda2deaae7cd650096347a99bc5db266d57360ac91b0aa83498c0b19540ab9701149dc93b48c37094c30d51dba23205748ed88df0002210c91355c98aa2175c94a55c782924b326e8cdd109e944f6019913d1fe6508aae2c8cf2597400c96555c382aa57067e69018ab7f175c27a92091e4d460e3d59182a447511c2cd509b8bde488c84d55bd81561afaaddd0b92b6556e60c39058a7ab159c23993d4ab6f0b6460355b5802e464a9e2c519278956ce42388bb29c9245641c8f7521e22452ad8c1a121a556be0d485c6ab5b179c94a55ab8bb6417aad4c02d010148062649200ab4f062c8fb50eb80fe210441f88ff11ba43ac35455a58cde47b2ad1c38b0e6a20543b154718fea51c2ad0c1bf249123563a5861511a9567eacf82a7054639e2acfcea3055a39aa57cc4c50d712b6e38c87090a350ede56d83b715f22bb41d78aee95f30f041da8af89cb7396cacf8be10fda306aacfc7eb10062fb272dc7ff0ffa1f945f24d279abe0534693411986ca0d4c08c4d3fab3e396c69f559f82b205546c6559d82a201eaacdc14f054e0202a4ec5eb293948ee01e923aa74f00fc9d355998e6e1d8aacbd57d18dd565602c84ed091505d60ba9194ab133224abd958918bd564e16682770c6a08e2ac8c5210b2930be16a8c2eab1f05b4ab74041808222baac6c02f021e4aca617c32b06521edc0bc840a985b30b40c58c2e880b0b54202558b8fb2205aabed57d2b131b7c6475587853e49d2ac2c2c524eb0cb41959274ab03096c62b5277865a0cac93b557daafa5602ac1d40500fd4c0e0169302ab0332243688c8e843700dc10d557f986e232c9d4557daaf6317a61bcf751ee6248a617c18906560cbc6168c2f032204f42b38c36a3f747ec41c557b865a0cac15d9274aac71344ab150098bde402202bc02d2272050c0048056a59b00cc9665009a012435298cc4d1008a4c649065579805e4c0aabbcb0707722be29a3d347119d55d608f817eaae70b6480e557181aa4412ab7c561285955b60418186aad70b3c13b863525d20ffc11c517b899245ec3d886b4aad304cc7fa554f85921edc97451698c6645a2a9bc31f06a60d7c23354298a5a14ac3278651285142064359080a9d321940e7548982be553aa1ac821103a1d743e7836aa85311742fa8b7d0e361f34a74461b8c36195a941c83f10d64a0c0e7531d8e861c6a941c18929ad29ee3688a7a9f4f05646b44ae38e823e9253dd5370d7e3b8c0538cef14f6359a56bc2ef15470adc98e4a7b814e2b5c02c8a7b02aa3a0c778810b0562045428e85192a8629dc5258ef3285205fa53dc02d00b213b434880a715c63a0c085815520320ac44208839107a20fc47f8f732006215443581151f4e37ec06a91e701ce3bcc842820f0d521b3c3c18efb08b217d4a44881d154619f433b8a7b091e0c3c2df8ff49547122c3388aa29f4f01640b98a4128520c3c7798ff503124202571c02d1da252fc03d883d20062154741833528692b5e0538cef1ace2b5c35f8ee3059209dc085815520320bbc41f94d51fea21ac77d81890be2073a56bced115ae0acc6b3433b867618dc11c4ad784ee3b440ab86bf05ee0bbc0ff90df056a0a5434e8ee31fea0ea419582070cba021ca2280591fea3e9c92181a9034e44841b68ac715ae2b8c121841f05ca4a0c1335567875a07328c3c035240d42fe319918683fb18d434a823b03fa196c85f5565828637f2aafc4b70b3953c6018909a8d7f028435f94f11acd55760d4809aa9e31afc0538cef233a1afc71e52058ace06a490246bf814e53c4aaf86bf194a47746b646bfa9e21afc0538ca48d7f557ca7886bf2aca55746b75565808a136c16692e92162400c467920d0db635a43d58d72a9e353c4aaf5563805a51e2aafd55f22361afaaadc7ab2879522622c9488a6ab13249aa554b8f561ad2a95c18d23ce155ca95554786a6196aa97c4ef239550e62ef9438a9e3136c9445065831a41927b6cfe70f851afe05386bf19aa38948ce8d468d7f54bc26d80a72ab6558c02295470d7e34e408580632006233c9068d690db635cc69c810b08f2045424d85ef21e62a842fa8d6a8d7f54bc26d846f00e655947b68e3f24c6) (ReplayFast.packedGroup 6 0x158c2604e2b898a18cc97b86b89c53142c9834c4b8a56182a592c29f05460a9cb4a86991fe638a459286bb098a48ac7134b25853e0a8c15396951fe638a471986990f061eb47168c4b20b62c946e94c4b9fe60a8c14f82a72d2a38cc71487ad1c5a49d462587b30f061a6417b803302c62c946e9839f0536008c1028203295a10bc03d883f11ba412471581a905e92c960b180330aaa17949724b09964a2c1458487e716052c96b4c8b250fde2c6ab4cc7e910022c7a7f9c29f054e5a5471993091ba64bfc1ca8e3f11ea3fcca115697847e0e0439f8342ad2b1a64a798e32ad271a6497f8901099a465431a842923f21aeab48c2c72761401601f9004ad1f178c805568d81ee045ab45c16125995a261589038a7a700fc7ca52f78f421c6a450c56f1bb1163e2c793d284bb0dcc39288a31142224448988b125ee4e6c12e844083bf077c987568786f206ee0dd9248ad0b0e2c3b05469885e51a21c8c73707215a0e1c6933b00d217241038365036a1974144515583e255b239cc4351032307c76e42298e72455210fc1e92676172410f822901ed4a9e39c83850689040e08192a6ad032d7c23687331039224e4708892a3f30fb48fc553dac563f7c35c52238f6e488a254c4e509261402252c529095212942eb953d11ce526aa9ec529094a22fca9e567fab2e030c62f567d8b1a146ab3dc58b0a3546de06a91b6acf30c6c4105677ab2e030462f52db86560cbc2b392daaceb15442e892e4ace700b4b38d59d2cdf20f442a948f81aa523ab36c7c72a5559aeaea8c1f17dd59a62619614a8ef0164276947698a702840558a7b18a5247648e9038accf144c9e1566590fe24649cd5581ab02309ab31cd6f02aa3912b30c477097a5972b2fc475095e166c291565d895e1ae4321565b88460c542355565aaca35a27e7c427101611aa7d3d6571f4e34e2696cdd91f9e34b40a08d3c9f1b1dec7c656599a5205346b44fcf82b23f3ab2bc16302aa38fab27c0332c9d5956275849c9ed71a347b58684980f00e46035653aafe11aab28c03920395596ab28e3eac9f058c931918f01dd0efe1df879292cb2594014564d80be046a134c37d048609a2b25c66f27351f863f987e116495926011829caabf12b4aaf4d319a623b62a93c1611d453f8625684b10b8d37c676e8ed50bba3b42593c7e7164d363658d8b1d0fba2c7a6b0c0a71b8134be6978d6102a636326eec4af0976165a698cddd1a61349e7f08d2702c637c2693cfe11a4d38560a781671c29541e25995069bb7376ca938d2e9bb759246f9815b1bb559260a781431c6d591e3a78751102d42be31a868c96432c848578ed896431e2c3c48f0095ab3f4caa94ad395aa19bc3318ad295ab2b543328b20a1d7188433490ea9a830e0c08b4d319a6205146a04fe182c2052c7f050eb932219ac51645778aee15d45044b1585661e348754abf957e2c5458985a9163d2c562d385a516292afe5608abf0b462b12b22c02d2015590e0b181611da55906b1f8eb30da23aa2b1fc6eb0da63be2b1ec4830a654d869b082a905563572a74c6c70c4d4cee1c685c900d24ceaa47c02f0a32523a904d209257144f62ab913c9257062c49594e8ac77135c9444fcb805a3f2ab1ccf7310ca4cda84ec02d2139571e25f85cb202a10c42fc87d2a7ef134496648e38322154426b85e9108e238c9fb808ca6d306448d99369266d487690e95c6a9ff0644a7f4f779eee469ab1bc69905824bfc0ff86b70d7218e4318940f0eee415438d8569098158d62b087c8ac671d7c7cc87330d6558c6914815d20e958be0c891f08f2b089c3ca562d8e4219a43ab562b8ef21f42b14c24d05e9589e30187ab0b3141fe2f4907f2419478639291ed05334784488421d8d320a6210ac03100c1001610e8005042958963bf9110ac47188c77f51cd978a0eb45f145b58b6a4732b10c38b0ec9240e381870f0c851f2623984e509811bde36286f6890b3f9c0148485020614d237bc7c90dee241449748fb8d8e1bdc48188fb1226193437e8756ac3f083c744557f86be0d4414151bd89ae55fa8b9c2612379443e88795b2a103420441f50f3805a43ca898c19522613dc68b98f71255947a6914883d10aa400c08581550a3247a2833c18920cd587628c8aaaac3700bca3c561982b24f12960c0452581585e0c89336ac2b17ccb09c4e70a01584639e8fa4ac1f1a6c3d1560d81aa44e2a13c699284d582e011813c8a0f1424283813aac1320f448fd00310aa47a21ccc76d0f22247c1cc479587024e4237dc7950df61e5a30ec74b06ea091430e4bb186520e041b5444988323eca222c8051fbd0d26224834908892e363f68c1c97170f3c1de8bb0966307d42314b2f89d21402596cb2d17162cbc2d48b92965b2e3459685a316612e362d285a717192ed61d783c907822ed287fc46f008a43fa7c3c0311f0d574e12d82651d1146d60c691b4ab431fa4ae951838992460a1bbc3772b41508e0199422a8e706e435f52dd88de4b720edc1db28e5216e017885aa7f70b149fd544f84a6513a45ac41111690cee13d833aabd30b34974539586fa4e5292ac0f924a9143608095e881ff03fc2864c53aafa314a045c4dd01154c0616a9300a3d300bc8f451eb897e47aaa81c77909812ffea818bfea38720f4801885523860182893c23b224e08fa945c5e72515)) (q (ReplayFast.packedGroup 6 0x6bc602962d0c3a245c0e2887d060a2a9a0d7c6b1218906666058bdd075603e40898c0d025b16448aa411387560de43fa83cb078a0ecc5878bc3179a044c553812d2dd22d52096c3ab025a30143a18233068d04b61bc939d121e2464440882903320d541a881f708260bfc1218447037206fc59d812d035e021c1724199a73a2464414891710fa19b41d58379051a2eac20982ff2d4e111c10381bf06822cec381924282270ca450281ed07064ce48f996e9040e08c41118c0516aa03dc9ce866d0226245c02f887d24ba09a46048bab0852094a07ccc0b17ba0de407c8bc30332245c43e8225070607745c281d7075647cc6028305181a0f2c1d98b0f179a0cfc99c8b55040e19b4b5381f6860b0e0c1d591f3180a0de4922879527222c3c5aa8207076219b423641d783ba2e1407c8bc3044a302c600830507fa4e840eb430583ba2e1460580f91786066448888c717ba30044008c0d10361c7c76e83e307f62f3458785750f2507761128c0b01f22f0c0cc891910522444463890f113e2f74600880106f20f1c0ee8c0d10363b741828b0f07ca2f342e4c4111f650c160e4857506921bec18286a716aa4df460241dd878e0e0c1949245161e07240dd844306922cec2098411060a2eac5e68b5528d20f9c0ee8c4c878f0f241e38c0d248a2c3a28fc30f175508968108c0083333004b738bdd180220042a18bf50e8a28141c18d5127420eac2e48b55273a5b946028b85044a08d4182853d2d1a2fec0ee81e90a0a2d6c0cc8fe1201a147a2e4c53d081f103c5fd41d78a862fd207ccc0b18022f7440080f90a7a2fec2a48aa703ae2d54207c0691f51075ead28c0a81f3302c5ee8c010a922a9ca0a872510020de44888919111e20a419b81d7161e07240dd84431676104c2088bab179a03e40ee85c916aa082443041d7923220a46058549154e5054400837903ae3d6c7b38349088223a45d58b3b0372103c5e680f92dd9075e6058379282a24644148549154e200417b81d703725a0c1858b5483af49242218b3b081e104c20881d701f22eac5e696ed825a02540d7541587860f145878c0d0a862fd429e85930e7a5052b72c543273a2fd460282331aa147e62a38bf50e8a1634b72442b825a10ac8fc56eb81c6039455381ed161d1e561fe8794add3089c98a56e78a922a9a18bc387062e118a45ac3b308221a7c16c88b5073206e4aba56e58a82505628f850517f53d6e2098440915f19bc10481b490c30a345c2461d86f2111c7ec962c88db5a9c5e681f7851a2eaa0ccc73d161e10d42e681b9167607dc20a941517f6169407a853d18160e4423687db069222cc457889110c206640908bcd07d60f9c5c28bc306423d6c60286450ce22d5430e8c08a82b1cf4a0a8b5b0a0a13ac820851eadc7156c2cd51aba356123a02ac05501355b86499854512bd5b7e07280e112755b7698096db9a7205046944a8b951a14f4545539987161d8a7bfc1f31efd2276078889ca50f4e6444642538ea6094c1b550c1806a4302844d1d921111b062a884d700ea17a447192870d861b0404688eb0b5d2216209824306ea2212b11cf012c463a12b6cc7990d655b5e1158faa8c57139c2728ee68c5318a437e862aa2d312ec8b45469849a51a2b68c2d50d6952d616286b890df0b544375301a6020524a5a8cbca703180c9c05219a432460aa5ad4b52dae5b440aa8149017a374ab68d6d102925b3a90cd0bf24315b460a48de4a96b05249808cbd02aa052405f8dd2a2d345a435954438d320b149b85301ad9a05540a48dd3027e0584a2196d11bf6043c01994b526025b62243c7550ea6121ab6cce031bde0af4b6c94c10f5e38143678e06adb312fc2ad8fab1bfe0b74270900ea603130c34c890125fe5b6c19584290f9245346249300a96b5b340b0814902aa374ca2196d11bf6130c30080332db21a64b6d87c90aba37bc3db82c5296a525ab6dc10f202620b46fc95cb297237fab6cc1492da200fc0878e031bc203ee15880faadaf05246fd56d1a88605540a48dd32da237eab6ac2c50d32406c8b494f2ada71394248923eada302b46d25443a8865b32a5ad42528414cb699680889837306c60e87f517c9510e0a48e05296a05840a481551ba65b3c09f8de51bde0a7ca2186d11c05510e22b87b72892510cb68937ba6f65632a21d37d288552d60a481551ba65b3c0878033296a3794b68c0ab1b495b3e36f8e04ad9b05240b18dfcad971eb435a56c9898a1adab63c35506a206dab62c6ab0d5e13028b4c55d096e45a2b61c569260d5b06af18084ad7f0dfc1c3823cad7b12f401384212d77108c14e56b9897a12bc16c96b7ad5a1ae2b5ac3e505355ace39e851aad631e643d29054ad5f19244f656ad8f421ecc82a45798aa21e1c2bc56ab84060bc49d850c3aafe430ab4bc2c7099a1a6435d803d232a4bfc0ff845f07da5a5a975c25b0062401281ec7732079229626580848b7716ec975486390c62292b54c425036d5a9e12182ff04cd5a960b593faa71b156c9c656a389ae022490893a8a8f300c4a3c56a1808a019433293e8ad3f04dc69355298ace54a2b4ec053092a01c2a9dc2bb2a76406ab4dd40f0d715a6634c84cd09815a561c3824d050504ae0ca92ad0aae04aa592c2ab164a391297bc69d07424252592cb250546389431a8e431fe71b647234e2d89ce) (q (ReplayFast.packedGroup 6 0x3bd42e684e70bf6130469f854f25c914460db86351dfd0f2e11a81b7007600f401586350f063bd467a83cb193e3d0c28895cb1e49144600a86ab0d5e1f2427286a6879717346b68f070aa2058c9724235836e00ec01e86350d5e08d4288851f19ea35b477a8b2f0a02139477f8f071e2237047749263007e0f2c41c8e431eea030c5548eae8a3f584c77a4511846a11160db803d0c6a35b49158efe8887174c9724413a4ca22ea11ac1b7046a18d435586af0d621cec28e84430e9e1d94b19938f06aa0d3c3d68799260e104c2228ed10a221464778451197022efc1e08bd0888b006c00b85011c5a12dc27285350a21104e35886af0d5600ec11a8413036e110c9c786352c665a043d684450a3a2fc2222ccf11da6043c53a8a8707822a42221c1b70a3a08d4117803d0c6a1abc34f8b51088a110cac4851f0a3235a439c8efd0bae134c5e080e525991ce63a9801b0c6218d435586af126213043b98563260d1a9e22384888cdb1594983451f8a3e2d2a221c51d1de2110c28c851f8cde2fca222c50109ca4c7a0dbc22f0a3e11140db8657899e2d420dbc51f0f5618d435781b72c2a3bd431ecf130c471b6c78841b7836e133e318863524b624020dbc635036e133a30ecc87260d133e01d8f0719ea572c77441b7836e133c28f879f007600f401580150c6a081c35786b10916123425b875524ea4c1c2828597027e35b46e08c8119ea32142e4cf110b6f245486a41b78b22006c355858f0f6e006400b86b1036e16dc3e1940e836f1edc00c86ab0d62503c2c88583099e005c09b81e50d621aac2c185911f5604ec21481370b1617240db81010a2117262c885830f3e1aac358956f027604dc9838fab08520da40db44cf8a3e006c35586af099e2cbc274858e899f1eac31a8f990a3e1edc11785c909de13b498f8b51099d17263d586351f32147c117801b0c621aac35786b10e76130493a8f1d0ea62d4464345bd9dba0a9c75a44cf8c6a00f46b68f13099e3c1c77a8ed70bba5a2a28fc6b10d5e1aac31a803b0f6e00649828561281d11b627484ed093911163d586350d561abcb1944138d6249d422287710ea208d401d822f003618c431a86ab0d5e1ac439d930708da1dc43a8803d002e147c7ef92390fb244843d687ab100e52b420981851a4e0edc5698ed688db1d447c68e2d2caa1302222c6b124ea11b411a822f0c6218d4358873b088911b635586af00361dc43a8803b045e00f400a86b108da3ebc1ac8427086240cc983831f1c5a032228fc8051fca0d447d7446d8f561eb43578751002e18c439d846d06563edc7c696370b7a1474288446d8c6a1ac439d9418888b1dc43a8803d002e081c2228fdf24721f6489087db0f5a1eac40394ad082606146938b51161a0edc0da8af0888f1d543ba8e2888872d4c5a585431699105632082cd0c75104e1af8656881f592409d43cb9eee40621e3c7710e6620143dd437386e658b20ddc7f703750efe7ec8f5a871b59fc627434988460c541a0c1f320950ce60b08d38860b07fc15e833885cb38d411281651a790a163bb87c084d329f42a28549171109763a0951a844b08940aa81591abd089671a8d36809f013ca3741f7815e56f20f0c56709de56ba0eec24929d1075e1889694838b0cdc4498f5e837715c437d41af8ff20c2c2204199820238e2089c0f90332044c606812d880204b2089c1af03762f0c0cc811318162f743c181c5179a0fa439c41c58fea47b4487889f0b9106be60581bb1786066408980f917ba06bc1f48401179a303420887f5038a09747d941c597ba100460683e9179a104494383e9179a10046068b5503ae2f743fa876d082219743928379066e081c45a81dd17ea4b8c87d81c5180907765aa96eb01c62a9c034811483af16345fa80e3154e14e420741af822606bc5ee41c59f66228c4538891124e0cdc3118790835f302c0d78738837706641fd811301f2302c5ee8739248a47e455341998226302c5ee8379161e0664606871f0fea06ec5e1873907c62f3420881c50eae243c4888919113e231c4149387077e051c22141c58cba19bc334866316aa30146048381045a1d0c1278619050a0b3c31e41bb981606646068b0f022603e45ee87f506f206ec59d84152d0e48bc4598b55122658b40e291ec83771fd41bc81bb272a58b48f68b55038b301433193f3181106ee1bc891710fa037c55381e1022a4c3c02f838d16aa0c2c33781c483332c3c08980f918162f741bc87ff035e075c5fa819903ba2f0c8f680df12322a9c41481e103762cea0eec1b90ffe0de43ca83fd27422d5476e8aa7061617f41a488b312261504b168bfb180a44741aa91f283af06bc3ff83790e461d5c48c882901ca2f0c3ca83fd16aa0c2c7ad851f1d4506be33481af0e7630120cccbdd18161ffc08980f906f2162c39e8199178606bc8f680df122e2464553887d105204540dd805f16764c3c1c68b5506160716917834b04d506be32e866f0cd2198c5aa8c05181208ac35890e88333302c3ca83fd27422d54553866f038a38dc34682330d62240c0d7411381f22f746058113181a066458781d70b162fd439183b1179a0a345d583c317861e545aa82ff08260de43ff964b122e246443e8829060a111c0e28aa683af044c60683b1179a0a345d583c317861e545aa82ff08261ddc1d583790ffe) (ReplayFast.packedGroup 6 0x44543a78751186a316c63382ad05762efe4d787e513552e065c08b89897a009c15d829a96bf2d7c5c2c7ed0ffe28e25c0c4af08ea1ddc7f4916289bb0aec26e4b5f93e61f944f74b4b95e227c43f889ee95e31ffc3fc8a3692831ffc5124893a89a15f226ec4bd095e009c23a889284632bc45a584dd046239248ce8cfa89bb11cc77784dd15e208c472492bd1df513764a084dd01823ad226ec4dd046213fc4d0830905fa0c1c4f189b5130a27de1c3965a928308c4724894113f613744d280c100da3ad4183898a928312bc25a8941092e14024a0c47508e62e045af8a01128214f496289f6928325042a48a0096bf006c0108b5f156e01c25c0caf1018202a4036806b1d6a176c25d84b51e1a371c4908839006605540868081060e24da57dcfed2b4d249e4938977039625c226ecf1909ba2bec1628f1695f72bec3698eb496b715548824b559fd21aca57dc2b709bb137457d80c115f613740578af116963b7414f82311c9233ec6e38f192b764be25a9cf7511725392586c02d201d240e3318665132113765788afb046211a475a8b4b1dba0a7c481843909ba2c3457d8eb51dba0a7c5a5890309ba02a40ad83011b8e44a47bc44dd846211a475a8edd120610e426e80c513c6240c5a9825719f645ac97c4b53920610e427f8983060226cc04a8971124e24fc1188114969711cc7774b3b849e196a57dcefb15f6137414f89031dba35cc6e3815b2b052bee1188e491df62bc411884dd1dba0a7c239815b00fe42e44668afb1d6a11a421c80cf0dbe2cec04a89711696544c7954b4b8382278c035893e967710e44d98301161b260c03689e295f711cc77794731e312bc626e8d72954f0fb414d4a7d870e594a451c0e513c922464c6866f145913764488efb016a224477d84dd0146371a26eccfb046239242398eef09ba12ec012802f23ae042c7039221031204dc0b88f05022a147428c8944912308c400d88a31d6a224405982d10142392467d8dc723ae042c703935b1e0a00bcaf84931a7be233c801932a875f0ebc4ce83b513810ebe1d783ad1331249e0e081bf13d1240e1188e48916b436482a48a38dd61b7c4518f530dbe328437882f7046255f427984732d723b742348e670872278c45a849d1d1201b416b898311d30c1c4ce48b584620bdcabe86df19425ae42348edd1cce10e44f182c7097a12bc35b899d0d020c1c4c148a3916a0b1c45148b58dbe3284375957d1ea6081c25e84af004e11d49f188938d6e1ae486c8fe8846308c477d8893114f3ad436f8f1891471bac78b489384623bec05b80ab1ae6371c4498e8f114622464488f169147325c2398eef192a220476e90c1217256cc78c489384623bec25e84af11263c5c88a8f130dae3c62449c2311df622463688f18910312f425782cf2d6d218612d90fe8f27099480242318f2608c405f8027003611cc44089f50eea127c8ae85250cfa27144c3823d10c2282a440c473017e33ec3c9881b093e220408780270036252c2a1895122ba149433e893b047a24dc430894c910302fc23987931dde206c24f84bb08ea12d496288810a524b647864881804e006c50a854314364574292867d138e08f44c48a1710c3083c747481b93f614dc2a287c193ee41f44a047938bf611d4239852f1dde3c3429484ff13ed08c628980bf08e602e46b9851d046204fc0b68eef19f6381c022802d01aa043c8ef47918a7e14f44a847759412283c39cc47508e6152429e8945258a281a357c73b0c751a9e29485cf1429195e32b8a1b0a76254232bc5390a8e251a118c4bb08ea1474290873d2981088e1118231005117261aa8ff88b8b014ca7d4535aaee0eb41e28afa8a3f15540a690868a231a641cf82c509ef582c14d446d82d6067c9fd4447873e0b1493644458c6a35b2221c4ef0a56571c7fa43cb887a51f2197c6310c7218d495593fe85cb0cbc06d9306846b0d4c1a192de836f18d411a803b09420f2c35886ab24ea06dc3d680150d5e13943e4844705c90f2e31a82350076127a172c48f0ea658da0dbc03d0c6a0b946b682e5036e18d41e581631dfd0f2e11a863505ca06dc2218c830076006c35586af0f063bfc6438f1324c60f2c41f846d11ba13043b99049260e158c783444385ca00ec31a8cf4879718d46428c810056081c2e48dc085cb11141e5851f0cae14d411a81b7003600ac35586af0f0613dc26084430a9e31ec17286ef0b89110e00d86ab0d5e1ac4260844324ea1442221c3cb088a1abc355801b0982153c28f86570a6a06dc01d802b0f065b343538cf1088633ca353c1b70cae5b34357801b0d5613042a783cb088a147c29a802b0f061bbc2e28efd1bfa3aac7b880af1b79171697285d30bd63ab40618e408a6b06dc117803d00361aac35786b109ce13042b396cd0b8a49d429a45c58ea61d3c2e28ad303b205fa32bc51f007a1b546b8451f807a147c6b9453580361aac35785348a3f0f2c00d86ab0d5e147c71684e70ee6325464b93068a3f06dc78695411e0914463ba96c2899f1bb475a4445846a00ec31a84a109fe08d21e5c235007618d425042e582c631ea11ac22f079608d4222880f0cad08961728157044911161e5822f0c6a1aac35784cf2c662d421e5c445046a06dc01e801b005618d435586af0f060f2c288851f187230ec6c185359c5a139c3b993068a3f))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c2d9d6dd17e10c8e1188bcd03ea11a20f6c0f500de095c2338231095e006c0f683230b6618a41ab834f2d5a2efc2348b890e8f07bc042462981ea27ec0378231060e0c044d589970ffa596c2dcc1f5134916ce0f680f507161d3c4fd806f08ce08c418383010dba265c64796ad290907b607a8467097a009c1fb81ed0716327a0f6c46701ea0fdc642806f04ae1ac423b84732a0103d607a82c513f607b4474806e8647009c00d93dc81eb07b403789fb11d237bc31482c126ea2fec0f6823113e227bc3f989e90e3e01bc1be8747194227ac5af8c090d3e0a34330843113aa27b43eb85b90646091430a85b312e218944f3841911c203d41a64bfb846237bc16093751e4a2d7a477c05f0935198623b84731ec518a66f789fb03da01bc604869f046211dc23986b113d60c0436e8bfb1366081c31488ef11ee19844f68f651c6d37be4fd81ed00de095c1188027003627046f786b113d608f41078e298dba3a326f7c4bd095e1acc650c1ed046211dc5a58735170a4aaa5fdc231097a11dc25a832926ea2d2c5af86b117f61d4489f4121824237ba4fdc4bd13f612bc35989fb08ce318c62f81ed00de095c11884bd095e11dc013801b096a42d4b568ca113d638a4735823d1f8a1dc471bd15d16bd38a6103820f17f6270269bd539041208344e54ca188ce317c63196ad1d4612d42578477097a42d44fd8d37004e006c1bf96bf1c6e39aa4fdc46718c6317c6048eaf097a009c23a8fe913f61ac486c49fb846207b460484671d5e2e147148c5f18c611d47f484bd095e1ae44fd95a3194138a62338c5f18123abc63184751fd208c425e84af0cfa1ae45e68ca188ce08c425e84af096a07d423493671c5e0b641d18d531bca050c5f84b8593c619f45a541ed9812119c118843503da2e147578ca11c513d4e33e8a029c5307b425e84af0d6532865a5867d0ff2280a5c2c30b00dd07b66048467046207b46438c831d5e5ab421d8ed683db119c1188f5303da0ca439f8ca11c5241543b88b849c53318c21d8c66994312f40138c3b87fa53120f6cf5300de095c2338231194230ec714843504ae1a7c00d802103da01c424b8c6f2d5a1d445af4e299abe5ab46318c2b04b6316a0f6c1ed04ae1d4c035868a987701bc2338231187638a403782571942119c11884bd095e11dc25a843b18c639ac85a8e369eb714e450a4e379d56147471b4f5380de095c2338231097a12bc23b8475096a1d3c3998f8322ba0d3c65096ad216a146c714843b1d5639ac71bc519066a2712714c30b1d45357eac08c5e9943009c00d8635047930ee62f843b18c907b6ac296ac80df328403787330e9e12f4257847708ea12d47c1915d20020d3c1c78937216a25fc28d8d5e80df38dc6508c3b1aa208c425e84af08ee11cc7a98e291eca1adc34386850f2a1ffc23a89cf100628940378d83141d01be07180e512a225a403781ed022938a61188e2916bd3d4e714823116be32843588d510c6612f423b802708ea3d0e7db829a9c6f38a44c18ca1046238dc7338b5e9c6f38a46508983187608c421892411c6e27bc733c38f1f0538de23a87fd13d216cc4f3853913ca360e39e967a994338a46a88231194238dc5a54ca19c52360c1184c3b9c523d0c4c18231097a009ca69829d194230ec7a987ff132130ee1188e6718753d4e3a784bd095e11dc25a8777216a543a7a1cd51097a11dc01384b529a60a746508f430e9e19fc71b913f0eee543a7a1ce2904622d7c6508f25897a009c14e8e67a4fa3da271cc4331f5d16e611889f113de1f743f989f30b7227a271bc4bd095e19fc3594e359c6a3a8c21f8e329c6b10ec21e8e2e9c53119c25e80271c520e1c64f8e35058a12f425786b89c6b38a41c38467097a009cb5e846507c20fdc14d4e299c6a265471482310fca4e3c4c84c6fab1231ba71ace351c52119c3a8842708ca5ab41fb92749c6b38a4233823106ae0d3c1c596ad132211a43fe81f5131538a6233823113261fc43ef87f7132226544c5838b03ea3f3a6c1c9830ff2264a6afc0e3130d35461188c0908ce3abc69fc6dd1e2134de25e8027193f521464f84649a4f0b142324ca1897a009c1628296993f108414e4c8586a63e7a640c47708e627b47f58982989b11dc23986549877264c3f18994987316cc2974c0b946219a45154c0988ce08c437786d51d6530163a8877120a915c62b88962980311cc036849c9713567c6ae8d530542351a324c47318d619246494b41946e0f244f7488188e63b3c3248eda89bb1cd4320446785ee13744408b4108e611dc32a8231069e0d64b3f838d18ca31a46418c8f08ce10f4b574b41895e08c426e82bb27c62d0444084b52c6d2e06013801b1f823efc11b488189ba08c44408b41990e1b54649488189ba0b3c17b84bd003611cc9f1943f11020e345a09677184e31a4acb8c7704ae011405d8c33229248a226ec23109ba2e04ac28880970312f425782cf0d721d3c3a88b5f07c22e2226ec23109ba2e0463986db19252fee1188fc526ea1dc45af4bf58312468a5f9c02d207242e40454bbf897a12bc23a86b7177e1dc47f44bcd979a28943f88a26970312f42578b812a192fc64b587f112d12f363fb87fd146d27ee4fd87f714052f0e2e6900a97031374acb8b80978327243f789d289bb08c45e0957b09b92f0605d84bd095e) (ReplayFast.packedGroup 6 0x31240a48c348dc31cfc3bb83e70f750ff623a96b300de1efc11d84bd004e1b9c3bb86e107fa0a6a373ca0f00de08ec3dc873f08cd1b86507846781ca273a11dc6e704621ffc37086e70476119c11887fb0b2225064018a248ff71b843fd480188ee4fd2370c8010dce08ec233806f04621b842c883c70e8f200c3f68a288dc31b84373874704612006373823113b61b843a3c7f912c11b8637092a70dc21b9c11d846700de08c440087fb0b221cfc7ea8746900312f40138c088dc30c8c11886e116961b84373823b08ce08c42c887ef900625023a3c74714521fa4512474790021fbc51c46e18dc21d1c233823b0b221b9c1188e671006262a4edc74f047611dc23a877d8f460d3c7c147478dc21ccc233823b0b221d1c31086e700de08c43be871318ae1eec2008d368efb1ccc3a7847708ea1e8c82a83c70eee2f041078e79075a276c3f789e08dc31d1c3be89d114061b8429289928dc31b9c1b7806f0462083c74586e11d1219dc519830b0d9e3ec2370c6e104611df65df86e68e8f1b9c11d846700de08c43a384770b221df4a4c8a21100228b23bec963100628823a3c6e704621d1c3fc8a2e8e8f08c403786e712c62bc2373c32300de08c423b87470dce190c08e873b17091b9e19189eb0e8e08ec233832300de08c437389f116961a84745877d1306083c10689c113f626723bec323193e2ada373c4bd08ee009c23a859113d21fac3fe89f313de1ccc1e38fb70dcd1d1e233802700361d1c3be8aa707fe100411f477d8efa2a9e191874704622d2c553915d17f52a9e013801b1f824e0a3bec23b08ce0c8c03782310b2227a43f587fd13e60f1c4f747478476119c191806f04621d1c3be85910e761eec4f487710fbb1fac4f9477d864601bc118847716961cd45c2863a8e8f119c3a3840105920c8c0378231170a579a3a3c467064612f43a3877d07ca42523bec9f1046212f4013801b046e3efc4f787dd13e61df4b6b4747897a0fb484a423b88ce08ec25e83230e8e2a9c4f84747864601bc1188b810e8e04744f596230f0e3c3c32f866b19011d1e118806f17022fc459083230e8e258c4f58c9f1306083c1068c38993f1a0c4f14c39933a0fec4e04b8184621e0c1918b4b046201bc5908783097a009c5c08c0987f65ad25c0c32300de009c00d8bfb2bce0b245c0823e97f708c4013801b170a278c341823c84772efc11d474784621e0c3a34bf19d161e1c7424bcd88ea11cc61c4bbf8ff208c211dc4bd0476119c553c06f0f7e10040138aa6847708ec3fd4bb98e86190a3bec4bd004e57743be829a8ff708c43a3c323169508ee2338747047625843fd89fb87f64dd23fdc9610ff627440378963145e264c1078e8513f60e4428c8a1093f711d44fd87370a3527ee4a980e31421258e23b896292c301bc23b89610e6a3d4c31d4961804e006c8ae823d0ff71494501423b8e8e01bc013801b135a1fec4b08a2f047e08ec7e0827706121a8c7584961804e006c7df915d046d1fee233806f08ee25843fd89638e6a190a4b0c4bd004e5ad49ba47fb8e8e28bc4d6806f13a208443518e8a8e8f119c03784bd004e1efc39987b90eee1b9e200829a88cf0c8c037823112ba119c37389690e8e1fec3f7896b12da238639987710f711d1e3a389590dce45744b4474792c61b9c4b4846708ea1d1c499896112d61ccc29188e092c30cc4373896908ce0c8c4ae806f046211dc23a87830fc62c844b684071f6e1cdc47047478dce25a4191895d04624fac3fc896a8dcf0c8c4ae85b38ffe08c2233c32312ba08c423387ff12d1119e191895d0462119c401896288cf0c8c4ae846727d624cc2c5895f097612bc23a847329c60d54299853b12c1119e11884bb095e11d44b5859d0fea25a41d0c7370a410c8e2d981f50b6607bc191806f097612bc23a83a10f7e165c229c73d0a410e8601284bb0b66078c09b823100de114c05c86e6864716cc0378231097612bc22b83a107de0fd41fb81f303ea2f342cd846706461d1cb6f8a108e8f3ed42bb85b98dd23c02233c4bb0e6e597a229c4bb095e166c314896b0fee258a1d0c4bd004e578c25e802708ce27ec2d9874708ae114c0378231074226b43fb85b8874350bc20583a117721ba43528d5312d60e7c9804bb9804e006c6458eb11ade41541518e8b0c6e08fa4fdc4bd004e07b22d9c4bd004e27ec14b83150b6527ee18d85b28dcf27ec37386cf1df127ee77b86db1e2925c635089a6919321b446448e181c6257a2d9c06f046212ec01284690b664d9c1ee83f702762384235838b17e225c43748e450282380a4b8ce2f02823792470c4bd004e5aea2d9c4bd004e16cc2358423052d16ce23485b3097a009c23345b388d2006c013838b046212f425796c1097a009c14d83df073e16ca3f9c4bd27ad1d1e257801b0e8d114e0378453097a009c5dc87f2912343ac44847f380de579a314d6cd2cb1119e1f0829a88a70c6caf3406f80de35420f6c3db053503d6239849a80df03d425e84af03da1acc319939900dd0c8eb70896280df12f425781ed0d6618cc31a86b901ea119c23a845300de0c8c7f483631a4d0c8e314832280df03d403784670d3e0d646378d5f017e11aa314c4bd095e1ae41ee8231179a12ec3c0842703ea11aa229c4bd095e1ae407a8467046212d41ab834f20aa0c8c1fa82d908a6)) (q (ReplayFast.packedGroup 6 0x314a2b9d41f023a1fba2b8c571142225ac2b98a268ae315dc2b8895e97f712f4257831b0d7128964d185471271286e4b489330a8e257a504c35520ed27a633e86b2939327244c6498b88ee11cc5048feb11211dd623a847317f61dd42a28a250a6e4b1450d496d88ee1aba4adc9e90616262a20dc96d1366256c4b3841b0ded3546036831d051118ee23b867d0c7534de19587771335255e4aa830112ad27562398499093601b434349bf88e602f424d499b8e9e1ccc82a43af875e27544cd89be9a4f11dca4c4c8180361004041906c98a711cc035849a956f268c4cc80e3127127c625d84b50f9a17024e0cab713e2314c4e04ab7956e27441e089ac956f0f2455b4b319bae3b42400c11d1002507a514c16f2ae526764f889ef130627044ce820918a606d2474c30b11d126ce4aa830b12b925e640c8817070e2cc24bbc301061626ca4bacc81146d1fbe1088e8884631fbc40f82308b4b16a451485a512f116a62d489770b4625d22d4c5a70b522852650c4bb096a04042e04947928e1a32604c47708ea302264fc0692679320635289aa98a70cc41e78ab698930c4c14b493b897631221bcc9c50a8e24ea14cc71f06f20a643ab43bf8e3e0de41df875698931d04b2f4c398e7630121c1c3150705251e4a38684983f08f4b0f46f98d4a0c1c37c4c0b88ea1d04b3e47c18a72151c3e0465988ee11cc32c4c0986521cfc38d499b8782266a3f7c7ef13d21ff44f74bfb8a8a1dd483e85431eb52fe61ab836308c52fc623a8d8297831cf423a85930a4521ee364887a8ccf0d9c1ad96b084d70df412286672cca09aa5dfca230a7a28625dcc6a114212e2e1198b4a92cb25944b54b85897a12bc35991f30d710e8e25e84bb095e11dc23a84b5004a04ec1d183dd150a1c6a4edc9db13252e06481898f0cde28c2516ca2d041e1a844e84a2d8d42264a26ec67d09b9272e03787db08ee11cc3508a2d139606d432e8feb14112d7e33189aa872f1044877839692cb009c00d8021004a1a844b24b4b88ee2ee2590c47708ea0ca498e4af188220e6255bc99d078a2662553ced91cd22fe46ac4a858e9e1d4440c4a7b945a25342a08a16867b11dc013801b08ea08fca28833c9413302c503c65f0cc628b24f0d6411d61251e23b847316751966127867b0cb115163ba89470a8e1514512494792961ce44a84945940e251c4f08944940f281c4f0853f1411281e50a8545140d27ee08085c78b8e27ac50a85491435171e4a589510a7a251a080c4bb08ea12d4239852f0a6604042e349f380be127a4f5c5410a7e28924f0c53b0a6e252a4efc42925fd26e61269406872f1db420883b3072d25c64598971135922ce35286a3145d16962d28a1e90f71b1c51a43758d8a26e20d7c37510f622cc4f081af13be09ac7e9939493c30dd44f041af86ea0d2c12281af076627724f3c9ef13da244e1be9395048a3f6a43dc91310f64e5413582451461278620883b3035d276e4bf83c5130527263328a2a89bb11dc26e4973897e48d239cc5430e71111e34c844692df1a5cb6c496182f24e024a0c4751c59245615f9692914717d49c647e7815e314a3eec3c917150e263f68c1e83bf0e240ef47bb898642b22ddc50b0b751ed6213948c811700b4045477d805a24523a3d4b328691b9e16294fc8dc3563c3da45b3896647aa233c4c92bed119601793f087b706e453d43b18282418a1c8c13b1a590e0e18d8296842334dc4c6897f042225ea090c1951ba50386090893b12b203844e241218242257c0718932868b10841bf83db08c90c8e4b480df12a108ee1af87d6829311d43a2852282435b7c4e280df128901be11d813f029216cc233806f0dc2048428e8344824308c403781210476119c3f189d10646037c4a94323829201bc23389d104760e4437341218476052423383231382037c072893f07222792037c5b3064608c403787e70e8e1f72037c3b102921d3c23b84750efa0e0c1d8858b02924fac3998467047604fc191806f046212ec01287bb0eee04ec3fd8f83027e009425d813b150a048471a80a11ffd1fee9808d5d029634a23f3c3b108ce052411d813f097612bc2cb89c90722037c4a543838762052439984670e9e08ec09f8323097612bc23b847527d6162c0f294e3069e41543d18777024304fc01284bb026e2a141c18121137e037c49e45b388ce0c8c3f385b3138227c40a4823b027e01bc118847708ea1b8459084071f6e1cdc45147e7829208ec09f806f097612bc3998771180a1ee41a794e28b6708c43fc823b08ce05242d9839113a21b9e0728a108b672efc2d946e1897612bc23a83a10b3916ce11d846712a6037c4e84467a2ba0526118832302922d2a1fec13f097612bc23a862911e616720a4c323046205241fe83290e7e30145af43fd864616cc4e083fd0a3a27942a38539127e41f44f343fd846201bc191823b08ce0ff44f987e713d2162c4514467827e12ec644942d188e0504374838c87fb1dc43a890550e7a228a1d8c06f0f7e08ec09f84af00360ec403787bf047604fc25d802524bd0ec69a2862882430ec4090438392de03944b94345942603944e9414984760c8c11889ef12820ff42c58a0f08ce08c411d832313de25042c58a0f027e01bc25d80250dc204ec0a480e112a1052639f8329027e12bc23b8475070640441a287a32686) (q (ReplayFast.packedGroup 6 0x75e20b806f08ee11d40eb87af0416324c3ce959707c713fc1eecadb0ee9082e03787af08ee11d436986d104161164169879d2b2e0e343f396770176310c6138c33213a31da169c41700de31cc27f94b2841701bc23b847518c6317c3ce41d7940e191c1058207027701bc25d84af004a25c40eb82d306ee20841fa845b0276166c7218e011dfe051c4b2437786ee105a169c41705a601ba0ebc971082e01bc0eb82d387ba18720ebc97105a61a1c18c841700da12f401383e303ae0a721f1c41700de208420384ff010607c406742d3882e01bc1f7861c84170eac5038647082e12f4013897104163a24343831900da0b4c1c083e30506093414e42d380de1f6c169420b92e20eac50381af0c8e01bc3ed820b0d0e089c169c9cb146e06d44e8420b92e20b4c164841708e63ba47578d6d0416095c036913719e9082e16984bb004e006c012823d28ea0fbc1f1813b07fa26ca0d7c647053e06bc0f68a07041622cc19ec29f1e1e1a1c19e841700da01bc25e8027052e075c30ec82106ef13fc4ea433d882e01b467b8c8b053e01bc25e84af004e006c13b827b1d620a5c14d8429067a3b644bc93611ed202140b484631c8a208421c810b0aee24fa19ed2f70679082e0d78a07053e07b4323806f097a11dc013801b08ea0824343820b1912322c157c79d1db20abc7458377047d0abe14f84bd004e0a846248eb084170a7c25e8027055e1874105832b0535082e14f84bd004e3124105461d855e0a7c25e8027003608fc13b8c6306ef436460442af853e009c00d82a9054a0abc11f827b0e7e1bd41a142af80de11dc23a8c571cf2316c3ce420b80de11dc23a8c631cd61e741578ea284130a7c20b806f08ee009c23a8473190e320c787879d1dae0aa415982af1d5e35b4744938b017612720f6c4bd095e1ada0d7c29f097a12bc0d786b9035e199c12b829f00de006c23a879903da240ca7386350c3907b603787ad0f320a7c23a93e32b0e3fa461c83571926316c9c882090d8a274a0d7c66704ae0a7c105941f035e0ddc37a8737053e01bc25e802703da2a1237ac29f097a009ca6241af8dea0a7c33382571002082c31b87c11036191c037847708ea0c1c0d78c3914721b14649879d1db506be20b806f08ee11d44ba8a371db23ac422c8821103227bc2bb84ff137e3edc4a88e45021606ba37ac29f0cce0eac1bb83070dea2d044ba8eb1062a3c5436389ba8deb0a7c1d583770cce095c105941f0f8212f40138c3914721b1464990d916410dde14f866704ae20041058637283e081c3e0881b048a01bc3ed837d06ee21e443f88f712321d5c37e87230e3e193437a8c390df21b1450946f9a7422fc44fd46f5853e12f423b802708ea1b147a18a3a86ef0c1c133420b853e206c3338245082e01bc3ed84bd08ee009c69386431696375c38e83772736245c43e820b13820a5c18a86f505420aa474546f5aaa60abc758420b84160dde14f8975259e273a105c30704ae0a7c03787db08e622bc1be939b04d627444e28917122224643528905118e20a47758e8b1db23ac437c86f503761bec022820b08b207dc4ce8dc325820ddcb5193848f8311dc00d870929ce190a333c927116a199c14f841700de1f6c49786810f823004787811d09fe25d41038821063a1a9475789d1055206d2497c927116a199c20b806f0fb611dc4c989910d4a24bc76c89350c862d2c3a0897f130e478407180e50eda24dc4aa89810aee0f7c4104935916a264c352892f1db2322c14f8737283d24be45a89930d4a11dc23a83cf077a25fc4c087431f6e251c4ca48b5853e105c25e8027003625b4693873b0d02539c61c89950d8a324c45a49278cce0a7c20b806f097a12bc35c89270d02320c64396b0924f12f4257829f0d72561c0378c392d6238dc4ca488180de1eb46328c672d61199e14f881b0c93197425e84af12061ae49f1822d00de1eb4333865d082e192444096b106560d3c6a883ae9037197414f8417097a12ec2578801102b01b498247c18e8608b4b304737a5ee2c821f8c47508e60fc49628927126a252c0e1893e8def07a42cd46c9897612bc2cd85231bb91986ab683ae86eb21ec1ba89bc882f1cdc4fa87c10e6e27d440d806f0fb62054404880f13c6281450184170ed61984322898506161b244ff86c50cca1bdc92784f3125e258c9cb46c98ce23132330c06f101e280c4048a05097a12bc35989fd0d42270c33089b50d923c524e1ca0513fe251e3628f148f831f04500452380de11d439e85230f364152360c1910d811cde23a87370a411fbe3f789528e6f1d0439b894693433bac2948f0892c71a7c352964112c6268418d82c90466278c76d83c5138538de3628c92928f147479289471cce262c6438e369e4b01bc25784b527d9399e4a3851d00de12d434294a50ea638de03789fd0d42280c39e879b2b2e41524a3c51d00de12f48958a0113fa19a44a38f0e9c5b01b4341849e93931f34299835d20a919ae4e4865f0cd6263a6f7c30b035d0416216832b004e00840128255020a44826c1c4bb095e360a6ebc741097a12bc23b802700361ae4b2e8fa30d0208da6c1c59b0a39357e7f885c69ab307bc00d831b07ea020c18b906c87e311d423985bf0a5d052625d84af07e2166c0a44c538f9a3fa24afc3f52ad925365dc8a0a8fdf1a844a6457789fe) (ReplayFast.packedGroup 6 0x6bc940423380ca105c2398b8b0466275424d8659048a0e0c6b38241037226fc0fa81f10cce3aa40b189b2848308cc0328473082e2e2c24d83831ace09142e6806b13aa1964771829f1c7a3d5c41c883f117221ac9408dbb014e3aa40aa810d048224da1c1c4731dc602cc04e8ea91b764a04460884f15523be21bed0f7057e3a0a1b9c32900de101c41042338466105c239849b06e602cc04e8065048a17341be84d109ea232c45c92810dd636ca1bec4730dd63a9a1b9c29f08e60dcc6b2824520560de62e6803320150dce14f806509a20dcc23f88bd119e13d42e6824486e700042688473048a173480595cf0683029c14cc6eb1aa5091623a88f30ee908ce14f8065082e11cc7758ef709a2126c03581491ade06bc23d847f0a4e00045e185c6835f3d6445d4149816607b2082c98b1e1d0196323810500ca08cc1be8f0f02923bdc0d78b8b0d0e0c640f6d0711d6105260f68065082e01bc27f882102921dd20d7c1af03da26b44d5871f04660df408280650c8e105c77b89d51e1e105c03787db16961a04103897b1e2a0914b2586df15a908ce0f684bd095e1ae403284af097a07b4359823322ea019425784bd03da1acc119837316421da43a18341065201bc00d83ab07de0fecab983a307fa07b4082806f0fb625a44ae829912d50dce25784bd0d660d5c7dd41ed80ca0ca4323806f06e60d043d696b106ae321c9c8863506f207b21b9c06506521cfc6028105035e191c1be8f0f1e2a0dcc5c583798f2a1a1a1b9c6c5135d0596239812d893e105a032c06506820594082806f097a12ec2578475025a1acc35c80e3104207bc4af94250b29038e60584170aee038c1bc89ce81c707c4041806f0fb6038c5078a110e4a47b448888c706e655b44af817f07560fa44f2811f15e227621b9c06f0fb615bc90087970f1e0f143b4876b13ca3e8450940e3882e15dc037847508e61cc4071895306e64804297865686e707c420b8577010601bc3ed956d12be05fc1d583e9127e047c578893c825b05940d7841717820dcc2bb812d156d0dce0b28bc100ca01bc3d687a50f5606bc20b8373010626644d180e325ae24e21b9c4bb08ee11d40128187030a07bc0ec82311f6e04f2032c165027e0414323806f1912322c1be8f0f00ca1a1c1b980831ade0e0c1c9873b18724154118879b077f07bc4af4393810601bc23a8821063607bc1fa82db06ee18dc290438388e63bac20b85cd09fe4fdc77b43738c8e04141be8f0f00ca1a1c0d7841700de1f6c4d5941f1332349c74591ed066a375c4d689111346231c07181bb127215dc4d24065820a0df478784731dd6059409f81af082e01bc3ed82570d0201b467b802f008a019441790b92b5235bc04189ab134e266430a8721118a0dca1bec1af0cba281c481811d04562d7a1a0ca070cba105c3248903063209ae03690b682cb041420b806f095e11dc00d847508e607cc6448c8b1dd609ac083857700d61b2467b8f01005e0114031882f2172498c6b780850a3a15c43ce8ed902ca0c8e15f8e8a84d704140f98c8b1912191c070851d082e11d436484ff0a421d044ea41f388ea07cc070852104cf12f4257873d0e821aca0f9c06f082e15dc03581f30f321e9495892d3296641520f9c41700d615dc03784bd095e1ae43598821102e24ec5fd81f3084e0b4c06782d90681082e2398499082d075e19189ce82cb0cd40b28958820b075c20b8473020a1a04036849e820b075c3238417020a099c135838306fa59041ba84ff1926323c10543839872317c3698c8e86fb105cb2084ff046204041fb84230682171a135c26703ae1a7c08281af082e26ac3e08c39135e590436284ff19262694291873884cf075c34f8105035e105c1338315061e26ac3e08c3904622fc42bb8a2484cf075c34f81051a4e12f486f4105920606bc20b806f0fb6099c17b810509e613fc4108315063626ac4bd899706fa091447d410584ce01bc25e8027020a0e0c4104105882e11cc47784170aee099c17b890303ae1a7c323806f0fb615cc5c5830f063620645428393179a041413589911326276c4c183bf12f909ae323806f0fb6190c51b89d10e4a09aa321cdef13cd15ce0d789ab135a244c4bd426783ae1a7c23b82670c861d041699640862f03d420b42d3882e13fc3ba42679206075c0d78417040e0b4c4d589ad12f6507c9ca824506fa245c43e826711d2590427f89a502921ce2169d641082e01bc27f882105a6116c1fa92d1062d0b4e037841709fe205c410842708e60d041698a09062e357c1bbc4bb095e16544af4317882e13fc49d854485a7105c27f84bb004a02e40f181ef026e1fec49d8a1a83af191c50381d705a60c5c34383770da63c4218bc9710d3e105c037806d06321bd4abf82db0ae613fc05c831710411bd64b88417044e27544b8869f082e01bc25d802509fe205c41084271ab20c5c05c81e3026e1fec4b2437792e201bc75783772cf1199e0378ef10c0638f22b9c9d5082d11660588d66880f1cfc602823085a71a7c20b84590da61b4436286c705a6318cb208c5f080d0b4e5038647004e006c2b9830f06360c644db89bd05a61a1c4be87711812307c4d84573940e06bc32389af132e1d443b8831318121a1c2b9461d882e12f425d84af102911663238c8f082e275420b8c93080f13fc105c5230ee9)))) (q (q (ReplayFast.packedGroup 6 0x14cc40583550caa0fc43b28e430e6a19aa082c065020a11d41d089448277019420b84731c59009e01280650e9e105c03784bd095e009c00d84730cfa1d64359823d20aa27c409d8e8b1d023a1c29481af943a1a8450b413b80de01943a7875920aa27c420b867d08ea0594290813a82cb271c50b820f131104ee25784bd004a1acc239812d145a2682096ca210a6e282a08dc02500ca105c25e84af004e006c194835d069e1c243b286bd0cfa08f43598c57191228b407086d3142e14fcb3f967702361fba012c065082e01bc00d88051022203c39980e31942040435e812d0cee0094194835906b6323ca358c7d06ea315c2d28211012a0c3c17a402580ca105c09686770cba1ccc35e806f101e20140808ca11a6e20443a787db097611dc23a802508e6266c3ce85230ed21e6c4a2806b093613cc09d837524aa169409e8efd1bfe3b540a9841b265e07a4330413b80de0194402880f020232842398f031dda1a9c785412d80de0194407880502021ccc3a781050eca25141a78522820b105c25e84bb095e01ac98240e380ca1ccc69b874f082e01bc31d879911021ac460483ae81c3289c3508a2080cb105c25e84af08e60384082806501c613fc35986730931038e08280e3104201ba032c10501c601bc4108065082e15dc4a78a3101c604140378819179a150450c410581c603840328881020a27b40968329065627341d689dc825b0194082812d1446038403787a5097612d4b588c050eaa40d451a8a190b4631fa096c065020a28c4070806f0d3e105c27f8bf118de2834b5887550a722862082c0e100de1eac34f84170ea65ac41f18c6e81c7038403780e310261eac08287530259041603780e3100e03843d58813020a0c541ba83dd19265ac2082c06f01c6201c0328a3501c21eb43d58813020a04b61ee96b0820b12ec25a8755206a2fe463f81e30b51038e0708417097a12bc5fd80e30d721acc0968105027605941358b8082cb038c25784bd01c21acc0968105189904ee07184af097a0384359812d020a11dc239865501c201bc071812d097a12bc35c880d00ca11dc23a8a33139a04ec1e883b912ce27740f78fb704ce0dda09dc065146201bc3ed80e101c604b44e691ed1222231c519880d144612bc25e86b3020a1ae434f81bb1dae28341fa893a820b038434f8065082e01bc3ed847708ea197431986731f6e28c451989cd13ba1db41dc91e081c7038434f806f097a12bc082865d0d721acc40b812d01c607ca096c37f097a12bc35c83ef17090416105841700de13fc40b40e180ca105c03784bd08ee009c00d847501c2041432e812d0d0219644d48a2b0d46322464582af067904b608280e100ca105c013801b025a19cc4c789a902761a945198d27046e3f74070812d00ca041420b86731352263c09d86a51466009c00d8d27046e28c41b9857717e2253c2a38a0c8277105c33989a9060e12f401384731dd63ac478a84db03ee370c02592811182213c87e412d820a038423b84730d0e3d8c3f9410581c211dc239861d1002195403280e11352262c08282091165038620b847701c213fc096849700d604ec7d185448277038409680c1082e01ac05a849700da13fc23b801b112204146438c83048a1dd42e3929d20da148c92c813a825b11cc0968417035e1d4c0b280e109fe01bc33981d718be09143ba8523102e20842138d591b05075e20b80e100de13fc23a831b1042114c3ba41af882e038427f8065035e28c20b2c0e100ca0594518841709fe06be511847508e62efc2a492c5129d05960eb806501c206bc17b841709fe009c00d87530cb2059433981db048a1dd411e82d31992313c712852304810b4e20b80e109fe01bc00d80b9186641b4291823188b620820edc41701c201bc27f847708e6076c7b28231102e04041fb83490b8d076e23b847305a6533c0ed42d388ee11ccaa341db81c2105c27f82f7037219640ed895705a60c5c4ad89770392260a18bc3f708c50b4e20b84ff1b060b4a0edc41702ca19cc070806f096a196417b84ff0042020c062809b048a076c64088208483096c516898c83af019407081af03ae11cc119c6d31dd9075e03280e1035e0a7c0eb86d319f1075e20b84ff00ca011481c802d107220f445c9003090227ac03141af853e11cc7758cf703ae35bc0d793271e29075e2398eeb008a028c6e19281118220dc87b832281c3105c23980e1093506bea6d903881c306bc14f847301c204fc041823303ae35942688241117a233c27a87a90dd602f46a94241835e03840418473053e04fc11981d71aca019494083411a3d075e09f841700d611cc03f8839217222e446686d11dda019426881d68467105c035806508e63bac6b784d100fe20e485c88b9119a075e23d879109e9038620b806b035e08cc14f847303ae32246458eeb09a2038428e81490d920de46b741d78466105c035806f095e11d423980e103ae148428e873d0e8247f429787ef0a8229ec3508a1c835f019420b81af1c7a09046b3831700d60df40aa810d12650df620b84730932019414f8ef70482359c18b806b00da08cc0d78e3d1dc604fc03f883911724a046dd80a7021a105c4a7867319021fba120c06507060c5a0d7c4731dc60a7c0d78d67016202dc04f8cef1d5236ec0229281118220dc1be41af88e63b8c18b80a51b76) (ReplayFast.packedGroup 6 0x63e12080a12c36335465a804b184a30a426682d105ee134490691bd2d4623344658cbd031e21c44548f751ef20b740ac80370d32410c8b19147043a1ae4673862103f20e543c18335043222141ea4537883614dc0598d688a6f106c12084f30a4636f46788e8500623c0c299c4dd218d148e35f8f0289bb2d4c416441b882e106c6b884bb8dbe354a239c47328f23292239d61b1945106e1208473083512d60ac8519021a421c075907f0a9a52742a9833523c111ce01c85e909a248344669045096a137425d8ea32ae657840b7847289772334429815f2bc212ea28dc33501d5143e04e8db289bb134490688cb1eea23344548039013a1b7c23b44c1813a36da25ec4af1db512d623f8e6a8837090425a841b28f2336a25dc335021a03aa25ac24109a24834467900308363a94668441b8482134420d920c895f10e4a3e449f899a1a647c74485887257ba240c1890a2111fe36f8e8c88fb36dc23482a116ed11de6e291bd1ef2381416e9043058e464c76d821d027e10e4150839528c511d604e8dbc88e715ec6f2441b919e400c120841b1f0e114e36f8cf88837233c80190b319a9105e75586df1e05105603b91fe8483090471d42238bae402a00dc01b0445013e00d804e880f006cb6a43fd80365b121f8c01b21110fbe00d903c843f006c10f43e38036163a081c01b02050f7600d969881ef006c07b43d1803612121d7c01b2a5d0e8e00d91ba8743006ca2a43938036472a1c1c01b1e890e0600d877286fb006c8ec43778036406a19cc01b09810abe00d8f548053006c0144241842239141208cc903ee0ce415783771c8d0de62b3951920750dde0538da9059e1b5c721828106ee211c7bc82dd29aa1b6c7244377a1720ddc712939f24c638fa1bbd0b9006a01ec34c943f2cad0dd62ae855f260e508219ec2d525d10abe1578d388673090419c8cc91c8a0cf47234373a2a620e21a4c07f217223341a0c4d124fd0cf636b93931c850ce6157824103ee34e46648e251c660ce4053953f1b5242e4ad98e46865f56ec03e4329920e44d2157c1f701660aba193c6db0d721eac75a4325846a0bd2191c5631fd10c5e3859110861f10bc7f782f485a7589414d42af84823322049c01b007a240497f81ff2d2e0264049969900521dfc2879306852f236c42a80ea848b1a64b4d4241848238ec02282451b52391c135cb532c09099e46588cf1172400cb504245814207da120c1f71c76017c2798e470d7e031a11ec1671c6508463688e46841f581c6d4420b8936457a0fec03d099a0b4488a827703f908269db8f8683ef391c0f9c6df1c5d076e36b8e4283af482c9e841bb82ce43320d7c7992259065631a969682cb1afc71d4149864a0c9c411413b849e19d47d64135803654ea096c19509c205448d1411b8e82423a077c7db0c1503ae077800301d504161c0822d283904065a88f9b169d03d600d90ab2a061f52071c46f0aa2436a037c14300dd038600d84c309ce17cc260906b206a16ca037d1292b4d019641c923c804b0e7c0b581350539008614b8fab22e1006e012801b0e3a105c03280210d3e18ec23a8521003601bc517872d142101be00d872901c50086037806501c22024010802500361c7420b84bd095e11dc07a8f090d661ae433e84151e163c1c36c8eac81eb006c38e811a81c30084012801b0e3a01943a7841700de12bc23a847301c213fc637849920aa19f44b78f090bea146c78085171422038e3938a0a81c30084012801b0e3a019420b806f097a12bc40e8ca107163c244f487648043009407084bd095e1acc2398eeb0b42006c23a852f0a52008450e40e1882e006c38e8065095e137431d832f00ca01bc40880e2804f1b5c78740218e4e285a00dc065082e01bc25e84af08ea11cc012801b09fe202424c867d0cee1acc01385a10a5e00847758f150a5228643628a1e8043009c00d841708e613fc01085291dda1b44771402780de019400d841708e613fc24c875908ea0384013851b0bea3c2c3688ef2804f009c032801b082e11cc27f84990cfa00942bb80e10fde14ec4a640e1804e149c0378065003612f440484b5082e11cc27f84990cee12bc012867d0d66173425d8eeb1e123c5477b84db0b960dd443d84f5012a232c6078dc2804f01bc032801b097a105c23984ff093212bc012867d0d6603d42e680211dd63c2478a8ef709b617d42fe814909ea3c047228d6f119a232c0ae90b9117211f403d402180de019400d84bd101212d420b847309fe126433b87590cfa00943a784bb08ea00844b880270b6a14bc299903f0bfa0d7482a8781051a0dd404d8eed1c8e371477c8f0324124ea2013c065082e11cc00d84ff093219f401281ae803704ec0128065082e01bc25e84af020a19f43ac86b30202046c00d802702ca3c240d7802501c211d429b88f3177204b20b2c4af097a019420b8105004a19f435984bb08e605942948eeb01c214fc2e785db0fde3b9437b8e3a82cb01bc03281050eb21d3c20b867d0202046c00d90550ed219dc32e80250fb6287450a8a171432173c35086150f1e18944568924803704ec00d8473065231a4a358c7d18ae14a40b2411b820201943a7806f13e2415408d8c8e820301943a7806f08ea11cc29789c90201041609d8065082e01bc25e84bb095e11dc23a847309324c1405f81050202)) (q (ReplayFast.packedGroup 6 0xb1c8c98ead0032503c80641eb8dd60c5c0f5857703f23f44022847508f20904858883310d612d22bbc1f91fa2017c23a857683d70c5c23c8475048207e403c821903d61cc68ee8e0483d7017c27982f708f201e410c82650cba0a1c24e824103d605ec0a08acc83d7099417b805f0cba0a1c0f591dd1db507ae02f82f7087205145a18acd03d6298a364c2f7075610e42348b42862f1bc418b4577aafa0bdc36443178aee0c5c70186df122a387a394c637198515de18b8cbd08ea11e403c872904310c5e23a81f90e621ce439b85771fa255f418b47379b8607e47e8847505ee13cc16b80cd03fe4bfc34c890108521cdc888473988f201e437882188e6f1c0c192473188ea11e412082f700f2134404395a70316211c4248f7510ba22f446592b90a4e03540a086f123ce43d4091818f0a9e0e5436f84f50b9a0afc82892ff212e12e418785c31e9d11d637581f902ee132c823809f08ea02c467b8dc30e5b3a2c9758f148d4b1b7c68c447583f205dc122c4cb23260b1c00c869926e209120fcc72308f207e4120807903fa1c9467880b31d561a9423a4725a3ba3c0a0fcc0b10e4633c40fc80b70e461bac75541f98e463c0405b87231d5637f403b80d503f23a1448a86f11dfd07e6755802f10c23e1c0fc882d2d223dd416e8f79013e36f2391c7230e4a02cc23c8cbd263202dc120421d872a0872392c723016611e405b80a1048246f498c8cb48ccf01e423c86668e471c8c39296ce83f707ec47e864c8e5302746d28f8b1c091c8e26887231bc91c9e03c847903fa02c437d472589a21c8e2f188d10a3d1c863758dc28e3f1b7c7a546fd83fe0912194c04b06511bee03c847903fa027c104c6f909a232d46d982091b5d1be6b0386f788a6336a37ac2bf03fe414c169809906711b2627980cd062f0b5c049869903fe0c5a362c6f11cd6468466d46bd8de236ca353ceab0d4b3e2c78146a38dae3c52345c6d71a1919ae2b283388ccf02dc0fe461f8c3e411a330c4ef2ab918de330803d04ee3f4427990dd1fee18dc317822906860d4c32d849b0d1519860ca81ed8cc21bac0f6466189e6278225ac4b51db1196636f86f31e31195e17c8b9e896b17bc25741fd831e07f412084b50c85195602595f519f1190e3688f028a9b1b446e241fd831e15340fe8d6f1ada063c2a681fd272613cc06341fd8c8607f47888cf50166192636f8eae83fb07f478a8cf70dbe02cc75841fd89e64e4c0fe464384820114afa8eff00be13cc78081fd83fa033231dc03b03fe0c14937804f215112d610385190969106e20d8cbc8c4b0434559454d8c4a063c2a685528c4b09040c7854d1ad24c646b78d6d0c3b4e4c652454d8c4a187225ac5ef09a213d446690452912233c4618159021a47bc25a81b50a991896050853e8c3b55f430e8625032a15da312d61b048118767878c870125171e2668f008b530eec6a5418f8432154c10c818f048216a46b78d710dbe0eec6a98d6b0ab61b6c09a8d728b6b42fc1bb45a9843213cc6b886df1aa61afc68f45418ac215022d2c56106ed163e34c82c529e515060b984468a670ebc6b743cd8a8233da10cc18f04321b4412083cd1d1a51e41e98cf888fb11f495a43d380720eec95a8f0b119a232c2ad88531eea569c8fb8e05031205c409b80d1021a54d49af8eda879b0904746947919f202746e24219831e09041e682191e2a3a2c1e980b30a6633da1e9c6df1d6108660c783cd04820f4c10c858f01660454279849b0bde0eec0868cf3154217d4ab0458f89961b7c193c699058e0c9a10cc24100be045410c8533806214ca10cc05f09e6086424d85ef0776044455085f51d0d0f4e120858f07a602cc67c43d39d1a3acc67c85ef077600e478595b70ab63b6c1508439021a0cd40ab947d10ce219442988a91eea54d41e995a723ee03441ca93fd1c09163e26882410b1e3a34018811124424acc0c582dd05a238148a385a380324d6a2c7c05f010e130627980cc88fb4844ad343cd879a11f42608dc30aef027467b44c1a8f2090223ece8b079b132c34c82c70aee45b412084f3079a17bc163858f0166027460384c108d212146d9810d054211f40358a728b1f045465a849b075e04343078aa0879b0b1c34c84cb048213cc02f81150bde044435c93710f620d1c24d8a7515422a1c3078591075e29241e68db68aef132c8b6857384323a32242c4851d6a10f47514571899615162ad84ef0671086636d8e8e831f15140c782190aa71b446b84547856e0e7c8864545831e08646b743d5873e416c14d80952c1508661ea8219016614fe27996408a6f36bc0538e6a87ab0f5429f82411d16012c26895711c06410c29b453f8a7e08622a0cdc3014e3ac229fc09d1b850f5610c8f010dd602cc755421b801e086a10cc24107aa0864498853999ee1b4467c45379db2057c19a84b58bd214640868f3310b203aa10cc24107aa4c6425a821888f71d2c3a6847a896b13cc65a8cf90d7e11ce3758cda8837410c673421984820f5498c84f319b232e420d821919c5106e12085e909a213d446688cf11a6411442988c310da12d21eac24107aa3a643688e9a87ab51e467842198d7e34620c7c41b0a6e063c05380b31a3e573c12083bb27b246f4b518d6b119634a40c485671eea3de416e8511228e008ca94418f883614dc0c784730481) (q (ReplayFast.packedGroup 6 0x134495d41f98446004c23c8d531cd63acc01a86d11d6207e466d95631ba24ef490a82411d5a2e2403d94b1282e37940a88eaa83f3088c75980131aa613440fc8eab0bc649a20fcc0131aa639ac3688eb1006a134423c81f91d5a0ca412085ef201613d45c488cd0a8242e49a98de48653004c6a98e6b0da23ac401a80a5282e36cc5c4832e83f3004c6a98e6b0da23ac401a84d10bae12940fc84f51712232c2a092dd1bc9088e36f822308fe463485c88cd0546455c01a84d108f233e422f81f9251e1bac8058f0b1e323c542f7855b0482460c052816d1b8a0ca4702445f844611fc151803509a25a3c78143d38f3220621cbc3b3072d0ca6025921c862f52c498042cb8d3244aa111c01304131b7c6b841f989a2088a0cad289048105de95e8240825f555409e412b82ce542a009c12b025e004c01e8176802704bc050812b025e07e423c8195048201e40c780b30026082425a8cb48413158426580b3041221248fb8189026e091e00b91ce8413400c45e9333265633e20fcc12b02e2004a0cac0b7025d05de165935b002504be09781f90a1e07e4095801302e201e423c8177232a082404f8241032a063a104c12b002605dc2798479041105de0fc8eb1025605dc0fc812f08f211f418b824084330024a9a41f98256004c0b884cb208e004c03c84790432091c09584f308f2027c0fc421980f211e410c809f048f1bc40c742198e4204be095801302e204bcafd847909e604ac0098087025e082606681f982e2158416383dd203e56c4278412f8256004c0b884cb208e04ac09780b108f201e40c782410dae0f4c746417789965184009412f8256132c0098171208e14fc758872d0d4904ae10c80b3043208240fc812f02563c0404e8176843304bc23c8219048e02dc12087250d15091e104958903f204bc09584f3048e46540b480cd18f6024a123c209025e3c0210cc20903f204bc095807908f207f40b480b7232a1c7c76042098c8604be10480b3025d05de8ca803d00a307fc028412f8e4605dc104812b00f211e405881fd08f202c412084d1241a232c7ba8219007a07fc04e8dc3232a014648092ff085204bc014805105e90866268804b22b21a8a0bbc07908f205dc058820980f211e410480b7048207f412384d10bd213d446588b90431091e98c832884334ccc32a4209825601e423c8209043209040fe84c12b121a8c98c8c2b0125086610c820902561c8c04f8169232a370a10cc12b0e4608240b491950096134430f904705ba12b47c088491eea22f446592b909ea4f4429385cd24f23c22104c4790412090498c8472841304ac3918169013e411c821861f0966425c214962905ea3fdc22f8353291507ee06d813c825704ac0fd8dbd013a07ec104821919e23e147814219825601e423c81fd013e07ec6de42099d0a07ee09584d108f208240fd8219048e090490688cf2006468423a4247816e082210cc667041107ee104812b08f208641208daf014e07ea10cc09f1b5d082609587270412027435e420989a211e435e809f0482483446790030d8907ee98c8cd4825701e423c812b048207f40fd82090d4e02cc78191dd19e1082e01794fe84131b5c10480b30ca90826268920d11963dd446688a90dae021c32a8f1500723a3423b8eb283f701e423c812b02ef1b8c0fe412b816e05dc09581eb8da23aca0bbc6eb025704ac37886d71d9a004c0b4812b03d61bc40178177034256d481d41eb825607ac05886d719c907ae7c580b119f104ae09581eb1d56017c37c41eba0e21b7c095805f002605a4043919300325a4416e8f791092400c88182091d3504ae0f580b1025507ae04380b10dbe082468641779d563ab413393d082571bec66f401389a211e40f58013025607ec1208177014202cc6598045005e426a0fdc0b7013e368a095c12b005e012c268847903f6426c120412b8256004c0fc847902ee02cc66386d70e5104ae09586e3041605da095c01302ee04ac0508da4841701e423c80b7031d04ae095801308f207ec1208731041611e40fd82410256017c00981f9005e042c95982dd0c6e240470e420b88f207ec120812b002601e4398821883f702dc0bbc01303d63792095c12b0166004c65e412b83d6004c0958deb02ee37b436b89151bd105de0f5801308f201e410c86d71bd904ae05880b71975004e1058177025611f4103804500ee11bc06a90b1005e1b8c368882f105a004c45c93e9048e185c0fd447d837201e423c86e304310ca60508cb484170ca41058475814202cc65a4329841607ac2878cda841711f40bbc479048202dc29f812b841605dc09580a101660ca423a84b5a3ba371223ac0b3196a0ca6ad391d7109222f49998cf8841704ac0f5820b02ee143cad38849117a4ccc759420b825605dc0f5819599b64774759417783f204ac0ca80a102ee370c0bb81b908f201e40c780b3014213cc1058dc082ef06e423c8079031e02cc0bb91d70c6e345a0bbd5a7108e21740c584cb037211e403c818f247604fc0bb419583d63ac409581b908f201e40c781eb032a3aba0bbc0d52bd6048a095c479048207ac0bb80b71d460ca406a81eb1d6207e49af8019058602c40f58699282e3ab466d829b072a04aa0bbc479048205dc05b832983d60c5e04f8db282ef052c06a8329016e0eac0f58eb103f205dc0f584cb0d32) (ReplayFast.packedGroup 6 0x63c22b8063105a3dd47bc8f1105ba09dca66406389e6004c0fe837301e6096481c8149010e03c4268802d09ea032414f8045205e018c12b831f05ba3de442488bd2945096607995f306e505de76d8ad71c090526079808b06e640e415990d5031e05240bb8259015636da12cc177031e03cc1b9808b21aa40e40a4829f0682115c0558c45094905de0bb80f282930acc375804508f236cc75190e10bd9022e0798373005a063c268847904d6022c86a903901e2096414f84f5038e09040a48eb105ce3c3c9a5827708ae4dea173c37304d6022c12c86a282930c1c17e90cb108a3de2045c0f3005a0114039818f040e13442378839107a42e47ba88b90292400c7bc847b25ea40bc1808665011509661a0826b01e60dcc01684d108f2435481c813f053e03c427a81c70482119c17c82e7069a096431e434d8dae1bb478c42f9853e1bcc15394011db90b9e75a82438db63aca078c0f3207200b40228073031e081c268846f1196233c7ba88b90292400c7bc91f708f640bc03182f9048603c420e927106f60d3436b82e684d703cc1b9802d242a0dcc07990d508ee09ac1b980f308f2467412080ab02c236da135c47706e603cc86a826b1b86004c055966288ef0dcc07990d508ee549c1b980f320720a7c1a0818f00261bc49b082a71dae148e31a93ce88ef0dcc0799039053e435409f834109a211dc80188cf09ea17342918eb10992488a291c29f0dbe500478a44779d4a0dca135c37301e609ac86a437383fa14e41b9834103fa063c2648cf90dae4f1c67a4475853e0a9c155847519ed0dce0fe86f686830dcc1a083498c863c021a0c37308ee0d041a48f030dae096477f447786920dcc6de80ab06e636f4279852306910dce079834102c611da1a0c1fd19e203cc93383408693105c079816308ee0dcc0fe80f319b633c467382a706910dce29f837301e6063cb66863726123c0231bc16301e509ae0c7826b01e50dce1b98477ab7e03ca1b9c1fd031e336c67b82d50de21bcc67a86352d9633ea0fec4770a7e03cc1b9850f05ee07f402f8013079a18dc019910e8a1f0dcc32a8eb086e707f4324847901e60dcc0aa850e86e71b5c1b946558dbe07f21b9c18f272603cc6b0803306e601ea324c1fd031e4e4c36b86488c6f02f4b3141fd88ee07f230fc1631e0511de07984d108f211da30ec161260240b476c45eda602524c12042998bda4b320fecf15031e4e4c0fe426ba6124c020fec45f1e2103ce00984f301e606e414c8087018e09ac368861d03fa063c009861f273e35ba30fc18f0c3a09ac00986d71b321114992461d8c3e09aa14cc0131a3e004c2a98299031e004c6b78d6b0c6e374430e4637802635c427980f303721afc6a986f11ad9185e3db96d08a671324a0142998026347c29980f30026185c14c45338026347c0fe80130a65185e0dc84f30d7e35c2133c2d529e507f623c80f30372099c0fe40f3802635c4079801309e103ce13586170c6e187c0798259831e09dcaf495930c6a134448092ff05ba0f9c1148f790d0e212432388bd25e903ce07982588c6f004c30e818e8c2f004c0fcc6d71ad903ce23c8241002613440fc80450c2e18dc6e88d9501e6149c9dc92608c6f11e412080ab0c3f004c25d461783f2011400984d11ad24d1c93f45778d2e19aa25ac695040107e623c8241014a07e223fc699058a416a0fcc0131949063e0fc818f04cf004c36b8d7084b3004c68f41f9831e07e412c802d09a2099c93f425983f2063c12c86d70de211fc6e885771ced11fe23f8479031e07e4901917f0dae096474d8e9f260637441598241096a3a7223fc1f9031e1bc436b825908f239dc6d8956308fd15de12c818f0dae3a6c74e855b026a1bb47504573a6364c020fcc18f08f21b5c2b98155048207e405e8cf88ae7063c36b84d10de24b34759847919f217bc287c0bd0481117e3788eb284473ac42a08de4831f088c0c7826b802635c20c7c18f08be011413544f18da235ba0c7c1f908f2088c0c780130156347a260c55f0671117e1118013194a11e4111845f031d088e95e8222896b1b4498081a1205a39fa252c6e12601088e12c822324563a12111c1f904b2129423c824104463a2c25a8e870ab604d42b944b584b207e4a3f84a48447088c14f804b04b2316c0fc953308ae1b846f084d12439088e12c8c5918aa07e417b8bf30066088a252c479048202ac6d7447da80a489a12cc1f904b211f4915803508f251fc77e84a526064ef490a8241055a01ec76994b12d991296268847919e211de05e8194844711e41118477048111f612c803503f20bdc00984d108fa06e4ab185ef044613d415882ad119a0f3485c807b244e55946de94311da511f623e847908ff02ac120447da45636f2197c5d11e15096612c817788f205da12fc5b5279d096612f81f9065e0bdc23e8259053e0ab4a00829f09921a648b68edd0db63b6a23ec03508ee0a7c15680bd08e911de05e807d10722d4c67c4475a802339a239c33502c203aa12fc1f9065e012c17b84d108be14e412c829f05620ab46458ed908ae1b8490e8e0284b3012c01a807308de01f495f914b10722d4c12f82591eea22e40a48f7923ee4a0420e80f10e96220a22fc0bd03f10cbe0fc832f015602f465a93bd1ba20ab46df94171b6d0cbe0fc80ab1b8a0ca63688dc28447)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4079816d214a067417680bd1e26040464b826c8203128408041e380da08b416693cf036e03cc48080bd0626128408081e31de903ce7de80f2845b01b497f8777120208b47e28fd70626068a116c9010d3207fc1668c3b062641340db823884433bd436a8ef883c71bb4311406d8fba01b4264810282a7132425f855f0aba4c1c35941038d320b0435c40718efa40e2036c071020601b46429407120101b6081806d059a1ad431c931f2d0a0c7405e849d16a2078a081c10302a507d636a86ef1d7d07c637984cf0db63b2a0a9c2c102a507be4ef962882a701b4038815301921ad431c92ff120210a419241538d6a02f424e8153263e078c5a883131201078e77480131de9054e35a8639288e3f047df876106a2054c35a86390ec20d441a9827282a71f5c3b980bd093a1c843c881f103ca5a7c1bf406d80da040e26682d727fd01b6160822100e2040c7ce94130d6a18c431c80530e4e51ec05e81e303ea07bc642911f2642123c0368fe70e3e08b40a98ad30e7108b6396837b0dda1c8a110c0c902060c54480410382061d3c3a88389192d040e1608102820b12b4af6410380e2504c35a86310c72040c1108053045a3d847fe8105091e0a2c1e7422d8ebe3cb430387371d6a08b417d8b7906062da2116c05324b6521c48d42218192040e35a86390c62504c038822d04423ff40828103045e0e2489083b51be2181c39b422f9dba0ed42149146845b1ad418f8fb90c721d7c3cb407185aa504ca23822f00e20ddc1b38363070a09ca038c22f02ea0b5435a8639068a13249b881792a0e54f48be93bf093208b42258457019209e4038422d85aa1ad424c931f081a0e241168b511e523d3479f947f1b9d0d162878345062224021a2c50f05aa05d41178385068a0322287d3e102ea08bc1c280c90d3e1f5c3f783891dde143c77d47ef85aa05d41c280c90d6a18e41828760870b0b5435a931f02ea18e422b80bd093a4d743eb83851ffa1e5e1c48720870b1f5c22b838507122d44789438588ae1f5c3b08385081a07c439087918e622ffa117c17505aa504c11784870e4e014c250427385ea2402117c2d5288e504c1bb82d50d6a18e411782732d0a3cb4303879684e708bc16a86b50c721d7c79686070e6e1e42117c2d50d6a18e4318941308ae02f49ae87d7020653343af84a124b60e245a88738820708841398f6104da08bc08191aa883b1a6420e46fd85821bf2080c65d020103862ad80e0812749dc04947eb828624aa398c7f70e6114d63fc853482371d5408d42d3897e0b4a2e3c4cb0b8d0c4618889b8896b18c425a47e98c5a38aa3f3c4c92169071639781c488870bfc44244078e22110a18cd585080d087e18c821e83bb197c0ee47e38972571a13dd15d1f0609ec11c47e182ce4b92038cf7f00e1195e382870f0f7903e65fe8bd30fd203e217dc2fb0cae2d1a1b9cd2d06e5129613c930686ff2bf43f68b0e84f300ec13c8221094a09ba1a2d2ff00760d1482640718076300c038837f11d90f3e3038f2d079d1f7616092e88f83175c75647a9a6fe16523cdc4e122611e665c38a78824304846df8e41031637fa090c1211b5206346d2479788b61e5c3c8c7911d691e5e28e87972bc21bbc3798ef48f2f304c60a47919df61bc439c466d8ac619b23abc7f70ead1e3e1f092fe8eff3f047df904c86e71dfc40183728f033bc42e98ef28eff2c6c3ff8b028eeb495c0bf47218e423bea3b9c01728cd1db68498ed08ed328249b74759948e2c0458247578ffa200c5f5474d8e9a0c0c1808aca8e9b2b241858ae48e73366c7a4922b1e7d1cde39b8c190ffe2f8a39bc7f90fee1fc45f0473190061fac5f745358fbe1fdc5f243b38a6a2bb457b83b315dd0f261de83c917911ca65c88b8f0fea2de2219c43301e90f3e39483ce8e5b36343f08b2716451ca660d95a118321f8c5f047278eaa51021e7c3cf1db90f4e1e9912d10311c9639291cd179d1c9639283c507722f22392cbb307662eea391cd2f1c2a37cc0a88ede86f70dec76841539dba1c8c0a98d908e47059c0a78e1886f753441bd8d7e8e3f450409b415382a634d21dac71f16e21f745de83b517951c866b98f0d2b923c121c4d5d52cd60e243f88bec879f1c841e78bc507822f8a1e7c3cf07922eea390cb6f17220f145bc471f886a2ed45b846fb82d2033237cc7db0c0d1bde00590f68d8b20f480191008d7b377c9568dac8d4f06440ad84788d4b043c95f46a39ede452a0ebc1d722051a2e436905e8cd70cd428c810d2c9d199e24284690c1e2cd232ac0092345152e086854a8c9300d4321c2ad201518f62f3810d236d18de1a984628bdb00e4514459d9bca577c89e421d85ba087229fc4d11ce20a9c73d44cf8de2133a268c2ad09a114e61aa853089a30a8c75144a5a1ae0364014447b8ad653e223cc5e128ad11de31c871a883b07fc160940f0d690dee0a98d2a86e71ff4582434d89920d1c3a287b10b3904860c88120868300cc9a642f9a6aa4c02173c2a71da109ae7ba915884b300648c941fd8ad215ac7f441c7ab3a489c6e9418fa17656a20a4c15d251503ce7e0904c81e33b4424294831c61022e435949c80c70acc1558ea2802703cc1b9808b04b240e415986d11db611e4279801303fa0dcc079808b04b2052404380f10dc6134401690d509ea071c12080c90da2) (ReplayFast.packedGroup 6 0x12542e281af264102966b38623051602940769417297d03b6052828b062e1db2052c623051603b477d80a5282e13243d585f72812502c7688dfb00661bf4acd40ed9df60a2c076862306623bc405285fd0f5a591c22d8821103a52c427587cd0d3e31bc6fd92630b3a0b1441c81890d6a511c7b987350b8623d429583951fd21c8a198c0a50f5a17f422d881d0f9e1f3441096470f5a0d0419e833086834ddc198840500760b5419586b5094a4132198c6fd231a3a0a076c6231da202941a080ed1b7506be296852b0c9e06ba076cef9054e01fc41c883d1eea21547c4800100123bc4052851901da0cc419a8e830582240448d81ef0ee506be3288451035e1d1a1a0ced1054e1bf41a044479552111c42346fd90723dd477c86fd1dc5167693188391eea3dcc8858e1123e2369a145c0b105150b9e01a8e4c85170a2c6a9828b0412359c145c0a50b5e0a2c26482e71d6a180c3d594090b3a3ab2173c28b05ce16bc34f95890e721b7c2648f191926180c3d59219281205e439682a71db51ce622582e68c8701b4747428b8516190c756428b85ce0a2c17386df2a823c0a225c6df0de10b9e05285af1df63aa439c844b1b763be477982df0c0613243d594092c8e1a7c6378dfb243204fc0bc82e715591ce677c86d91de9112e2258ef28e5b371478589091c091bc63788f108e470b14a0c86b48e432224186471f884e562a37ecea9155236ea349d1fb00fd16beb2085231d6113868309340886f13842ea855125f610dc46b8691001910de0c8855125f6057c46b88df1eea226c006886d234e4cc404685af0d2607440249253083e10da27accdb09a636ccae284f48ddb581c6d946a78562550a321d5411d55188e2918ea88c3f12b425b8960891b1d4c246460d83d22b6213cc43904f1181e3698f188bbb05847674591a88a31aa29ac82b10724a5a13ec27d2d39148eb1f90711ded143eaa08f00899f1b4c723449d908e001c44c44279042109c40b447b8026359223cc6d31ae1112eaa08ef0888f0a9c7ac43edaa8a40e21efc10f021a333a1d8c10b07610f3e2578033225e219a1c2c265228a56a20ddc167261606ea118c6030f5e08c21bfc775030d0dee0ab92c8829315440a443458f06512a1a1c68516761a32192c02d25cd0c76b63930e863740b49804315a28a40a217dc291051a55a419c428b8dbe3c2a12fc6d31e15086e10d95348433086410a422d808a4fba110c535171a2f8a0a6d3011b1e0534699410182023bcc080822c83eb0b1c04bc1710ac2594480f80cd0f86025c1ee4101820207d418a410185f60a2c2f081f502021f6c77c87c7063a3b4411080b319de055c1a142218fb6040430781f505161f6c08085e105f63be43e3831d1da210f463995970992088419286bf1dc613b41348be50636097a192cd6702b636ec353832510ce33bc85c939f2a7e3a0a18ecef909be54ac6fd860f26a90bee14581f505f63b44778831502be0c740598cef06870c940508dba864b06449e691ad08f10c76778815f1ace542c46f884310da54fc3538e83223636ea17dc1f505f60c5675483138dba3be217dc2cf02021f6c306828b0bc207d477c8ef10f8e137c17d84cd2a7a0564a958b1f02de37ea17dcef909be1f1c1108ef10fb618342f08d6702ba4d743eb8b1f2ad63a0c01a82fb28660f7c1f6853518390bee6b385511b7606449fc9226851707d40808e3c83eb1bcc0fa4269ac561f443bd833883eb07d408086db04d109e6085929884d335c47238eb3016633e4017810b014253fc6e241f58db609a40fa81011c8e3acc053801319f23bb402b84ed04e7169470242698db61bb40fa81011c8e37147598f110322510c76d86a702b6219c88390b919f254fc9cf8e8c83eb1b6c08081f509a6391c7598f03014e48b467c41f582021bb47238dc51d663c0c788801303220574776910719f20a0423e8001005646c4083969c820307d436e8269020202ac75442698db607d2117c0131d4d07d677c86f3020202ac7594101845e1b740fa81011d5108be77c81f582021b6c0fa4175858a1a640ba951683eb1bcc7594101816e04046b381010db635c20f8d18f08e5040605e810083cb0aec12f41018fb60bdcb3f806d020213240fa8dbb03e23b4474182ad04423bcc77c87c718e633bc15d8699279e54f435c862d0c661e7c38d85d903c62e4c6fd859103ca036c38f41f583ea08b636d8f0a83eb04040f887db05ee59fc03680bd0bba1b6c79d8cf91d1a3b6c018864283e31f6c3db943f02f20b3c22b94492c5645741c4412ba1823e5c0954101817a04020bac16b02e9078e95688eb24f505d623d8446820307c47788d6719de1e047798dbb03c61544080803f1da204b416781750d3237ec948923725c907c63ed82f72cfe01b40f886db1e163b6c7818cf91ae23a343c58167006259d20f8cf3b0fb60bdcb3f806d0db63c2c7818dc519f235c47468031007e04b4702816b27f6187c5fa41e39de2359c3c08ef30f16154408087e082eb3bc40b18d6682d307c40fa822d1d7501b603684cd232a05d40b486fc81e709a43cc406d80da03cc0f1803b25fe0b0448084292c520bd4826914f06a61d0c1f38342845b1b7479e41e381e603220cec16b297503ce079822d059a148a080c02d19dd03ce166822d279e01b411681e30f6e132416681b71202)) (q (ReplayFast.packedGroup 6 0xa7c2d693b083cf354c631940b06321f045c4900a835700540f54195802a3acc00a822f041e3aac3688eb128163ab43e084f4826708142684027a766430200ac015004e004c6764027802a083c0138cf0811302ac099940b0355009e67c84f30ebe502c15d86990202580467d4015804e0284013820f002a02240098db88113079c00980891dd602dc120810b005e004c95991d705ba37e40b88738802b009c10780890b8e06541238dc51b860b4405b810f022a36a400a803d26b609c200ac0b71b520b4436b8dc1053215840b8935b203e00543e194f505de1edc9aa853328261434a4042ef9b5e36dc1a6837a853302dc6d482719b4a46d4a058dbe848f02dc01784d704e20444910818b03120a640b882470f850a66701940b024109c67228e4705a25634087933505ba502cb4885a3024106562e38dbd1e020b44ac682dd0d325a4400c8085016e04fc71f91d123ae3bf49ea8dfc82ef062c8d791d2811302242a64123aace048a044c0b72af20842036c1111541015e0a190d4804f083c279959700da022414c8177004e004c77684d501560652013c02709e602ac72384ed0942015c994952d1e2906ae276805929ae54b4a18935d04a2547c0d9413389da535ca19813306ed009e27684f309424ca4a96802682ef022400980ab02ee3bb4a98824082ef022414c80ab0356391c009859109da015c0f28f1480af00b42f794d704e23cec785900b00ae0acc0bb4271822217bc0c481a91f9638120d5c089053206ac009859109da07920d5c089053202ac0d5802d29ae06243688e451e1250e47018ad71db2056c84090d48357004c2c882ef29ae06b40d581a904e20ca415b94d50da21b6c78b432989aa1b447228d3120110a6678184d501564a2471f40899ad213cc6b880ab1a720f6c6b786bf0f323592036c4f3018e083c2788349065201b43368dc5005a0224a0b829881133714016808905330d0496140899b8a19b426b829880db0ca4107834909e201b436b8dc080db13ccacb8027011210bc16794170f6e05e422b846700da3a1c74786550bae078c6f0442f804e0224217854709e6429409a806c8a8f1b5c744442f804e135414c4089807e1354009802d0dae3ba4a058f070b3e175c465900b1eea0ab404492ad1dae0624b528e00804f1b44013432989e6565c107834909e20ca46468dc5085e3c5426480131dda151c2bdc7911e3110be26b8c910cba00b43aa842f1e160d042bd859e885f135c01685f70d4a0acc76d817908ae52c43ba86ec86530d24278842f0651151e279940b020110be26484f3085e151c08087910c85151e26a8546885f135427985470202580c2174547a82e0a662ad8013281604d42ee82991ddd10bea2185470f023c32194c329069213c401f802d0da218721a4cf0306921b5c77f434989e23c0c1a4865d18ea31e46de87cf1d0a1df486a8629085e590a3e7c03f005a043c86792bf266a20bc156818921723b4cb5294231bf913c62788d688f9b004c6b284f30da21e646b744f189e2004c6b284f30f33502c15d8699020258046b944f189e235c20f8d039021607c23cbc5f508ba1d1a30ec10f219e4cd441781892172187486a4755ad124b2c41e448d8eaa12323c8c7ab0d851e06aa290c08eeb20f480188391eea00fc99690128ddb4c0486a420f841e336c10786ed0eea027cb0c8e2e8eeb083c9158d528ddb083c376477388b61e74204461b8e0a3f1a2d6c61b1f361ada206cfe70a6215a409b43b79eea06441db800c88071d14206431382d6115c15b839f0b5a100c39f87b90d3a0c4a361c6992a190ede36192a287670edc35683b28dc71e9435a45ad82d6517220ac4151175134e26985d10b5915eea5e900a8a8f13cc0808edc83770acc0dd44378af6106e8e393c0852f056414b9488841f1b8c2a3820f016e028466485e909aa32d415c841b0aaa051c3688cf7099a1a6435c87830afa30dc46b441b857217a46128c29197a106c0af877319e6154447186db208a10dc2be8cf70f0613349ff4773802633b42b384eb07ba1d7e3688cf6841f1b8c05b86e301425864107473985a2547480e45478a8e33e2006c55100191cb628c8a9c8a8f1b8c05085468e471a649ea46fd86761c6a2a3d6071b8900962a384bf004911fe16e847e8dc715bc37181b91f4e48ac9e28ca48dc748ac6528d390156581c68f442faad610ba336cf150dc63c42217c2c92bd218d413b915a87ab0b1434c937285cb159c1ea4205ab0a0b1434c847f073e0a6c0118203040a0bd4a03836306a210bc28894ad09621ecca9086ba84df07fc97f803b074e013c172826f229d01468ca803b00a2060232ac2c528b9188e275837c8b3b0a9c1558ed8881f0cd40b080e68683175c7854313a4d6459a121cbf7182d079e0098ee4814b0c4c05281e704850cc633683fc86273aa40f3c0a50de60c4c0524139857a05e42b08139073e067492b86e10d36079c2d940ed8ac240b40c4839f011a0b7420740a5814a03b4453428ba25a1aca076c341014a0cc434f9589051608bc0768eb3094b1b5c757434185160cc4052869f2b120d0422580ed80a613ac39385fd01d911461c98efe880b277c9b54341814a1b7c19ec0131dd90cc61988eb1066207ac0524331814a41c437580a4800705448fa80030ca906be8039358814b02c40528ea881db) (q (ReplayFast.packedGroup 6 0x1c0f5939300fa011c36b8c8700263ba400384d703d61a7cac4801525fe2404176891b072a0b7413793631c0101f60f58007002a4e4c00a80b303f1011e00a800703d64e4c1f681da802302940fb40078482001c6b8800703d601f478181ed00223acc22580471e1606442ef8015007206e426b8299237a0a0203ec1ed000e021c0088eb30896025c023c1eb00263bb4649869f2b12079a008c011008e07b400384d7230e3a32023c00709e607ac78184c9008e04042bd404783d6001c13e4011802a02cc6b8800783e6011c0f6807d0dbe105c75686c1076e001c008885120e507ce0f981ed00fa021c0dc84f300f2032a0f9c6df00fa1b5c00981eb0d3e562463182fb1d5e079c6a9407d83e601f4023821703da00d40dc965700f620fc435847d2c2e3bf210bc1f300fa011c0f68e851d0e1b041a08007244d07ce03e8217006a07b402384d70db6088c782922710723dd47b989231c0e159c0f9866b1db9088e0f686d7008e01f410b8223002a0b6402984eb0e4e080a16cc03503da004c26b92071dc9088e01a84d7240e3bfa10bc6db0dae004c7448e811d1e316c101407d802a02cc0f681b9008e0b6427986db1ad235cc0fc847b092a01f43048d6b13f21b0203ec015016630d4101404783d61b7c36d833d1d6a1eac194831f09921b5c0f684d70d3e005402f8e6b1d5a318462e85ef006a0644a1c82232b3e3a8ca15807d109a056c3108839107e21dc8d18f7510d6002c02392a328b2110c10b433d83da17bc19481eb09921b6c26b879128863a3c3248edc86530ca418f86df03da021c04b8d528653005405987cc863f0ca4009831f03d50ca60f5940b0ab61b6c00981eb026a3bba18fd40b05f50a064698e0510da28a49898eda84fb502c19e425586a6501a04bc5ef03d6005401c95b7037213cc34c82c7012e580409081b10ccd080e00a828100a6080c0f582bb04fa09520f9c1eb03e61442120d63b03db0fb40fb808583da0fb400a824100a607ac7238c510dae1b6c7218e4905021a6415d82032c0209f471f82551c821544042929484ab0054140849500a607ac34f958909d61714245852d0a56193c22e836b0eba1a3462983d28407080c12a427d889e0bb418f41f3831211fc95141ed87da391c00a81ed01660fb40f941f983f235c20f6c3ed1a7107ae0f59071002a07ac0f68e4500be0f3495a81eb03da3914268919b1add0846275848b285212220f6c1eb06523ac20f5c6eb03da00542a680a703d503de01d827d017a09d415a80f683db13ccb2082112c7607b2108c3290421114e265846683db114c0f644f5802a13cc0528e2e88cf158423342558ca20bac12a44d189a207b2278cb0b00d6292a10dc10d0435134e28c955089a302cc00a449f9a8a350a233c1710b35114e00a80b30aa510be3c18796883b3bb40258dc4883736bc19a8db687db005427983a7817a02921a6c519021a106c28f434982ba10e483a9358868320fc4358839113605740c891db238a134a19dc18b29410cbe28c854a81db05cc0764329817a005217dc6df1d4d0bce4298f752bfd03de0ff904d01ee3502177c2512312447a0d6c1ad05e63fd216cc5e30bde34f200cc5611985005600c86eb0029019e017907b00cd0a6e37b821683af0bdc0644019802a004c00c86df1dd906be2b3833883430b0434c84c90b1e1aec3d8941080330064229801480bb13b417d401986760684ac48019035e005417b84f300ba465437d891480bb005402e82c70d32580432c405d802a017417b86df082e371474681d71e15017600a82f700ba13ac39381948033068416384f32b12511427696ab07ba006417790bf053500660d09589003206ba042c5d10bd2390200cc019002a13b41ee9445099a0b1c34c82f70de61b7c20b849f0d723c6478586330c5a1eb42e893d12282027c76d88d31c0a1a2c7234019899a0b1c34c84f30c464f5404f82d9222200640c08084841309940179004834300540d0844a835f112c00a41a1802a068419481af28861b7cb038f02835f06bc10486df1db63c2c15383ec835f0824a0582f70dbe105c0d78eda8343068419d80150412005416286f30dbe3c64b6586210c6a3a3412d82a30d45068600a90710342562400a832f0dbe3712197c699288a13b41bb90bf298644fa0d0c1a1002a0824016832f054e3b4cae48ed4865f3cec17b900b0dbe0cbc20b41a1ab12068419dd071002906860d084d51ae248ac78141a1802a0bdc27980cf09d60d242b381a10a3a40dc970834105824bfc31a94c912020e9c38d833b0dc647942e5852d215236f49158d1e86930d0431a841c8683005417b86df171235c4b2285e3082d0ca6279852285b3511416c84cd09d615dc24f83dd2d56158c7f4829ba23e51da02ec2c70d32007c02e829b232e4ec2193c6992bf10c8e97f890106ee10a48a642ef8d320b1c8bc4299a7a2483472f42479136091a138c7a707e1091e2a8949b239108be3c88cb0841f1a6419c41e789d606562668577093e0c8c1ee4015802a336c0ca8015041e3aac0f58eb11d66132c19341ab83fe4bdc15e86fd26a1065600a8eb3094a0054631820f1d5608bc0ca84ed03563ac40f381ff05824bfc1bb831905a60e948a641e7802a083c75581ab1d621324117819509da3acc26a8d53005a13cca0581e70f82128480595952652) (ReplayFast.packedGroup 6 0x9ec34a90af0d0e124412e422f84da068c12a822f09ca510c191422f845e00bc205426d808e068a12ed44f2a6e196a0d1cd1f04aa068c652803f0c8a3dd48788d528347068c12a86d1007e19147ba93cd1ad5068e333866d04aa199c368803f0be6156c27284e30c8a3dd48188f81031230b416e90410b8614b429585f30ab640d426182b520a20fc48f2842d0f4e09b48df87a904ba068a368c2551949199e33383bb9aca0eec6b5466784aa4aa432294b91ac9191641690b1194916a69bb86452099095612a8d1e87a32cfc1858b9a84ab09541e893ad092e59a4a2d43d184aa125c2d483d08b6317fc6fa45a9acd235943338d6a87a303046a942558182095468e86d91a45095601d8255275a4c8c12883d109bb124cb34425581821b446b241d1802a07b40dc81d1018a347c2d4825509ba502c36d86ea8b53095426e84e51842308c0f284c30f2232b436a8cb089bb329402385a90062102e08894ff233e13746bb422f994e4aa42618cad1e7222fc4738047195606442d8822e84ab347c12a86e309ca102c24894a50dda0444378803129fe124427294a51b261b3c6cb46f19a9a1b3c6a746ed995e1b3c65846eb8222082c6a546e384aa16a465286db822200c436bd4ff1ad516a62d48d4884ab0954205866d892259a2205cd6f0d9a35b212ad2a90be6139c2ad8d4704aa24846b24255905a53c465241d1802a07b42058d1f0dae125c12a966903a212e627293ad2646121cae886e283a31b5c12a86db092e59a40e894a50dba19b20e8d669096e12e436e866d2cd2130c2ff87ab2256166c09f8d6b032258bc2ed884b10d6074421a830b104219145a646db892e317c61886db09ca4c8c371c64f0dbf1a641bb90bf227d1b6eb348d570776355212ac6d71aa6095424b84e5294a1b4c36e8d9e84ab354c16f86d7092e06e436d84e70be652943698d9f087e17c45e98ba104aa596a36dc6d31af2199c6c946d79ada1b646a946d19aa63e2c6b644258be65b8a205c0c10029102681692a115450e9615b840884df246c97f83a504dd10261cf8173205a2a8c9ab840b0812109417580d729211b069758cf083db01440f643ef8be61eec1f796e28d3f096c13541ed9a7207b434f8da88d471eecb71873d1f4a01f234fc0b1016a1a2e7179349199107b669c80bb016101460f680b900a213d204bd349010901460289349012d07b60f6801480fb01f42e1466d9b2e199c6be41ed83da347c65280c30cd74d246a94667a9562aa2003c0070ed903c600380f08cb3001c5984655800e52fa324c007253d190e0038f408c47001c768461d800e361a2f7c0071b0917a60038e548bc7001c65445df800e34ea2ebc0071a5517460038d888b8f001c64e45c5800e341a2d6c0071e3d168e0038f368b3f001c7294591800e3af22c7c0071afd15ee0038f2e8ac7001c6c04553800e393a2a6c0071a05152e0038cee8a8f001c6364537800e31c2299c0071ded147e0038ef28a1b001c77a44f5800e36ea279c00718e5135e0038ef889ab001c68444d1800e3cc225dc0071d7112960038e308917001c7064489800e395a23fc0071bf511f60038da688f7001c7074467800e378a22fc0071c1511760038e1288b3001c65f444f800e3822225c0071bcd105e0038eba87db001c68243e5800e3cd21e6c0071ca10ede0038f3e869b001c7904349800e33f21a0c0071d210cf60038d748653001c78d431f800e3c8a17dc0071a150bb60038cca85b3001c66e4299800e3a0a140c0071cdd09f60038e9684e7001c66b426b800e389a120c0071d2508de0038e948447001c6e64217800e36aa101c0071b9507e60038dc883ef001c65b41f3800e34820f7c0071b6907b605f800708b107ae02293ba83cf00fc867826b105902de0038ef08163001c71e4097816e02160038ea880fb38e42e04051800e02c467740478ab6139c1bb4015800e359a009c0071df50046771800783d6001c02381ed002a00440098f03014e3acc2f78033252a04341a6854f0692570c70284811db5004e00881eb000e004c77680511e1607b4276885f04e501460f583af0021011e003807c80230214003c6df00a200440f38015012e029c755804709aa001c0f59393230e14da0f3c01103ce025c02880130b22011c0f5869f2b12005434c939303de00d4a1c81f309da1b6c1bb8561217e44ac70341f3802a025c05382fa83df001c00a86df0a6d079e04b81eb075e005404b80a70dbe3ab2008c4f3002a025c0538010812f079c04b8051000e55046de41e78026011c0038c451b7e36e436d8dc70dbe080c6d9409783d6132400386db1b8e1b7c3c88db280a30054028809d00a2005405384ba80a31b7c0284047808e3c4400a8097014e011c22f4097808e02160038dc480fb001c00a8dc5013a35c2028c007002a36cc0598d1e808f1b7c25280150166029c02384d5000e4a2468f4047810a13d2003c00709e6005402882f7014a011c723405180a2001eb1d800680a300540238e47017a3aca003c1eb002a001c9c98051008e1bc2028c047002a01440598eb280a335c4023c015000e07ac9c980472c76001c0f580970dae35b416b81eb000e465403e80470372005401d808725fe240402881ff03b70f940f78236812f01f400a800703d61b5c6b682d7180e0054003803b010e45dc0f5407d802a)))) (q (q (ReplayFast.packedGroup 6 0xb744178189120242e42e18eb10a5606740bc80e085f302142a5850d016e17dc2ad802d007e13cc271810f03d60874867802700220b74417818909d642e42e190df0a561a6c97785b285733c3c7c58eea856f0adc15c934919490ae617b82b8856f354c0618014841302fc1d3419d80c640e20bac02d0f2504ce1c087b882573f7c3e8877b0b29049e92b839f062612fc34d819d0ee5006600c80c70192049c71f95411c81032606380c9003204ac09381331c4a05d410482f9199108260998175092e4abc71786dd1c9105d617b838d18a204b2099c3cd1c4a38fc0608e4505623324b44883d10aa332408a851d0a32043c2398a77056e38ca096c4c509ce542434c837d12823fa2095c0c9018e00640938e25025604b431b8e431c7e1314664917302ce0544a848e330dce374a096c6f31c8504ae06480c7018218da093cd39018f032400c81270b5604cc28d820909720b7c27180bf018e0a8c8c6891d107209846798c2b184e3dd4a888aa9197a33b40ba96d319ce18140958cfa818f138c66a8e8718b6315c01f802d123a04b4063959f02ea378225cc0bf0c9108266a380bf0ae504ce104813286e31b6477f41338972354c7578e6b1d563ab42e7860d06e23a9c9d685270f36550c0998de486e3173c271852906e24cca306cead1cd61a9c75845ab824e032400c85fb0c1a191405f85ab05be138c324866d0546463448e883904c23dd4b698aa919d919b666a931721e119263608e848c8b03240938019017e354c66d8e6b1d56578408792632c9e20f419a88551d46523ca588de48c1b032428d8209817e16ac10482a305be138c36c891d19e908261048cd48b57351c2b9d2eb1949146e09380c9003202fc25ccd531d56122e8a18cda86e3154445d88bf2172239caf285ab1d461f143e38eb50c0a1eb4a1b4209805a082210ec10f1619049e06180c8811f3dd47b9808f043a049a064c0c901610b862a694b108b1034e087807b2c9e20e441e8f75200621547fd806101d20b84171837101a63df21cdc6ff0735032624580a50191122e00c8015016e450c211c0bd0a95105e003953f0c450fb6003851b0c450be69758e2e84c3336c117c6d319ed009e0169220803307b413084c3004e006408784230dc61d5475880470d323ab47b895cb1bca58d4753401983da0984013822f003233240198cd50986180466d86d319ee0be467684e529bd0be61518aa9108e42e4860808105f2339a130c027045e0a642a5810f0dc60212013c22f04c2030c0f68cc9007e38940138e3328861d547224261845e07b4058829904c213242a5810f0576510c8b1862322ea0ab40b083350c1a29ba130c54b0eaa14ca117c1ed003208bc0128497017e38941e696691c5e12e471d8aa9108e42e48608260879b38bc07dc6d31c89031e73586d31d15009605280b0803307b43228025018e3a2400c810f0dc6105c26180fb0d32011c76295cb1ee23adcb1a8de881f7043c371803f01f63b2200ccccd07da338430082df05461b4c68b801919d2505c9aa8d0f26022ab466140198da6345c16f83ed0986430441c8f750d32011c7bc8d0f19fe304400c87c88413574c80240c78c8a00940f680330192031c1e6803f021e07ac10490cf266a20bc41690b91eea122c8608ea3018a1804a0b93552bbd122e73684e5008e0ddc73985610d790f3632280250db2336a063c4e3018e00fc08790cf161a20bc16e90b9006640e403d829f1cd204fc2b940c78d9a1b6467140258de2191433681ed004a031c0618e42818f138c1e683ed021e031c31194170a820f947b8848a818f430441c883d1eea2154818840f03121baa012c6f10c8a19b40f68025018e00fc7ca882f217243040618261a88638ca063c0c31991009637886450cda07b4063803509c6152c01f82611f2a043c5b5882f161a062485c82dd2182188ca0b8649004a11fa378c6450cda07b437886f7018633343aa8e608def1bc406186f38d9a3912378c50d0ddb1b34299440f806a103a375c0d101aa434c245466d8532030c7124645845e0ae431bce430db238ba1bdc6d31e1d0ae605f80a4845f02f406080b0841b0acc04040cd83da068c322820d019a02ec0dc8115045e0ae408886e30c6d0ae606680bb037204541179043037204540b882b906f5083e273820e86f70dec6734637a08605c415c866c845f08bc211d3491cd508be086817119a20b7c8218cd10372334c21c8157148e290ca0384230c6d083632280cd0176083411786eb0372045466d82df02f6043465e86db8372062c0a08a3d061e290a117c22f19a9083606680bb041a1b6c375c11108161b8e018803f04b6458236dcce7021a336c368c277197908360868e6b1cf209dc6f040cd864606e40669043021a06e408a820d05310ae626583470e7e1d14a2f420d8c4605c415c837b02ae4c548ba8a41147e0834528466d9d460dee086837a8c8b02d405980390c8a199e9af86230a6602148c9817108fe043413b46458166590213bc4390316051413b440ba3ae3792136c26d037203341f8c4cb247605c4191c47f23ae152a136c0b504da143213bd09f23e109b605986d90109097657d933284ab0644b1791ad266d08be8eb8de083a3159c10741a39ad207b400a81d11a3e09540d181b90189068e0d184c303720b3411782770c6a57a488a954f2a96) (ReplayFast.packedGroup 6 0x3754086818b2c060c7c2f895c083db00fc12e96030daa117209ac03f09c60d040d093330ac222fc460813510d6213c34c80ed04fa188c2f883ca83cf536c91341a1807e0d0412e8466832f1bb4060816f8d9a33da01fc0b302de00fc03c8087032e00620bbd151266500fe059816f005a00fc0138e451076433c0878e3f105e1a9499a90b90566062403d831b1c6505be01380b101823322059c17702de068401e80bb01660c9c088805f004e021c08a94f704da12840f3851d0e59079e043826d016d06860bb80bb02de05dc26682d101660c9c27181e703420a620f3c087019a02da0bbc16f0166138c0bb81e71a8d07462b4856b260e48c20bbc0b3064e05bc00a803102ee30d4088812d0dad05de01880870346138c08885e702ee34a400a84c51ada53fc7c28d6b0e4635920d0c6c30f06179c088803f0a32056446c8581086a235c46d8f7520063e04a77821482df068405d85330166074408881a100be009c271811503da15bc2f3851d02ee11fc28c81591496020c0b78a770c461e3414b83c111b107b605981d10342017c04380b707e203320e8c027016106866b780b303a2021c0d185e70222009c00a856f00be0454aed8fa70a3a2aac8e886cf034107460138d3882ef051c0bb41a19ae617e46b54125949213fc527408f9ee6049404741198c46061c19a8a4b26722bca063c4e703a102ce05980c10176329203ac4e300ea1a44367921b19f617e46794063818233c2013c1a10372021c1bd8079018e04642b7806309c6444c013802d1ff6211c85c807b00f2021cb2182050c51009e013837b2a820462013c1a102ea009c05f8cf283c7445c87c41d799ea1b5467d41a180c606e4043837b00f2031c08c84e312020b740618423262e3fea0bac0a50a9502ce00a80b30a9504660eb82090372021c0f68079018e018c27181e30186444c08c8175043a33c20bac1b9010e01e406380630c6a444c30086172da605d40d09165108e212485c88bd276a177476782a72b510686676844719cd05d666d95cb1d4d04660438063037207b403c80c7004e08240eb80c32226138c10081750c0204620baccf102ea3bfa08cc4c50d320b0493a92ff120207fc8cc8429080a0bd425a836506ce0d4c08c81a10c721d9478e87c9260a2a7a100c21d19b5078e0eb8209004e33cc06193491d59075e10481b9010e07b403c854b00c6031c0cbd11309c6087205ec699058245ba031c0bd0172018a09cc8550741018e0cb80bd004e018c6b78cf71e120b2475881d721e2212445e93b51dd61394248850f01a71804261850080c706e404380c7032e138c18b865d05920dec031826103c6081c069406386f60b2418b81b9010e031c0cb80bd004e138c031826106fa08c4100813903c70b7c155891c827306e404380c718c63ad409c85d903c63792118c6d31d550806302845b2966130c853861f12c208c45be94a5097e19dc33e82011e390df63698eac80c70dec16483170cba06e404380c7040e065c271806304c240e448e82df18c231743be437b83720c9e04381ec862f1a440cb8027062e0b24193826103ae122a193c4e300ea35ac6528d531ada1544878849d0f250c5e0dc8087032e07b4164832706f6579c0bc80bd0986065c22d87af21ca25842ae83170a420a7c201437b832e06e404381ed0592018c18b432799e2075c75543178d4a0982164c0c30179065e05f80bc82d71b3c75a4127a08611fa05ec087037206bc05e86d30a6502f6b3f81b9010e031c013851f010a005427980bd0a96065c311845705923dc423f816b0dc2049a0cbc1b9010e0054016803f0a66151c29b80270a3e031c27182b30a6a40e448e847f107220f47ba90030d9e4e9c15a8013032e1184aa0810f02c202dc030816d0c7e2b7215bc519291e471c2c04027810e06e401381af80f207b2064c6350d3244ca038c69906fa06bc19340278372021c15b802700e20324104831706f618d424d802d200a095c90f8450893730ac228c4c509ce1a6416092752c6e250413d437b804e08249a4822e862f06e404382b7004e0b7c03880c90412138c18b837b08a243c40168793123a211c15390b91dae5674a588e0088a313142738c2b184e1a64160837d12824c1cb64437b862e0adc013807109ce0dec016879308a10dee038831709ce08241c98cf0862f0adc0138209045e075e016879306f5009eb3f807109ce06e404380c9040e0adc10480270cba075c0618cdb07263aac069c02d007e3174630856f09c657840b180d283af08240dc808701920adc038967f004e197410380c318c2317466d8eb1005a1df418b819c80e30824038808703ad01c6b3f81b9010e0adc0648209004e13cc2a5808500e2126c05b802d0cba151c29b820702c616da24dc2cd0c6a57a426485f722be1e7c3d5917b0d6e25cc295849a80e306e404382b704120324299854b005a19742a38537040e01c43be8317862e01ea038c54b0cba151c29b82070c460acc03843ef89ce0fba102d30904090e860179212825b55ec096432f8bce0cba0f2d57b03c904e6ac78138871b0e8431d43278582509a189c5a102010be6266832681c71364071427b8fd25b220f5c1b90d91038613d9388804f009c07080c3091503868a1854a804f0be40618cdb1d5e3aac2ad803f09ce17ec271810f03d6087486780271d4e)) (q (ReplayFast.packedGroup 6 0x3dc08cc6d31e0103de02780d10da635ba068c03324c620e441e8f7510aa57f47c4404f807200340018cdb1d62354c019815500f620e441f88b910d6585c75684e7009e3aac06880ed1d5e4ccc26e8ea681db125ca5240d1800605aa027c00302aa00cc758807b107e21acb0b8ead11ba20f442a810d0bce013c83984d3039e159c06890671d4500e600680030a9603b407b80390232199c05b411981ee03b4299810d00060214006854b0bce46dc23f85ed0c4612bc43382f310c903de0018027010e032a076c0030da60212059c51902b20434ae68097800204349b4408faa2a0bd41b0946c80df02d466d404f9d62379434890e6801b017c00180270d164d24047800d010e000c75580cd009e01bc26394610815023e088804f00be000c013856f0bce0454af0851d00c7018c555406f801a000c335404f8006025a006c003004e138c884800d1c5d00fe21f8048801b0b7c592891c800700fc32e8003009e0034037960303ad01be027800d02de00fe0378003009e0034059803f19ea023c2ad85f32cd240640768838811f33cc03ac1552032064441f886b266d01be006804f0a95018e27f8a9c800702cc01f800d0006013c2a5806300de33dc26282cd1856309c27192ff12021a641ca82dd02ee4d8c6768cbd03a21f22037c00d0006013c2a5806319ea4f2467b4063804e02cc01f800d009e152c678815d022a1474073810d0a32250c03a404f8166442401f40498222179cb184003816600fc8848002801b017c00180c1009200349c98532801b02cc01f800d0bce057434890e705ee59dc01d82b503fe4c94310847f009e4bf458a8623060a49bc17584f306d50126024850d01660bdcb3b803f09c614cc279911325fe05dc1ca801126c609bc23f40498d9a143201ac15b1f9a0832006c00d272614cc05b80f700221a4401f80b30092188c0ad86cf006a004a024c4f3264a18bc01d8275056a41343a181ff05ee59dc97b8305073a1c6c86b8033234a0e8c06d847e806b13cc992803b04ea0ad482687430c4207fc01a87af074a00cc8d2847e806b13cc17b96770076188c159807f0d2601bc420819108fe23fc28f804f0d5208d4217400d816e143499282b5007616a413a81ff05ee59dc059803f09c61b3429986992c06451c17782dd02ee00345a8810128161262006d2ff072a0c7c2e3826f26c61172001c08f0092000c059803f001a0304678815d19ea335401a9227107e237467b84c50d861e0c9e58cf3185604b2006c08f009202cc01f80270d2203040318cd5247a1b3c41c8cfb001a33cc2fc80e681db139c248892119d9039e2f3851d022a0434b0e40638092018c047c049016600fc01384e30532023c01a815500f620e47ba8f73016e248c23f811901cd023e0248299016600fc91e883f11ba21ac41e885510721a4401a8155016e439c006847f011e147a073c0350af6489c41f886b107a21542f3815d00f2043428c9073252a073c1f680d10a9e419a047c5670bce04342699073039e019631180d120cd0126024808f01ce0194261849109ca14042e6848703ca5294b348269018202cc01f8027022a03b40cb81a1247a346c1ef87c702aa43049b68a54834300fc0c880b3107e21ac0aa9336832f34443678d1481db00fc05984e301da344468d966d198903b691e883f10d603b4980961681db3304086833a80cb02cc01f80650986011cb0182bb2a7a510c0608cfb185633cc67385f10f8e079415684f917250196059803f0182019401380ed247a20e47ba8ced29d633ca076cd0107be34440258155236501966768cf729720192073c0030092030467a408f8092030466a4049800602cc01f8299006a012429984c90d320aec35b94430c42188c0ad82ad0102210441e887710aa086a024c54b0a1a00fc05984e3011e00440298495016600fc91e88391eea14dc27985472b2e138c086804908fe039c3119357074a03b406d960e81cf48f441e885510723dd427995970d9e103c00980090422469c28f404982aa138c41c8f75266220fc435883d10aa3dcc01a818b01aa483c87a808d039a5034a9a80e700921564171836f1049023e91e88391eea4cc441f886b107a215445c884110ee0ac401a85370a8e012c8d28f7908fe10243118655066a043407380eb001e4754109844328f9000e0478003032e02cc01f86990342131406087c90d86153c3c18cd519e200d40ae85e725c9068604780b3032e00fc01384e3053202dc01a922710723dd47b9892308fe046614c8035016e489c41f886b0bce057403c851d021a146494681cf0232153c240408f832e000c32e96032816023cb0181358a3e0c4c0094003832e000c09a80b3034200d4262865d007e1a6415d95090d861e0c39d864100420b740bb8ee502ba179c972854f0aa218ac83541a1898a197434c82bb2a121b0c39d802105ba05dc7404135832e000cb01865d011f03040eb4003832e023c00180b3006608741008010811f065c264865d026a07b4a7a931f011e0b3c3db9524811f197424c80b30c460ab415d8b830021000e059803f09c6068401a81e7089e0ca40a3818b0aaa56740018839053e023a0f3c0b3007e097499981e708bd080605993331176230485c884f04023de416e86992aad087605983410482104c99942018c46195473e41ed816600fc01381ed089e) (q (ReplayFast.packedGroup 6 0x7b406380270166000c0f6869900ea03b4066858b01a103b601380b3000607b42c180d19e32079c2f88ac0819b009c262859709f2009c262833880eb1a6403a8027098a000c35980cd0e823e949d681e700dd033601380b3000607b4262955f04d23c640f38ac50fbe2b0a063cd2d0a3a062c55e40b3898a1eac2ff859b242e166c121859880a700e402984cd004e031c059810d00060342059c053010702d401340758006032c78593a519f1014e01c8053004e131406380031e0602cc785406f8006021c0868f0b083a46ca029c0530006009c27284e700ea0eea029c56106ee00e60018f1500a601bc01c8003019a3c0a029c053010500e6037805301da00e40a3800302de242c702416f800633e20a3c00319d6475c6fb403981da009c01c84c700a601bc2b08171028e10941f7810d022a020c21c814d02ae291a0a6c5f309ce201c0d085c0828f03b401c8053004e01bc17b8087021a04540a3843902ae05c452384691412428c2ff840d08a6293c526938f0a7a294a0a3c00301da04340298ceb04163b52076c027016a00e2041c0031db500e603782f7010e03140298003010600e41128187011b04340a6403980063c54001805300de009c01c8d71011a17c42738f1901da1b94788408d800605542ce807f107e21ac25e40398006051c029806f0196167408680388107014c03782f70006021c04787690106061c11281da8107009c0359669004e01bc17b80530ed2041c0018087063a020c04681478bb63c2a046c05300de167401cc155007201fc0c8883f1daa21ac2574083800636746b18d9508720644046405b80b6051c0ae8d3280b7548c6c74053800601bc02d805302de04340ef81d305ee021c28e818b029a020c53b821115060c3c1008a5e84230bf403741df804e016c029816f016a04520e9c1590282385a0b7c00300de021c0868096829b14740c58a4a812f0bdc0a6817f018a14740c584f080a7410c029805b00de000c043809702de043428e818b14960fd453b82fd15060c441838a64812f016c029806f021a0eac17b8003010e14740c58a93087e0c0c541839f15121dbc55884312c520c2c5324053800601bc013805b012e045404382f7011e077c28e80692142000c0c581d3087e014c106cbad05fe2d620efc1df26de035c1bc41db8a3a062c5748aff05fe01a45674097a086000c02d816f021a000c0c581db012e46ca0edc0031e15074e5a283011739062e28c8f0282df05540ac8d8e80b7009c02d817b098605bc273855b03a505be0c5802700b605ec05a8115000604347e8806f05ee021c0d881ed147a083452d816f14fa295c0ed86e906021b6c710416f80061ebc2ff859902de144c70d84a71a25083621f81c914c217fc0edc1411c45062e821805a811b36542ed8b350bfe1ba46d0405b80063c54001808d03ce043402d843500de032c80b883f10d607340c5820e811b016c013806f05ee074404680bd83a205cc2b084c303b502362e480872d5240b202dc05b041a01bc065901910723dd4107818b017a0c0c046420f8006381203ac0751e15083602d8003021a079c0659019107e21ac0e68201831638120f6c18b0322386a0f3c155028234ca02dc027098601bc001856102e6016c21f81d11b4201d47a881db89ce075e2f986a283a3130c2d8405b82e6158401384c300de0bdc043810d03a20554062805b09ce074e2f9807d884a1ebc0d0807c80b7009c00180871b2a176c0c881d310ca3dd48fb8d7b09ca016a0e8c17305ee291c062806b15f903360af85e7021a146406641a38306349457e41a189861eecb088424832f21ac97840cd8872209a02dc493275a016c7f391e3081901be03780cc82ef06440b785ff090a11a452d416f8bb60644530406f80de02ec01340e799f2475c70240d19e16082c67c406f80de032a066c0031d65032e0018d70817b128c486406f80de009c00180c11d6501be001910919f1014e2fc8f1880733f3403f40278006135a00ccf9726c9003601e919505ae4bfc48081ff03b602f2001c00d003202d40014019804e00e4058400d807200340138cc8800700e404380190006009c0ff80530d320b0497f89012bae0bd4066803b25be02f403780ca819b021c0138003018901be1f38af880a7009c01c80030799013e16295850d324c8c2498053275a12347c9850b04f609449d895d726d5012e26280c6807300340438039009601e4068804f021a01bc2b780cd232a3f4405a81710da2339a037c027001a00e4025804f00de02d467880e70bf203de36e8cfa81a3013c0258039001a02d4117406f809600e400680b519e202cc679404f800600e4025800d00dd012e01c804f01ee011c043800d0072013c06881a3009603dc086815504aa05bc0bb86d91e0d05dea2193931daa3a1c13b90c11bfe20e42b08f7506ee2aa4315416f808e33ca07bc04b01a2013c01c800d004e3e9c67882551dfa0dc424b92af0dba3c12025c0d10072013c0018eab0096011c756404b810e03440d1800302aa0434755804f0072176c3f591b31bca012c2b08f931d4d034601c804f098a179c07b810d016603448db8d6b018e34a20b5c6dd1ae503de2f38039009e13140018d532a824a54756854f041d013e01c800d0006021c02780f70ade068c130815504aa1b4c7849669092e124c15c40f7809e) (ReplayFast.packedGroup 6 0x11da069c20d002a084426b80d3042a0a6210bc4d7042b148c9c9820f8db21432069c00301a6188c19a80ed01a6188c1088201014e02940588439054e19540198081108222ac1ec8783107e21ac2cc85cd095d034e1088201014e029402f820f016213cc23f838d02aa0a64173883f10d6034c0d8902d28ca062499b851e841f080405385af0006080410a820f0a3d085606a80330402029c05291390161034e0018201014e15bc06942118402029c042420f875e03b2106c09d0401082eb1c91e68403000c27a41ed8ade075a084d229107e21ac0844031806220f20f3c54b0a3e216c23f41df8362077c00184c303ce140425b84a9017e59a436986dd03d207cc0fc81ed274616543d58dc683f3000c6d441f3800636fa0f6c4c3095207bc29481ec83df000c6dc41ed8bb618940478069175e0c045ae41e98006370a0f3c6dd000617fc6e341df8152076e0018db283af000c07641c7838e074e0018dbc838f000c05480ec8363000c6788dbd015202da0c5c18b067105960b28b3c833745d4aa682f883231c54382863110dd062e4b985c102ef15943bc833882e313141ea416fa32a1334163869925aa0596aa691750d75057e156814f2b51051e5958b4d03862d0a098c4c30b29044e05284d481db021c27a4065810e07e40f981ef0a32058c01980ed042e179c0869263252a10dc41e883f0a9e11f442a886b20e6073c257806481db07e40f981630a3202940fb810f0225021e05b80ed014203b4055808702ca04c40a3815f005a48a441e9003218e0d341ed85ac82cb177c2f783db0c3904c6076808702ca179c0ae816f021a04c20b2c0ed014e02ac08a8073010e17a4176859f02c6043c348816529ae06a430485530b9e154493984df129212aa0b2c0a705da374cb37816482df029c2e283db09a9059605382ed005a071a043c015010e02ac0b7815d021a1464a18816482df021c05580a705da1464087943102c605960538115030e14745254131a50648a2043c0ab0262051c0af80870c3a1afc19e415f814e057a043c02d245220f49128086826302ac05381310bbe178c08685d70bce146401784368263029c09882ed08b2146408680330bce10da0afc4d50d7e0d220a3c1650bd104c601688a12866535c1ca8189038e20e441f8f7310d643b46e981098bce3dea076c0d3016d039e15392f881a70214069852301da02c407381090253027400a41098a3214742f38115021a2aac30883d5099a0052076c0b101ce56b42aa8699058a03b4172847e81db154428f40e7810a148c04280b101ce0274311843902be061c28c810d0a3a292c3b48afe81cf02c4311815f021a033c08a84390bce03b408686230872057c2f381d510d2400c07384f30125039e073854a81db0b1c93b862309da51141ee80ed0ace18245278a9514f23e4409884690f4a2a341de8ab881db0b1c0c0825905a5039e14c801104b6011410a40d3816e039c07680d3014a04242e282d90da61352084c10902520a042c882b10a32058caa1892d097620f442a948f07424f942254129805a04a432182372052096c087851902c6470a094c1290da65504a5885a2825359cc369847a81db03b40734113ac12498a076c0d301da05d4084d493005a59c423f40ed810a034c1d580a5037200cc0768273054614640b1892d2a8620e441e883f1ee6215446e82e10aaa0354094910b0afe03a420c84490212218c0cd40ed806659c4236847e81a716bc069809f002a02dc31181750a3a02141608167054e043c28c8a7703d22b7a069c0d301cf027c00a403184b600c480188730535034e14c80790c46105c41e8855016e05d4087851908e5014e24f8aa68073096c002402788d21efc583400381a603b48a180d3004e000c07680e702263c0c7468eb304b600e477690cb105a22e4a5c93b51e1500e606981130006009c01c8f030c023a3402984e52da616947888e0527a620b47ba8047255a3c2a089c0e701da014c0018f0322263acc01380390c02034c01680530006034476d82a702c20e140408f1110725b4c7ba8f791dd9039e073802681db009c01c8003017235c2069c00301a633e2068c6010f6e0b546178179292e5304923837481973e5c2bc40538072000c02980b909ad014e06580d30006014c0688cf880a7032c001802701a63c5467c802d00a63bb40738eb325e620e445c94b91e4e3c2a029c0cb01a6000c013805319f1039e061803881a7009c05f803881a3450c781405389ca00e406980c30922000c7598f1500a63c42066c20d17bd031e08987ed01671f945ec409786422352046d5cb0021021eb39844e81071c1ca654075814a1532037c73b1f8500e600180391c8d014e016902904ca1b12027c561067100e6029806f0072083c001818b0c7a129c686403980a601bc1918039008e01d4027817b00a601bc1918003021a045404381b1017605dc6898e1b1daa242c763406f8106013e001804f00a6039a027c03900a601d40bf8027008e00e4029807502fa009c043813f00de0304027407580a6000c03a8027016a045404b81d30119025e01c807500a6091203ac0390006009c03a80b32142014c01c802700ea02cc6968003012e045404640978072014c01380750166000c043810d012e030476191b71bd902ce27384c50ab602cc0eb407580a600e400180870362))))) (q (q (q (ReplayFast.packedGroup 6 0x122203ac4e9097e1f8c0bb85ca80970634105400199f2152c06c80eb01e2038c0d880cd19b6152c06c807902ce0a9c0698cf70db233d40568cc926ca20fc435804b19e601d4ad58783000232f2025c54b01a633dc06c80cd19b61b7467d80ad199203c415380e303624d9441f88dd0db233d42f385f9009602ec1a28cbc81e3033466d822f0a96339c0668cdb02e203da071c54b01b2038c075c0a31949038e071854b01b213a41bb8561197a02b466480cd19b611d406c83af20ca33ca071ccf701a703343698cda819b152c05780d88003329466480cd0362057467980bb019a06c4652811f199201cc26f8c29184a03642e6800f0c1605c46738439054e4d940a48075107220fc28b85150f0a21ac0ea93130a7606240c98001048e33b423884911fea0e6c4eb828d133d0336664800f01b213a42d240bb9992003cb6980d919da13a40518ca5017606c40668cf30bb614a447285a51979033605d81b1075e036205dccc9001e03640518ca5098a13a4b698ced09b630ac613800119e615dc34c84c512822d52000c5e7001e03642748c2b184e131429488e5197a0004347833903fa1aca000c55100e611bc44b80e31072000491340b1898a2cbc053c0050189028627484fd04d101d69b28f972795000e2e7800309d201d40f940038ade000c03a85cf01a501d62b784e703ad003603a800d0a99027605380a1001e0272050c699011e0eac00284cd0de90276002809f011e0eac0cd800501420b1c34c809d014e13342528dd305da09ac0a580b102de0cd4150818102ca430cb0080f116d902c634f84a4814f075c00280a1000a027c0fa4093886203d2047c093011e0792049c1d7011f028c002c0ed00a202ec002406995222f4c0e08b32801b029c100400580d2036400681db058e01442638699017207e4b6486b90c421e0c0028171040a1edc0c8821b03a617940a082b6800b084412d81f704460a840ca800480a301e4028800a811306bc007807f81761b4c0ed406d83123db40904069816a0802030c4c30b2e0fe4098403d898a07a4036808903e6018408384c7041a130c0e984c503d213f40fc815d0bce00f404980c100d2076c155807f107e21ac0ea84350a3a023c066409383f2179c0ae84b1095a03649148109009220fc0c4843511ba170c8f7858101fa52bc0c84089898e130c0e98087aa820832030c4c503d20184036c0c300cb01940ed406180c203040ed84c503d2019636980ec80c3130c0e981f90bce13ec27e806d01b100f626180258a32074a007c1b90017075c0058299004a005415f80b1004a005400582991fa2188c10084cb0142021421c803d001e144cacb88a526b6027409f858d0b0e11fc0f3854b021600bc9e184ef0ae22154835869d03fe21a489381cd0236062480a40258162009403c84d700160a640438201010a0f6c88d8532804b080405380850016085c14c400b8402009405380b10142002c007851309ae0f6c29982412862079a012c00b001e144c0588201004a0054161904300c20194299869903ce15c40eb4065810a002c0128015058601842a5825b208611fc10380b1054a075c0bd814102162b1c99d8a4080c3301c0eb40258b5e002c03c944300c9002e100800b010a029c2a58623001e144c0588025002a00de15681f0804b08040a7800b8162003c289810d0c46002c2a5833502ae00dc0758857107e080415080810251002e19a8157006e0a8412d810b032a03ac1098857001620cc030400f81620094008854b002a00bc08580890c4605e4042812701260a6412d8335032a084c005800f00c241e4a9a4195821621d443b8857106a0862049c011002a021427982010126148a093c08509e6080415482a10a66024c14c40898022005404481950109022605880890a3e004400a8127004a152c0858011002a479c0c68141076207b47b9843f016e2194009817b0f5e4a140e741ed8baa479c0c684e0832b028410040898402004400a8089029d05e610080a102a3004400a414f81420212044c011002a0bdc10084ef09e6565c26b96410db214cc0ca850c8023135c00880850da6022428f8201046e14ca044c0110b5e053c23f81d7011202c40b68178829f155c0eb84d7002202141078011011202c40a78085004a152c01684f302a2188cacd8839107a3dcc42a80d521c60e5497f8299021e103a0bcc011010a022405884d72c4e1b74009415182f21edcaaf8318829f05440a780b703cb510c3114089802208c4042401180f213cc10084d7046a02c435f83db002214cc27681ed016e07940444241840208de0f683af016d08d60558200846301e40dc8025010f0bdc06740038006021a032c00300c9088e001841a843b000c174421b8006369210ac00308f908460018dae841b000c68f42038006088a0fbc0031b6d06460018dc681db000c6e240d9800632d2069c003040502960018dc08077000c0fb4025800603b410680150402029c01285ae80530a9c01d402581a604fc10880250052188c1538201075e0f3c2ed851e804b080405380248077176c1e7402981a60844106803b03ae04fc10080a7014a565c279803301b220e497982e70a6600a414c40d982e611fc10080a7014a02c47b991e70a3e0ebc2d7403b841a0052014c2c52d561a64026803b03fe0dfc18292f700524d440c8826701b2) (ReplayFast.packedGroup 6 0x47940908fae80fb0014055807c815f1d5c39b407d80fa002a054c00506aa0d840d28054810300b404092290479029e2f885d91cb102963c587871db1028e0518a6b0cc629b2051c6650cde2aea045c167005a224a043d379117501961d78004806700cc035805381460012019c03b006638fc002805301520004016807b107a1464087891e806701e401d803300ca05fc0448087000102260548004810f05742f3803b00be044408a812480cb001401980a9000248a441e88c300ca01b4293832e806700cc029c03b2cad00ce02980331d5501fe184830b106256a2019c005007601e401980a90002044403f81870ace06a478186d30a223c0203fc005007602a408a806500da014caac8a4901fe124403f8eaa80670014054803b1bb201e40bf810d00fa00cc0008115149213fc5278eab0a3a292c2a18a5300fe12443418ee5147e431c183818e80ff3bfc000838504ca0c2417e8a3f148e4cfc521407d815e001203ac111032d01b6002856701c606a427792050b9601d42fc91e5211901ae00280530a3a02a401d8d711aa635a403585f902d5019600280a90076130c263851d09fa01946b4806b822a036469c4065800a014c26184c709fa078490284fb0a3a131425980a9007604542b392db0352019402c8ff52b2a14b4819825306da01b482c95b909ee0efc200806b00fa021c28c807e810f297c55581c3152501feaf081191e0501f628e807d0a3238fa03ecaab155e2a4c54487f7072d019627e806480db0014029851d007604542b381a9073e08940c38137003a1984146806b1482292c2ce95e080d7043c0004065800a00ec26184c70ace06a490280ff025e5562029c005015e00ec005404b889a1152023c00509de156c2f9903509861ebc3d1852b0315010e00285f30986514c597403d9cd2014a01ac0050be6130c277855b00f900960008129022200d2002c025008e00f400281c6807b010c0368001040200f427f806b0bce0434032403d80da000410080b5041a0304025802509ce00f40ed9263021a17e441f808b032101b6012805f008d0196002851d2c39012e100815d01f9010e0b18025800a074c002802501da07cc2e7855101124a3410640298282012a002c029000a080406181f88053001403f820103e607e4300806503d200a4b6981ef017e572c0004029840200140fc80bf00ca07a4100800503f21804000814b041a010c0ed8029029e0a9c06881f6805300a4ad44043a60205849aa81f68053029402181da800b01b40f48005041a01fc014800102aa07cc10090f3009607bc9d7821a805307a40f9820101820014106815503b600a402581f70a82086a036c07f03e60804086806d0182076c043820d02aa00cc9798029009620fc0fb821b10d607449788190810f0424100406d80fe021c0528201000201b4084820c80db00bc0f981b904020554879804b00f607bc10d883f09ca12442b0886b294a4cdc8278191031210f40fb8173026e01b4a63407f808e017c100856f01da01fc24b80c103bd01fe052816300fe03b40238201014e124c0f780c50182076a062c10d0066055410085f30ab6139c0628081107220f441f88b910aa21ac8c08f390a4e00242e180e903124712062c20109ce0aac1c981e8814f59a4100407f8402083405a804680a31c543828520808f01440e9820100fe011c0f4407f80fe021e36680ec80ff080401d805101da000404380a5014e01fc10681f903a659a4248919d03dd029e05281d30be6139c2ad9035025a07a2043c0ed010e07a403f80c4810f00ec053405181da021c3668050810f021c0f9803b03f215bc0eb80a5010e05940f98001029608340c885f9029212448e081ee82cb014436780ec807b00f42804163807607e2020c0410881031601d80c4829f076c151821080a30144043c14b010d000e2e68003247d01460f481f300a200020a5c0ed0113022400281e8827306a40fd4121827a007481940198f160a9c2f5815d003215f207bc4912b2a193c96384c5015a1f24285853101e219c40b88a0907a503c64b7828a81c713a419c40d98ade179c08695db155502e601d8d3880a30014106803b23d207e201dc0f7007602fc000403b81e2038c01d805101ee17ec002820d021e498c89d883d03de400cb6990bd0149014602880f103b604e409080f10172083401d816301e202e410682ab01ee02941c280d8827303c405c820d027207a205cc0b901ed04e632e80f701e20aac05f814b027200020a5c0f70bf603c40a4c03d2c25042603f80ec81b302fc06c40fd816a0832028c0c301ed00ee078803b041a0144078803b0172083201dc03b01c703c407b80c303b500ee01d8001017e03da01dc0e3007603f408480f70986228c2ce84e701e2529409cc0a5092208b40f740e3807603f408480f70986228c13283150b3a3b640b08384807703f42ad810901e248048c194170a2604fc0b68139074e00ec10a8623005a566c06a80e2827303f4084855b23061eac26492010bfa139c0ec85c315c650aa094c02d0001049e2ad84e7206a1eec28285b2821303dc07e8127021203c43678190824f011c090c0f103d1042607880ec81fb03c40e940f781e20802028c051040503c605684ef03ae02ac1c985ae81d7537481440e3827220f2069c38717620ed2066c7330f7102ee17d800f074e)) (q (ReplayFast.packedGroup 6 0x81c0f78a80817310ac20090251eb9018e3b884fb034a018c0c940a986060022031c5bf2471015605788210381010e33c804280a30f4418083031685010e127838f025100f627f8e5a804706e40b78119004604440b781190a3a576c08a80628047179c2ed8d8a803700ec0bb801b0ace043406581d9023e00ec0698043017a04f4091934f098604540878017003a008c08581910fa607ec03681f5007a1e9c834403d80ca1f6c26181fb269e042c2f991bf0f5201447d2811b051e1c74893803d14e229645378a7f08320ee494d83988087034c019801b01a6159c08680cb03b200ec076934f098617cc08a842d23ca07ec036806505220a4c0c98055013602a47f880430eba05ac079401b807605bc019817901a617cc261801b007603b408a817d021e5b8c0d08381017206341d48a8b151d034e01d805e803700ec0bc805f024e033c01d801b033a02e62ad85f3025a07341e3401b819e156c2f9818d0316034c26181fb02f205341ca88f10352164c39e81cd038e024404a9069021e142405c8157068e006c82841cd898607ec2ad85f3025a1de43d5897282af35740ab8759075a29120e3c1d5187a1b4c61f41a9807606760be815c824f033c2ad80ed098641ac0fd803b186605f4093418b807604540bcc03b02ed053601d814d02ef04640b7414d8076017c01d80cf02fa130c01d81410bea156c0a696e282df003c2ef40cf8066075a05ec10d02dd01ae05e806a80bf017c067411580be0452094c05f0251049602f81248243017c090400184120002026c04d000105d63728008824f17cc093416f807656e20b6c385001102c602b908481130224058407181da01c20b5d361001105a685e800882cb015c83740a986ba02a20b1c80511c102ae0558fde82bb130c212414f810a11120a5c0d9294904e606c923e825b03b42e041238ace04e208cc0890001042e0768176801b00ec00640fd82ea002a074c7db02d1035e0a5950481a703b481a40cb81da40da05bc19b19350216029809c80af0994004404180b203a4247403790320e240e040258d3252d2004c0850112014c0bc8001015a05bc004919d02590026042805302f202b40b780890002009400490e0804b021405b815d00ae15847c98085016e057402b80ad02de00dc0b585db01120454000810b0082071c0ab805302f2130c06c804f03160674012883d107e062442a886b0326119482783ad03e217fc1498a8c80af00dc02b816a808300dc0b5804100af053c06a808500a602b4044817902de00040169138808302dc0ae80410f5e070401b816b010a02b40b785e100a602240bc8001005a055403d810b107e21ac5ba81ce808300dc04280b702ba130c02b80cb27ce529c07e80408197015c01b816b029e155c0c4808500a602b40bc890d02dd015e01b816b010a02dc0ae80890002014c056802f02f205bc02b960d029d015e26194d927ce529c06b8041a23a13fc0d2403780b2021405b815d0986036401d85f303f602240b780010082064c9a7818d03ce014c0c881770fa614b40bc802d02aa00dc0e387af03a246fc0a7851323224f0a01bc0b702ba021426180d9269e05dc2ad87d302f205b40ea8271010a02dc0ae84c301b24d3c0bb855b0be6063401d816f03f605b40ea91bf0f52144c0288037023604640f48293051e052c0698238808300ec0b78085011200040b18165031204340a780571ee6032c0bc8143022200b403d883f10d6073c2f881cd107a215406a940d20ba1044091836f00824382065c0530109015e04280890002015c029817880af20e4086814f0076015c0b740b7810a014c0bc80ad02de02240009229107e23742b780b702d606a488c40b7810a15bc0194015898a1a640714011810a147c0088014802700ec28f40118a66004405b80132052144c06540a186ba5762002c0a1000901f603e964081ef001403e80f6816301f405840e381c6001209cc139000907f603e902683f7151400241f9aab20012013c07d004d044e03e811283ef01f47f1419d80fa06720bac07d02e906b60d6800483eb1984002405d80ba00120d5c1ab000905a603e816883e701f429f41f180fa12120f7c07d193d07b603e8e3483c3078400241e99f9200120f3c4070009079603e85bc83bf01f42e441dbad56001202ac0550009076696d800483ab01f462f41d380fa4cea0e3c07d1d45070603e8eb483632cbc00241afa40a00120d4c07d2bc1069eaca8004834b4b1c002419f993200120cdd4450009065e0d38004832b514c00241939fea00120c8d0330009063e9a88004831b48cc00240cf80fa033a04dc09b0009062e03e8eb0810b01f4042417980fa354a0b7c07d1c5d05b603e8c6282d701f4756416580fa31720b1c07d18c1057603e8eaa829f01f46f2414b85e200120a4c07d08c5050603e8468826f01f4235412f80fa0b6a096c07d1d4d04a603e8288824b01f4141404d809a0012090c07d050d046603e8e6a815b02b4002409f813e0012086c1a9000904260cf800481fb069400240918122001204ac095000903b6277800481d313b400240998132001206cc4e90009016602c800481a3398c3698e60807b01f401e40c594ce29b429e8a68818701f41a9835f08d501d6ad48075107d030603e8d5a817f01f47178b251a7102d63ec8779098102ae00285670352) (q (ReplayFast.packedGroup 6 0x1652050d42b28361c7c39a876501330d441c59124801b158c00683e5054e0342044c0890c45008601087ab014102460328552811302ec2e881e501a5008605187ab01b202b4044814100420244043803d032a493471c809a8123028c3d580ad011200ac06c874f271219dc0654021814602b4044802b0f621eac26480df097e008435880910e9e58cc33b88f88123008435887ab01be156c78685890b0a15842ae81c10992028c08c80ad02820224029802b0f62021c0ca89f303363c748c58653090604ac048812102520abc1aa80dc812302446ed805716ad008606f855b097e1eac26480a3015a050404487b10d6e039404380990041039633e963281bf132407186ad01b20ff49e740a38f56160c0328015026902669e786ab0f56132492680990146160c07180090c1e02ec36e811281334f3c35580df01320f8a06fc7ab249a4f3c3558e5b010a1eac76e924d010e037c3d887ab0f3e07942e88c41002a4a942b0911081bf1eac78684c901a6038c04a855d0b0a2cb413f80f281a70edc2e880d182c205b205bc24d0251028e72d81190175021e04380a3015a04e4029814b2cd2050434c802b000a046405680d909920f8c07183890d663c3485f8e49188243cc05b40a381460282043c087013a034c068803b0269034e04380a3813a028c30180d180be03f2051c7ab0992109c40b80a300ca02d2051c7ab099203b425b81050e3e16543a094b6810f021c06c802b014617fc3d596470197032c36f40a389fe02b40a0802b01b2021c06580a3015e325c36f40a3810e00ac06580d901460d5c36f40cb8c5a462a051c0ad023200ac06c8699099207ec3f3833906d21c342c2964d16e5021e3a980870146031606c802b0dbd028e33982cb0143019409a40878ce619ec3a9864709921c5438b870f0d2a193c8bd81fb0d6644ac3e8829f014222dc04e86230146174405d8087063d028e264869503f619cc895870f0fa219ec38a864f0d660284080408782c2021c97a40a1899207ec06c80ad01c6013c1f181410a5e00242c480531cb63c3476e8e490122056c0a28d3481232afc04a874c80bb1a649d8829d058a0172035c06b003500ae0568c4f01a20764065834f015a0d7426180d3023259340d8805301461244050818d012a02441c1802b065a0cac6198c69188e431c0a1882f21724614ad440a382221c241ad834f0e320d7409487651906015c051963d018903461a780cb015a130c06981190362014c38480d10eca12446278c7d186643cc63440d1819602b4069811901a20d3c389835901be05243d7871e81bf02b4069811901a20d6489140d18e260d6406840d38232032c05685ff06b217cc38980d18faa0d3c1ae964d06b204dc384876303aa313c64a8111087e2a6c3f28a9681970754065813f015a014c08c80d101a630cc63b8c4f005a078c0248c7d087e17e464a40d381a20464056834f06ba593456d8c4f01a6044455540d398ee173c2f38c7d0076313a065c0ad0195034628c8c768197014c08c834f06ba2b6c08b8c771f4e043caa440c1869e0d6409b40b987020332037d0910d02494202dc05b098a02b40378e4480b702b40298119098613ec27e805b0012014404a814704c60c2c12d830717a62ccc5bb81bd15fa034c5ed828d030e2f1c1d583fb08322edc3958337111a227caba938680b702b4262805b01530024034c4cf1c89016e02d84fd012a13ec08c80ad022a02a40348a5d03862a82054c10700d2072c0df8b3880df002405684ce80c7432c71d405b84ae13f427d84c3098a12cc08c8053015a018c5e98b9b00b62f643fe806f00aa20845ed82fd1e2e1a843698bd527e6069c06091371e5501be27d8063173601bc5bb82fd001101be03184fb015a014c08c84b3098a130c27e8bd300b62f645cd87fd01522f5c0378bd50cd2093c3ca8bb70172032c1d58401036a2bf410380df03de2a42065c28503f902e603184fb015a014c08c84b3098a130c27e8bd300b62f643fe8b9b01522f5c12787050e7a2f4432d806309f612cc2628795176e064c05c80e515f901be33a806e81531b1c124866300120bf45bb8795176e47b448788f7262219345ea86130456526202dcb9b00862f5c00486c704920bf45bb805b17b6058c5ee80a926222f54115867f023902a620f88fd110e087202dc04300120bf45bb8bd70d8e016c103822704562edc5ea872f0d42077202dc38f024204bc092867f01ae2f541f4839f0d422bf402d8e6480c713f427d84c3098a12cc08c8053015a02a45d08063174a00241848b6701960e3c0688121025e049433f80d717460fac1f48ba915ce1a840e485751cb903461848b671006095c103822704562e5c5d1836f0e5e197c30a80d1038a0cdc35086d3111a223c5d488f7125222c40b187cb0c962eac1a5913724961d242ea8d8e81a30eac1d683c517322ea43998284819700241848b67174a2e844018ba70cc6032c103822704562e5c34281b508720342065c1d3021e2a02031c4fb09fa02a45d088030986131408c80ad049e010c5d38063019607bc54081cb1c91032e0e0830916ce081c113822b172e2e8c3349471036a2ea41d587be80c702a427d811900862e9c12784fd1742200c2618053015a208440f800906122d9c3ca8b9700c604ec5d1866901962b9c069c401030d032e1e181b50a92) (ReplayFast.packedGroup 6 0x1b743ab87f70cf23efc5708bcb166e2c1c5f48be707b2087c3a582490f961cbc31383331532227447e4061800a027c056803b0ac6174c2c74051800a002405686230876027c003801d16062f8c39283c9067e08a4394401d800a0074012c0ad03ad0076002801d004a0e243ed80610c22182c27f84fd02160024aee805080c300740578025805201843ed84c5004a0502030c0090dd21b7478a402f800a1f6c0c080a5004d007600281d7000a1f6c06c80ad00a601f48ae806100aa024455a809301860e2c032965b08421d8cacc809b0326415c383871d0e6a007400f852f0cb60a7414a83bf097e00bc5758b1f16262c645688b1d15ea2c5c588876b0a061b2c04b40938fb6018455a807d01110246056806100fa03643ed80910112016c2194091871607da043c1ff057a063a03ec7db012213f406c87671f3a0d44033807d010e0022048c00509fa13fc05680d90fb6182c048806500ce01f43fc87ed181902461af8351035a4f6a046c0090dde34fa044c7310441021e3fc830b0fda2d9203ec4ff00f72f6c3ef8bdc80cf03d408587d280cb0e2c09b4061800a00ca02ac5e5000a029a01bc0050e021c2c3dc4031800a033a017c005027e0e42014c00503ad008600286f8801f0d5c1b18136800b00dc032800d001200c40078111000a05ec0b98d29005e00a46b5855b0be600846b987af237e144c9e188571066431c0b48d6529c235b2010c00d005e0084018811500ca044409f800f0be210fc95b8a9510ce01844299666800b00dc0028055008f00246b986dd1ae10016032800d006e0024018813f001e00140208055003635746b58439209e05d44328d6d117253849da8d648083014c6b7403780ca00340048031027e003c0028079005a00dc020816b2b5220f441f900310d6431c05892b71dd63c3ca708f1680830194006800f000a00dc088802d001200c409f81731c0600a406a8f090ab617cc0208f170f5e46fc28993c300ce215c02b88331e1e431ca708eea808300840068031022a0194088813f001e17c421f92b7152a21a40308513123d00de006800f006201ec0878173001240a441f886b107a400c41c8f73005a019409f802b218e4adc058807d1e263bbc0208491006e00d42898047237d01f6006800f0062043c0b98065027e1ebc01b8513237e01f4a708df923ce3b9a03ece0123ce3c1a03dc07b001201940069029107a400c01690c7046501ee018800d001e0024814883f10d620f48018065027e01ec95b80b11dba538476b407b801e130c004800d205220fc435806504f2173436986e503621244788406580420014054405da07220f4801816480ab014c00740358c9e069a018c005001e014c0188d6f08f20022018c00d005a002400780530042001401890292cc601ea018c035006220fc435815500124adc006404f8dd2002201ac021000a391400486e900630024010800500d2003c0298021001a0454087805d009e5b740188a4f0be617fc786403180ba002400280310ab6097c78440318b9a013c02e800f0986166c01887af006a3c32018c00d0042003c02996dd098617342cb8513000a05acad480311079013e0068021001e043c08a8053098600ac06c80050ac2013c0aa906b00aa17342cb92470b66036c2839357052205ac520405d801a0084007810f022a05542ed80558012001452785ff0c0e3c5a020ce0721063c32018c855001a00b40108031022200de48f800c8063374c08791a8804302b4007c00500fa14ca006c11901f90016a218005001e0194010800d006200dc02a8041277e1d8439a943c8083015408c8005037200c40a0800d004202bc02080571e25010626480550362003408c89f3032a00c40108005037205040578f0d006e07c406c808701360224020825100b9021e049808681134bb42dd8130810f025405b808680ab001401884ff03e206e40a08119022a04640888a90806f0014018800d01b20084264835101ea015427f8103023206e40a0942b1f320e2401b8edd0242574c0f540558992046406c803106a203d41aa800503e206e40a0800d00421a64081942b009e06cc7cc81210712015478695d3010f2d1c5a485a7165100c606c8021099217fc0188817084e02d2018c4c90bfe06c408c8021001a00c4a158735002a19042ae86190eca0d54298804113e500c626485ff2c8e00ac0a980e300621a5c04c4031ac8e13240a98aa50b290036043874f0056036401084c90b6a50aa002c00d00a60034056808d000a008400985f3237e05745718030802702b4720400d80260014004809d0c46022401d800c811300140484031835e05f2009c0210112021c3a780050c5a03140098090800b008426480a100560014043874f0d3245a407140058146028401885a1015a17fc0a0802109921a64b1980050711028e01880a10bfe02b472440a1806216840058603026902360108089899250aa018c0210062021c044808d0cfa19dca1e9023008223bc07e408d813a054407e9023034a0232044c0ad02325b4cae58e3a8063008404480d9015a014c08c8d391c66002459284c90d32040ca15804f1c4a18846e9803102bd022618985a1013a008426480890142028c38186390e3e556c3ad8aa48147132405180bb2c421c7a05dc7110abe5642051d6470992208440e8765069e0d440a987d9296e)))) (q (q (ReplayFast.packedGroup 6 0x7b2003c005001601e400387db00021efc01480d9015a13140a083811f8a004400d800900422104455801f1daa059c15383d7072a004c00c854f01c6061c1d9401380520044009801f8052006c010883f11ba002c0038009015a1e0ca4f85510ba62c94986401b800a004400380010fb600a406c87bf098a0e043de87331fae02b40a086570036007c7ef803d0685006e00280090036013a00fc00500160024008800700021f6c01480d90f7e13141c087bd0e6602b40a084911fbe2f7436e8ee1054e031c5bd4011805202b400f802500220022012c0051c7d0046002801f00520464005800102aa00440f98074803f001400380010fb600a43df811900161e0c00486dd004a17ac00f4025815a391a010c00b023200b405680792072489c05f4011800a001c3ed80010f7e0044014401b8dde0022005c0050002002c05680531a72005e00d802280231314038400b800a001c3ed80010f7e002404e86dd0c3900063ed8021000202b404f80108003000415e80050042000400387db00161cfc013400b800a00bc01280210002001c3ed925100164bdc0ff80cd047e005c0188033009a495c937839f097e025409e4033800a03bc0028033001500c600387db1fbe06447d7402f800a008400080070fb61cec013d2f70f7100960028021004a1f6c0038037010600041f983f70052036401580ad0186077c013802f03561aba017d251047227dc04d4027800e0f841fb8001012a4142010c001000e1e3c002800105aa001c3d987a10756023c3ed80210c6a00a406c80ad098a5b2434a802701c20d0c27f803d0156010c03783ff06e5009e0cd8026804300140eb800105aa001c3ed8015006206dc3bf8005000e153c0108119001202b43c1802f1cb61734377814f164a0c94027c6dd1e8d00c600082d5002a12fcb644021898a046401580d9000e1f6c3a88fdf1f5e010c0108331211500be5bd8b7f0ffe2e52000c00d000a00040eb401f864a153c00a401d800a014c0188022800300143ed80ad003e00c4000860b02710006000801d015a00c402a802f0012096c714402f89fe001ca768b63271e1f945b0401f811a001401287db000e39d40008031003e12cc27d8689295203343bb802f01ae196a017c005000e1f6ca548083034a001c3ed85391f05007e00280250fb6001c73a80ad01b2007400081330e661a1c00f803d0922030c32d401f800a000400e8031009e1f6c0038e75005e036409987330d0e007c01287db015a196c0618050803f02b402c801f00a3015407c401f815a036400f404f800a1f6c0038e7501b204cc3998687004a020c1aa83530cb614c40d2404d800a014c056817f1a5a2c22017c00501b2001c3ed84ff09fa02e434640278056124401796d2803f1f6c00f4025800a001c3ed861a803f07dcb2d809a803b00143a880070fb63f7c01d8faf06c20d641af83510322007c00e805300121dc4aee87b50156000401284011a5a1d32012c7db000e3ebc1af8fdf03221d441b0835906a2007c0c7401d80be0b0c0c74001800e1f6c0008fdf1f5e06441af8351024a0132000c005004a00140eb801d071e00340908001004e00243ed8357069e00f400387a10f6604e4017804f0dba3bb401e805300a234e421f80b317b9014600691c11c8d00be0028035034a312c38d402784ae009c16e8009005e013e36e803f800a3c0a017c0530dba1ba40068e651b3a3a7c21f922905461c82013c005000e1f6c0418001003a0e3c01e80d906a6003409080271cb613f409987050cb606940cc8192804f00143ed80071cea00f4342401d801a0484000812504960934014800506ce0d7c1ad8365000e1f6c01382c507d6020c73a90990e660072013c005000e0d7c1ad83650fb6076ca4a8e75019a007601e8f6a80031f6c1c38001018604940064001800e0f841fb838700020494125824d0529003e0568028800f001401287db000e003c0618141003a0e1c0ef80c1001a021c0924007800e00a2008c005001603f401d8010800f009c029804f1ade0024017843f000d009e0138119005e00fc004402f823200bc0048053015a007412b8d39164a40e441e900300c5009e0028119005e002402980ad003a095c0138d39164a44dc725402f80b6046406c801d0fb601640178389008709a40c88066805f010c29281a6804f0014004843f0b72001e02d811901b2001c00e87db004e0e3c7df86b505aa0484092835f0d06019c03d4027815e13fc5ed87f117b100861af83510251001e028800500420024311843b004e001c0c28b070f1601b2013c0050012188c21d87db013e027432c8181004e00bc3c4857a80a30144002802100a602b4692818303da2c0c3fb8b0680a302b40f6800509fe008402980ad03450086032806100420142036c6dd09a10196002806100a21f6c056860a80c30014028801d0fb600ec03080650232014c27f80bd23ca01b41c48043034e03fc0c381f880cb001401d929280c313f40054051800a01440f087db0052014c8f280bc80a300a40288089003a1f6c08c8053015e001401588950ea20e3c0308683036212c411d8197275501861c78ffd02521c0c1af87d480a31f6c01d810900a222540444051800a027c05680070c4600240288061054e01840008009087602b400e82570fb656a4420888b11561bbc18680e90dd2) (ReplayFast.packedGroup 4 0xa2002c0050045005e0b88028800f001c864400180023bba00ac4910051002e2fc802880070004014800500360074001819f00123c1477280ad1c7e005477f80b1105e42e4073800a802b00040148017000a3c142488035255e069400a8699003e142c07b877b0ad9007e0148017098a005434c91410ad218cc0784003803600740038029001e00242628049164a38ec81c88411116000c0c4819305ba0c3402b825b1c86032471240038002001c014800900922c9481c88391136392400f8e4309224abc00181a51c8e390429391b8803f001c0048049164a017200ec029015a00748e08009008a00b459290d0803b00148ce8e3e802300a400b852d0096004200dc029003602b4722401b800a001c00d80491e01006e02080288033014c0144017805600a2003c005000e075a009c005002d004624881a70ca2069401a802b0a561e74008400b82e23b4a003c005000e06e408c8053001204440058fa700fd002e00e8007801e00140eb8009000e391c00580fa802300ac2fc852d0e8d002e00081711c91001e004800503ae014c00080051c7e001c72485f91c8215442e6800d1c6634e405f81bb011602047228783078a210426288772856040c31080391c49001e002800d00a634e40348e3f1fe6390cb69913b1c7500060008007001e)) (q (ReplayFast.packedGroup 3 0x640058013035e001c0028009000640a441c80730076005c8f48e471ba62d6c71d4007800a000c00b8d391a523594b6d8d7100ee155423784db000e1a4446440138a4e00540028003002e004c00e8d651ae234a4237943b09b61a4420a40158076001400480031c8e34e40758e3a800b0024002800f0036391a008c019008d0016001801110ce42e481488692006001400c80b11ad90016001801110ce42e48148019033600140234013a3d2005a008c01702b2001c00b4005802a069c32881a5000a0044009401b8da6000a00bc00900061b4c01f40038036000c0428047003e005c009401f810a003c69c401d80d6) (q (ReplayFast.packedGroup 1 0x5c89d8000800f0044001c0070032002c00484790005002e002801723d2002c0078e3a8017005c8f48009000640a441c88b9276a003c72040078076) (ReplayFast.packedGroup 0 0x3400280070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33593 : (runProg 6 (evenMask 217) (s33593,get4 s33593 0) p33593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),(R Z4580 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,(R Z5773 u36 36),Z1546,Z1546⟩,⟨Z2476,(R (R Z7358 u34 34) u98 98),Z2476,Z2476⟩⟩,⟨⟨(R Z272 u38 38),Z3536,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1034,(R Z4969 u36 36),Z1034,Z1034⟩,⟨(R Z1789 u36 36),(R (R Z6553 u34 34) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2689,(R (R Z7522 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z557 91),Z3823,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1208 56),Z5140,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2058 u120 120),Z6853,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2930 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4268,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1422 91),(R Z5464 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u38 38),Z7011,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3316 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4652,Z913,Z913⟩,⟨(R u91 Z1580 91),Z5954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z7395 u119 119),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z382 72),Z3591,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1106,(R Z5014 u36 36),Z1106,Z1106⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6712 u119 119),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 Z2764 56),(R Z7566 u119 119),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5184,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6893,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R Z7774 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z754,(R Z4332 u36 36),Z754,Z754⟩,⟨(R u85 Z1482 85),(R Z5544 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2382,(R Z7036 u119 119),Z2382,Z2382⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3378,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,Z4906,Z935,Z935⟩,⟨Z1628,Z6100,Z1628,Z1628⟩,⟨(R Z2591 u98 98),(R (R Z7448 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u72 Z398 72),Z3651,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u85 Z1128 85),Z5066,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6774,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2808 56),Z7675,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4084 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1355,Z5333,Z1355,Z1355⟩,⟨(R u44 Z2233 44),Z6943,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),(R Z7815 u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z784,Z4428,Z784,Z784⟩,⟨Z1511,(R Z5610 u36 36),Z1511,Z1511⟩,⟨Z2429,(R (R Z7133 u34 34) u98 98),Z2429,Z2429⟩,Z3209⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3460,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨Z1652,(R (R Z6455 u34 34) u98 98),Z1652,Z1652⟩,⟨Z2651,Z7483,Z2651,Z2651⟩⟩,⟨⟨(R u10 Z472 10),Z3750,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨(R u37 Z1973 37),Z6825,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2870 56),(R Z7721 u119 119),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u10 Z688 10),Z4160,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1388 91),Z5400,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z6988,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3100⟩,⟨⟨Z810,Z4512,Z810,Z810⟩,⟨Z1530,Z5735,Z1530,Z1530⟩,⟨Z2445,(R (R Z7310 u34 34) u98 98),Z2445,Z2445⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3296,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z4596,Z894,Z894⟩,⟨Z1550,(R Z5782 u36 36),Z1550,Z1550⟩,⟨(R Z2483 u108 108),Z7362,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3546,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1040,Z4993,Z1040,Z1040⟩,⟨Z1813,(R (R Z6558 u34 34) u98 98),Z1813,Z1813⟩,⟨(R Z2696 u120 120),(R (R Z7527 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3835,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u56 Z1216 56),Z5147,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2100 121),(R Z6861 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4284,Z724,Z724⟩,⟨(R u91 Z1426 91),Z5478,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,Z7015,Z2365,Z2365⟩,Z3173⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4672,Z921,Z921⟩,⟨(R u91 Z1590 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u34 34),Z7405,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u72 Z386 72),Z3599,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1110,Z5021,Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z6723,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),(R (R Z7644 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z643,Z3880,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5197,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),(R (R Z6922 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),Z7793,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z765,Z4352,Z765,Z765⟩,⟨Z1496,(R Z5549 u36 36),Z1496,Z1496⟩,⟨Z2401,(R (R Z7072 u34 34) u98 98),Z2401,Z2401⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),(R Z4911 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1632,(R (R Z6256 u34 34) u98 98),Z1632,Z1632⟩,⟨Z2600,(R (R Z7452 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z402 72),Z3670,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1132,Z5074,Z1132,Z1132⟩,⟨(R u101 Z1939 101),(R (R Z6783 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2815 56),Z7682,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 Z676 10),Z4095,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1363 27),Z5372,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2242 44),Z6950,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7839,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z793,Z4444,Z793,Z793⟩,⟨Z1515,Z5656,Z1515,Z1515⟩,⟨Z2433,Z7146,Z2433,Z2433⟩,Z3233⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3471,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1013,Z4945,Z1013,Z1013⟩,⟨Z1656,(R (R Z6534 u34 34) u98 98),Z1656,Z1656⟩,⟨(R u56 Z2658 56),Z7501,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u10 Z481 10),Z3756,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1174 u21 21),Z5106,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1988 101),Z6835,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 Z2874 56),(R (R Z7737 u34 34) u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z699,Z4180,Z699,Z699⟩,⟨(R u91 Z1392 91),Z5424,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R (R Z6995 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3105⟩,⟨⟨(R u72 Z814 72),Z4528,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1534,Z5745,Z1534,Z1534⟩,⟨Z2450,Z7339,Z2450,Z2450⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3303,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨(R u27 Z1554 27),Z5793,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2487 u108 108),(R Z7375 u119 119),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R u72 Z331 72),Z3566,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u85 Z1077 85),(R Z5002 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1850,(R (R (R Z6563 u34 34) u98 98) u119 119),Z1850,Z1850⟩,⟨(R u37 Z2703 37),Z7531,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z583 44),Z3859,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1232,Z5158,Z1232,Z1232⟩,⟨Z2112,Z6875,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,Z4304,Z733,Z733⟩,⟨(R u91 Z1430 91),Z5492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z7026,Z2371,Z2371⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4700,Z926,Z926⟩,⟨(R u91 Z1597 91),Z6056,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z7426,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z390 72),Z3615,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z6730,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,(R (R Z7649 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z654,Z3886,Z654,Z654⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z6929,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2956 57),(R Z7806 u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z772,Z4372,Z772,Z772⟩,⟨Z1503,Z5587,Z1503,Z1503⟩,⟨Z2407,(R Z7093 u119 119),Z2407,Z2407⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z4915,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,(R (R Z6312 u34 34) u98 98),Z1642,Z1642⟩,⟨Z2630,Z7464,Z2630,Z2630⟩⟩,⟨⟨Z406,Z3692,Z406,Z406⟩,⟨Z1137,Z5081,Z1137,Z1137⟩,⟨(R u37 Z1959 37),Z6794,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2862 56),(R (R Z7689 u34 34) u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,⟨(R u91 Z1379 91),(R Z5377 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z6971,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7848 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4464,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,(R Z5708 u36 36),Z1519,Z1519⟩,⟨Z2437,Z7296,Z2437,Z2437⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨Z191,Z3489,Z191,Z191⟩,⟨Z1022,Z4954,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6539 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2675,Z7506,Z2675,Z2675⟩⟩,⟨⟨(R u27 Z518 27),Z3776,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1186 85),(R Z5117 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2009 u119 119),(R (R Z6842 u34 34) u98 98),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u56 Z2878 56),(R (R Z7742 u34 34) u98 98),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨(R u27 Z1396 27),Z5441,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R (R (R Z6999 u34 34) u98 98) u119 119),Z2341,Z2341⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z818 72),Z4548,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1538,(R Z5754 u36 36),Z1538,Z1538⟩,⟨(R u44 Z2454 44),Z7347,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3312 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4632,Z907,Z907⟩,⟨(R u27 Z1565 27),Z5850,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z7387,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z336 72),Z3575,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5010,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6580,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7554,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3864,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u72 Z1239 72),Z5173,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6881 u119 119),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z7768 u34 34) u98 98) u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z747,Z4320,Z747,Z747⟩,⟨Z1470,(R Z5522 u36 36),Z1470,Z1470⟩,⟨Z2378,Z7031,Z2378,Z2378⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z4728,Z931,Z931⟩,⟨Z1620,Z6086,Z1620,Z1620⟩,⟨Z2585,Z7441,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z394 72),Z3642,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u85 Z1124 85),Z5040,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),Z6745,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2803 u120 120),Z7662,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4064,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,(R Z5270 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2226 44),(R (R Z6936 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2976 121),(R Z7810 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4404,Z777,Z777⟩,⟨Z1507,Z5599,Z1507,Z1507⟩,⟨Z2418,(R (R Z7128 u34 34) u98 98),Z2418,Z2418⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z4922,Z992,Z992⟩,⟨Z1647,(R (R Z6363 u34 34) u98 98),Z1647,Z1647⟩,⟨Z2644,Z7474,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z447 65),Z3743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1141,Z5089,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6803,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2866 56),(R (R Z7694 u34 34) u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u10 Z684 10),Z4140,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1383 91),Z5383,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z6979,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3089⟩,⟨⟨(R u72 Z805 72),Z4480,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1526,(R Z5714 u36 36),Z1526,Z1526⟩,⟨(R u44 Z2441 44),Z7301,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨Z247,Z3508,Z247,Z247⟩,⟨Z1029,Z4959,Z1029,Z1029⟩,⟨Z1765,(R (R Z6547 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2682,(R (R Z7512 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z544 91),Z3786,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨(R u72 Z2046 72),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u56 Z2885 56),(R (R (R Z7746 u34 34) u98 98) u119 119),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z713,Z4252,Z713,Z713⟩,⟨(R u27 Z1401 27),Z5457,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z7006,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z830,(R Z4563 u36 36),Z830,Z830⟩,⟨Z1542,(R Z5765 u36 36),Z1542,Z1542⟩,⟨Z2469,(R (R Z7353 u34 34) u98 98),Z2469,Z2469⟩,(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3284 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4584 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1547,(R Z5776 u36 36),Z1547,Z1547⟩,⟨Z2477,(R (R Z7359 u34 34) u98 98),Z2477,Z2477⟩⟩,⟨⟨(R u72 Z287 72),Z3539,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1036,Z4970,Z1036,Z1036⟩,⟨Z1799,(R (R Z6554 u34 34) u98 98),Z1799,Z1799⟩,⟨Z2693,(R (R Z7523 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3828,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1210 56),Z5141,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2067 57),Z6858,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R (R Z7757 u34 34) u98 98) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z721,Z4272,Z721,Z721⟩,⟨(R u91 Z1423 91),(R Z5468 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,Z7012,Z2358,Z2358⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,Z4656,Z914,Z914⟩,⟨(R u91 Z1584 91),Z5956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R Z7397 u119 119),Z2554,Z2554⟩⟩,⟨⟨(R u72 Z383 72),Z3593,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1107,(R Z5015 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z6717,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2766 56),(R (R Z7633 u34 34) u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z639,Z3875,Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5190,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6897,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2949 57),Z7775,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,Z4336,Z759,Z759⟩,⟨Z1483,(R Z5545 u36 36),Z1483,Z1483⟩,⟨Z2388,Z7056,Z2388,Z2388⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z941 27),Z4907,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,(R (R Z6130 u34 34) u98 98),Z1629,Z1629⟩,⟨(R Z2592 u98 98),(R (R Z7449 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z399 72),Z3661,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u85 Z1129 85),Z5071,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1933 101),Z6775,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u56 Z2810 56),(R Z7676 u119 119),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z673,Z4087,Z673,Z673⟩,⟨(R Z1356 u74 74),(R Z5363 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2235 44),Z6947,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),Z7833,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z787,(R Z4432 u36 36),Z787,Z787⟩,⟨Z1512,(R Z5616 u36 36),Z1512,Z1512⟩,⟨Z2430,(R (R Z7134 u34 34) u98 98),Z2430,Z2430⟩,Z3210⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3465,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1006,(R Z4942 u36 36),Z1006,Z1006⟩,⟨Z1653,(R (R Z6456 u34 34) u98 98),Z1653,Z1653⟩,⟨(R u56 Z2652 56),(R Z7484 u119 119),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u10 Z475 10),Z3752,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1168,Z5101,Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z6826,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2871 56),(R (R Z7733 u34 34) u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u10 Z689 10),Z4164,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1389 91),Z5402,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R Z6990 u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u72 Z811 72),(R Z4516 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1531,Z5736,Z1531,Z1531⟩,⟨(R u44 Z2446 44),Z7312,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3297,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z4600,Z895,Z895⟩,⟨Z1551,(R Z5787 u36 36),Z1551,Z1551⟩,⟨(R Z2484 u108 108),Z7371,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3550,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨Z1814,(R (R Z6560 u34 34) u98 98),Z1814,Z1814⟩,⟨(R Z2698 u120 120),(R (R Z7528 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 Z576 10),Z3841,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u56 Z1219 56),(R Z5148 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2102 121),Z6862,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R (R (R Z7761 u34 34) u98 98) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,Z4288,Z726,Z726⟩,⟨(R u91 Z1427 91),Z5481,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z7022,Z2367,Z2367⟩,Z3174⟩⟩,⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z922,Z4676,Z922,Z922⟩,⟨(R u91 Z1591 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2567 u34 34),Z7406,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u72 Z387 72),Z3603,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1111,Z5022,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),Z6726,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2784,(R (R Z7646 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨Z644,Z3881,Z644,Z644⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5198 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,Z6924,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7796 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z768,Z4360,Z768,Z768⟩,⟨Z1500,(R Z5550 u36 36),Z1500,Z1500⟩,⟨Z2403,Z7074,Z2403,Z2403⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4912,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1635,Z6296,Z1635,Z1635⟩,⟨Z2615,Z7455,Z2615,Z2615⟩⟩,⟨⟨(R u72 Z403 72),Z3689,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1133,Z5077,Z1133,Z1133⟩,⟨(R u101 Z1940 101),Z6785,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R Z7683 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z677 10),Z4096,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1371 27),(R Z5373 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6954,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7840 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z796,Z4448,Z796,Z796⟩,⟨Z1516,Z5661,Z1516,Z1516⟩,⟨Z2434,Z7147,Z2434,Z2434⟩,Z3236⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3472,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1014,Z4947,Z1014,Z1014⟩,⟨Z1657,(R (R Z6536 u34 34) u98 98),Z1657,Z1657⟩,⟨(R u56 Z2660 56),(R (R Z7502 u34 34) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u10 Z482 10),Z3757,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1175 85),Z5108,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),(R Z6837 u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2875 56),(R (R Z7738 u34 34) u98 98),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z700,Z4184,Z700,Z700⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R (R Z6996 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z815,Z4532,Z815,Z815⟩,⟨Z1535,Z5750,Z1535,Z1535⟩,⟨Z2451,Z7340,Z2451,Z2451⟩,(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z4620,Z904,Z904⟩,⟨(R u27 Z1558 27),Z5799,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2488,Z7376,Z2488,Z2488⟩⟩,⟨⟨(R u72 Z332 72),Z3568,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u85 Z1083 85),Z5003,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1851,(R (R (R Z6564 u34 34) u98 98) u119 119),Z1851,Z1851⟩,⟨(R u37 Z2708 37),Z7540,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z612 u74 74),Z3860,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u72 Z1233 72),Z5165,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2117,(R Z6876 u119 119),Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z734,Z4308,Z734,Z734⟩,⟨Z1446,Z5493,Z1446,Z1446⟩,⟨Z2374,Z7028,Z2374,Z2374⟩,Z3181⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3355,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z927,Z4704,Z927,Z927⟩,⟨(R u91 Z1598 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,(R (R Z7434 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u72 Z391 72),Z3616,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1115,Z5029,Z1115,Z1115⟩,⟨(R u101 Z1892 101),Z6732,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2800 u120 120),(R (R (R Z7650 u34 34) u98 98) u119 119),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z660,Z4052,Z660,Z660⟩,⟨Z1318,(R Z5258 u36 36),Z1318,Z1318⟩,⟨(R Z2220 u108 108),(R Z6930 u119 119),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2973 121),Z7807,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4380,Z773,Z773⟩,⟨Z1504,Z5591,Z1504,Z1504⟩,⟨Z2414,(R (R Z7108 u34 34) u98 98),Z2414,Z2414⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z4918,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,Z6318,Z1644,Z1644⟩,⟨Z2636,Z7465,Z2636,Z2636⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3696,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1138,Z5083,Z1138,Z1138⟩,⟨(R u37 Z1960 37),Z6795,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2863 56),(R (R Z7691 u34 34) u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z681,Z4116,Z681,Z681⟩,⟨(R u91 Z1380 91),(R Z5379 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),(R (R Z6972 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7852 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4468,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1521,(R Z5710 u36 36),Z1521,Z1521⟩,⟨Z2438,(R (R Z7297 u34 34) u98 98),Z2438,Z2438⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3491,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z4955,Z1026,Z1026⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6540 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2676,Z7507,Z2676,Z2676⟩⟩,⟨⟨(R u27 Z522 27),Z3778,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1188 85),Z5118,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2011,(R (R Z6843 u34 34) u98 98),Z2011,Z2011⟩,⟨(R u56 Z2879 56),(R (R Z7743 u34 34) u98 98),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z707,Z4220,Z707,Z707⟩,⟨(R u27 Z1398 27),Z5443,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z7000 u34 34) u98 98),Z2342,Z2342⟩,(R u121 Z3136 121)⟩,⟨⟨(R u72 Z820 72),Z4552,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1539,(R Z5758 u36 36),Z1539,Z1539⟩,⟨Z2463,Z7349,Z2463,Z2463⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4640,Z908,Z908⟩,⟨(R u27 Z1566 27),Z5851,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),(R Z7390 u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3577,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5011,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6600,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7555 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3866,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u72 Z1241 72),Z5175,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6882,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7770,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z749,Z4324,Z749,Z749⟩,⟨(R Z1473 u21 21),(R Z5532 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2379,Z7033,Z2379,Z2379⟩,Z3187⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨Z1621,Z6088,Z1621,Z1621⟩,⟨(R Z2588 u98 98),(R (R Z7444 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u72 Z395 72),Z3644,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u85 Z1125 85),Z5048,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),Z6767,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z7663,Z2804,Z2804⟩⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1348,(R Z5276 u36 36),Z1348,Z1348⟩,⟨(R u44 Z2227 44),Z6938,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2977 121),Z7811,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,Z4412,Z780,Z780⟩,⟨Z1508,Z5601,Z1508,Z1508⟩,⟨Z2421,(R (R Z7129 u34 34) u98 98),Z2421,Z2421⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3441,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,Z4926,Z1001,Z1001⟩,⟨Z1648,(R (R Z6364 u34 34) u98 98),Z1648,Z1648⟩,⟨(R Z2646 u119 119),Z7475,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5090,Z1147,Z1147⟩,⟨(R u37 Z1970 37),(R (R Z6819 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2867 56),(R (R (R Z7695 u34 34) u98 98) u119 119),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z685,Z4144,Z685,Z685⟩,⟨(R u91 Z1384 91),Z5387,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),Z6981,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3091⟩,⟨⟨Z806,Z4488,Z806,Z806⟩,⟨Z1527,(R Z5715 u36 36),Z1527,Z1527⟩,⟨(R u44 Z2442 44),Z7303,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3510,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1030,Z4960,Z1030,Z1030⟩,⟨(R Z1786 u36 36),(R (R Z6548 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2683,Z7516,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z546 91),Z3787,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨(R u72 Z2050 72),(R (R Z6847 u34 34) u98 98),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 Z2915 57),(R (R Z7747 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z717,Z4256,Z717,Z717⟩,⟨(R u27 Z1402 27),Z5461,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R Z7007 u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z852 u21 21),(R Z4564 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1543,(R Z5767 u36 36),Z1543,Z1543⟩,⟨Z2470,(R (R Z7354 u34 34) u98 98),Z2470,Z2470⟩,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4588 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1548,(R Z5778 u36 36),Z1548,Z1548⟩,⟨Z2481,(R (R (R Z7360 u34 34) u98 98) u119 119),Z2481,Z2481⟩⟩,⟨⟨(R Z298 u69 69),Z3540,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1037,Z4980,Z1037,Z1037⟩,⟨Z1811,(R (R Z6555 u34 34) u98 98),Z1811,Z1811⟩,⟨(R Z2694 u120 120),(R (R Z7525 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z560,Z3829,Z560,Z560⟩,⟨Z1212,Z5145,Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z6859,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4276 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1424 91),(R Z5472 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z7013,Z2361,Z2361⟩,Z3168⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z918,Z4664,Z918,Z918⟩,⟨(R u91 Z1585 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u34 34),(R (R Z7401 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u72 Z384 72),Z3595,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1108,(R Z5018 u36 36),Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R (R Z6721 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2768 56),Z7640,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z640,Z3876,Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5191,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6917,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2950 57),Z7783,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z761,Z4344,Z761,Z761⟩,⟨(R u85 Z1487 85),(R Z5546 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2389,(R (R Z7058 u34 34) u98 98),Z2389,Z2389⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z4908,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1630,(R (R Z6132 u34 34) u98 98),Z1630,Z1630⟩,⟨(R Z2593 u98 98),(R (R Z7450 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u72 Z400 72),Z3663,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u85 Z1130 85),Z5072,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1934 101),Z6776,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u56 Z2811 56),Z7678,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z674,Z4088,Z674,Z674⟩,⟨(R Z1357 u74 74),Z5364,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2236 44),Z6948,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),Z7836,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,Z4436,Z789,Z789⟩,⟨Z1513,Z5636,Z1513,Z1513⟩,⟨Z2431,(R (R (R Z7135 u34 34) u98 98) u119 119),Z2431,Z2431⟩,Z3211⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3469,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1008,Z4943,Z1008,Z1008⟩,⟨Z1654,(R (R Z6494 u34 34) u98 98),Z1654,Z1654⟩,⟨(R u56 Z2654 56),(R Z7486 u119 119),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u10 Z478 10),Z3753,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1169 u21 21),Z5104,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1985 101),(R Z6827 u119 119),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u56 Z2872 56),(R (R Z7735 u34 34) u98 98),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u10 Z690 10),Z4168,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1390 91),Z5417,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R (R Z6992 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z812 72),Z4520,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1532,Z5737,Z1532,Z1532⟩,⟨(R u44 Z2447 44),(R (R Z7333 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z896,Z4604,Z896,Z896⟩,⟨Z1552,(R Z5788 u36 36),Z1552,Z1552⟩,⟨Z2485,Z7373,Z2485,Z2485⟩⟩,⟨⟨(R Z324 u8 8),Z3563,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),Z4995,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1815,(R (R (R Z6561 u34 34) u98 98) u119 119),Z1815,Z1815⟩,⟨(R Z2699 u120 120),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3854,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1222 u8 8),(R Z5154 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),(R Z6872 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z728,Z4292,Z728,Z728⟩,⟨(R u91 Z1428 91),Z5487,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,Z7023,Z2368,Z2368⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z4684,Z924,Z924⟩,⟨(R u91 Z1592 91),Z6030,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2568,Z7410,Z2568,Z2568⟩⟩,⟨⟨(R u72 Z388 72),Z3613,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1112,Z5026,Z1112,Z1112⟩,⟨(R u101 Z1889 101),Z6727,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2788,(R (R Z7647 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5214,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,Z6926,Z2214,Z2214⟩,⟨(R u57 Z2954 57),Z7803,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z770,Z4364,Z770,Z770⟩,⟨Z1501,Z5552,Z1501,Z1501⟩,⟨Z2404,Z7083,Z2404,Z2404⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4913,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1636,Z6308,Z1636,Z1636⟩,⟨Z2616,Z7462,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z404 72),Z3690,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1134,(R Z5078 u36 36),Z1134,Z1134⟩,⟨(R u101 Z1941 101),Z6789,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2860 56),(R Z7685 u119 119),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u10 Z678 10),Z4100,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1377 27),(R Z5375 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6956,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7845,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4452,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1517,(R Z5671 u36 36),Z1517,Z1517⟩,⟨Z2435,(R Z7150 u119 119),Z2435,Z2435⟩,Z3240⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3475,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1016,Z4949,Z1016,Z1016⟩,⟨Z1658,(R (R Z6537 u34 34) u98 98),Z1658,Z1658⟩,⟨Z2662,Z7503,Z2662,Z2662⟩⟩,⟨⟨(R u10 Z484 10),Z3763,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1176 85),Z5115,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1997 101),(R (R Z6839 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2876 56),(R (R (R Z7739 u34 34) u98 98) u119 119),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z701,Z4188,Z701,Z701⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2325,(R (R Z6997 u34 34) u98 98),Z2325,Z2325⟩,(R u57 Z3112 57)⟩,⟨⟨Z816,Z4536,Z816,Z816⟩,⟨Z1536,Z5751,Z1536,Z1536⟩,⟨(R u44 Z2452 44),(R Z7341 u119 119),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3309,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,Z4624,Z905,Z905⟩,⟨(R u27 Z1559 27),Z5800,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),Z7384,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3572,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5005,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1854,(R (R Z6566 u34 34) u98 98),Z1854,Z1854⟩,⟨(R u101 Z2732 101),(R Z7544 u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3861,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u72 Z1235 72),Z5171,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2118 44),Z6877,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2942 121),(R (R (R Z7766 u34 34) u98 98) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4312,Z739,Z739⟩,⟨Z1447,Z5507,Z1447,Z1447⟩,⟨Z2376,(R Z7029 u119 119),Z2376,Z2376⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,Z4708,Z929,Z929⟩,⟨Z1606,(R (R Z6064 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2580,Z7438,Z2580,Z2580⟩⟩,⟨⟨(R u72 Z392 72),Z3619,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u85 Z1122 85),Z5033,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1894 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2801 u120 120),(R (R Z7651 u34 34) u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z4056,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1324 10),Z5261,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2221 u108 108),Z6931,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2974 121),Z7808,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z774,(R Z4384 u36 36),Z774,Z774⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨Z2415,Z7110,Z2415,Z2415⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z4920,Z985,Z985⟩,⟨Z1645,(R (R Z6361 u34 34) u98 98),Z1645,Z1645⟩,⟨(R Z2641 u119 119),(R Z7466 u119 119),(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3727,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1139,Z5085,Z1139,Z1139⟩,⟨(R u37 Z1961 37),(R (R Z6796 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2864 56),(R (R Z7692 u34 34) u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u10 Z682 10),Z4128,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1381 91),(R Z5381 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6973,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z803 u8 8),Z4472,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1523,(R Z5711 u36 36),Z1523,Z1523⟩,⟨Z2439,Z7298,Z2439,Z2439⟩,Z3260⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3493,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R Z4956 u36 36),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6545 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2677,Z7509,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1199 u119 119),Z5120,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6844 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2881 56),(R (R Z7744 u34 34) u98 98),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z711,Z4224,Z711,Z711⟩,⟨(R u27 Z1399 27),Z5452,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z7001,Z2345,Z2345⟩,(R u121 Z3137 121)⟩,⟨⟨(R u72 Z823 72),(R Z4556 u36 36),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1540,(R Z5760 u36 36),Z1540,Z1540⟩,⟨Z2464,Z7350,Z2464,Z2464⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z4644,Z909,Z909⟩,⟨(R u27 Z1570 27),Z5852,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),Z7392,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z380 72),Z3579,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5012 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1867 u98 98),Z6628,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7559 u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3868,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u72 Z1244 72),Z5176,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6889,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2946,Z7771,Z2946,Z2946⟩⟩,⟨⟨Z751,Z4328,Z751,Z751⟩,⟨(R u85 Z1475 85),Z5533,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2380,(R Z7034 u119 119),Z2380,Z2380⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4904,Z933,Z933⟩,⟨Z1622,Z6090,Z1622,Z1622⟩,⟨Z2589,(R (R Z7445 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨(R u72 Z396 72),Z3645,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u85 Z1126 85),Z5064,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1899 101),(R (R Z6769 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2805 u120 120),Z7664,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4076,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1351,Z5314,Z1351,Z1351⟩,⟨(R u44 Z2229 44),Z6940,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),(R Z7813 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,Z4420,Z781,Z781⟩,⟨Z1509,Z5606,Z1509,Z1509⟩,⟨Z2425,(R (R Z7131 u34 34) u98 98),Z2425,Z2425⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3443,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R Z4927 u36 36),Z1002,Z1002⟩,⟨Z1650,(R (R Z6453 u34 34) u98 98),Z1650,Z1650⟩,⟨Z2647,Z7476,Z2647,Z2647⟩⟩,⟨⟨(R Z455 u74 74),Z3746,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6821,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2868 56),(R (R Z7696 u34 34) u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z686,Z4148,Z686,Z686⟩,⟨(R u91 Z1385 91),Z5390,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R (R Z6982 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3096⟩,⟨⟨(R u72 Z808 72),Z4496,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1528,(R Z5716 u36 36),Z1528,Z1528⟩,⟨Z2443,Z7304,Z2443,Z2443⟩,Z3265⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3512,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1031,Z4963,Z1031,Z1031⟩,⟨(R Z1787 u36 36),(R (R Z6550 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,Z7519,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z548 91),Z3792,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1205 56),(R Z5138 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u72 Z2052 72),Z6848,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2916 57),(R (R Z7754 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4260,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),Z5462,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),Z7008,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z859 65),(R Z4568 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,(R Z5771 u36 36),Z1544,Z1544⟩,⟨Z2471,(R (R Z7356 u34 34) u98 98),Z2471,Z2471⟩,(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3294,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,Z4592,Z883,Z883⟩,⟨Z1549,(R Z5780 u36 36),Z1549,Z1549⟩,⟨(R Z2482 u108 108),(R (R Z7361 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z300,Z3543,Z300,Z300⟩,⟨Z1038,(R Z4981 u36 36),Z1038,Z1038⟩,⟨Z1812,(R (R Z6556 u34 34) u98 98),Z1812,Z1812⟩,⟨(R Z2695 u120 120),(R (R Z7526 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨(R u56 Z1214 56),Z5146,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2096 121),Z6860,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4280,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1425 91),Z5474,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,(R Z7014 u119 119),Z2362,Z2362⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z920,Z4668,Z920,Z920⟩,⟨(R u91 Z1586 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,Z7403,Z2563,Z2563⟩⟩,⟨⟨(R u72 Z385 72),Z3596,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1109,(R Z5020 u36 36),Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z6722,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2771,(R (R Z7643 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z642,Z3879,Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5192,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,Z6921,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z7789 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z764,Z4348,Z764,Z764⟩,⟨(R u85 Z1493 85),(R Z5548 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2392,Z7060,Z2392,Z2392⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z951 27),Z4910,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1631,(R (R Z6254 u34 34) u98 98),Z1631,Z1631⟩,⟨Z2594,(R (R (R Z7451 u34 34) u98 98) u119 119),Z2594,Z2594⟩⟩,⟨⟨(R u72 Z401 72),Z3666,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u85 Z1131 85),Z5073,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1935 101),(R Z6777 u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u56 Z2813 56),(R Z7680 u119 119),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z675,Z4092,Z675,Z675⟩,⟨(R Z1358 u74 74),Z5366,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2239 44),(R (R Z6949 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7838 u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z790,Z4440,Z790,Z790⟩,⟨Z1514,(R Z5653 u36 36),Z1514,Z1514⟩,⟨Z2432,(R (R Z7136 u34 34) u98 98),Z2432,Z2432⟩,Z3219⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3470,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1011,Z4944,Z1011,Z1011⟩,⟨Z1655,(R (R Z6496 u34 34) u98 98),Z1655,Z1655⟩,⟨Z2656,(R Z7488 u119 119),Z2656,Z2656⟩⟩,⟨⟨(R u10 Z480 10),Z3754,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1170 u21 21),(R Z5105 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1986 101),(R (R Z6829 u34 34) u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2873 56),(R (R Z7736 u34 34) u98 98),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z691,Z4172,Z691,Z691⟩,⟨(R u91 Z1391 91),(R Z5421 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R (R Z6993 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z813,Z4524,Z813,Z813⟩,⟨Z1533,Z5741,Z1533,Z1533⟩,⟨(R u44 Z2448 44),Z7335,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4612,Z898,Z898⟩,⟨Z1553,Z5789,Z1553,Z1553⟩,⟨(R Z2486 u108 108),Z7374,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨Z326,Z3564,Z326,Z326⟩,⟨(R u85 Z1072 85),Z4999,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1817,(R (R (R Z6562 u34 34) u98 98) u119 119),Z1817,Z1817⟩,⟨Z2700,(R (R Z7530 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3858,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u72 Z1230 72),(R Z5156 u36 36),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2109 121),Z6874,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),(R (R Z7763 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,Z4296,Z729,Z729⟩,⟨(R u91 Z1429 91),Z5491,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2369,(R Z7025 u119 119),Z2369,Z2369⟩,Z3179⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3352,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z925,Z4688,Z925,Z925⟩,⟨(R u91 Z1596 91),Z6038,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,(R (R Z7424 u34 34) u98 98),Z2571,Z2571⟩⟩,⟨⟨(R u72 Z389 72),Z3614,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1113,Z5027,Z1113,Z1113⟩,⟨(R u101 Z1890 101),Z6728,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2796,(R (R Z7648 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z650,Z3884,Z650,Z650⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5215,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6928,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2955 57),Z7805,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z771,Z4368,Z771,Z771⟩,⟨Z1502,Z5559,Z1502,Z1502⟩,⟨Z2406,(R (R Z7085 u34 34) u98 98),Z2406,Z2406⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z4914,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R (R Z6310 u34 34) u98 98),Z1641,Z1641⟩,⟨Z2623,Z7463,Z2623,Z2623⟩⟩,⟨⟨(R u72 Z405 72),Z3691,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1136,Z5079,Z1136,Z1136⟩,⟨Z1958,Z6790,Z1958,Z1958⟩,⟨(R u56 Z2861 56),(R (R Z7688 u34 34) u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z679,Z4104,Z679,Z679⟩,⟨(R u91 Z1378 91),(R Z5376 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6958,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7846 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4460,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,Z5691,Z1518,Z1518⟩,⟨(R u44 Z2436 44),Z7169,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3247⟩⟩,⟨⟨⟨Z187,Z3486,Z187,Z187⟩,⟨Z1018,Z4953,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6538 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2665 56),Z7504,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u10 Z485 10),Z3775,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1177 85),Z5116,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1999 101),(R (R Z6840 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2877 56),(R (R Z7740 u34 34) u98 98),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z705,Z4204,Z705,Z705⟩,⟨(R u27 Z1395 27),Z5436,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z6998 u34 34) u98 98),Z2329,Z2329⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z817 72),Z4544,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1537,Z5752,Z1537,Z1537⟩,⟨(R u44 Z2453 44),(R (R Z7343 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3311 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4628,Z906,Z906⟩,⟨(R u27 Z1560 27),Z5820,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2503 57),(R Z7386 u119 119),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u72 Z335 72),Z3574,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5009,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1863,(R (R Z6568 u34 34) u98 98),Z1863,Z1863⟩,⟨(R u101 Z2734 101),Z7545,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3862,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1238,Z5172,Z1238,Z1238⟩,⟨(R u44 Z2129 44),Z6878,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2943 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z742,Z4316,Z742,Z742⟩,⟨(R Z1469 u21 21),(R Z5511 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2377,Z7030,Z2377,Z2377⟩,Z3184⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3359,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z930,Z4724,Z930,Z930⟩,⟨Z1618,Z6082,Z1618,Z1618⟩,⟨Z2582,Z7440,Z2582,Z2582⟩⟩,⟨⟨(R u72 Z393 72),Z3620,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1123 85),Z5039,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),Z6740,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2802 u120 120),Z7656,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z4060,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1329,Z5266,Z1329,Z1329⟩,⟨(R u44 Z2224 44),Z6935,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2975 121),Z7809,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z775,Z4400,Z775,Z775⟩,⟨Z1506,(R Z5598 u36 36),Z1506,Z1506⟩,⟨Z2417,(R (R Z7118 u34 34) u98 98),Z2417,Z2417⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨Z1646,(R (R Z6362 u34 34) u98 98),Z1646,Z1646⟩,⟨(R Z2642 u119 119),Z7467,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,Z5088,Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z6798,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2865 56),(R (R Z7693 u34 34) u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u10 Z683 10),Z4136,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1382 91),Z5382,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6977,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3074⟩,⟨⟨Z804,(R Z4475 u36 36),Z804,Z804⟩,⟨Z1524,(R Z5712 u36 36),Z1524,Z1524⟩,⟨(R u44 Z2440 44),Z7299,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3495,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1028,Z4957,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6546 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,(R Z7510 u119 119),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z541 91),Z3784,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨(R u72 Z2044 72),(R (R Z6845 u34 34) u98 98),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u56 Z2884 56),(R (R Z7745 u34 34) u98 98),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z712,Z4228,Z712,Z712⟩,⟨(R u27 Z1400 27),(R Z5454 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z7004,Z2348,Z2348⟩,(R u121 Z3138 121)⟩,⟨⟨Z826,(R Z4560 u36 36),Z826,Z826⟩,⟨Z1541,(R Z5761 u36 36),Z1541,Z1541⟩,⟨Z2465,(R Z7351 u119 119),Z2465,Z2465⟩,(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3315 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z4648,Z910,Z910⟩,⟨(R u27 Z1571 27),Z5872,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R Z7393 u119 119),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z381 72),Z3589,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1095,(R Z5013 u36 36),Z1095,Z1095⟩,⟨(R (R Z1868 u98 98) u108 108),Z6658,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2753,(R Z7564 u119 119),Z2753,Z2753⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R Z1249 u120 120),Z5177,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6891 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2947 57),Z7773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z752,(R Z4331 u36 36),Z752,Z752⟩,⟨(R u85 Z1481 85),Z5535,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2381,Z7035,Z2381,Z2381⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4905,Z934,Z934⟩,⟨Z1626,(R Z6094 u119 119),Z1626,Z1626⟩,⟨(R Z2590 u98 98),(R (R Z7447 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u72 Z397 72),Z3647,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u85 Z1127 85),Z5065,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z6771,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2807 56),(R Z7665 u119 119),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R Z1354 u74 74),(R Z5330 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2230 44),Z6942,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),Z7814,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,Z4424,Z783,Z783⟩,⟨Z1510,(R Z5608 u36 36),Z1510,Z1510⟩,⟨Z2427,(R (R Z7132 u34 34) u98 98),Z2427,Z2427⟩,Z3208⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1651,(R (R Z6454 u34 34) u98 98),Z1651,Z1651⟩,⟨(R u56 Z2648 56),(R Z7481 u119 119),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u10 Z471 10),Z3749,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨(R u37 Z1972 37),Z6823,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2869 56),Z7719,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z687,Z4156,Z687,Z687⟩,⟨(R u91 Z1387 91),Z5394,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z6986,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z809,Z4504,Z809,Z809⟩,⟨Z1529,Z5718,Z1529,Z1529⟩,⟨Z2444,Z7308,Z2444,Z2444⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3515,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1033,Z4964,Z1033,Z1033⟩,⟨(R Z1788 u36 36),(R (R Z6552 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,(R Z7520 u119 119),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5139,Z1206,Z1206⟩,⟨(R u72 Z2055 72),Z6852,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2929 57),(R (R Z7755 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4264,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1421 91),Z5463,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),Z7010,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4572 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1545,(R Z5772 u36 36),Z1545,Z1545⟩,⟨Z2475,(R (R Z7357 u34 34) u98 98),Z2475,Z2475⟩,(R u56 Z3282 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33593 ok33593)
