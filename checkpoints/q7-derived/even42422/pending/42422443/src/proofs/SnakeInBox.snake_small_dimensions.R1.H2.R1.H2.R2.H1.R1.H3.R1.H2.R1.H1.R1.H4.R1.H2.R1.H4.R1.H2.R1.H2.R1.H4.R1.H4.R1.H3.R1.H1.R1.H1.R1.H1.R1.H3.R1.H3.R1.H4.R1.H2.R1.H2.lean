import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s34632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 1062927584633323534) (lf 57349)) (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 9150593961442522431532) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 122053777408068) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1206988891270258698) (lf 3342685) (lf 8781541976481743814682) (lf 1206988891270258698)) (node (lf 11363716799950966136882) (lf 900822190256504856) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054855) (lf 9150611983537613340730) (lf 6376054855) (lf 6376054855)) (node (lf 1007715) (lf 8707502788712033533960) (lf 1007715) (lf 1007715))) (node (node (lf 1261038683667218440) (lf 1008913529116033048) (lf 130857453863016) (lf 1261038683667218440)) (node (lf 1548349) (lf 8264979100320919928860) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 936823494652878856) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 8781695088973470040072) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592719) (lf 1008913530592428078) (lf 1062971565098647620) (lf 122608365592719)) (node (lf 17114325151) (lf 9150620975343705309214) (lf 17114325151) (lf 17114325151)) (node (lf 15638241507) (lf 1153019921233346586) (lf 15638241507) (lf 15638241507)) (node (lf 14167680482238421467232) (lf 8707754992490189996044) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1597587) (lf 3359031) (lf 8707854072781503954958) (lf 1597587)) (node (lf 26941189316623) (lf 1135032459752079460) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 8486340039101441851438) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 1062958375723958342) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 3539303) (lf 11811717168) (lf 1171593)) (node (lf 974911) (lf 9150548914451132366872) (lf 974911) (lf 974911)) (node (lf 8120885273) (lf 9371954901322555981888) (lf 8120885273) (lf 8120885273)) (node (lf 1859763) (lf 129751499767816) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 8191246178216592326704) (lf 120409073901723)) (node (lf 68723839311901) (lf 8412679153700431380508) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579599) (lf 12013633548) (lf 140202699579599) (lf 140202699579599)) (node (lf 114852675792889672658288700) (lf 8781289767206029213708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1008911880251736216) (lf 878307492936286266) (lf 8707854103567829532742) (lf 1008911880251736216)) (node (lf 17248559293) (lf 8486340035802906968104) (lf 17248559293) (lf 17248559293)) (node (lf 128108608413863) (lf 13960110160) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249018049) (lf 8781650055176219508748) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 108861986488346) (lf 10134560903)) (node (lf 26941189365801) (lf 7822122132363240767512) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 7084387492795500675124) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1062971565098647603) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 3424627) (lf 130854501072956) (lf 1269907)) (node (lf 2023591) (lf 8412426952121298173980) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 1144040762612105318) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 8781496930589865377800) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 1026907585788018718) (lf 8781650074967428808752) (lf 12684861595)) (node (lf 106115557138605) (lf 9372080982320913285148) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321745) (lf 9529876494) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131228) (lf 114358605185036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125356406571176) (lf 1026926277485690944) (lf 8560289163674697580624) (lf 125356406571176)) (node (lf 127008023060679) (lf 9298185926231953539112) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598295080) (lf 846773490995847216) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3326217) (lf 96766553096206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3244363) (lf 846761396904886298) (lf 11342520455)) (node (lf 12953460909) (lf 6641584554839210524696) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 9298167918430513791028) (lf 14698586323) (lf 14698586323)) (node (lf 17248919761) (lf 630578719186059272) (lf 17248919761) (lf 17248919761))) (node (node (lf 116560313417874) (lf 3539325) (lf 140750776959046) (lf 116560313417874)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 630578718045208584) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034793) (lf 8117504215927661133832) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730829) (lf 1134999474403246120) (lf 999907975236206660) (lf 121508719730829)) (node (lf 4362592287) (lf 8264979101420431556638) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 1112518859862933518) (lf 6778806307) (lf 6778806307)) (node (lf 9445881521099734106334) (lf 7305757406889440149516) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786663433) (lf 136352864755832) (lf 9445804943405474496604) (lf 26940786663433)) (node (lf 127557309112456) (lf 9298023798844391161900) (lf 127557309112456) (lf 127557309112456)) (node (lf 1925227) (lf 1112518862144634928) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 8191147080333092323342) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 8191246159524894654478) (lf 90119)) (node (lf 59927477723149) (lf 1026943873429831776) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 9150611975841031946284) (lf 1925259) (lf 1925259)) (node (lf 1639378441399468076) (lf 129749620391987) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 918828892453707914) (lf 3342687) (lf 8707800036183045177370) (lf 918828892453707914)) (node (lf 12685090997) (lf 8486340027006813945880) (lf 12685090997) (lf 12685090997)) (node (lf 118211661586583) (lf 1008916280579457088) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 693629113969360904) (lf 2023669) (lf 2023669))) (node (node (lf 1253513) (lf 1135014318682636312) (lf 8117414165925346115632) (lf 1253513)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 990866690986631176) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 9445804897225986129928) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100797081) (lf 1135002772938129454) (lf 1071984262045827140) (lf 15100797081)) (node (lf 35738222010417) (lf 900814494748737576) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 12616958003) (lf 16443613413) (lf 16443613413)) (node (lf 14167680481138641207360) (lf 8191291194421656813580) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 8707863079980758712334) (lf 4630585349)) (node (lf 61027123585039) (lf 1135033563021803622) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449862223) (lf 1008916279371497518) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182190) (lf 1153057307581481030) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155209) (lf 3178861) (lf 122057602613296) (lf 1155209)) (node (lf 1515699) (lf 9150593950447406153752) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 1144030867007455316) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 7305703361494888349704) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 1116978478823964700) (lf 9445624775231123537968) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 8412724189696705167388) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 98415686483980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768221) (lf 6936669403027247153164) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1859747) (lf 1026922978950807610) (lf 8707863110767084290118) (lf 1859747)) (node (lf 565315) (lf 9150449844055423057960) (lf 565315) (lf 565315)) (node (lf 9076870068535266394310) (lf 14898937907) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 9445795892225754628108) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 129752707727386) (lf 11208351879)) (node (lf 1369121227842879528) (lf 8486204919017992585240) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580942) (lf 8486340042399976734772) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936173) (lf 1071984266676387944) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161240211) (lf 3375481) (lf 14764703812) (lf 14161240211)) (node (lf 3825639465) (lf 6862945485923151052828) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 9150548947436481200212) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 999873890375729160) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345243) (lf 1134993976845107230) (lf 891816085010546748) (lf 14832345243)) (node (lf 103915996946589) (lf 7895981169550786134046) (lf 103915996946589) (lf 103915996946589)) (node (lf 12987084341976450695248) (lf 78069889392654) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872510601273245884) (lf 129751768203276) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6912548903) (lf 1135012668542779456) (lf 8707908152260916215888) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 900815594528817196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 891811144321777712) (lf 15638257865) (lf 15638257865)) (node (lf 3260685) (lf 114358739402766) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 8781496940485470027802) (lf 110512261243017)) (node (lf 1450153) (lf 9150341748868272947224) (lf 1450153) (lf 1450153)) (node (lf 8043744303020015894674) (lf 9298023806540972556346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248886961) (lf 8190984947447971807240) (lf 17248886961) (lf 17248886961))) (node (node (lf 5838675991) (lf 3539327) (lf 129756331606096) (lf 5838675991)) (node (lf 16711622825) (lf 9150368772665060474908) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 806222407751811080) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445854497302812360888) (lf 8781587002582412951560) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613777399830) (lf 837764098019508268) (lf 1153030364848504900) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 1008916278297755678) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 10335182874) (lf 15504007331) (lf 15504007331)) (node (lf 9408965512754617893054) (lf 8781496932788888633356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10920940896786378440712) (lf 139651399639166) (lf 9445795937305731367006) (lf 10920940896786378440712)) (node (lf 647179) (lf 1008916279237279788) (lf 647179) (lf 647179)) (node (lf 7449960547) (lf 103362079522876) (lf 7449960547) (lf 7449960547)) (node (lf 3490077) (lf 846754799835119630) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 9445624756539425865742) (lf 1138823)) (node (lf 15906250925) (lf 1135030259721961483) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 6862999539014284247086) (lf 15906611405) (lf 15906611405)) (node (lf 15906676941) (lf 140749501890628) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593097067773902854) (lf 3375461) (lf 8560280126788628873242) (lf 9961593097067773902854)) (node (lf 16443220149) (lf 1008916277895102488) (lf 16443220149) (lf 16443220149)) (node (lf 1108003719927611542) (lf 1135017070146060352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 96766150443016) (lf 2007219) (lf 2007219))) (node (node (lf 17044376608787) (lf 783712106397941788) (lf 936845484885573680) (lf 17044376608787)) (node (lf 33539064438813) (lf 1008916278163537948) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424395685918) (lf 1112516660436992008) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2072701) (lf 6936615359831718608908) (lf 2072701) (lf 2072701))) (node (node (lf 12953297049) (lf 878307492533633076) (lf 8117504250012521594950) (lf 12953297049)) (node (lf 11806492703664705601592) (lf 6862972514117985091624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029942616135) (lf 557107) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 9445669791436188024844) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 8781695092272004923406) (lf 1543577607)) (node (lf 131403384938639) (lf 1144050657881211000) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 1144024268192858158) (lf 14966989007) (lf 14966989007)) (node (lf 17114718443) (lf 999913474472263760) (lf 17114718443) (lf 17114718443))) (node (node (lf 14027202701) (lf 3309933) (lf 140749300564016) (lf 14027202701)) (node (lf 2023609) (lf 9298185917435860516888) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 1144031966519083094) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 8560081958509419560968) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 810734803673841694) (lf 8707800048277673082928) (lf 51129237069837)) (node (lf 95509714830349899516968988) (lf 9371954881531346681884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 990868890009886732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8559982881516640485388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369412771) (lf 1135014320964337722) (lf 9445777909713082318918) (lf 15369412771)) (node (lf 1859779) (lf 1035937876733116456) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 15838576691) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326211) (lf 6936669404126758780942) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 792718201376342042) (lf 7305658333200028598407)) (node (lf 106114751783081) (lf 6420178589958019465240) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712335) (lf 9298023803242437673012) (lf 1712335) (lf 1712335)) (node (lf 16040927441) (lf 1112519965682810988) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295670931) (lf 3473785) (lf 15972810820) (lf 14295670931)) (node (lf 4362543129) (lf 8486258964412544385052) (lf 4362543129) (lf 4362543129)) (node (lf 51133398294557) (lf 9150621011627589025888) (lf 51133398294557) (lf 51133398294557)) (node (lf 1040503) (lf 1152996279988027400) (lf 1040503) (lf 1040503))) (node (node (lf 1548445) (lf 783718703467708456) (lf 8117459208518689669180) (lf 1548445)) (node (lf 9298023808194401697964) (lf 8264925058224903012382) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 891811142040076302) (lf 15101321425) (lf 15101321425)) (node (lf 115457138711704186634616894) (lf 792710504794947596) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503532199) (lf 116561655914580) (lf 8560289170271767347292) (lf 15503532199)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 990888681219186736) (lf 15638241449) (lf 15638241449)) (node (lf 3211535) (lf 129751902421006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122891) (lf 3293521) (lf 999883785980379162) (lf 122891)) (node (lf 483379) (lf 6862972505321892069400) (lf 483379) (lf 483379)) (node (lf 6241820741) (lf 1144024268998164538) (lf 6241820741) (lf 6241820741)) (node (lf 1153052362330144944) (lf 9445363544462503018504) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671562903) (lf 810731505138958360) (lf 127558113624156) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 7896017197248293535772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 9127780360) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 8707854069482969071624) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 1008900883859898412) (lf 1071971067906097220) (lf 12819095707)) (node (lf 12953575599) (lf 9150548917749667250206) (lf 12953575599) (lf 12953575599)) (node (lf 57731139264581) (lf 1112485875318915098) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023841345) (lf 999876089398984716) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12416589993) (lf 1008922877850550356) (lf 12416589993) (lf 12416589993)) (node (lf 1679555) (lf 1135017068803883052) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 999902477677985843) (lf 15906726115) (lf 15906726115)) (node (lf 3490079) (lf 8560136005003482988558) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 8707800029585975410702) (lf 1204363)) (node (lf 15906218125) (lf 1144037459983581280) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 900822191732899886) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 990900775847247923) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745353871) (lf 3359079) (lf 8781713113267584204826) (lf 11745353871)) (node (lf 466983) (lf 8265096191712208519192) (lf 466983) (lf 466983)) (node (lf 8120885333) (lf 8412724209487914467392) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 114358336749576) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 109961632899100) (lf 1062946276330995760) (lf 85232590831888008332066826)) (node (lf 35738221977629) (lf 1144024266984898588) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 1153019920025387016) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 8117206980551277395980) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1581209) (lf 1116999922052169780) (lf 8781587036667273412678) (lf 1581209)) (node (lf 17248559295) (lf 6862999535715749363752) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 13288128563) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 8781641047976964751372) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9445804900524521013262) (lf 2617368583)) (node (lf 1071953480082833550) (lf 6198808653873847435288) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040845519) (lf 9371954891426951331886) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 1153035862407045200) (lf 17114718415) (lf 17114718415))) (node (node (lf 1712305) (lf 3285391) (lf 120958896275516) (lf 1712305)) (node (lf 1564839) (lf 6641539521041959993372) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 1035953272043389028) (lf 8255135771) (lf 8255135771)) (node (lf 7852433461) (lf 7305757404690416893960) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279072875734867994) (lf 109964250300446) (lf 8707854091473201627184) (lf 1279072875734867994)) (node (lf 103916399665325) (lf 9150620974244193681436) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 1112518859728715788) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527069) (lf 96766418878476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98967590600866) (lf 954870336271843392) (lf 8560280156475442823248) (lf 98967590600866)) (node (lf 1630279) (lf 8486511172588747358248) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 15973376110) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178761) (lf 8559982882616152113166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188963496369373188) (lf 3293511) (lf 8191147086930162090010) (lf 1188963496369373188)) (node (lf 1450159) (lf 8412426949922274918424) (lf 1450159) (lf 1450159)) (node (lf 1843409) (lf 8265096207105371308084) (lf 1843409) (lf 1843409)) (node (lf 16040730801) (lf 5682227753418909384712) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295670941) (lf 3375485) (lf 122059079008326) (lf 14295670941)) (node (lf 8120639513) (lf 8264916049926136627228) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 9150621013826612281444) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 8560181037701221892104) (lf 2089207) (lf 2089207))) (node (node (lf 14832607389) (lf 109964250382376) (lf 8781641074365243818044) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 8486313008707584557086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1112516660839645198) (lf 17248821469) (lf 17248821469)) (node (lf 141304358756543) (lf 8191147079233580695564) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503581351) (lf 125357748478052) (lf 8707908158857985982556) (lf 15503581351)) (node (lf 114362699792520) (lf 900825490133614636) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712016041) (lf 1044933531652653104) (lf 16712016041) (lf 16712016041)) (node (lf 3408153) (lf 792711604306575374) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1269899) (lf 3195229) (lf 1153006175592677402) (lf 1269899)) (node (lf 1532083) (lf 8264952076524132401176) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 8486511182484352008250) (lf 14832804051) (lf 14832804051)) (node (lf 1153051262549885104) (lf 639585918440816648) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14429708439) (lf 109964250251288) (lf 127558247841886) (lf 14429708439)) (node (lf 1126004373065261234) (lf 9150395794262824747036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 135798813392904) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833435) (lf 8707863076682223829000) (lf 8523833435) (lf 8523833435))) (node (node (lf 12819095695) (lf 864786795295408174) (lf 1062970465587003460) (lf 12819095695)) (node (lf 12819325087) (lf 9150593953745941037086) (lf 12819325087) (lf 12819325087)) (node (lf 64328477483077) (lf 990876586591281178) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889590881) (lf 7674737324360576057356) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15637881001) (lf 1008923973604081750) (lf 15637881001) (lf 15637881001)) (node (lf 1695939) (lf 8265105209906579554348) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 108859637678148) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3408169) (lf 936826793187901454) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 1071934784022282254) (lf 90117)) (node (lf 33538393350157) (lf 1144031962425442390) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 9298167914032467279916) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 127550328700979) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887652997285959254020) (lf 3162463) (lf 8117504225823265783834) (lf 9887652997285959254020)) (node (lf 1387172460663054386) (lf 7896044216647034552344) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 5839052823) (lf 9150620990736868098106) (lf 5839052823) (lf 5839052823)) (node (lf 1007699) (lf 8781289765007005958152) (lf 1007699) (lf 1007699))) (node (node (lf 1253527) (lf 1026904287253135384) (lf 140753058660456) (lf 1253527)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 936847137911209992) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 9445777875628221857800) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302685) (lf 1026916381881040942) (lf 1071978764487606340) (lf 1302685)) (node (lf 9371810785588751483038) (lf 9298194927933650157598) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676963) (lf 1153057304628690970) (lf 15906676963) (lf 15906676963)) (node (lf 14167680482238421467200) (lf 8781541968785162420236) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 1597603) (lf 3408183) (lf 8781641049076476379150) (lf 1597603)) (node (lf 34637904994319) (lf 1135032463510175844) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989319) (lf 9150422825756193669166) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 1071965570347876403) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879440521) (lf 3228009) (lf 108863462883376) (lf 11879440521)) (node (lf 974887) (lf 9298122867041077215256) (lf 974887) (lf 974887)) (node (lf 8120967253) (lf 9298276011418640646208) (lf 8120967253) (lf 8120967253)) (node (lf 1728691) (lf 130851011411976) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1026906486276390940) (lf 8560181059691454447664) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 8486466129995403804700) (lf 33538661785629) (lf 33538661785629)) (node (lf 122609976598687) (lf 16577036300) (lf 122609976598687) (lf 122609976598687)) (node (lf 114852675792889672121417788) (lf 9445372553860781031436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1335331) (lf 109963646165050) (lf 8781641079862801956934) (lf 1335331)) (node (lf 17248559289) (lf 9150422822457658785832) (lf 17248559289) (lf 17248559289)) (node (lf 131407143526599) (lf 16577593424) (lf 131407143526599) (lf 131407143526599)) (node (lf 17248821441) (lf 9445732841830971326476) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 114359544709146) (lf 11208302727)) (node (lf 35737416622125) (lf 7895909108658213191704) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 900822192135553076) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773255855) (lf 1071978769118249054) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1728659) (lf 3473779) (lf 140750105870396) (lf 1728659)) (node (lf 9076653869361316282518) (lf 9150296715071022415900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 1144050658216755320) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 891787497708224520) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345243) (lf 1035935127282958366) (lf 8707908134668730171440) (lf 14832345243)) (node (lf 139101174472885) (lf 6862945487022662680606) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838173) (lf 12013649934) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131196) (lf 120955675049996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 1035935129564659776) (lf 8707863116264642429008) (lf 1368103)) (node (lf 118210990497927) (lf 9150620980841263448104) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257893) (lf 1112492473865175088) (lf 15638257893) (lf 15638257893)) (node (lf 3178765) (lf 103363622961166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342651529) (lf 3260747) (lf 8117414153830718210074) (lf 11342651529)) (node (lf 1450157) (lf 6862945483724127797272) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 9150620987438333214772) (lf 14698602707) (lf 14698602707)) (node (lf 17248919729) (lf 7305541231908302716936) (lf 17248919729) (lf 17248919729))) (node (node (lf 116560313417880) (lf 3359103) (lf 120960238452816) (lf 116560313417880)) (node (lf 12953526441) (lf 900815593455075356) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 806221308240166920) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034745) (lf 8191291192222633558024) (lf 8658034745) (lf 8658034745))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 1044943972181000260) (lf 1302559)) (node (lf 8523358271) (lf 8412553054010376405022) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 1071955127135223822) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 8117414146134136815628) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31339370061833) (lf 136352865214584) (lf 8707908159957497610334) (lf 31339370061833)) (node (lf 647235) (lf 9371810775139363586092) (lf 647235) (lf 647235)) (node (lf 7449976939) (lf 1071955129416925232) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 8560081961807954444302) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 8560181040999756775438) (lf 155655)) (node (lf 1351139265865973805) (lf 1035951072684589152) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 8634058124478226382986) (lf 9298276000423524368428) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980484331) (lf 129750358917188) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3408225) (lf 8781587012478017601562) (lf 1171471)) (node (lf 1515701) (lf 9150422813661565763608) (lf 1515701) (lf 1515701)) (node (lf 122609976533143) (lf 1026930679088971840) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 7674539163777948139528) (lf 2056437) (lf 2056437))) (node (node (lf 1515673) (lf 711654512359882780) (lf 8191201142220318539824) (lf 1515673)) (node (lf 33539064504365) (lf 9150449837458353291292) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 999873890375589896) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846250171) (lf 5682236762817187397644) (lf 16846250171) (lf 16846250171))) (node (node (lf 1581215) (lf 1135014320159031342) (lf 1153049056546455620) (lf 1581215)) (node (lf 70922862567473) (lf 8264916056523206393896) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 12617932860) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002361) (lf 8560226075896518934540) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 8781650056275731136526) (lf 4630618117)) (node (lf 11142112670088899641358) (lf 1135043454868357240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 1026930677881012270) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 990906273405468723) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026907785) (lf 3195245) (lf 127555160834096) (lf 14026907785)) (node (lf 1564857) (lf 9298167903037351002136) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272724) (lf 1008923977697722454) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131109) (lf 7674638242969750470664) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1116999920441557020) (lf 8117504237917893689392) (lf 8043618172539877081226)) (node (lf 95507501207548606221221916) (lf 8486511165991677591580) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 135799081828364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180253) (lf 7305604284502109274124) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11611218083) (lf 1116994971498381370) (lf 8781650087062056714310) (lf 11611218083)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 9076870068535266394278) (lf 15570722920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 9445804899425009385484) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 130852219371546) (lf 13355835527)) (node (lf 1369129474381430828) (lf 9150287705672744402968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580942) (lf 9150422829054728552500) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960209) (lf 1071984262649856104) (lf 16040960209) (lf 16040960209))) (node (node (lf 14295441555) (lf 3408249) (lf 14898937924) (lf 14295441555)) (node (lf 3825639449) (lf 900812294920142876) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 9150593983432754987092) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 1044909887320522760) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230797) (lf 1144001176099864606) (lf 990895278289092668) (lf 121506572230797)) (node (lf 139100905971885) (lf 8264916051025648255006) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212113) (lf 98415820701710) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089087) (lf 130851279847436) (lf 2089087) (lf 2089087))) (node (node (lf 6912598055) (lf 1135014321366990912) (lf 8781713142954398154832) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 8486285994806401679404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 1112497971423395888) (lf 15638257833) (lf 15638257833)) (node (lf 3293453) (lf 120955809267726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502150) (lf 3211601) (lf 891797393312874522) (lf 900812294652502150)) (node (lf 1581233) (lf 7822194189957278826520) (lf 1581233) (lf 1581233)) (node (lf 1744981) (lf 1008916280176803898) (lf 1744981) (lf 1744981)) (node (lf 15638077617) (lf 8559919828922833928200) (lf 15638077617) (lf 15638077617))) (node (node (lf 2080563219) (lf 3277185) (lf 130855843250256) (lf 2080563219)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 693629112828510216) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284664) (lf 9445669789237164769288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613777367054) (lf 864785695783780396) (lf 999913472794427460) (lf 10551960982613777367054)) (node (lf 8523341871) (lf 1144024267119116318) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 12013748250) (lf 15772442787) (lf 15772442787)) (node (lf 2105473) (lf 891789696731480076) (lf 2105473) (lf 2105473))) (node (node (lf 11342766217) (lf 139651400097918) (lf 9445804944504986124382) (lf 11342766217)) (node (lf 876635) (lf 1026930677746794540) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 990895278289027123) (lf 8255299691) (lf 8255299691)) (node (lf 3359007) (lf 7305757407988951777294) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 8117504219226196017166) (lf 1204359)) (node (lf 130304812916909) (lf 1135030260728823904) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738445) (lf 900818893197967406) (lf 14832738445) (lf 14832738445)) (node (lf 15906676909) (lf 140754065293380) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105863866925062) (lf 3391845) (lf 8781641055673546145818) (lf 9961593105863866925062)) (node (lf 16443220149) (lf 1117002668952191000) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553853078) (lf 1144024269400817728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 103363220307976) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 810733704162213916) (lf 990888681219326000) (lf 32437673631771)) (node (lf 68723570860077) (lf 1035937875927810076) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 1062947927477813256) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889558125) (lf 639588117464072204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1581213) (lf 109964250480692) (lf 8191291226307494019142) (lf 1581213)) (node (lf 11806492703664705601584) (lf 8264925063722461151272) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108203214782563847118798886) (lf 1466436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249067233) (lf 8191345237617185357836) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 9445777878926756741134) (lf 2617319431)) (node (lf 131404458745999) (lf 1144052853146370172) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 8486511175887282241582) (lf 14966972615) (lf 14966972615)) (node (lf 17114718439) (lf 1071971067906097203) (lf 17114718439) (lf 17114718439))) (node (node (lf 1450121) (lf 3342701) (lf 12617023548) (lf 1450121)) (node (lf 1564851) (lf 9150620972045170425880) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1117015866312949856) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 8707655911099364409352) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569883) (lf 837756401438113822) (lf 8781587024572645507120) (lf 51131384569883)) (node (lf 106115557187765) (lf 8486529180390187106332) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 990890333708189708) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 8707556834106585333772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12148121769) (lf 1144021520219095098) (lf 8781713137456840015942) (lf 12148121769)) (node (lf 1459221260487139394) (lf 1117002670025932840) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 15839158380) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 693632412504244238) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3211591) (lf 7305703371390492999706) (lf 1122313)) (node (lf 11879702697) (lf 6641539518842936737816) (lf 11879702697) (lf 11879702697)) (node (lf 1712333) (lf 1008916279774150708) (lf 1712333) (lf 1712333)) (node (lf 16040927409) (lf 1153051258992459884) (lf 16040927409) (lf 16040927409))) (node (node (lf 12147990681) (lf 3539321) (lf 17180917828) (lf 12147990681)) (node (lf 8120705081) (lf 9150341751067296202780) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 9298276029010826690656) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 7674737322161552801800) (lf 974951) (lf 974951))) (node (node (lf 1810589) (lf 864783496760524840) (lf 8560181066288524214332) (lf 1810589)) (node (lf 9298023808194401697948) (lf 6862999530218191224862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17248821471) (lf 1112497969141694478) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985951) (lf 7305703363693911605260) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11745419427) (lf 117661167542358) (lf 8707863122861712195676) (lf 11745419427)) (node (lf 114912455614601) (lf 9297969755648862617644) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 999895880608145456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244303) (lf 130851414065166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 3342673) (lf 1044919782925172762) (lf 221195)) (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 7852433477) (lf 8486457139288823463994) (lf 7852433477) (lf 7852433477)) (node (lf 1071986469257216176) (lf 78074452492296) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14429659287) (lf 837753102903230488) (lf 129757136912476) (lf 14429659287)) (node (lf 105016045559963) (lf 8264952078723155656732) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 16577003528) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 8781641045777941495816) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966579355) (lf 1008913530458210348) (lf 1153035862406725700) (lf 14966579355)) (node (lf 12953575583) (lf 9298122870339612098590) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 846761396367941658) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808609) (lf 1044912086343778316) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11879653513) (lf 1026937272601968724) (lf 11879653513) (lf 11879653513)) (node (lf 1794253) (lf 1144024268058640428) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1071960077420576828) (lf 16846266603) (lf 16846266603)) (node (lf 3359011) (lf 8707709957593427836942) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1335435) (lf 3473717) (lf 9445669792535699652622) (lf 1335435)) (node (lf 130304812884109) (lf 1144037463741677664) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 7822257252446690033710) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590605) (lf 1112510067527876678) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600842271574514024582) (lf 3408231) (lf 9445795899922336022554) (lf 7600842271574514024582)) (node (lf 516147) (lf 9150539907251877609496) (lf 516147) (lf 516147)) (node (lf 5839167513) (lf 8486511185782886891584) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 120955406614536) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 109964250284060) (lf 1071953475719954480) (lf 85232590957989897477251082)) (node (lf 68723839311925) (lf 8265096193911231774748) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 806222408020246540) (lf 140202833862863) (lf 140202833862863)) (node (lf 68726792364093) (lf 8190993956846249820172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1843353) (lf 1135014320561684532) (lf 9445669823322025230406) (lf 1843353)) (node (lf 12953559225) (lf 8486313014205142695976) (lf 12953559225) (lf 12953559225)) (node (lf 128108608643271) (lf 13289021510) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 9445723834631716569100) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 96767358402586) (lf 4764852231)) (node (lf 1071961176731410574) (lf 6420169582758764707864) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966972559) (lf 8486529190285791756334) (lf 14966972559) (lf 14966972559)) (node (lf 17114718383) (lf 1071977669606621276) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489046913160) (lf 3309935) (lf 122058407919676) (lf 936845489046913160)) (node (lf 1564823) (lf 6862900449926877265948) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 1117018065336205412) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 8117414143935113560072) (lf 16980582645) (lf 16980582645))) (node (node (lf 1279072875734867980) (lf 963857191004717086) (lf 8781641067768174051376) (lf 1279072875734867980)) (node (lf 103916399665309) (lf 9298194926834138529820) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 1071955127001006092) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 103363488743436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125355869667490) (lf 963877535526600768) (lf 8707854109065387671632) (lf 125355869667490)) (node (lf 12027736550504854511682) (lf 9150593959243499175976) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500738601) (lf 17180917811) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211529) (lf 8707556835206096961550) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972292462395396) (lf 3342663) (lf 8560081968405024210970) (lf 1188972292462395396)) (node (lf 106114751766697) (lf 8486213926217247342616) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 17248919785) (lf 76974940848136) (lf 17248919785) (lf 17248919785))) (node (node (lf 98966516727954) (lf 3391869) (lf 127556637229126) (lf 98966516727954)) (node (lf 12953526453) (lf 9150359765465805717532) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 9298276031209849946212) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 8707754990291166740488) (lf 2023655) (lf 2023655))) (node (node (lf 12684861581) (lf 1026913083346157608) (lf 8707863105269526151228) (lf 12684861581)) (node (lf 1564735) (lf 9150395795362336374814) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 1062927584633184270) (lf 17248821457) (lf 17248821457)) (node (lf 140204578824415) (lf 8560081960708442816524) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503515783) (lf 125357748936804) (lf 8781695135152958406748) (lf 15503515783)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638012073) (lf 1044931878560006192) (lf 15638012073) (lf 15638012073)) (node (lf 3473689) (lf 7305703364793423233038) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1155085) (lf 3244381) (lf 7674737332057157451802) (lf 1155085)) (node (lf 1466531) (lf 8412526029114077249560) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 9150593969139103825978) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 8117206978352254140424) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 954870333587488792) (lf 129757271130206) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 9297969746852769595420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 891787497708085256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8255266875) (lf 8781650052977196253192) (lf 8255266875) (lf 8255266875))) (node (node (lf 14966579343) (lf 878307492130979886) (lf 1071977664975962180) (lf 14966579343)) (node (lf 17114325179) (lf 9298167906335885885470) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 999883785980239898) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590849) (lf 8117459182130410602508) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15637749897) (lf 1008923977362178134) (lf 15637749897) (lf 15637749897)) (node (lf 1794255) (lf 9371909854331165917228) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 135802974158916) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 990869989521653774) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 1152999578522910734) (lf 155653)) (node (lf 59927477755949) (lf 1144031966183538774) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 9371954890327439704108) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 127551335628868) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11611119757) (lf 3277151) (lf 8191291202118238208026) (lf 11611119757)) (node (lf 1387172460931489842) (lf 8264979098121896673304) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 122609976631495) (lf 9298276008120105762874) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007667) (lf 84671522357256) (lf 1007667) (lf 1007667))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 130857722298476) (lf 10268893321)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 936823497270362120) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 8781713103371979554824) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302681) (lf 1116988374428614702) (lf 1153043558988234820) (lf 1302681)) (node (lf 1581121) (lf 9298275992726942973982) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 11811577904) (lf 15906709733) (lf 15906709733)) (node (lf 14167680482238421270592) (lf 9445624755439914237964) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 873787397950750854) (lf 3424567) (lf 9445723835731228196878) (lf 873787397950750854)) (node (lf 61026184060943) (lf 1144039659006836836) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 900825490267832366) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 1071965570952183878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1450127) (lf 3309929) (lf 114361021104176) (lf 1450127)) (node (lf 974871) (lf 8412724187497681911832) (lf 974871) (lf 974871)) (node (lf 6510256153) (lf 9372062987713613070400) (lf 6510256153) (lf 6510256153)) (node (lf 9224480056518695862450) (lf 140746616209416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 1035913685531148316) (lf 8707755012281399296048) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 9150548916650155622428) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 1112485874379390988) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852565098911132447113276) (lf 84671790792716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1306097771362959395) (lf 1008908580441292858) (lf 9445723866517553774662) (lf 1306097771362959395)) (node (lf 17248559281) (lf 900825489865179176) (lf 17248559281) (lf 17248559281)) (node (lf 131407143526567) (lf 14764703795) (lf 131407143526567) (lf 131407143526567)) (node (lf 9482770506747171569856) (lf 8781695091172493295628) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 120956614574106) (lf 13355786375)) (node (lf 35737416622121) (lf 8264843990133075312664) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 7822257255745224917044) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 1062977062656868403) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 3539315) (lf 13288128580) (lf 10403111059)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 1144052857240010876) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 936823494653018120) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361549) (lf 1116979578335592478) (lf 8781695110963702595632) (lf 10537361549)) (node (lf 106115557073053) (lf 8264898036627138740254) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 1112485874513608718) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 122055186694156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751782947) (lf 1116998270033264704) (lf 8781650092559614853200) (lf 2751782947)) (node (lf 127008023044231) (lf 9298275998224501112872) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659625) (lf 98418102403120) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195149) (lf 9530015758) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490135177) (lf 3293515) (lf 8560136011600552755226) (lf 13490135177)) (node (lf 12953460905) (lf 8264898033328603856920) (lf 12953460905) (lf 12953460905)) (node (lf 14430134419) (lf 9298276004821570879540) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 7674476113383164837896) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 3383707) (lf 122059750096976) (lf 1237015)) (node (lf 16711688377) (lf 7895990175650529263644) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 630578722608611336) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 8560226073697495678984) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 783720902490964012) (lf 1062958370958917700) (lf 52228882915343)) (node (lf 4228341807) (lf 8486340030305348829214) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 1153019920428040206) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099733975230) (lf 8560136003903971360780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128457) (lf 138551888011388) (lf 8781695136252470034526) (lf 57727649128457)) (node (lf 745551) (lf 954873083708735532) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 1112519961656279088) (lf 7315742819) (lf 7315742819)) (node (lf 3391773) (lf 8707655914397899292686) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 8707754993589701623822) (lf 548871)) (node (lf 12685025453) (lf 1117015862219309152) (lf 12685025453) (lf 12685025453)) (node (lf 14832771277) (lf 9372062976718496792620) (lf 14832771277) (lf 14832771277)) (node (lf 15906726061) (lf 135805524607044) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789794823) (lf 3514795) (lf 9445669799132769419290) (lf 43432789794823)) (node (lf 16443187381) (lf 9297996766251510611992) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568553951430) (lf 1035937878343729216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 8117261021547782684680) (lf 2007267) (lf 2007267))) (node (node (lf 12416393353) (lf 756690508633669660) (lf 8707709976285125509168) (lf 12416393353)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 999873892053663752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846119099) (lf 78074720927756) (lf 16846119099) (lf 16846119099))) (node (node (lf 1843359) (lf 1144009972192886830) (lf 1153051255569743940) (lf 1843359)) (node (lf 11806208975238779568176) (lf 8412490009113151242280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 12617441340) (lf 1892455) (lf 1892455)) (node (lf 17249067261) (lf 8707800028486463782924) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9445732842930482954254) (lf 1105927)) (node (lf 11142328850567662002214) (lf 1135043458626453624) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731087) (lf 1035937877135769646) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 990906275217506384) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1450125) (lf 3244397) (lf 129754184122416) (lf 1450125)) (node (lf 1515687) (lf 8486529178191163850776) (lf 1515687) (lf 1515687)) (node (lf 1549291054145634328) (lf 1117010368754810966) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131061) (lf 8117360100739585015816) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1134992877333479452) (lf 8191291214212866113584) (lf 1286173)) (node (lf 95509714830349899919687724) (lf 9150593952646429409308) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918371161129118) (lf 1112497969007476748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180221) (lf 7674539165976971395084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148088995) (lf 1116999922454822970) (lf 9445732873716808532038) (lf 12148088995)) (node (lf 1630403) (lf 1008916278968844328) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 15570231400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3252619) (lf 84671925010446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 140747824168986) (lf 13355901063)) (node (lf 1369129474381414440) (lf 9297861658262689251352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549364817) (lf 9297996781644673400884) (lf 22549364817) (lf 22549364817)) (node (lf 16040960177) (lf 1153049059969204328) (lf 16040960177) (lf 16040960177))) (node (node (lf 12147990675) (lf 3424633) (lf 15570108484) (lf 12147990675)) (node (lf 8120639541) (lf 8264898035527627112476) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298276040562678857908) (lf 1062924286098440200) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730843) (lf 1144021518340046878) (lf 1062952873400762428) (lf 121508719730843)) (node (lf 139100905971869) (lf 9371720695450234617886) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 78073312083982) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 140746884644876) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766243) (lf 1144019867797536832) (lf 9445795929609149972560) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 6862999537914772619308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 936845484885434416) (lf 16712016101) (lf 16712016101)) (node (lf 3326221) (lf 122055320911886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3244369) (lf 936833390257668122) (lf 1138699)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 1117002671233892410) (lf 5704933445) (lf 5704933445)) (node (lf 17248690353) (lf 8707493781512778776584) (lf 17248690353) (lf 17248690353))) (node (node (lf 2080563207) (lf 3309953) (lf 140751448047696) (lf 2080563207)) (node (lf 9150449853405299277976) (lf 7084360458003596869660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218701) (lf 9127223304) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933496) (lf 8191345235418162102280) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671579287) (lf 109962706640940) (lf 1044949469739221060) (lf 10671579287)) (node (lf 8523341855) (lf 8265096195010743402526) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 792718200235491354) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 936825693676273676) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15637749927) (lf 963886881576763476) (lf 9445804952201567518828) (lf 15637749927)) (node (lf 12175328519692063621130) (lf 1035937877001551916) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13355992209000642732130) (lf 990895284127760444) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3408159) (lf 8117414147233648443406) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 8191291195521168441358) (lf 1335431)) (node (lf 12684992653) (lf 1135030259721961539) (lf 12684992653) (lf 12684992653)) (node (lf 15906480269) (lf 8264952088618760306734) (lf 15906480269) (lf 15906480269)) (node (lf 16980484301) (lf 936857586157355078) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593105864873598986) (lf 3457381) (lf 9445723842328297963546) (lf 9961593105864873598986)) (node (lf 2007221) (lf 1144024266716463128) (lf 2007221) (lf 2007221)) (node (lf 9076798001593970114710) (lf 8265096213702441074752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 9127362568) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 837755301926486044) (lf 999895880608284720) (lf 50029859676187)) (node (lf 68723570860061) (lf 1117002669220626460) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 1112518859460280328) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492573) (lf 7305550241306580729868) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1843357) (lf 1026919680415924276) (lf 8560226107782356140102) (lf 1843357)) (node (lf 11806492703664571351088) (lf 9150368779262130241576) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 108203214755541699262988326) (lf 974916) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17249067201) (lf 8560280119092047478796) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 8781713106670514438158) (lf 4764803079)) (node (lf 855780697969049742) (lf 1144052856904466556) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714439) (lf 9150593962542034059310) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1071971068510322768) (lf 16040911055) (lf 16040911055))) (node (node (lf 1712265) (lf 3162479) (lf 108864268189756) (lf 1712265)) (node (lf 1466535) (lf 9298194924635115274264) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1135030264822464608) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 8781442887394336833544) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 864777999202385950) (lf 8191345257408394657840) (lf 51131384569869)) (node (lf 106115557187757) (lf 9150611967044938924060) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338141) (lf 999897532962947084) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653501) (lf 8781343810401557757964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15369412777) (lf 109964048818240) (lf 9445795924111591833670) (lf 15369412777)) (node (lf 1459212463387459588) (lf 1135017068535447592) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500755045) (lf 15838666860) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7305604285601620901902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164741) (lf 3227975) (lf 7674638252865355120666) (lf 22541666164741)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 15101206729) (lf 1135017069340753972) (lf 15101206729) (lf 15101206729)) (node (lf 17248936145) (lf 1153052358504087662) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295474329) (lf 3187075) (lf 114362497499206) (lf 14295474329)) (node (lf 3825541145) (lf 9297915703657241051164) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 9372063005305799114848) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8117459179931387346952) (lf 974935) (lf 974935))) (node (node (lf 12684861581) (lf 878307491728326696) (lf 8707755018878469062716) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 8264952079822667284510) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474257) (lf 1112511163281424398) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887647) (lf 7674638245168773726220) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15503515811) (lf 123158725222496) (lf 8781650099156684619868) (lf 15503515811)) (node (lf 128106595147913) (lf 7084387488397454164012) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 1112511165563125808) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293455) (lf 140747018862606) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155211) (lf 3490133) (lf 1062934181703090202) (lf 1155211)) (node (lf 417811) (lf 6862999526919656341528) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 8265105217603160948794) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153052362329948336) (lf 6493893499862860808200) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 130856648556636) (lf 10671546515)) (node (lf 138001528627387) (lf 8412526031313100505116) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265136760400524181660) (lf 1112485874110955528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615707) (lf 9445723832432693313544) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671546511) (lf 1026915282369413164) (lf 999920069864292420) (lf 10671546511)) (node (lf 17114341567) (lf 8412724190796216795166) (lf 17114341567) (lf 17114341567)) (node (lf 64328745951333) (lf 846761400327438362) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023808577) (lf 1062926485121695756) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15637815465) (lf 1117009268907638868) (lf 15637815465) (lf 15637815465)) (node (lf 1925325) (lf 8265096202707324796972) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 108856349327411) (lf 16040943843) (lf 16040943843)) (node (lf 3391779) (lf 8781496933888400261134) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 1597579) (lf 3506485) (lf 8191345238716696985614) (lf 1597579)) (node (lf 1062952877965025420) (lf 1035953267949748324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 8264979110216524578862) (lf 6376005711) (lf 6376005711)) (node (lf 139104127393965) (lf 1112511167039520838) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722761) (lf 3424615) (lf 9445804907121590779930) (lf 9597722761)) (node (lf 417815) (lf 9298113859841822457880) (lf 417815) (lf 417815)) (node (lf 8120967255) (lf 9150593972437638709312) (lf 8120967255) (lf 8120967255)) (node (lf 2056371) (lf 122054918258696) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 954848892238331932) (lf 7674737344151785357360) (lf 85232590957988797898440714)) (node (lf 35738221912093) (lf 9150539909450900865052) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 1112467182681440268) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 8559928838321111941132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15101075609) (lf 1144021519816441908) (lf 8191345269503022563398) (lf 15101075609)) (node (lf 12953559217) (lf 9150395800859894513704) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777095) (lf 16577511494) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249050849) (lf 8560289126291302236172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 103364428267546) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 6641530511643681980440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 9150620984139798331438) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 1153042462899437660) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3482023) (lf 127555966140476) (lf 1204243)) (node (lf 2023615) (lf 7895918118056491204636) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 1144039663100477540) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8560136001704948105224) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286299) (lf 1008893187278503966) (lf 8560289146082511536176) (lf 1286299)) (node (lf 139100906021045) (lf 9298275991627431346204) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 1153019920293822476) (lf 8657838175) (lf 8657838175)) (node (lf 139104664395965) (lf 9395798028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125356406538402) (lf 1008911878976176192) (lf 8781641085360360095824) (lf 125356406538402)) (node (lf 12027664488512300269574) (lf 9298167911833444024360) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621353597059760168) (lf 17181335680) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3227913) (lf 8781343811501069385742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052934) (lf 3162443) (lf 8707655920994969059354) (lf 1188972293469052934)) (node (lf 11879686313) (lf 9150296712871999160344) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 8486511179185817124916) (lf 6107603027) (lf 6107603027)) (node (lf 15906709713) (lf 6493884492663606050824) (lf 15906709713) (lf 15906709713))) (node (node (lf 116558702772370) (lf 3416479) (lf 129755660517446) (lf 116558702772370)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 9298276032309361573990) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 8781541966586139164680) (lf 2023639) (lf 2023639))) (node (node (lf 14832345229) (lf 1035935127954047016) (lf 936857579513495620) (lf 14832345229)) (node (lf 4362592315) (lf 9297969747952281223198) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 1062947927880466446) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824383) (lf 8707655913298387664908) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486285992611741450374) (lf 126457260105830) (lf 8781713149551467921500) (lf 8486285992611741450374)) (node (lf 127556839325832) (lf 8486367059599694495788) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835670185) (lf 1112516663121346608) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490073) (lf 7674638246268285353998) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1206980094170578948) (lf 3277149) (lf 8191246166121964421146) (lf 1206980094170578948)) (node (lf 1466515) (lf 8486313005409049673752) (lf 1466515) (lf 1466515)) (node (lf 134155184283858) (lf 9298167921729048674362) (lf 134155184283858) (lf 134155184283858)) (node (lf 958515) (lf 8190993954647226564616) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 963877532842246168) (lf 130856782774366) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 7084387479601361141788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 891787500996575240) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114833147) (lf 9445732839631948070920) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966841503) (lf 109962840858670) (lf 1153042459476590660) (lf 14966841503)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418583777378) (lf 1071941381091909658) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889394241) (lf 8191246158425383026700) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 128105521160329) (lf 1026938372113596502) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925327) (lf 8412724198492798189612) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 114361222430788) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522857) (lf 999877188910612494) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 8117459183229922230286) (lf 548869)) (node (lf 59926672416781) (lf 1026943869671735392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 8486529189186280128556) (lf 1794187) (lf 1794187)) (node (lf 1639378441399517228) (lf 135805256138820) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 13758734477) (lf 3318163) (lf 8560226083593100328986) (lf 13758734477)) (node (lf 12685090997) (lf 8412553050711841521688) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631447) (lf 963880284305670208) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 6493947543058389352456) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893321) (lf 1116999920173121560) (lf 140753327095916) (lf 10268893321)) (node (lf 35738222026781) (lf 900825489059872796) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 1112503466297262088) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816731) (lf 9445795890026731372552) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953313433) (lf 1116999921649516590) (lf 1062977062656868420) (lf 12953313433)) (node (lf 35738356260913) (lf 7084324435803647606824) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 12013928496) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238152835136) (lf 8117504218126684389388) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 872488965) (lf 3473719) (lf 8560289127390813863950) (lf 872488965)) (node (lf 61026049777679) (lf 1117019164512288870) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 8265006131814288850990) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 1153030368271532102) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1712271) (lf 3539307) (lf 120958090969136) (lf 1712271)) (node (lf 93696104730989123072213014) (lf 8486511163792654336024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120868889) (lf 9372081002112122585152) (lf 8120868889) (lf 8120868889)) (node (lf 2007157) (lf 792708305771692040) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539944263818) (lf 1035935127148740636) (lf 8781541988576371720240) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 9298122869240100470812) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 846775145632071692) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 6493947545257412608012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 1008913531397734458) (lf 8560289158177139441734) (lf 1368227)) (node (lf 9445602264933595545776) (lf 8265006128515753967656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 14765416540) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 8781713105571002810380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 127553684439066) (lf 10134610055)) (node (lf 35737416605737) (lf 8412417942723020161048) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549241934) (lf 8264979113515059462196) (lf 22549241934) (lf 22549241934)) (node (lf 16040960233) (lf 1062977063395098728) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161207443) (lf 3252619) (lf 13959299140) (lf 14161207443)) (node (lf 4362543157) (lf 6641584557038233780252) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 8265105231896812109908) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 990866690986770440) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861595) (lf 1116999920575774750) (lf 8781713125362212110384) (lf 12684861595)) (node (lf 139101174472877) (lf 9150341752166807830558) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838161) (lf 846775145766289422) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513899808129212) (lf 127552744914956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3154452519) (lf 1116999922857476160) (lf 9445732879214366670928) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 9372080988917983051816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 135801497747504) (lf 16712016103) (lf 16712016103)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490266249) (lf 3342667) (lf 8707709964190497603610) (lf 13490266249)) (node (lf 12953460905) (lf 8486258962213521129496) (lf 12953460905) (lf 12953460905)) (node (lf 14698569875) (lf 8265006138411358617658) (lf 14698569875) (lf 14698569875)) (node (lf 17248886993) (lf 8117197971152999383048) (lf 17248886993) (lf 17248886993))) (node (node (lf 2080579607) (lf 3408255) (lf 127557308317776) (lf 2080579607)) (node (lf 12416524441) (lf 8264925057125391384604) (lf 12416524441) (lf 12416524441)) (node (lf 123709890977949) (lf 1112466082901360648) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 8707800026287440527368) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10551816850382935736334) (lf 810742500255236140) (lf 1071965570347876420) (lf 10551816850382935736334)) (node (lf 4228341791) (lf 9150422816960100646942) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1153057303823384590) (lf 15772475619) (lf 15772475619)) (node (lf 9445881518900173848766) (lf 8707709956493916209164) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10920940896786848227366) (lf 138551888470140) (lf 8781713150650979549278) (lf 10920940896786848227366)) (node (lf 876623) (lf 963880282963492908) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 103358656905267) (lf 8255283307) (lf 8255283307)) (node (lf 3440925) (lf 8781442890692871716878) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 8781541969884674048014) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 1117015865977405536) (lf 11879686285) (lf 11879686285)) (node (lf 15906513101) (lf 9372080991117006307372) (lf 15906513101) (lf 15906513101)) (node (lf 16980484325) (lf 130853897093188) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 8191345245313766752282) (lf 9961448981879698046982)) (node (lf 1548469) (lf 963880281621315608) (lf 1548469) (lf 1548469)) (node (lf 1108007568553951382) (lf 1117002671636545600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 8707556831907562078216) (lf 2007251) (lf 2007251))) (node (node (lf 12416393353) (lf 774704907143184412) (lf 891809487940780080) (lf 12416393353)) (node (lf 68723570860085) (lf 9371810766343270563868) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 1044933528968298504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9372081034554964132026) (lf 6493893502061884063756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286297) (lf 1144021519413788718) (lf 1153052355081388100) (lf 1286297)) (node (lf 96718788228421268288241712) (lf 6641611585233067819048) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273482311) (lf 16577429564) (lf 57731273482311) (lf 57731273482311)) (node (lf 17249067257) (lf 8781587004781436207116) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 8707908115977032499214) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1144050654123114616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448519) (lf 1117002670428586030) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538181550126) (lf 999913472794427443) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1712269) (lf 3260781) (lf 130853695766576) (lf 1712269)) (node (lf 1515671) (lf 9150611964845915668504) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 1135024767264325718) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8191147077034557440008) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 1144000076588236828) (lf 8560226095687728234544) (lf 33537051025421)) (node (lf 95509714816837451367415836) (lf 9298167905236374257692) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918370892693662) (lf 936847138179645452) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067049149) (lf 8191048000041778364428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12148121763) (lf 1135009370007896122) (lf 8707908146763358076998) (lf 12148121763)) (node (lf 1728707) (lf 1026930677478359080) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 16577790056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 6493947546356924235790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 6936768489915630878746) (lf 13356032135)) (node (lf 11879702701) (lf 6198817661073102192664) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 8265006135112823734324) (lf 15101206735) (lf 15101206735)) (node (lf 17248936169) (lf 1071986465699643500) (lf 17248936169) (lf 17248936169))) (node (node (lf 14295474323) (lf 3449251) (lf 15838576708) (lf 14295474323)) (node (lf 4362543145) (lf 8412471988117571960860) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 9298185957018279116896) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 1071931485487398920) (lf 991351) (lf 991351))) (node (node (lf 1286285) (lf 774711504212951080) (lf 1071960072789721148) (lf 1286285)) (node (lf 7084401006900703232156) (lf 7895990176750040891422) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 135799216046094) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634747966) (lf 6936768482219049484300) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745435815) (lf 1144021520621748288) (lf 9445804936808404729936) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 7084360466799689891884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 936845487502917680) (lf 15638241481) (lf 15638241481)) (node (lf 3162383) (lf 127552879132686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106507) (lf 3260753) (lf 990876586591420442) (lf 106507)) (node (lf 434227) (lf 9150359763266782461976) (lf 434227) (lf 434227)) (node (lf 51132995625029) (lf 1135017069743407162) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153052362330144976) (lf 8781280757807751200776) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5838725143) (lf 702645114081869848) (lf 122060555403356) (lf 5838725143)) (node (lf 11585104751533025091634) (lf 900818891990007836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 12013600776) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 8560280116893024223240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671579279) (lf 109964250415148) (lf 1062963868517138500) (lf 10671579279)) (node (lf 12953575611) (lf 8265105202209998159902) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 792718204798894106) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 990868890010025996) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 128104447402121) (lf 1008922874092453972) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695949) (lf 1117002670294368300) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 1112510066856788028) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 8191201123528620867598) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 8560226076996030562318) (lf 1597575)) (node (lf 15906349229) (lf 1135030264486920288) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472298815628) (lf 8486313017503677579310) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16980484269) (lf 1112503470458011718) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 3539301) (lf 9445732849527552720922) (lf 11745222791)) (node (lf 516153) (lf 7896161310237346398232) (lf 516153) (lf 516153)) (node (lf 6510272597) (lf 8265105220901695832128) (lf 6510272597) (lf 6510272597)) (node (lf 2023603) (lf 108860778528776) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 878307490923020316) (lf 1044931877553078320) (lf 85231410240267290920763402)) (node (lf 35738221977645) (lf 1135017067730141212) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 1071955126732570632) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 7674485122781442850828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15101075613) (lf 1116991672963498036) (lf 8707800060372300988486) (lf 15101075613)) (node (lf 12953575613) (lf 9371729708147047514152) (lf 12953575613) (lf 12953575613)) (node (lf 108203214782563847118569510) (lf 2023492) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249050873) (lf 8707854071681992327180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1543626759) (lf 3309885) (lf 9445795893325266255886) (lf 1543626759)) (node (lf 1071961176731410598) (lf 5829873772398985314328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13893165199) (lf 9298167915131978907694) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1153035862406725683) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202697) (lf 3211631) (lf 114361826410556) (lf 14027202697)) (node (lf 1466519) (lf 9298275989428408090648) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 1144037464077221984) (lf 6107586587) (lf 6107586587)) (node (lf 7852564533) (lf 846751501300236296) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279055281468424204) (lf 878307491057238046) (lf 8560280138883256778800) (lf 1279055281468424204)) (node (lf 106115557187741) (lf 9298185919634883772444) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051153) (lf 1062947927746248716) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224522429) (lf 9445426597056309575692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15369412781) (lf 109964250579008) (lf 8191345275000580702288) (lf 15369412781)) (node (lf 1459221259480481796) (lf 1144024267790204968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273498665) (lf 15972810803) (lf 57731273498665) (lf 57731273498665)) (node (lf 3383707) (lf 8191048001141289992206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098481635332) (lf 3260743) (lf 8117360110635189665818) (lf 9740061028098481635332)) (node (lf 12953460911) (lf 8264852997332330070040) (lf 12953460911) (lf 12953460911)) (node (lf 1712329) (lf 1144024268595511348) (lf 1712329) (lf 1712329)) (node (lf 17248936113) (lf 5239505895649074839560) (lf 17248936113) (lf 17248936113))) (node (node (lf 14295670937) (lf 3219847) (lf 120959567364166) (lf 14295670937)) (node (lf 8120639529) (lf 900814493943431196) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 9372081019704308629600) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 8191246156226359771144) (lf 2040055) (lf 2040055))) (node (node (lf 14832345229) (lf 109962438205480) (lf 8560280145480326545468) (lf 14832345229)) (node (lf 9298010295745849426076) (lf 8412526032412612132894) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101305041) (lf 1044933529370951694) (lf 15101305041) (lf 15101305041)) (node (lf 141304358887615) (lf 8117360102938608271372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11745419399) (lf 123158725681248) (lf 9445732885811436437596) (lf 11745419399)) (node (lf 127557309112518) (lf 9297996777246626889772) (lf 127557309112518) (lf 127557309112518)) (node (lf 16712016073) (lf 1044931877552939056) (lf 16712016073) (lf 16712016073)) (node (lf 3326223) (lf 6936768483318561112078) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171595) (lf 3277145) (lf 1071941381092048922) (lf 1171595)) (node (lf 1482931) (lf 7896017195049270280216) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 8412724206189379584058) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153052362061512880) (lf 6936615357632695353352) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 140752253354076) (lf 14429642899)) (node (lf 855787295844221082) (lf 8486313007608072929308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 98415418048520) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 8560289124092278980616) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579351) (lf 1135001673426501676) (lf 1044956066809086020) (lf 14966579351)) (node (lf 12819325103) (lf 8486511167091189219358) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 936833390257528858) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 1152998479011282956) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12416524425) (lf 1135023667417153620) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 9150539918246993887276) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 108863664209988) (lf 16846282987) (lf 16846282987)) (node (lf 3375401) (lf 891790796243107854) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 8560280120191559106574) (lf 1335443)) (node (lf 1433647) (lf 1117018061242564708) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8412553062806469427246) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 1044943977214443590) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 3457383) (lf 103365904662576) (lf 1171597)) (node (lf 516135) (lf 8265105198911463276568) (lf 516135) (lf 516135)) (node (lf 6510272537) (lf 9298167925027583557696) (lf 6510272537) (lf 6510272537)) (node (lf 1859795) (lf 127552476479496) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 8117459201921619902512) (lf 85232590957989897410068490)) (node (lf 68723839311917) (lf 8265105201110486532124) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 9395658764) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 8707502790911056789516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1843393) (lf 864793392365174842) (lf 8560280150977884684358) (lf 1843393)) (node (lf 141300197728433) (lf 8264979106917989695528) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777063) (lf 13959299123) (lf 131407277777063) (lf 131407277777063)) (node (lf 17249018081) (lf 8707863078881247084556) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 10335322138) (lf 9597689991)) (node (lf 1450033) (lf 6862891440528599253016) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 9298194936729743179822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 1153042459476811868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237139) (lf 3391859) (lf 129754989428796) (lf 1237139)) (node (lf 1368215) (lf 8264852999531353325596) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 1117019164847833190) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 8707709954294892953608) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 1008913529518686238) (lf 8707863098672456384560) (lf 10537361549)) (node (lf 139100906021037) (lf 9372062967922403770396) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 1153057303689166860) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104127525053) (lf 108861046964236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125356406571170) (lf 1008913531800387648) (lf 9445723872015111913552) (lf 125356406571170)) (node (lf 12027736546106338197510) (lf 9371954888128416448552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311464) (lf 17181892736) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3293449) (lf 9445426598155821203470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469052932) (lf 3195211) (lf 8781442897289941483546) (lf 1188972293469052932)) (node (lf 12953460909) (lf 9297870665461944008728) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 9150593965840568942644) (lf 14430150867) (lf 14430150867)) (node (lf 15906709681) (lf 6936606350433440595976) (lf 15906709681) (lf 15906709681))) (node (node (lf 116560313385106) (lf 3441021) (lf 130855172161606) (lf 116560313385106)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 2023475) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 9445624753240890982408) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 1116999921246863400) (lf 990900775847247940) (lf 14832607389)) (node (lf 4362592303) (lf 7822257243650597011486) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 1062927585371848718) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 8781442889593360089100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1384489) (lf 126457260564582) (lf 9445795936206219739228) (lf 1384489)) (node (lf 1044949476249747592) (lf 9150449846254446313516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150634525732254580904) (lf 1062947930162167856) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162395) (lf 8117360104038119899150) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1206988890263601156) (lf 3293533) (lf 8707755000186771390490) (lf 1206988890263601156)) (node (lf 1482805) (lf 9297969744653746339864) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9371954898024021098554) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8559928836122088685576) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1008889888743620632) (lf 140752387571806) (lf 1253401)) (node (lf 1126004372998078618) (lf 900822190524940316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1112497968739041288) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 8707908112678497615880) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218043535) (lf 109964250431534) (lf 1044957166320730180) (lf 122606218043535)) (node (lf 17114325167) (lf 9150611968144450551838) (lf 17114325167) (lf 17114325167)) (node (lf 13134604255219359170628) (lf 1153006175592538138) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70926620958785) (lf 8560181039900245147660) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8560118009301034123400) (lf 1117010368419266646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695883) (lf 8486511174787770613804) (lf 1695883) (lf 1695883)) (node (lf 59930565189677) (lf 122052099473459) (lf 59930565189677) (lf 59930565189677)) (node (lf 3375405) (lf 1044913185855406094) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p34632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c9738931133d27363758a1325c6247c4a4811325ce26bc498c81f0f492066375876b125e0c041698395107e233c40c86df14264b8c48f86a90502273440f87a525ce0a3c49852e780ee154c2ac8a33946604c47ef8165226928ce03a80771e1e28ae0b28f58939b24bc096891f25b51bae50992e3123e42c437592e70226272440f899f135e1dec4d549c9945628cc4e4876d13991bae497812d00321b5c37582930d7e0382519c7750ef628ca975c09114df01643e7c7cf11aa1ee2509d2eb142629ba974d2e9138929be03a8f3894274b8c09890a6938b27145098a6f14194bae1fb8407025a063427c52e9831a4b9e49a89490ef62512972c54f09f14b8e03c903aa5c300bc96fc07f25bb1f1446b87bb00b1219e43383eca5b70a3c1a952c7875200ac22283b5251f211c435492f80f224bc81d510b8056442603f904f888a3f5e3e6883910e5370e17080da85ef0de417b492f80ea413c1fb812d080e13e42a7891f00ee0634497812f1e1e3d640b2893506422522497c3f7080e13e40cd818d0ab242c42a784fb123e006403b8fd71b86442c0b280db08f624d44a4877b128a0b84375491f880e0fdc03a819f032613e4947891f125e413e827813302623d3a827cf57025e4422497c07900ea413a48fd28f031606640c9819f123e23bc96390b1125e1e442548928925f242c48f840707fe14b4497850521514b1e496876b25a64b1c17292d586ea0e9a947c19f0326066400c83a1073642c496a928f12524b6435f80dca5b31b5c37552d5a5aa0e8485883f7033e101c0c984f903164b642a190a6a5b301e449e92d713494b560c9819925a90bc613886f706ce044c178882d905a23943f18138a5af044c81d52d580320ccc06d52378dae48da3dec8c70f794b4e94789288ddf1b5c17285d70ddd4b4636b86eea09f413c793813520ad245696889150626243a968c315065225a2967c7d1259b235c455520f8dae483a965d26705014b26175920ea58f247c3b7892ea58b1afc961c5d925794b06138811305e14afe13882f092670d741b18933103e252a471c8e511c5271650989c4a57b1b5c17486e8a57712d40b28118908f235c42352b9a4061f0a95bc3a9255f00ac957807ca46f177491b52b581f24ace22f8490a5630ea403f92af876a4ab63e68839109d4aae42a88c70fa54aa644188d510d14a0603b9280a54f210442188e0a54b01d403b845700ce02ea951c8cf10314a86472882ca53f0df411a529b8b964a6a94ec079067a495294dc1d10b591f663ec8280a5330dc494c52638dae0ba49315299839e094411a45d58dae175437452978dae498a943c27106ce044c36782d901ce4a1a94ac305213d49de3619276a4f701d493d523585c60dd413383a6937b26f491a520b83ce0a9c90587f6a50f05a491dc2a724761fba4dec9bd250d4a3e48f8779125926263bd898892c325843bd8952903f0dec94747b58f6a207a140c26f05014a4e36c86fd0ec11fee45e87faa5230ab411a528f80f24a3613c870905fd098603a8261043a006c945c61303794a2630b8746a50f27343bf8a18919b233c466425780ee095c94049bd8ee61dd44de52858b9e4a0e22b8678a50318ec11c527f80f249b613c926ca4fb1bf43a1527b8c2e087293cc6170e8549de3078742a4eb205c4654a13a4ea284c3bd89bca4eb1de43bf89c8a4e7098c33c52718d8e1d12937c7b5108149b61b782f6913f22f444f526b8dae1b0417086e88fb3205c3ec52698ac616b2933c83d102f237440b52658e121d92410d20d05051ede3db8821054d226647288988b5f076431b85aea4c71aec37447dd8d3a0b0a3edc7fb117a1f6a3d9c7b30fb9498613c86d90e121a92517c075003606f40dd834b043928ae5158a2f0ee2271292fc209213d49761b2925b8dee0bbe13882ee94df1df4515423b8dfa1d8a11cc239057208ea535ca6f094629aa92cc1a703b9495e26081248e9305c40b6812904f20be434982c28e8f1d243458746a4ab09e438182fca4a71b74079845f091d494613c82f6a49f1b5c9274a9f8dae2a7a5d5c6db03aa15a42d54ba997562e9c3b98ba8a49f0ba435f86eca49b0304092524b8d92162a452c2e703fd16f642685bd0f5f1ebc4525249a4464894923c8ad248b231c424524385c607fc920c2b9074d48fe17286eea47b201491dc8cf10490f2e1d683caa4731b5c91bc2e90ddd48d65178a0d0eee2712919c6dd0c62102c231851f0e0e123c15d8764a4631a2c34d847c900f22f44034aa183a216ba54dc2e90dd92a6654c8a9b1542125c554522f85d61bba54fc2eb0dd92a6654b8a9f09322a6254bc49d09462a5a4eec6bd0dcd255e4ab85b913b948b607c85250702123c34d8764a45701fc914c249244f1f1446b880ca44b0ea42bb8029076d1eb603f87c70f5a21241db52238aee1812910c7c9243f22e443e521d8bde102a90dc10901b5486626186a4a42f00ec90ac2250125484e263840a80ff01bc03f5211806a016a907c6bb0dd5024e038809290a32354428520d854e2054905c8e51041482601d8092a40f1f0c902c8d50f9d041e08382c2a40723543ef52018fc2235c3e851ff9162221c3e551fd89a61ac439051fb8db6074416151f986f61c2417d51f7887a026a8fac1d90b6147ce0e885aaa3e303cc24751ef8abe164a0d5c1ab0049) (ReplayFast.packedGroup 6 0x3ed6015930700fd017e03c8173261100fe01f90dc80bb017c000805c9c4711c495b403f807e388c38d90d69c47388c057934f1c4600fc991900d0e2e3ed42aa9011085646b2806d00d085646a27dac711268a4d4c260932720fa04bc2158fb4a64f4d142069351264d4d4e9a2840d09f213cc096846b264d4d1678a842b1ef94c9e1f483e3264e10ac9a2532787d20f8c993535188d6054c27e52b58dba4ad29a7c03f2696388a9a6c5270dba03e4248534b8e22152c20684bb25e94d260e78236a647029c71142f984f20be2711d0d51c4600fc2109349013e4c8a9a4c41d0842388c01f87110826055c972809f20114b9625d92e4a68f149c959c6dd25654c6e2fb85f50d49388e01f83e907ce388c98d90d725b64372975c17b25d54c8e806871b200d4c6e7c0871b1ef5388e01f8e232636435438883e907c610747be91a90e2e46b42ac9323098241f40a984fd08d64c9e9579160a6471c4497a531b8e2212ec2a792f582a613e2711c3f31c464354993803f0e2210747be91a922c21c5c015807f235a1f3441c884f0ab20f8c1da846b02a613da711d0d5083e10841fb9327047e10641f18e23201a3e048d9916502f600ac98b807f236a1f2c3e6838b110e20e4408884f049609341db8e25843e077c2b78e249c47107c210854f25ea0fcc01f871108321c5c711900f20224bac3aa818302ee149c95984f69c4700fc38b841f0a9e4bd427f83f307ee4c9c388841902f60284294931b268e009c711807f025a0c843e584f7110e117c408824b043e4c8c04d53479f0a4bac7c14e238832107c27f803f0e2e05ec98d83f7264e08fc1f483e701021f2c44388b1102218142b78e231c4f092c126821f03be389604d801525ed388e1f3932707d202043e58887116218142b787c511ae1eec3e188d50fbe1f3441c88730832153c1f9817b007e1c5c97a84ff07ee1c4411f838906120e1c712809b002a00b402480471c464c5c99b8e2722d20b0c91191b103f24bde10e81ba9c47009c71181e100b538961f480810f8623543ef87cd107221cc3e58887102205ec27f8419043e09240f08e23262e4382711c41f08420fcc1f483e51c4638940759081089a050c97b5345a55e3fda99ec1bd05160b0a8ccd335233210a48c95335883e10748d5403f807e42d293ec4bb262e49f4296403f807e4cf499a534382a613d299ec205264e02bc8cb5335a66a02bc99e534183ca016a99fc47109c1493603a8173027e493299ec03f21a94cee07f80dca5d7154c97553378ebe14b299ac03f266a02d499b533988ae324299bd0dd1e7e41fc74b5335a32e3de497d802b22b94cce38182f8a6630ec435242f788f60bda997c53909bd4cb617183a6a6570434161507d9efa04bc83e5329917220d2993c20504063e02992c8390f9900fe01f84211f8d4c7e08480dca62b03fc06d403f807e10740bd90d890f3235c43c5155802a4c3201fc421083e4c5420e841907ce0f9401f9155201e403480490111fd64c5c3aa8607200e22bc45c887d0aa614b42638fb50266150426f5155a62a4c7c8aa80a11d7241fc04f8f60a63f107c98a803f083a10641f483e701424c7c76d931b1daa4b6c04f8e62a647011c248531fa62a027c98f53218dba124298fd0dd20fe3cfa98ec4bb0a594c6e76b8edd1dbe4c5e25d8755262d4c6625d93178a9a14b298ad0b5040a4372989c54f0826055c25d852d09ea13e43ad93118d8a1d0a987c0792607030492b403f87ce00fc30388ab11ae21ac985507f804e4bea01fc421201a45541c5809f00ee455411f84191f024c0c46b880d0496093410f81df0136004c00a803f1db6009c03f87cb110e20dc986812d026a04bc8d0925720fd4c36198827f043a06e2985c54708994c0e0509302a61303042638124a60f1f3441c887308994c161028606a6071f1445583e70c0e3b6c7c09301804e01fa97fc44d049a4bf64a48870a5f70f9c97152f98dba1b6429852f787d20f8c29984f909ee046c23592aea5eb0fcc1f792f38dba1b6429352f187ee0fbc0c0837f01354bbe15a86a10b5516f62de83b6a5db186430a8358a47701f43e187c511aa235c3ef87bb0232002c02d411b8a8e046c869499f804e016a08dc4211f8a267c20f853307e60fbc976852d0eaa4342075c11b023a03ac91d816aa5db05ec4cf52eb8eaa14b2973c2350c894b8e915807ea5b71c6c10481350747181c8ff808087330e641d182c2a4cb09f413d8024a45747fc3034a33926247da509c02703ca48aa4e6c7110c0d267e20e90ca9293221c408494582f614a249ac933126a14ec2a091d6926b24cc8df8535238d24ce29e85470a8646da0e6c3ad23f60b0c1e583cd039a0ffc219802508ca123a498c17502f20b0a497c1c923dd14be44388b08a5714bc1fd852a923f0ff42028528911f18e4318840a908303dc24748198db20dec93247658db21d92375c33f05ef1c0c3a1428984f20bda036c019025a24bc03682890216036a036ca130dd6206449889450f3e1bac3b5891f142624c449a892f060224cc1c988411086223c4a4812d080e0fdc03a806d00ee13e449e84d703423d5c7ef80ff021202ec7568441004e00bc2a4842b25d524c63758a1325c624bc096891f080e0fdc1ff807725ce13e4498852d146524c640f92da90331bac50992e3123e1b7c4e68819126a)) (q (ReplayFast.packedGroup 6 0x20e443984469fdf1b0c3a14e838e36137a73bc035133d07e60fc82c2915f12f435247ad80561eb2415d199084610948e241fd83fa0b0a3f0c2a7108620aa3e2c8d70fc10fa600f80de871307ec0e0405f843a070201fc057015e00fc2138389115e3fcc2118fef00ae3c4410383e9025a1f147f6813100be3ec23e2c40d0976152c27c871125f600ac7f443e9807e109c1c488af1fe63c4410384251fea015c1f480810f8a235c3dd80b51cee12443288ff09cfb081c79d4e7b83ca01726f7c7bb1bdb235c3e248b19bda37bc16148ab875e102a41ac207217d1246013935a8713015c01f8427084622bc1c490290846109c24880af1e3512461028423084e109481580b51cfa41fc38b865520590e2602b80af007e109c21288af07123a0c02b841907ce02d441a88b12116081424886071156235c4068651211e0e2c1268e7b026a395c0f28f1c9cf73c6483f8e7aa11f3c8c09a9024a11b09e48fc508b9e3e04d481048b1807e109c02b88af0712109432a8e82906b04b42a8840d097622c497284f502ee1b1441a4f8b937e273c3b989c69d0704b4790812f026a3ef4811807902e64c0a1c4c057015e0e2243ec87d1172212a44ec4bb09e90e2601f8427084a015c4578e83016a0e2478f8e810406195481b838b1c4a1944817438980ae00fc2138425115e3a0c32a889d02ee060c7c585510832103425d92e509ea1b143a186930d360e2244ec4270caa106444e88b11f171d1c2488457162d22c62a8840d097648f4972489d840a0fa41f3819302a61d1c24886071162221c3e58081113a3c8a741ce83015e3c82741d035040a0fa41f380b525b63a0c811934b20fd3cbe7c58f9302663cba7c5c12f026a423a774c16f260538ce38387649c4f1c6c3034e25804e079403f922704992f1e013923a978b2f145de8773178d22be0538056915b489c12542fb84f20de417d489d87164ce241ac8350e861d6c9a348358eaa4d1a409c047264214aa408c6990bee16b432247df84f20bea248c7170e3640921d1c6a526360ec42054057807e106c02b90b6871312443ad852680af00fc213841b00ae3f221c3d3172625015e04f805681d7233c44e4057807e108c20d805702f6439202bc03f1c4e01dc211841b0142015c096838701d6399409793031d150e1e1c391b7026a3e221c3c12d070e3e1c09993091e590e1e096812f026a4d52075c387025a01dc0758f89025e4c0c84240eb80ee0e8c20c854f09764c5c97c933701d60e221d1c12d1f1a04bc981908881d703ac20c83e70e2e181c83f88b307460f8e41c8812874734bc0758077047e092c126821f03be026c00a8049008e0b0c10e828b03710e260968f91025e4d3a1c3c41901420e2c1c38e651dc63bac09a93171dc10e1e190838b01d610641c48387074641fc09a91ba87473e1c7c8813325d6131c79643899f1241fc8e1438788324c5c7c8907f2399015e050803f0836389c075842307d20f9c02b8e651dc63b9c1c392db1dc10e1e20c80a107d20f9c98b8eeb0e2e0e8a02bc03f00ae0e2420d8e2701d601dc11f841907d20f8c8dd8f8d01021f2c4438811106e092c126821f03be026c00a930d0e320e1a1f1c03f00ae0e2420d80eb00ee08fc20c83e70fbe106c9ab43898836389c075842307d20e247c491c320fe020438b87cb238e221c408824d03ca193c8e043898836389c0758077047e10641f483e3262e0e247c6802701021f2c3e6888710722044427824b049a087c0ef809b002a45bc1db856f25ed0e2620d80eb00ee08fc20c83e707121f7e30388ab115e235c45c880d106a092c126821f03be455404d4389806a106c0758077047e10641f483e30e2e3e4401380810f961f148b9888711ae20443dd87ad00b638941254057814200fc20d8e2701d601dc1f483e700ae0e247328ee125b63b9a1c4c03f00ee389c20d80eb0142015c1c5838721d200fc20d83e70c0e22b4463884920fe3e443278f8b244a3db21c3c41b07d20e2438d8f8d239a009c04087c50c9e235c1c391c88713106c1f48f87237e009c04087c50c9e235c8dc83878f764d6a02bc38b0846106c20c80571dc64c5c77540eb840a43a202bc38707120e2c1c2842308360fa40758f892386471c83f80270ab2020418487c30f8a235446b87df0f76015c84281432605015e20d84231c6238bc01a842707d20f9402b40eb806a0e1c1c4838b084e108c20d841907d20f941f1854f09764c5c8e68f911c7238dc83f802701021c4418487cd0f861f1441c88d511ae45cc42787df0f760ed402d846b03c213dc07581432119389e03b84250846106c1f483e723963e3c8e2817b25b646f4713812d025e49f2713c3e7083610948e582051f1e106421191c502f60284774802700fe1f2c44388b10c0a15bc3e288d70f761f0c46a87df102241fc1f492db237a01dc11f8e331c4d38d622f86a49c67108c212841b238a153c01a8e331c6a109c1f483e5070a0e2418483872116015e07581e100ae03fc0a981a0a117422c0a1927ca6b7079490848bf917e1a1a9acc145018203829abc71b21c54d569849082a6a700540dd5351802a06e23f8c88d0fe14d3e981908ca4fb4c0c845523d89ea1b1493e422f854e48f41175345805615dc3d653278eb61a92991c4dd235321e4435507d9156235c435500d88d613ea01fc03f2169) (ReplayFast.packedGroup 6 0x4a438582f8a81712ec27954098f7637b49a35407818611a62428468a80b06c40125403902a0a02a00c04700920b0a9aac42526a94ffe1d593e0a7fb00540de53e9875a4fa29fdc04f05854fe61bc82f8a7ef0244903807ca7eb104439c847b09f5484e2f7807924254fce1bc8860a7e300ac2bb93efa7aa01f2711c4351c454fb629c84daa7d7105410c8088a7d317bc97b53c18d824f029f1c129031a4f8a9f3c4c127cb495c09493e389f205c443053d3a7a648229ebc48127ad4f8623888e4a7bf10ac0b28094a7bb01e406080db035a00929edc0db0d9603729ecc55909f14f5e212859107754f5695683b6a7a71f446f6807ea7a317cc2f886a490f7215443d53cf89020ef29e6c8af0d4a17cc20553cb857608ea9e4c56f076d4f1e21592eea78b1f040ef8e76a74b10ac9d253c38352166c2b653c185c24b629dfc01f03754ea69d48e769bdf4c046f7899ea77b05bc04d53bb89921a929dcc55f0392164c35a93b79136224c2be53b58e7222ae39588af11561a929d9c16f26c54ec60dd801f01b94ebe1bb8860a75b4ea424853ab9bde01f29d4cdef26014e9e6f69300a74b059404853a3898a1a929d0cded01054e7e0c1809a8ed30dec3848768a73b158c2d5485f8afa225442f539b913e208a9ccc45f091d4da62169368a72f079402d9395a6060ed29c9c43b0a594e46259811c821f043c083538f891603f29b8c4b126e14e36992807ca7171f0c03e5389877a4e1e1da938590a221129c1c50d110a215a9c0c6c50e894dfe42887b8a6fb00a4922935ea6f71d5429342fb8e1a0bea9bcd20501214dde25784f508d60ed29bac7150c114dce1c281a0a6e314d426e52138872484a9b7c04500494db638a8606a6d74c0c1db438788720e1a9b4c02f24294d9e09880808b3306a42cc5365916a226a9b1c13d26954d86015935f88e20ed29aec1a700494d6e23580dca55f04f49575357917618aa9aac591077d216645d8858a69f00bc02c483390660bba9a5c0c102494d1e013807ca68b00ac1da533989022a5a99bc02f01214cd61039300a667040c08582c2a62f10d41e445998b0216642b652ef805e024a95dd2a70e414ade21b804b01354abe06080dca46701fc0008092a3f31c241bd82f8a3df0894904519982ca23040058090a0ff007c06d4ee98bc608943164e7d8a9e12ec21c852c9c4716741e54a9780760ef2519c02f0f864814049492f804e47e23a4c0790e9116f61d485bc91db01dc51948eb8c7248ca408c6931021239603792ae91bb106c8cc48db8836111a46bc2051cf923560378e22919f0ea49a248c7840e41fa462c06f256d230e21c9336918301cc95d48bf8da624ba45ec4a9152d22e636991ee8b2b1b4c2ca45978da6165a2c9c6d30b250ed61d483b487670ea41d943b787520eda372c6cf0dc91d4636887508e9f1b443a7411f80e6047a08bc073022d0476039811c87770eac1dd43bf87560efa08cc073023102560388094850b09bc142428384de0a0a047c071011d02460388090877b0eac1de407d80de01f2040c06f0101020e0378082911b04f4774486184f24cca415c82b08364cd2421c439262d20ce42188329013210c40447fd90861ff241cc8cf10c11fd646787f48f6320e43d847d790721f5a414c8d71051003e46b800e90eb223443a47e9911a1fa244ac8bd112922d646e88be8f5323743d448a791ba236a449c8dd11251f9646e87e4834b23940d2480391ca200a3f5c8e50fd5221e44388ec906f221c41b48a3917223aa43bc8b910ed1eae46387aa9107231c4514855918e2152412c8d510491e9e46a87a690cb235445a486391aa220a343c8c50d0d2186460868690bf230c34345ed914e17b21f6c86307d9217643083ec9053217c1f6482790ca0fb2412c85d07d90a9e41482a69047209c15347f5904a0a9a3f9c823054d06963f981a48f531fd40d2400f8f52003a3d8c7b1001d1eae3d5800e8f4f1e9c0075209884e01c490452c98dae4b22377c7a10ddd4a9613492a4a5371b6c94d484188ca210211dc6d90475175617485d48b5f1b6c2d752698db649a291ac7952469495e03c9256a45b1b64916522f8dae48ba4eec6d713b948fe36b923e95371b5c54d4aa18db62a82093c079024d048e03c8122825301e4094412b80f204aa1e7c3ad079d0f1e1d683c6a3ef01dc8fb409b80ee026a3b0c6d90ec10bfe13c82fe85fb09e417e47698db21da23b1c6d90ec5049603c812488d30ebc234408980ea0222376c6d70dd91ba636b86e88dcf1b5c37347678db21d9a2d6c6db0b5947d636d91f48b631b6c2d845a98db616a28f9c6db23e516ae36d85aa879b0eb41e643c9875a0f222b6c3b10ad947c636e91f0891b1b7424644958dba1252247c6dd091d124e36e84928d2f1a5c977531b895e4c4e23584f4910b22e4442530d8586042c984c28b01b54c0e42387baa5ef10d420548af897e22ba424c1df0ade06ea08ac849118e1f4c4308091022a0fb2774c0771dd14bae24083ed077a217c46b8852a4fb0fbc1fd84f49177221c45d523d8e9a18b24a2c43b0976153c4a240438082010a8ccc06f2331010e02182c2a477178c31651f9933e016416a920aa39b10e425d854f0a51471e9238604a38b126c02c508b8056422a8ccc0272115455602c87c190721f02847c6e11965422e03e87cd8f9a))) (q (q (ReplayFast.packedGroup 6 0x4bc58443c3aa6a441c36387390d8a1cf435d868f02a60f0c7ba94a7015e02b425d916f230214fc64ac0e3020606648a69119091e325a1e1c73902a654d488386c51d1e0f0c2a3853d1f1a3e7c62dc40d11390f0e39c81530d8a1b1ca9a80e302123a3c73680290e7a3d9c0c2819901fe040c08587310d161a443478689163612eca3884f51e660fbc20685290a5a3e34a96908d198e0f0ca958f1f18b34bc404d876304620b0a58dc6c70d8a1aec347848f1636325418c8c5f18b2126462d4e8f8d8a1b1c07181850332040c0849535220e1ce439e86bb0d1e529c0579359013e02b425d848f2a7a54ec5b68ef91d1e0594740553d8a8e14f48e1553b81fe1b1435d8b6d2a7654f47f98fe5192f0e2c64acc9d192a126464b553d805200bc0b2805923861ef4436844caa7742247dd844d005e21b43de94fe96db2db45bc849916dd54e61f481be97eb30042538bf496371b1435d868f165a2c6c8f88499163d54de17c8128aa6b1b1c36284ef2a67066c07152f7875a4bdaa98c02f08424cdc3e794feaa5f012c21b83c8aa5b03cc990552b805e1084a3bd47700b154a6017802725bd549e1df945b088d549606f9523803e06f2883c7310e72441aa90c47f2a3f109c54b551d844a0922a8dc421088954662609362aa2f059499b551583be0172a89c15f01c5544627486c50e81543e28e83810ecd510e9909443091d543636782d901ce1fd2a85c0cb0049542624788bcaa0f00bca39805aaa0b082485e55039e4a08248244ebf8406497c8564bd79d7e04bc7474bd582b20d525e6cbcd17c22f4c1818bd6979b2f345ea830f179d2f36184831b179954066478c8b0b762e929b5c02926d653fe0148058a9fb00ac03f54fb8842024a537c421005e29bc04954f9805e00d46a854f782b21cdc27b54f590d2111a8ccd203240a10ac8cc53a18aee0eda460d3df11821f4400293a0a7df00ac9f754f380765262a78c0f7004932ae20283fb15271b6c36c8644811f00bc0474a91914e239a547ca8f19562a4424e8a929957128424f8cb2951f32ac54784a9195931be193830d18dd53be10192b0a9db14eca75c41d089553a62108446a9cf4a3c22354e5a51e0ecaa16c6ad2859538e3da88e0a56300ac95854e1805e016a9cbc12f0101480602683ca999b00bca4c4ccb817e036a664c029272d331e5888b69022631aa55dcac515720c3c55d4a99a40a4822460d3df2402230245eca99117a331c24f849b1995331e66484a5199922f625388bd0942331a9abc0e301ba09dc9ab54df808601aaa6ec1fb0175536e2f1841f10494de69bc87c2a9b3058c23f8510a9af081c30354d582c614a208cc13109660462a69c47109b5534643594c4a99f12c420e8828a99b3f5ca5854cb8f8e37b4922886b076a1114235853309ed53262109336a98f00ec1df44fda9764c0227bc4f707e613f2a62c5410889530e3a6850ea45748ac04154c18286495aa5fc87d09c152f61da887d09b952ee013802f25de02444cf805906d2039c12081c7125d18063008824a97300d41de54b78a8211c422294b5a51e0ed2a59c131296300ac03e54afa3521122a56c1b90376173493545ab8c6e07642d554ab898e049a0e9c02524ca074c16146ff8dfe1c04205436b86d61d3aa54c015037d388e1ea80451c45529e209815709e91eb61d487ac8d631ac426c8720a94b1bcc3a754a38d620b44a50c31b05011e363c6837f0c7608eaa4fc77106c60e4265fc68b0d1e145c24782bb0ec932ee319876699730d841c84bb3911e1d8a5d8c61509da1d1a5d7ccb917662ec42da8bae997332ec2dd85b9197132ee65f85b71975527620e84432552142a924d225249249141f3949b90da111aa4cc421088e51a404954978dfa1d92997c4b1265d525625d84390815524e1f38604a923107c223546587565192a47c035291b4d54a45d45b11b552262a28442a90f20944548606923f0ff448f852707021d8aa42c7fb1035509ea13934a8ff3079c3fc857ca8af12eca2b54838286520626084f48ff3224c3fc547f880a13d2a3ec54d26f551ee0ae8088a8f351a42225477a8be1112a3ac4c102514dee21c937aa8e74de43dc43ed87da487c26d5471827a05cc9a5546f8f561f1aa11d3710962508aa36cded28da21ac222546d806a1f0c3e388510f7a016424f83bca8d74de443454678842519c22254698fae21caa33c869240a4cdaa32d3550bc650caa31c8690885518646d945f8f8221caa24d449077d517639984f2a8b7215443654599fae01f2a2bc43b0a51515683e88daa8a747fc03f5451804e513e46d944d9fae01faa25c4b310514e4e0bd9392a89316dc9085447a40a202aa22c54d09f1510e21983caa883004c035535f80524d7aa1fc847076950f6422933aa87707dc0f581ab26af02fc1614827a6ae209aa1cc7c100b550de3f088d2a86b00ec2138090a867215442e533b80520ed402c846b267550c642383b6812b089404a542f82524fcc0925215885a4852a16c2cd0dc950ae15f8236a85313e427a86c50dfe1a921bdc70906f61d8aa13c37902515096453871ea847487c1f65421a59a07f2a0fc4970779507607c849283fb178c30241ef83de07f2a0dc42910495066118823305854f4623c93d0a82f05fca0ac1810585504e2329320a82305240608128a81f10ec205540d8816) (ReplayFast.packedGroup 6 0x256c167838f107a229c35889f30d9620ec47195a9294a260c31286690cda287417087a513b20634059894107be14241e089fc8523097c4d4806d073e0c04134823f1382207c51283630ed62654163838f107e4a8c4ad95b70502287c3598797144101b64ba801b037e01dc94e958f06762704491806d048e090c4ad8983039e0ddc11a425f85222704135806905222704add825f003606ec54d85dd0691097e03a825f2b2556ee14889c100d201d4add825f07420872addc01b037d568ead1895aab4b12a450f42918522006c0dd95a3a54a276254dc06713b1177603a80770ab602ea1a4ca0713b2568cad285dd143d0a461ae80690ed601d4131821d06020a4441f8391058e0b3c54d429180ea01a4131821d06021dac03b92a3119a0a4450f82d32b6a26541a581b31442256c1a486a9048a1b944c185b9047218dc50e429180ea01a4131821d06021e5c510829112b606ccadd429180ea01a4131821d003601dc0ef8349037a0914148898305c2193c11c55bb932a0b1c94ac6b305012a6e4ad81b3132901a63b580770cc6192411c898300d2287c54d95bb13524a54adfc9c12b7b067c0cc8a070952240a94ac3650bf64a9c510861712ea090c94a52a785a61aa418486f707224a9c38f55bb943e01e440f927f24a20bf492a87a505761a6c0cd85531206123c25089fc9537198c03b86490472260c32d86610bf61dac18087352a8628844e086a905a60d7c1c8883d114e1c7c37b86f31352207c51240698cc601dc03a86610176196c3cf801b00d20b8454d81bc80d3281c00d86c100d206f2adcc5d9247156de16b89952b6b1ab414055b3863626a4ace8a2080d3276403489030952129450f924f13e556c60ac9594ab5f1aec37355ada5460a02ac4c0792b1156ae37b92beab531dc43a8c6f30ea1569e1a9837705fd5696ad18a1f0d822a6aad1c4a3095227cc06b8902ab431ab4933c28124ce0e421a4c075043a006c0de8a2f069201b4491559f80364f0491c81bcab3b01e419f9254ab371c84accc8a71195557e216955eab2f21c422449898a9e06824c2c9c9250225e44c48984ab2b1cdc27c5409804e00bca04805aab270d0410e491192f2064c48855918d820b8617086eca653020c19793290f91563e199927eab1b101c1fb958b8aae13d2ac4c37724a12176922885c92771404282893aab0f0eb41d7952cab0b1e2c90752d585ca1e4496a4a9f8d7e2a7a3acc75902fa14b2955d2ab26a922263eb8888ab070e2c38c8784ab030924167824a82c30584ab5557f840604d4040557d884200bc0f295508b4307b42d09258aaf701fcabccded10d6524239ec73d0d4955c625d84312ae12f1e0378bc6aaef012c01255758e6e5532ab9c4f909ea102c39e872f08f24cc2ab8c54b0a5955be9b48225288d55b690294f4aa2f10aca8b5447a88e0922ab5c2150111554e01a955311b5143e02588710a1e22ec1f58626aabf557c049556980764d528d4d1a909bd51cea398058aacf00bc013844710d621a44368ded240a1ef49a3809100b204b40b180ff034155961ba843b0ecd495e06093630992495cab1d3db08fa0372ab0c777191d557e3ea88bb0c59557600a8bab0795556e21783d32ab301141e555578ac616a2aaac421005e111caa9d45f00b55546223945f133d4dfe46d945f1ced484601a921126fe4d520b6d22901010316062816d0249553e14781b8aa9b05441d08358aa9702fc08280deaa93488404055478b12160c352450f886e21c443488bb10c6143c285816308fe026c1e7821f0b1a18baaa2c18d013553ae29b94ea8237111c08d844caa870e841ce8676a307107c20e9182aa830b34141553f84e20d9c3f0553d839254aaa9dc28f037a007c13d9535834e4c32a95c55f0b2953561a38746a90310f402585a307955126014886b10d221b442388510f7a51241db53fb832a4faa54bc427152d4eae2f185eb10bd4e362f78411292a38cc205532da9ce4e82989c02907694bc62af85770bce4d9445c4a9790a2481401d8a97012211fca6a52df8822101430584faa2b700d41df514d840e01fa883c12d26253fce10392fa90fb0ed443e84da9ecf213429786029d1f137c663d38d1101325609888d498b712ec2a6945c98b301349fd4bd79fae236a5b6c14b29012c6e0c285288897151c225426584ca4cb21e1c73d0e721b1c88383c30d1e1aec3629535192a054c07180ff02122db485f8103021606140cc802b0e62151c58d84bb28e213d41f785290a5a54b462c8c5b084254ac2228bd728b1316e2a38fbb025e2c2457983171f6931661f7868b0d221a240258c5896db1b14363815301c6061434786bb0e7a1ce4883953518b642dc20680a709ea3fcc25d84c123e2456c833853d02ca2db264bc12f2331316e36286c702a6038c0818109030a066407f868f0d761cf439c91072a6a0f0c64a8c5b163612eca3884f507de10342969089211a04bc5808b0906062bca62dc1530a7a325c77c8c5b1dcd325e0158c9701720294a9e9019097651c4017908900b204bc9d54c978a7a054c0158c972a7a44c425d94710716080c84492b1025e128c5854c97881a029c27a84bb205244fc017820325bd32560a9914d01c603fc0cc81091d9a325c8b7840d017213d425d91810a7a325264bc02702a6151ca959001014a223488c90750716)) (q (ReplayFast.packedGroup 6 0x4a9e3bd92a6a5b701bc96d4923859a248a9eec9dd2b3d1d662a98758a673109c99c539784124e5a75fc3011d7d497e103925ea71f01349c741a584e606923d4c2730f514b261b195a8a3e7109ca6351c78b6e54f2806c6ad2a8138662ac94f697631e745d848bf8b6e22fa6ccd1c7076d33ae21d818106fe026a420c41328f5058620981608f331e6496447b981e64aca2ccc5f50b311eae36e88408bab1af42ea408d80560ea4038827504e633aca1e8ceb011a00ac1d48e192b46104439f8ced005e1ee46db85ef0c3e192c2b787aa99d7023410b8ceb0ade02d43d5c02b0f56367a675c08d2b461cfc208861f1c320ea401585ef1b6e1ee401d8d990be2101404695a30e7e1044675900d2ab62eac8f9954e9c33568c70c85ef1b6e1014046873f08221994806cd9f292221ac6f6884729624d14096900c9c33023439f8411042600ac30f856f0cca19346db959d1b3d342614781c099d7023410b80b30b0a0234ad1873f082200ac1d486470c3e19746db83fd0bc2101421687b9005a00ec6cc83d5079616346c28d9f044a18ac45b88bb1bda21c4a588449025a14cc27c47b999d636123d5c42107a74c3c223408d9b1200ac1d4807104ea09cc3dc820300fe1f0c3d393e10f723624015820300fe0f4c3d58d99082202346b4807909824fa46db8ded10d65244a2e47b9ab6636121e9d5b31b1202343dc802b075201c413a82731af23744101807f0f8637b43d3886b005a00ec0178e191a124f741e994e91c554f761d693dcab6702ccad995a30822023401583a900e209d41398ced1ad23664017807909821e9c9f487c3108a21a46db91072922155c6cf55b38f56568aa37c4c125ed517605a8d9ea61f4a3c1db47ab811a00ac1d4807104ea09cc01d84270f5651bc3e9812d0122058c9878d68a87b080403f943d0f850236046812f1b1136ee2108547258d02361d4807104ea09c4a3794b1005e1f0c3e38ded24064664922886b022e047404684af1b521ee46d284110a9e33b405a8d9f268a112c235945d1b755696100856f0c3d568e3dc8da4ab4313040a184f8a6fb1cfc9be559d876e564e9479490a87b1e9c9f0c02f19d933ae038827504e633aa9c8c7ab0fa533ae3d587d3242921260989390891303cc24495628f730ea49f0812d2572564c01583a900e209d413980b52b3a33ac017943d0f4e007c3e187b9108a01fc02d83b704022122acec0c1025a00ac676943d875201c413a8273005e1e9c3dc943ca7bb042409e93dd00d54ae609894b325724e42ac9c02b294a367aac7c109255d4e4613a8271272151be13a8273005651bca5845638ac617148f954dd8a9e13d2a68c02b294b1084a5b5471851e237ca32d33301b5441e9a29107296150e621083a900e209d4139802f0052111c3d88872a83700d4a7f53cf8836456a9bec4c1029a13ea955c14105e605c409152178076109c9559216a6bb0bac96c53318842531296bc02b296d4a76219840aa50347141de527f80b20da40e380e7125d1396272840aa4eb03fc9d85267a6fa1f1a886c46b25613d3e10388ce96db102c54dc3af266125d60f2897524492a4601494b6828b0514060933a945f086430f4a2587ca1112510c6bf0dcd287e28e8764943b131ca384a078f7a21b4a6249fd806a190a4f9c0350f86214432149d989ba1074a5749c1a68e37b4a6842fb88262db2090c12105f526a60b19518932b10ac048498388d64d124bad439109d256e038803b28c9255e258941a92830cfc9d74923ab6a49d4a1649038182048a46fc3ad009e4d72321c423279d18fe31f8643081520ee37b87208fb31adc14045dd8d5616ec1cfc2d70dc901b6950925a80d301a4036826912b50d2614781be80db01b400d81df03750cee07382918fb20402034c33b143e01a4adf425f83260d5a034c06d00d2006c12f8a1f278206fa12fc06d12ea01e412f877f0eea281c512818d103e4a040ca89411352260c491824325ad097e036897500d242c412395a280db098c036825f13820cec50f82d3069228843bd839f052226a41ae85dd107e0e422eec26300ee01b412f89c10676287c1a48a210ef601a4858839f052226a41ae85dd130608e435482d325462334ada86e5132a16cc31b81b30cf2115c4ab45dd85a609144ad81b32b4226521cfc06904c60cec50f825f13820d24510877b21621aa403685fb073e260c12295a2873f01dc11c92810c4228941b186f3294a2a4438f43498c2e01a4131825f13820cec50f8349036601b416989952b6a205c41e959d13520d7403a807707221dfc503845929ba19e21a4c617145d0cee03493c1003656e40de425f80d2006c12f95bd143e48fc2ec81bc85c31de426b87212b5a237a12fc069278256f450f406d80d20c0403689c1032649fc0cf8199124626a45038903061a26549e095a480db098c034825f132a4f040d98a1f00da256a12fc3032b6501b603a8301043a185c51083090ef626a48589589048a260a034c76b00d2097c4d4806d04c60a4640f8a252b3a288403a821d06020cd419c89c1132a0d8c16386b324cd01b612f89a900d201e403a897500da49fc92a9589138228844c1831f04860a447a7925f22190a4600d825984d206ea036c25f135201b412c829104be26a419d892306021dac40f8a25253a2884379806d047e0e7c4e0836304d2) (q (ReplayFast.packedGroup 6 0x3ea4999854726e61e12b01c71b0266137aa89c86b108e4c4c235927d09fe21a41d48f3500e6544a93ec16f028649f404d54cf8142396a001c4710a820ea4a76886b108e580c1da8003299d58ee0b794c0ac7321b4a76507da0fa1822af7c371074d56b6ad6882e877f0f9425c95ef077d58de42889fcac6b1c4427b563388be47c406d52f18752214441292f1077d58c62f18425104958be2f1842510514f36147815b01c6038407f801f00ba077c9e656158902274aa08c2050e3650423b3c3750ecd57a602c805b01fe077ca925415a82a0a2caf4805e8297104c0a584c10112585427d562d88fe52e2afec5e32bf958aea5b911eac53106c851562788e244e2b12c3c9079e16741f053b98b4e0f3a8adc035083600a4435886910da0cb442388510f7a4c4c1db915b2772016ab11c4710a8235b2b10c8db2c3f21ac423931310da1ef44348851083652e424d941aac3b211c9af561b8052586620d94b6ac2f129c2df46878fc2117434355fd908257f4b0ac2011399584e0d4856cac235244882560fa6be43cab02d6050a59578e03995e2ac1b1504226544589765112b05c59d079d5826102871b2c0f178c30356058e96087c316560387d6211c43c85fd876617f426d56018eb61c3aaffd5fb037957f6209815d09f557ee00f80e0abf315bc1d955f78c820f3aafac0e1276f007c0df48d18abe4edc2c9489f913e2342af9c28b037957c61459524abdf22d444d88beabdb21ac23595eb908e4c4aaf4c15f051e0ed41db846b0ade521c07082e72a45579e2f190eaa6131d2c322410d821a4c22af2c7ab01c15056a0c91f70b3e5052af1c4b329b550ae15d942aabc32134aefc52f0c11577618d8922abb709dc13d81bcabb3106c20e9120abaf09f413b80deabab107c20d91b2aba74bf412455d184ee09ec34886a10b1606f2ae7c105017e037201ec3bb077a000401e83b7076a22e435a846d26c957361eb806aab97546479955c983ee07ac16155c7aa323c9aae2c57326c9570e1238243172556f60de81bb051e0872adbc85126a9539e20d94e6aa2b041405f80fcaa273d147a58f25096a536aa43c28f2a2551be0c0944d84664ada6e8c4371ba1389e1028e26a87b1eac01254118bc6521a9f0d4db10d14f3610a954e83f307b40fc5259898213ea2cfc59f24b14eee060814701b54ebe2608126865701cc1955329a852102a95cc41328dd219643288a8a51f1304a08522184ee09ec0df41f183e20a2c0e04efda442020a76ec4b30262137a6f8c6d90dba05ec2984deb851e05446e9c39d06b1374636d86dd00960f3a6e0cdc1025e04d48494dc1a0d204c48ac4da988224b7c30f4da588be11f26cfc41f0895362604192ad0769361620f841b1db935fe29b85451df935f620d841d1dad35ee0158d69a89a111a6a0c6db079d19f620893cc865f1094a5c432d883600d4a24432b896a209214ec28f2a72070407f9514853709f413c812881eb03d407880da822f07040df81df003e036c07080ff08d601749819312811b02346a080a71b4a36146cf826d040200ac03f87cb106e35f408b8d89111a0cb208bc26d040200ac03f82750f86480c3e588371afa133c046829d0d0a0a6c33e827104de17ec6bd8d89065e0cac1c5871d11b21fac4468d69023a045c25a816a9af700ac136820100fe35f4208812d25ca3624097888d1afe35ea6c2c0a51b0936966be873f04da1044100802b00fe05649728d9f1b5235fe20e94ca9afb369413682011af311c4958426d811a3504053826c99bf03040a38cde9ae7030466fc28f01c109b66b98cdf04d935ce6b98d9e9aef132c9dd4d7384da15bc0158d7308221cfc0ac92e507a610746d44d7384da15bc01583b7248a21b46b98d69257236926b9ca1d2b7a369266fc56f287a00ac1db884f264a35ca136cd9f287a09b466f8d85082200ac6bb8d89040601fc3e58ded106e21ac196861f0bde52446db432d840609c413787110e660cbc196812f071635fa6bbc88d19bd35ceadb807e99bf09b4a1e8cdf1b9a42dc715932925721c446bb95c12765337e136943d0056337c6bc92b91b8235cc101932900fe1c646f68d7f10d619249f08d7c9b8300ac9d98a1d07e6101430f87112652570c6f84d79811a0a7413a8685053619f4138826f0bf600ac6f5820300fe1f2c3e18837240637046bc812f022e0474197832b096a0e2c0b5871d114e1fb26e0c16f00560ea4037827304ea37ac101807f0f861e9c01693b3027a0fec1f984051206026c9d7861e99bf00ac6e08dd119be04d450e8dd300f909b6015826d08221cfc0ac861f080a4b7c27c846b0a66367c6b6c3b510934a3c226426d80560544136828f037e007c070846b076a21149018da5109235a266fcd6d25723742136c15100ee05bc9d980c1120610041f984050996132430f873b067a09b466f86a5035252a401255c3883a52daae0c3f32b7f101430f55bda9d636a26e9cded1ba656ee43594eaa65309c4137802b040604d499455b79b0a080c6c455b582e256ce46f930ca87b0294a1e504fa09e01f2ad4c3e10795568e01181b8ab3f0a1c0e0554187de0ff430f553d8dba03e416154c788221cfc0ac92e4a47b10a491e547b80564c3c46d545d876e4a3ca75543d811a35029f0d4911aed122607b848892b710944ad5257827a495a919c4212465) (ReplayFast.packedGroup 6 0x54ea01ecee31a02341c6818d05087a1884103802b00ee45343d692b1119e1f0c3e3857308d611c49228ee1111a054c745803d1da6012cb1287ab2c8100f642883a90846120419585e70079116e2868207256211c4236850d0c8202848f68207256211ac3d6856f02f610f403d80771d32116c1d6804b1ba251bcb1292b709164994118941926660a2ca9c80e302a2087222dc02b229a1f1c3de87c310a2081c3d692b10c4201bc4e683e7258e46447168e2b1cee078422d52c7928a11fca5c90d4939b2874015914d0f8e1ef43e188510f9614bc10392b108d61eb42b9857b0ade188403783a9139a46447168e2b210639dc01a83bf2bd22094147803e939b27348774e3d90a21ef471e51ed8c8243ac28682070c8200ac1d485e323da453495887c308e2593444690e2a3db178c28682070c8200ac8a692b10f9611ac238852f29ae1c4487790e2a38b11ac877c54f112138f61978035238934e6147815f2bf656f2320c6410a1a38f41008203040e34e401590ef2c6a21ac43688470f7a0edc9a2856f08d60284750829d217d47a62f49604a1df028475090ef009658440158ded108e01f49a2812d2c1e11ac0bd843b0976153c27b852d19d608ec70c90bea1df5754223961f21b938f628686411a7200ac03f8ded10d65244958847108d606046b48fb50a66151c71e8ff30e22224487a4e3d8832479c8ee95d523da05ec0a984f726321e3495b4d39805634e4103914d0f5a35a4958944f0f9637b42b7841d1fe611ac4a4886b0e22113429984d30a8e028471e889121dd38f621e817b1a6e47a4025946f256e5894327821f0462122c12481df112238f499995f1058547a601f93ab0c9e46928adc28f2ae934e621e86210056588c0508d3923d2080c75090f321f642fc8ad841d0a76056486e92c7009611ac14795e52c4947a60158d691f6a10742a3864f23d134e60159623087a05ecb2792b71a7243ca320c6730a1a00ac3208207119e588c6b492b11f6a10747f9846b0a661c44a0a889123a150562868641040e233c01596231ad2513c958846b1f6a151ca0a804b087a02840bd948187c24adca4085ab0795505601f919f1c3246c2320c50d0c8210f4a0a804b01420f841e5858d2ca2080410190bf1d4243ecb2194ecaca300ac03f8d6925623ed43e5841d09461ebc8f18ef903ca16faa0ac62101425052320c50d01420f840bd80a1087a00acb11964f00964adc1e5864121e6153c98e564f8c425056750915b21b9060620e853b221505fe01583b70ade01ec421817f030207e4ade80152829488e2f19222ac9b4394b029042a75f050c9d7489182a613da22dc57b006a21441f383eb2972116c978432b88460caa0d2c561034a22442be521183ca4842b25d325229959261d881a90049591e914914ca8c7107ca31564580564cb28add15b11b54eae0ac84f68bd317a49d5561190d65842b21c02b10d621b442387bd268a0edc235856f053958f616d82c2ac77172c3395635a922111c20e91e68a1b027c28654bf88e252fc9af560588520caaaf1c0c308f9544e2a784bb118534e62a784bb1a7114362868f40aa17053c06d54ff887605ec04d48278bc6209aa31c5e30c554dce14580e28a1b027c286530580063a727d4d3210a613e962a095e3083e518a6b6d4ed28b6190a69bc6dd0db214aa69ac2050e3618223a9c1b301c5143679c94cf00521434b118f428a1b533c2868419083e106c20e8d3707ce01dc6b683ad0096374469a8fa11a7605ec4a2854f0976121424592b70a5a087c6758fa5101a21ac9858fab0ea64c14426852f02a63ea423d86a50352542c0d083850742092c1028f689f5338647d484f6a60b4adc989846b2c853e9669d8029259a211c9899225076e11ac7d2856f02a607e427b953b1f531c449828f689a6b143420e8d35248a21b49858f4502f6210c7a64d35a99e014c2868419083a107c20d8d6d009658946e88077262611ac69a4d6d9efa3e0c0bd9373108653fc9858f849a6f00a47d38f811f3e05eca3792b71a6e588c7cb4d3782f600a42a788431f52151c9858d6d10e211ac44381532c6a34da286c50d299e49f60148f29a96e3d0a286cf49299e5814286963d0096111c1d4886910e222ec27f84371e52087c7a585e3065618ac2c683cf0f5658ec7924f29886e111c4358847262611ac96688690752551404d939f09ee49f40c287112a26178c1958607290e0814794563da99e3d24b02850d088e21a41d4963d1f06178c195888d1e5558f6b1e94ce8a1b111ca7f843d09fe111c4358847262611ac966886900a658f479f8dd12c4a1eac29d850d046608c40a98d2126660372286c4ff0f5611fc6e8843d10c601dc8fb9545273e058c0bc817509ee1434247871107d61a8c303947111ad58f6b0f8446ac0b3d24a67844710d6211c989846b10e222ecb0f94ff2c7a58147a2843702f6153c25d92b70a5a590e0a9878d09ed58167be8f83087605ec2a784bb0bc6581404d54ff90d6211c989846b10da1ef4009802d29fe03fc0a980dcac7b10f4a6784472c3e21ac423931308d6014c03b93731ba2589469ad63d1a6a1eac0a9964181ba237cb1fc10b266623b611988ecac7b10f40bd854f097634e495b5373887a3df40bd854f097647dc69cc63b0a5934de0a9817b0876153c25d852d0e9634dc69c88430462))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc2998e2e9e073bbc2a28f02ac9f1cfc208861eac9b1a5423e5643a48a21b4a745641890e14a281ac653292240d2b1fc16328d558f63018fd0ac6b4814977562990da112aa61c42d096a0594a6156258e7e36a2b08d3c125b21af40de55f1892e547aaf4c1472695579e13b827b03715796a8c816328694fce1db83b50ade11ac99ec20d051e057cafa4047abb60054023933c853b546494793f30539578613b963cabbf00ac770828f2a9e15bc00f83b701b6213c07f87c1269d57661478ee12a9e007c0d4924b01c154ee19788510f85518e252910a8c0702943015083826a04bc8414d998bc615dc6cc53a1827a54ea196c32d11b549fea3188bb239f21c4a484ebda742182271bd26b037936deaef87ca879b01141e64d118e9a557a687cd111a1e0b0a245cc5909160f3a301ce370c0636dc4678dd380564c6493f4db78c0636dc0158dd31d7a15dc1db884d0a5e473c7ea55058e2257528e7c6090e2e3f0a75ece371f9d374e3018e37005608340a8828f1ba61c447e785772bc20eda301ce370056082475e86032a0a15dc1db924510da53a48e746039d7a08046db802b073a05441478dd3069e1c0caec8577076e2134422884f248a14bc90287c110da53a405c87110bf6180c1f380b31d3200bc9a7809101fe058c07195110341576675e8e37005657641db924510da53a493f55d984020a3c2b781c103be07cc74f955524fd3af61048ebd1f8557562ab840d09f13af60158e371f9e15dc1db884d0a5e08040a8828f1ba61c4430183e72c8a3af2a39c5e30c054f860179472a61f12c426d51cf817242da7b3d3e1292138deaea81f51ece38dc1048db70056473c7ea856f261e4c2aaeacf671d7956f690287bd29753d9e7b38e36a8df0a3ca9c53858f761f44a5d4f6781663d9c0fa8209040200aca74886b10da37b442387bd00fa0edc1da812d0ade11ac9c29275269d3d9e10480b9216e07d4100802b0ca643ac2f18ee11bd615bc3888f67076d38de0158e371d7a36dc03f8ded10d64c2c329946e9c6f1eb42b781f51dc200ac6db80b9016616cc11f8653263238daadac1532761564e13b8279069d55d61f584daa48f491c303553b81824c32a9cd07f2a9d52d625d8a96a83f01fc210803b0f86442c9588851283d51beabd9038a8a713043a49518a82b1db464753859dc23a4a8e7cee11f8538e69c291f29c6f42dc71b87171c723a62775c4c1018a502a71cd3010f9614bcaf386069c6f3bac71b8e39239e24bc980540b82a601e42609363018256d29ddc5471f693fc61f386069b6f02cc6db4ee1841a34226dbcff11b6e19a433690e71d3200ac2bb83b7109e1f049928845240a19b4017930100b24fc4100820901fe04b485b802f0cae19b41d28ee10f3a37aa770c1a102c63b84048492f885a00bc3e187c7240a1ef40488093125e01629d0c02b28a549fe05c90e69fe336dc75ec0b91f91392e1068dea9b6f3fc433486571b6e08240158421265a01bc1d48e4b1e023af42f194e910d637b4423882900fa0ed4268846b1c323bba725c02b08424cb4a74943910d621c4434886d108e22ec90287bd076e52ec2ff86271c9536de3348ff10cae00ac210932d047e01fc3e387bd0f864814210957b1b6e3c04725802f25de024493f805aa6cb00ac98cc07f25e337b4818c86b29d13fc6334802b25e2195c818820926324e841da8ff108d63862978c66900564bc4426884f248a14bc992886d00fa3f3c7e58577265a11341f384d70c054c66ac98fd2a063233c015957b20614bc601593a11cfe4d7c80f52c790a64ce2095cd7702554a0637c9364a4b311ac8f6d4b5088d44a63e98855267142160158471026a3622770c42d21d53b4e23890e29c7b161c36381c09c63077caaa4e2f82c60682497c0e706d2089c4974e2d9bda211c8834e2b80960f226e5c4711de934e601584f309f211ac0968d888c4f1b443698626829b13040a684f88c830a3c9dd450d806a4a0214ec14924b105fe6e88e1a807f10342a5940a807b00f485686410a1a372c029803d00ee00fc100817f075a012c21b8dd124ca0a74857962524be0a3c0a881170ade4fbc69c87ab11be58fc06d4d3982a23744025817b143a53fc245903b04625064098963f07362624853417fac5238b4223403f8c8214346e58053007a492495887ad030211ac2b7817f009610dc715962521520eb403b804b24ca374401f90aa82ff14343208dcb005601fc3e392450f7a4ac4238957b0302492401e8d390a8e1294a0d817f22410a76100802b292221ac43688470f7a0edc9a2856f08d60a7492f4e2dac3e428a715c50d0c8200acabd803d215d372e01e80a11d2134e62868fb50c81341eaec910a82ff00f42868dcb1b92448c88f912702fe44a2320d0a5007b190401e90e8939b1f0c71e87c688b71c4487743bfa78232ca01fc04b28de122ca7f941903f20a2c0859524807b116c8f6843d0a1a081c050864100ee4ac42358471007a0eb40258dd12c4a49943d588df2c7e03740a990e2807b1434103803d26021f0c42892b108e2116c320803f232227f48db403f8c824354446850d040e00f498087c70f7a1f0c428864123da1eb42b9856f256211b4239846b08b6188403d806f13fa39dc01a8e2f1c6242140ef81e1077e34e401f92f0807b116c8f680a10c8200f4286432b82a2) (ReplayFast.packedGroup 6 0x12c21b83caaaef0ad415495772b6e16140ff55f582aa4faa6b5cd6b1b25577e34886a304ee09f423e80e0abaf1084977528b840206fa6b5cdb32516575c6c58db32516573c0158d6b00fa37b443594910c9a36e2aebc1512bad35ae09781351ad64e146d355d784f209dc1ce8213069d573e0568d20ab6f09ec13b8219037d4eae39f93aaaa1709dc13e950aa51753746d995b7251616146d555b7abb6077c67780292aa6366caaa95031a8556d60bd92b6a5170ad415485b303fe09ec13b928b0371564e0f29554aaef09ec13b82190371555ea48946926d1540e03b827b04fa0eb4abb538582864e12a80c5ef08225252a6ec6910d4609dc13e810901b6575c0a9847c8147028c01e54db810204b490d54cb84f209f40b78141024552d646d8d50a46721ac4348ded240a48caa36d49900024c62a31cdb9044a350aa2ac21706a1514e2d68644a5fb4bf4226543da7ae080c6c5543387ca52f21c4c2170b0a0e22a18c0271ad1507e01494a4a817127c22253f388224fa29ebc2b505660aa415b8c06a6df09ec13e83ad26dd2bf6586830f15f94f26359883aa70b130414d534384f209dc9a1938518fa0c0c630538584f209dc184831b188d4d0e13c8277189e319c1878c9e85bf037416f80e0a3ff47fc0fe4e2b809610dc1d680771c554cf6ac895089c5738acaae943c8013002400694daa65f4e6427d5303a8aa581a970c0272af5366642381f09543366491180012b6e22a2430caa12aae2182954c3fb09f539de013828f006a39dc02c81df01fe54e28e4c789114621ba6b9c1f51ae545568aa884e9dd710447754d239a4627f2442c425090227f43a68857110a142a883d43313f943c616b81e6a10f27f47d150678002190a7dcc54719a13bb69eb8d2390aa58e2604c0f30925144695485109107220c4364c079a4634841614b8d980e2e342dc8c089c9f393c72882c29b5300ac6f6884700fa0edc1da812d1b5139fe25d84110a9a39fa775c73f029939fe3998d388e7b1464247472f8e5e1cf2718cb09165e1dc459847dd8d261f726f5c151051e0d3a6d7c479018603720f8c28f03e12396208934290c32eac0dd400f816602e4007963d0c06218475043c388d63b921d2c1531dd509b62068eed0a961f0c422910683e30edc1da856f08d657d2007c0b3038a003cb1e4117a77e4cea007c00f0c0602e4874400f8056003ca52860321e5003e0a98421088208042d9860300560ea41f0800f27de01f4472856f1bda532c1e181f110d61bb4a8d84a31629003e2d9844107c2180c7508153084208046f58603005601bc017800f0ade0edc422924504da481443683a50122112c0b190c32a3204bc84d400f84d616cc0a98201022e5644210826d1c620ed4235820103e200bc0a983a92b6a06ec9df950101fe068c0d3933b1b5e0c749f087bb20ce04440074deb8b66180c0158151210e57640ef8deb1f7202e47738e7f23753ee60a8860300564fcc42787c11f7202e47734deb8b660544843828f073a180c0158deb21e2529477850f184da4f2408b4deb8b6605448438deb0e6e10841ce81510c0600ac878856f076e4914136886d08963c1a878c28f022e4cf4783846b1b75421e0f995d8a06b0edc1da8da98ade11ac6d44f03883611120e9c1d303ae0b0a717c13511a9374e131826b17b109b60178845109e491490287c110da38ba0e2c1c504da374c7814ef586362bba404c8a1101208b2776c4310a9652d26bfcd7f1dda14fc77a502f803e0fa40c780e0a033573c070827d05853c0e0e28fce9dfb14fc8854ee58976054ca6e4db1805604d477e8719265d354e6a88d530d4936be0a980c128a5071632f81c49b5b106ca364d15883e40aa657c02b283d0716059826d2c7a07142b0c6031d410716301802b075201bc11f92e1260200bc07f87c30f8e4ac43de924508d653841db82d50d6a07143d380bd01ba11c40a990f2838b07142b087f890c300ac9808ded10d64ac497084a52a3643a22b2d2b100564b84210946284db02cc05c8f031dca36c42b2820104da00ac03e87c30f8e48143de8e9f21ce36b468a45659dca15941808329025e04d40968daf1b56411c878928f09824d2c50e80c506f243e4a05849307c2218486d8481195d3c0e7e78ee58cbe36c23a4c749269536d67e98d9f1fa936c605c80b31dca58f4301802b00fa1f0c3e392050f7a43a47508db11b6a3452772c5650c0604bc09a8fd10c063a84301807b005e43a4879950308425464b1f94e8913b152c44e4ee1818204f406d45658172159273fd4e126064d7a723c49b2a3d39161ea83c89ae71614770456581661592424c849076d15962b290bd0aca197c30190be8acb159414782010c0600ac0a88deb073a0d3c38195931c8a1cd439f8e471cfe3b948dc95df1f72077c3dd9409108e04c41da908708d635ca73fc151051e00ac73f856f076e213c92287c110da546c7818fb98056577c0ef94e09cff045ca528eee9c8f39fc6ac901f022e551c2b780c327de036c0708131030a11849a58fb89c8b08040158eff1c8a391c8e4902f022e10842b794312709159610085649a2b1084a5d456580560a3c0fa81c10ade0edc922886d0b0a161c0dc8565003e579c30181511bd60e741a780e10e064064aef8d151dce1a94a5284791de1406681a90189c5f4d3c210951b0122)) (q (ReplayFast.packedGroup 6 0x9c3e58d692df214bca4946599b0e348432a96391b41195605a86550c961964a5a96f71b660aa415a81ff2df233bc15486910dd236ac0f28dbd1a424cd471287cb0a5e18249ba877b0efa369c2ab8bbaadf315bcaed56f78cb2361ab78d6f1014a361ab78d6f12deb17ec32596f39ad63682b78c23f014e00f46c956ef83fe576aa5ac6530c8e194432794b52dde5bc404f8d931a8633bc014827b04ee1084aaa844703be21ac42383b70ade06f2b78c6511b415bbeb778da11a4233bc9808ded10d650c4210930b1ac95bbe01e8cf71a5237f4708930b1fae4c02b76ccf71a5237f4a288df6a96b02a471186511b424f5c05096ed1bda21aca7494b4addb09dc13e94daadd714941c080f90eca1a6c24a4723805200bc21084472932517caaa8869038e0b54902872301221fdcb74c36901ce1edaa05c02f08421eec429886b269e502c1de536b805e4daab73c51f1c655b9663d811316f15b8e85082071e795b863878a9aadbf19dc2c28674adbb0dd43b256db8e0e4862a2fc42128bd5b6601e9118adaf101c2008024adab07acb5d56d38056588a204c3f70812187aadfc3f10806187a960d5412d8e56fc296475186ce4b02282c50506da1d42b68c31510755ad656596b515c62b5c120909ead5b246448d802495a32b44b568b3495a35b4456785b515a15b462dc85bb1665201e403822c95b72c0c59e831315b507a616b81c703d15b3e3bc876f167d5b0e58096c3165d5b362d985ad175d5b2e5968b290b762b32954c3ef25513a367468e67025e3aeab64c3152d795b1e1f783f30a595b1679790baabc3430c85d853f216d075e1b881d72bc15b0e1898ad896831dcc5a056c1965a2cbc3b68b30a773013c21a93b8ad7f03ac2c956bd8ef2430a7b2d6bd1e623d940998f94ad7b5ae485e56bb834e06eab5cc12f026a4242b5bc209219d5ad658b8aff06262b5a4d7c10907c1245648a8977135e0c4449656b3841242cab58c76d177d243649485bb12195abe2dd8c00ad5b2ce42db8ad2ad570dbc17c56a987824c82b53c5c90ce50df60e7809906f95a960b29466a8b7236ca2d951e96db04c45b656a38212495ab50c63b046d5a7e2fb840aad3b18dc95b535582c6265250cc03b14324d52136c4bb04d94f5601493d526015a6e61295f198521ddc618547f861a1f62a3bc7050ec151c60af9624a86711c4a1994b697a7104425d873318b613e42358bd2a84b120429e84aaa43b01dc21e921ca83b156439984f6a4b747fc0404c4187ea51fa602c6ad285a50944654bfb875a0f725fccc610606327a28cc51928391a7e34f868d08f90f163d58025078a03ec2494975805225d25b6c02b2ca627e64628ded13f221ac781460b8e56182c39c8b6c97a704b44624bcf82ee05f4ae44b4d81822d2e95594709433516ca744a03806a51da4fcd5f10f85252e11991f68647252c4fc8329064631424fcc94b17c20c9c5e7494b863a0c8418c8bd28e4f16ecaee4723838e09040f3467b8e4619ec39345ab8b8e16aa1cac27705ba0b0a1c9c36724b50a5e1ca8297072524ee19283131881140e2818a1913f2142449e45039276280c281894a96932d245fc8b4b0a1230125a4cbfb169214045a64bfb8a0614145fd5693860a0c7c18b8c4cad1f11ac26d4ebf9d7e5a3ab36c7752cd94f6620893d8a7930c3c9e4459f85a232e20f6c1ed0b3d4ae603c92b8a54f0d749534ee9885a3ba2b43c54f2d25595e2c196868f430b943d054278182509a35cc6b92cad501e2619406aa2705f4a89551580825452b3ec6bf1b4937c621d8df0a82703e4b3e40f781ee504aab9c15f2ae551c60a89470a81b01e4a0641cd98b20732287c4290a1d50a62029428ad331c14205538382ca12d429d9382ad2f47e4295569583124abab49c4bb294d57c642895f0ad23140c85d56678842599ab18c3ab2c615a3e92f90bead1b52bc26e568b943a4182a27c02b289d5a2610c8840ad0f06a42d1856cad0b053c9f55683844a5262a2fc44728be4d3ab40c207263151de20d9476a59f07f496791eeac3b4da4b0e87d0acff080495854d78bc6535a04ac42d01294e569ca934eacfb14649cc567b88424cb4000949897cb2f945f7849917cd59e69e080daa10b080c84256779bda453242cd56910b259d62c885e3084a18aab39d051222a05947ec56718c760dfc3b153498d121a8cae4425584aa4d221bec37d047959be3b78c9cacdb1db43b98c9e84a3094417195eea88f511c049566b8f8e49149b056698e7e40d2b33c53b088a516c99c53d98e664f623aac4390c8a1d5433c5665807a02ea94ec4c700f20eb494e492f8f8648149b4892eacc705cca6055f78a3e57dab30c131268d597e20f94c4acbb4a841774c5b8822316a2b4c1d50ad216b29c1c42b09024e0ca8f565b850204e43f4881c8f431e842e686e8acb3075401255dd8ef65772a42c281290a07a2b2bc2cb050559362e689dcaa6f030408680790d121a8c91880432a6e035c08282c32b92069c0de80250d922a6aa9bc0c124624f6c320847d08c254da344c6892c991a8e351869108f915b62f8856ca8935124223537b89764dec95a8842acab4854a34844c8a374ff403545158a3614542055653826201f24cac02f1329594635f92d8ac7f17bc868548ba9164f3ab1ec3f507e60dd41b7870eac7335ac3018d92ab6f) (q (ReplayFast.packedGroup 6 0x15345e94bc983ca55ba4bac02f12e92ea64fe887b26e1169e02785a707952e5e2a0968c962b524446893ce8f9f00bca7087cf24292a863708b14946700ac09884b3297913b61378361241a22a2272c4ed09c926561698cb8931f0b94374498d86ea38ca45bc28f2bfd22ce26b92bb293d22a635994a091271afc9ae4885898a149a1a6c34d24e103ee07d94f090cf117ca21480b87d614d4a6947bf8a7a221234ec421083e3c82332c4eb08f91956274847c8b23178c21688668a2716cc0e243ffa40e26521f1d2052a2d0d3e2a08e8e84fb0ad415481ff2ba102de289939880a3537405b8051040209ec13b827d0ba206fa13ec0510402579a05bc0b700a20804133c2b5055207fcaf3420f9b0e02de13e86651b6609f433686650d3a1a441078741041e014410095e704ce09f405b8051040209e413b815f069d083e1078051040209e413b95e704ce0d4469082091b1509f66d082b505660aa415b820f2c72301a131c04b086e56a205bc69d0d2219943368742810b10ec2a7817b2639014602883ff016e0212055ca332601021613e8da10b224f5c677805107c615bc055865500a219ac15486910cda1ba4159869d010a1d8c3328e5308ae374c131877f0eea116465b426384c62fba2c8c20f00a10ffe13e8da087c7576c12e922084fb0144b1c95cf00a102ae0428db8811f2ea45e287710ef61df466a405180a2029c13e40519b0e0ad41598085047a09f434882a9056e0f8c04785b328c60ffc02888931c9d014613e83e3011e02acaad8051242e366a028c27d07c602acaad808f00a20ad41598085047a3544a3180851ac616445e595db0ade184c6ae9675284222da055c3e3011e16cc02882b50566021411e827d0d3a1a4415483ff10163574674866103ca1d8c3748d6501562e5c3df8b9508aa1dcc5c9480b87fe0f8c04785b3056a0acc042823d04fa1a4415482b71152079401788b11c9e198437480ab101522a61ff83e3011e16cc15a82b3010a08f413e86910552345c689822511271984374880b88ae1efa34bc5e30c0a22a44599205264a4854000807e8cab47fc98043ff87c6023c2d985fb00a257421f1c08500a21a5c2e195da811f09f404786671b55023e13e845705661a74042876307c60ad411e827d05520adc0478e491aae343c726822526d21f544a4824b08b257c2047c65504fa0acc0428051056a08f40558cef0cba0acc34e80850ec6023c125838507fe4da43e892cd08b25a6c72996f903f90ffe125838505661a74042876307fe3952047c02f05661a743b182b505520adc406880b259a48149b4808f0126393c72a816307ce10ac9b68e432ae238ea32ac27d010a33a432a8385015602bc1258d1b274e203232acd65010a09f4159869d0ec60ad411e80ab07ff1164b4d43e384fa556c1f1439f8d5207a43b687fd11a60e7a1f1c0512bb6579c309856f1a8602146dc8db3259e366a055d4631b0d014613e808507fe0aa415a805103fe556c0ef82b3047a1a440558661257a0f8c32a8d8728c61efe6168bc9185e184c2da8c2a87c7115c13e40ab810a09f40ef805105520ad40ff83ff2ab619540558de31b8a377c5508dc8815702ac44987bf24462a844598d5107c65472055c2b505660aa415b8e4f1c1e15dc3d680ab1a7519566ec8e491aae195470f4051810a077c13e869d0d220ad415982a9056e17442ec86670cba1d8c0fd80511c9e378c72a8d17131a0e9c3a18df307161c5c22c8ca72cda328a4c6cde3131a34ec98087cb1292518c124498d842a4882028cd87010a09f41ff85d10bb2176c333865d04ee014421783cb295200b40fd82b30d3a1d8c0ef82a9116235746748459131e0e9c4c6498f842a346ca319229266926366b28d5d0d3a1a443a18d4707161c5c9a18ca70ee6328a458c225085a511a028c1df04fa197404285d90cce07ec6c387bf08b2178c15a82b3047a0adc028869d0ec6518c0ef8249101a37b49668607015e22c4609898d131e4992609c76d0ede30d2458cd3d26023462449cd4b0caa37da3dfcd5d0caa38821ffc5cb0d2d09f66d0827d03be02146b585fb0ce658ec2ed81fb07fe56dc2fd803d013e5bb21ffccef07fe37147078d4b083e0894017944687ff00a43df802d29f20f2c1d683ff24c91efe02d95550f7a358c43694908cb3157c44d88930afd09f66d08d87010a1efc0a980851ad617ec33a8d870ce616cc3b582b5056609e413b827d2a16066404f823d2bb617342e79463182630946178c190606248a13ec0851a6609dc13e80db2bb603fc2b780e108d6196467192b119ed19666b585fb116219649b58d2891634ac49708e0e8f7f0ad415982a9056e1efc6d395df025a05444588d270a824c1c0404d3384ee09f490d47bf9b7235ac3df8da71a66577c09696f924b5369e0a795de8f7f35ac2f18e270a5e473a14bc83d052d196668d803d1a51195601d8427044a511a042d6f5010a36ca107c20f04d2579a042c085015a1952042d4b51b56195432c94b51b0e0aa415a81ff04f609dcaed81b90ade021410a8cef03ca09dc6d387bf1b15369e13b827d262a01723dfc7bb0f7e4b344a48609049a0c6c1908ac68cb302a432ad6f11a8619546d0865927ae53a413b827d10d637b4a6d4659856a0acc15482b7180e1954b7986551b4252d432c82a9056a08fc0ff8cef266a) (ReplayFast.packedGroup 6 0x1514831495d948612745224943928612a44ae4a4781ce54fa4aec4a1163d250e4a19287095212845b749438392072c2548b92924f14a420583ad2641241638287070c72298420587f18042036a2efc64b015e0872153c26b06ea1e5491a834104c20e9c15682830d321c1c38288210332067c96a82a70c722984482840a854f09ac1ba879506824b5491a8193033e06640c583a704c247e415682830d321c1c38288211bc60a9c37e876709fe177c30c8927120a102c21d823d12ba1fc44a190c31f7242da4aecb5914fa2e6a4a1c7f12186250c55387791569250e2548b77177230cc6f98b2a924f3064482ca27141612a448245df8cea19c422b85de904318cc65d85b1075a10cc2058c190b87186433a42a784d60dd43ca819923f20e9c156819f25aa0a9c6f186330b864e72153c61305061bf4382870704d60dd43ca8341246a064c1308199031647e41d382ad033e4b5415387670ce219d427f85c3014e306411e8a271286257460b8904854f049c3198a61111e13e44938a2714520c54523428384d60dd43ca8341246a064c0cc818b23f20e9c162819f25aa0e143b296710ec613fca55863314c20a0c6f18a670ade184c93b92e5054e20846688c6316722e0466e84d70fe21acc089965a904320845238315061e2bda523d0c3217e1c543bc906316ee044c595482196762e0c61f8df315691fc6186830f16750a9e5dc8b9b17862acc556428384d60dd43ca8341246a064c1308199031647e4b38876314c21d941d382c5033e4b5414182a70c2649dc9428c6d1886161c5428a3f0f0729ec5464587895231aa1c3cb6716c212a452a42a78c420a9c1c38b5316ce2d8c45f889b102e40321c3c1c90da618841c38c8118962a2c61188bf04de039c2c34387870e311c2548a74870f0724369862104de0e1c07384a918ee307445f858786d24e6a1c3c1c90da618845438a7111ea22fc1b4888f1142147c3f080ef15050a9e5318b9f09522e8a141c26b06ea1e541a09235032609840cc818b23f259c43b18a610c421d94a5584ff074e0b14157819f25aa1b643a58051070a29643c183870c2e184c1538a9b111e147c14142a78eca47e43b18a610c2e184c3108a5909fe1b3431082832dce161a141c1c905060d9c13886d314d2291c07382a70fe205a40898b21093e2ca22c3d3e925650e1e1c2826b0e961e541ba834125aa48d40c9819f03320e9c16296710ec61d9427f8261031647e4a55862114b21e0c53086d900a2087405783870cf253542cc8821111e008c54d85871a9520860e4836704e21b4c27f86d90a3e5b6c14186a70b0e29a452380e71041291e5588a47154a2abc53dc779064e430a534ca7b06ce09c436980e7054e1fc40b4811314cb2bc424f8af28507072436988bf114254fc07380ef050629da530c0870c320872141c8bf1136205c35b82828f070d9c13886d3040229843c18a6515a62e5453481cb01ce4834a3f4a658b6a299451c84a91599299618681132186427c832824d0c8e19444068949217e42dc9668871089a111c3bc8ff094c32b1c5308b9d158a2e3a3c1c2011566430c84f824d101e29944518ad317761e0c08984d71bbd29965568acd14ca2e4c562c1cb250d2ace186830f15aa49dc5674aad8402430c84f8779049a20349668609217e185c3098bc094b329645a38b450952293a52ccaad156629645bc8b7f1586184c93b830d170a135c562929494b31ab452c8abf16ea0c343099277218642fc5bd82810e2a2b1640e87e9157704ec03d821c94b329645609277158a2aecb5e4a59861a430c3bc84a914b249dc52f4ab396b62d545ab8ab924ee5b245ae4aad917e226c40b8aad14a62d6c2548b54955b1adc140830d157e2b0c2548a3694cf1d8c3198765295613fcb388de314ce2e0452d84a916ed299e5568bb9178612a45334aad94fa2acc66c8aad187637cc5994ab386ce09c46fb8c3d16722acc0e3830d022651fc0738d75241937de2dd8c17154e29241868113218641942a38651216d305e60b84a91655305e94381c7095230ca53ecc1718c62bdc53e8df3838e4a1a6f1ca89190612a463c434185b60d041d34ddf8d660c9cb2d4dd98db607641614dd388aa173c1eb45ad8ad216b41d88024874711e423d83a2981b08948684c0b9816303243ec47110f91cd639a828f042e55326e4c02b2cd645326e2c02b229936f625f86ff09f536e62358db3851e57ec69d4dab851e085c1ac4da78ab256526cdc19b00d50bd617a83529b1718cc3d24d87840e35a2006d2050bc6209400692149acb1b84a124d63915e4ca26a8c6dd0db60f1a66bc2011b51328666a8cd70ef632822d1c5a32c25303e26a965a9817302c5f0876d17bd302e3ba8771181530366078be30ef630326a5c2db05c606f26a3c06301bd350e01483d29a6734cc10b95be9a77085c1a4415b82b655aa699c72d0e762a6a694c4b10e2a4fb2693c6ff2621348615c82ab03fd346e20980889a33072c31288b89a2f0d9c95f81690fe220c2689c1c7048a079a687c4bb2b6128964259245243e21b451284da99ef0004a3544c7898e04924ecc5370962276234bc2070d2d33a602283d500d5338e26080c1285d30b6a1a946911b530ae37b8750983310c4229840a967f306459f8777165930663ba877f1661301e20293f527a12f4e6d4886a9797)))) (q (q (ReplayFast.packedGroup 6 0xee424a8a428fcf16cc1658281102a226425487e703960a0c45c8ac30f422b023f3cae90bae2b8a3c1c18b01da09c413583750f2a066402a8347068a0c041a0838511de244c488890b124a0b2c2e183348e0b18cc3ca85fb0c261864323888f131e244c496892512524b4c03485b5180915b613583750f2a0d0402a834503160e1c1c986390c6218ec319819f03321b64028875b0a521c1422f86a50f06184c30c856d0036223a043c075010e223a3c1c5990eaa164c60c470584d60dd43ca834100aa0d14342c19901c5177e47784a512390e4e0b3826b06ea1e541a08055068a0e1c0cc87670ec61a6c3458705072623bc60c86750c32531c2058521148611f424b8a408b871adc35986ad166e1e8459e439386ea1e543b187050d161d9c0b3826b068201541a28387073606641c985938032036a1c9cc190cea186420585210952127c96c8b24850b0d94b2e416784d60dd43ca834100aa0c041a2834701da062c0cf819902ce291455f8b2f050a2bca19ac28328050a162c3881525420e4a0b3c0550736067c0c580ed04e209ac1ba879503320d1c1a2833506020d0436c805101c6059c49e8a5716aa2dec17082cb0b0e1bdc5a88815102e0d9495092bf2ca25b942508b6f050a03941618b6901c6117c990804f058a5aa483f81dc850b1b3c3f98b69038e0b145a2416784d60dd43ca8199068201541a280e308d6067c076834706020d9c08982851556318450a8a1101ce164c3f387ef105e04e40b381690ea210ac25886fb07d9164e16592a3050251fc3568ccf2c9a334a142c0ed022609ac1ba879503320d0402a819f060230ac41792a30b2629e435982848b274a8c07686f706ce09ac1ba879506820154180839b033e09c40738d1709fe5b7465d87670d1618ec2c38c5d182a072ca8692d918bd161e165929485c309ac1ba8795068201541a283872ce21c14170438783321fc2153c1130b8509869069294847b1adca4240ed831601541a38335060209ac1ba8795068203b411e8261189626b45b38c85135609bc16580e7252a205440e87b30202014c15386990e0e1c141708c230506320c3198cbb104230640ed867529fe086c05d42e18f2a09ac31d8767183219d430c940f04710a9eb388763184618cc64182838da60b82130c23d04d60dd43ca8055066a0d040cf826105061a9c34586bf0d7a59c43b18621070e0a9c62384a518890a9e0cf8055066a0c0415385870b26205444c88b9039630742528c1a8b270b2c14045878f2a16cc91f42a7859609bc3698c1f0502072c15343878d7e2d842528b5e85071e5417292d884c30b943ca837525b21a2c35f87630c6631e42528c72847b015419a819901da2a2c3778a8081db09ac1ba8795033201541a38345066a0c041a080ed2ce21d8c3108633033e0a0c53a8a3f151a29c45448a85059a1de40e58a81058a298c11e85b904c10a0e18082d905060b142c342838d9e0a0c5cc8b5315d631346088c49188e039c35481c706d216e411e87790d0a0c36a1b86e485071ab413786cf050220541418ba116862e44170c1cb2dd10a0e3568281102a09bc367828316ca30840e396e885071ab4140881504de1b3c36f838703925ba42548c1c84c31a04a16889f0b2503b602a833504d60dd43ca834101da0b3416c8a7481db067c076423d895208f454440ed80aa0cd41a28347050609ac1ba8795068203b41308c6b058b176c10b928284c30c0413086f1095229d454686ad05c10a0e4d284a911e503b638287070d321b3c02a8347068a0cd4180826b06ea1e541a080ed050631e46238b61150a208413786ad038607641408c1d054f5ba440a42838e0a1c1c13084a9151223d4546863319761de426b8c190cea531c87b40ed8de21b7c02a8347068a0cd4180826b06ea1e541a0838701da08f4130c4a9147d08f62548a6314ea2a342dc86ad0ef2135cacd86e481db1c1438386cf00aa0d1c19a830104d60dd43ca8341188e2e7c4d38a8518fa09bc0e4929518d6128440a845718ea5ba460e863b0ece19d429086190815015613583750f2a0d041008385074e4b5491a8193033e06640c582ad058a47e414186f10dfa0a9c36980ed00aa0e1c11e8c4716022e7c5428c7d04de0724193929518d6427c40a84572dd242dc97e824a847b1b4c11e8aeb160a28fc564826f0d5a1de40e485b90dca2324b7496a115c108f6254878314e901563698c4b15162e8c63d8b671606321413781c901ce1acc26b8327252a427c40a881d0f6a5ba43d987e911c2092c080813b0e4a203402a967681db0a9c14186fd0e0a1c1c13583750f2a0d0491a819304c206640c591f9074e0b140cf92d501da08f43b3863914c2102c27c8a0f0bbe24d211ec7070dfa1c1437884ff0eb608f43f88c18847b1b4c09386750cee17ec30986190b6613e411e8ad315862cd457c8a4b0392157c35b8a47112e15f211ec30d047a2de4b728aa90b87039c68b430d862a0c34632423da18642dc52a854502262dfc5ad8b850d6e51fca71872481db0a9c13583750f2a48d41a08261074e0ab414187070e0a1bf4378869b032606640c582af033e24143b380ed08a6170a076c4ff23f2049c27c892708a2148421d823d1286257452c90c3213e03b452b877914bd03b685b81131a2e41a47d88a5501da595252cc315061a29fa52ad0c3216e) (ReplayFast.packedGroup 6 0x128c54a80d51951093e06c84a7195107b6a098cb083bb0b8c12d83a682cf12a454a4137997a1b0c3888bf30c2627ac4f485330f3a03cc375830318e103ce3a18bb1217e1bfc3048419089e14bcacb90b6819727ac4f484a3095212746548a9519621ee436e80f308be032c62c82c32cb2510a076cc57198616ec35582d70e4e331409b816701d904de6618c570e4e33142dd86ab05ae0c04076c2811246206c3b5877f0ff632dc0768d13198230c431b813717e6093c30b81dc826f330c2dd8c5705ae1aac140881b0ff6205c41e8247026e43c20eec4590ce9059e3938cc50b760b5c18c8303062e2c646388bf3128230c468987fd11a617743b5877f196e13bc9444137838e30c414c829f0e4e0e346628303062e31c44a08bf281db0b3c2af81c90d6e0a0440a881b113222543fd88bf0b2a15f40f38d130bc61094123923b10ca181a043c7cd010101b63ca8055068a06640c5819f010e263428f806d02ce01541a28795010e263428f83750e0e1d8c319806d052209ac0cc83412ce2067c0768271068e0c041b38137149a28f451d8a491486095c0e580ef04c104de09b8a650dee161c40a828505b22b9a09bcb2f093e2c9a036c26b06ea1e540cc834100aa0d1407180870e0e1d8c4c684ff068e147c1cd819f031603b4180806d03da0d9c08980e702d21fb43f2813700f607720f6c795131a147c0f68b7b093e2dca0f6c05106ea1e544c687070ec618ccb3884ff068207b419d830d2ca22d6a0f6c98d0a3e09c416582e10b0e0d9440a81ed16ee2dbc36981cb01d21eda0f6c3750e0e1d8c4c6851f0db2127c2548b710d7e5b6c2cc898e80db09ac1ba879503320d0402a834501c6021c3839671131a13fc28f818b01da0d1c180833503da294452f836505064a54036881485070b341648a5d258a293a0f7c82d2b5507b63ca8087131a13fc28f80ed033201541a3830106ce044c0f6807b026e1f8c95087eb185605a40778aa283db0dd43ca8199010e263428f87070ec6067c0eec28304d60dd43ca81990316021c4c6851f0e0e1d8c31980510db201541cd967103da0d140cf83410176036c0219515003e0b0c0ee82c503de086a19aca7714a603bc19a433b96aa318408980e7082d0b865a8849f169d095e13583750f2a066402a8345068228f41668257059a0b2452585d914710b6624f8ae485231b4c36a8b228507115c328821a84af48fc525421ba47e2a3a0b3cabf157a127c51b4087810e095c170408784d61e5402a837506820d140c58387010e0e6c0cc816703da02ec22984510b265a645d941ed8f2a0dd436c80510b2e18e4ab24087843602bc043867482cf09ac1ba8795068201541a28387033202d40b395430cf218642c9888e82cf1b641ba8055073602d4141816704d61e541a08301068a0d1c076818b070e067c0cc829105b2148496c83010726014c0f681130676135c4168c2a86772adc66d82cb0d6e0cea290c0510c26174494294de8677148419d8ab68a43044c26b965a83db0c041c98b8514ba1bdc26b86b305960a043da88e10e4a17ec0f643938b660b3435684a90726297c26b87792da256643724393859a12a435686d900a2044c607839318561d4454e86f10eca1d8c31c85991c6a14a21c9c6ad059a56b216cc3750f2a0d04180834707360a4416c430d8952294a16cc34507360d1c1ba879506824b640f6860d0c32191c27c87670ec648c445e85210816265c25488f083db1b6402880430cea18e4711859905b207b416142d985b21a6c3ad848d2a290b6636c87652c821a92148c5b300a61b6434786a70d161d943b184ff0c4218cc31c8e230a524c84072829105b20c34254833594a60cd453f430d98ca0cd45ad42d980a256e42eb94de85230b64165829085b30e4c2b6836505b2072c16682c90b86044c18681690d025afc3f745c394ba56e4527456d94a20cd453944178dee345a1c9cab514b60cd637b830d8226345a16cc36504e21b4c0e587b728050a0e0b3826b06ea1e541a0805506020d141a380ed03160e1c1cd819f04e2066436c8051070a0e4c319863b0c6218e4043856d0d1e1a9c34587650a520b642cb828311de293451d8a491832223c1b286d3039602ec30c87550b66105c7118a4b26420b343bc80e506190a0e02886d90c7618e42cb86a7010e18c431982710596170c14180bb18322444485833512490a0e318863b0c6609c405a87550bf61864447892d1222242c49286f70506236439285430e3d170e165863b0c6618842d9841709522ce45748ac30da6072c52388a1094a22e458e86c91669165ea00809a882f194432380870d7e13dc2ef8417111d0b66318863b0c66188455c8a3d15be244c57b81cb1832223c36986190eaa16cc16c8a470952228457c88b90b9a2bd216cc2d905aa2be4adc8ac68adb09ac1ba8795068201541808345068e03b40c58387072618ec319862102ce067c0cc856d2dba1bc43828783111e114c33c85b30b2e2ae451e8adf15ee170c16c82d515f24b0c56345c38da6072c52388a111722bd425487a115f1165e3ca826b0cf218cc0cc8055068a165c52484a91672175c589459780aa0d141a385c30f2a09ac33c96dd0d3618ec310818b01da066418085b304e21f9c51d8a3706ca072c2cb82cd0592292c9618a388b2f1b4c140881511321edc2cb80e501de)) (q (ReplayFast.packedGroup 6 0x174c0de4307816a00746e582ef82a60e4206ac01d004206540cd80dc803b0bbc0a982ef0aae02bc06a80b5080610041f883b1003a0fe41d695d508f6105c70891691da2384c013957311562a6c861918d0dfa0e1c1048083060e1f0cb1b9184882f0eb405a846b015e035401583b5109e1f0499282ef080257541d88023089e1cfc20b924b2562080422890b103ea553a228c201040e46d473b8f06889f430c1c380b904f2020a20bc023005601fc100834885df02bc06a846b075e008423e86c90d8a1b2c17793db082e00ac1da884f264a02e40cc807f04020d6413c4417880200841d6916922fa113c0989079024a28740c4841685df0eb409682ef22fa45a4227c0b51da2009c20083f9175246142a880a7200a2a5c9c542ef804600ac1da884f264a4a2c04140d5816a0ebc01083ad1eee3e14738803500520354177847d1f364f6c9af80ff22a90bbe7bb80b51ce200a41d68f851a7e34f4235840308020fc41d8801d07f2155caea847b2ae622ac3a186fd076a211442882ef210d03560a9812d1eee02d47388029075a3e1423583af08fa3e6c06a813d0d7e4d7c79b88450966214405394bd1e46547c24f849d120d110e4f889f5084b0ebc1d684a9093a23eca9689ec88331b0c2c54417875a45a41d7848d230a120429a89fa87270ebc01081092ac50e4620083f12b150e1e180840100420eb40978135014e0e1c1c9812502c60e448be91a50076109c20b80b92161105e015820326f201fa1c8c021080204bc09a80a7072604a414d83f12baa155c38184f508d61b1454d8e1301720e421c9c40308020fc41d8801d07f241e46c190951b0200acaea855709ea11ac23d93451156003c427909b2c9642c21c8d4ef21610e1e20083f1004240947df855727c90d9648b89a1062a272a1adc43b00ee1314b4f434b840a42921a3c105271d0cfe0d7802486770114020932086730114722433595fa0c0c18d8b048633057c6d9430d80f213049f943078a960bbeab892b511090b8627980d909f10b6607195e301b50b2e147821702a254e2162c5d529590a7e014945c853347bca349490852f123c94e932085231e6c4c742858986551a141c4c52a8d0a06423940a84f3430c10190b084c33f8c0e28ffe84bb081c45882250002591a12bd57526d9093e278938083db1db437986b0826f29ac25284a917ed03ce4c5877b130d03c60a9912a81db03c4649819901d903c635e8cbd0d82315c35d8cc5058e0c6c3ec80ed01e248bc07985d9176d03ce40a889901e62dac07680f1245e1aec66286c118ae0b1c35e8cbd0d1e171c66086d3238e07241dc84ed2a5a03bc65840f3830a03b2078c76b0d7633143608c5706360b1c3538281102e20f40788cb916d503c635386bb198a1b0462b831b058e0a043da88e1103a21d440d87fb0ed603b417586bd197a1afc65486910d1e1b5c07880f30cf64f243908c710d060de423b879f0aee32dc24b8cb123e254b42918c59079647ec6ec8bb71a2630c2079c6bf19521aec66284d30f3e32da076c6c118ae1afc65486bb198a1a3c54a80f30ed603b4649831b2946205c41e849b0b3e04dc65840f3952a03b464980f305d22edc15786c118ae1afc65486bb198a528c40a88990d7a32f4347849b19624c841dc91c7198207b409bc13716d507b63608c570d7e32a435d8cc52946205c41e831b05961a341b0838d048a16ac61840f381da324c54a92d103da03cc5b541ed8d7e32a4347849b196204de09b84a5196d04de07c873c81e71b0462b86bf19521aec66294a3102e20f440e87b306360b2c073836102020e34adc85c7176e33040f086d309d903b635f8ca9152a12940cf8cb68197032c0ca80988197032c04c8cc3192603b466280f318ae1dec09b81ed036e32f20f6c5dd03662eda09bc77b0d522c6416988cb11a6229c9378cb916d604dc54a80d71952136435896d10de231c419c93f8826f1dec16988d324de32e409b8b6a81e703cc5b58cc30132061454a8137894e12840f68ca881e7330c06580ed198a324c3bd86a905a64b2c4ca40ed9632032c04c8cc319261e7430b80f301da32a436295110dd631c43788cc318ae1ab404c8c9305a60a0440a92a10ea206345b540ed9986324c04c80cb01e6315c3568b1905a60a0440b88cb01da0cfc12781372859093e30b879d0b66059e22c9272826f31c40798c570d5a2c641698281103a1fa440d8895102a4a8430b879d0dc204dc5b5875102261a043788139099e11c43a086c30afe32f209bc4a703122a52076ccc31926026406580f318ae1ab41698281103a1fa430b820102ce04dc26780ed176e097455d40f38c2e1e7438882010a661b3c4f589e90d8e06cc1a586eb0e862edc5d8816701e642fc63886f10dfe13a4355827106ba10642278ca9216e110c43592cd2c0e181c2f282ef105e03ac41c88bf08da330431a914e819702646498cc30602032c662824f16320c1c18c8c7118ae1c0c363879d24f1093e6618c930132032c662830109de059e3ce928881970c8418d8b1918ae034c1278a948133330c04c8c57196e059c65b84a301ae32a204cccc3196e324c3bf82570d5a0b4c04c8281102e0a5a04cccc3192632dc12b86ad05a60a0440b883d047e324c12b877f05a632e41c88b6b06b60d7c1ae8c3118e209e404c92910195095e18c8b190952) (q (ReplayFast.packedGroup 6 0xdd42008021102a4a841378907030e06444a38125125630ac94689ac84df03fc07489c700421832079c0e9003a1d2c07986eb04de1db40cf89c684df1d2c00e80f301d21c144e5416b8806100415e836f2dc103ce07986ef13ce03cc377801d0ede05ac0f7c9d7038627420b5c01d0ede03cc36883af075a275c91f85c70bb2277c4ac81c92782264c13782c902d6274c99095870a32039447c89390d720db4906416b803a1dbc4eb849b033a23e2079c74b01d2007435b87b3136d03a600e838501d21d2c3b886b70d4e1ecc4f340e9870a00740748a3503de28b41498a2301e616cc2da85a909d903ce0748a35003a07bc2ef8385145a0b4c1498a2309a611541d6816b0c760c0c07988a10ffa0f5c2ed8d1309dd05ae0748a35003a07bc2ef8385145a0b4c1498a2309a616ac5008455075a0dec4d884a109320f641eb890913ee014c2e485db01ae13b4277816b13350c0e310863b0c6603cc27682c7839622e2149c01d070a07bc26981ef003a177c1d68dd283df07bc14941c38042224cb2881c31b850a4e07482930bae279a149c0e924d6279c91b8255804606f211ec5d7144105ae2db81c9060608f2074c0e902d600743be82552b720d741638a0903df07bc149435d8bae275a163c56f004638da149c5d50a450956074816b0f66065448d41ef8c26162a0e1c3af09d61e820c4c3b1075a277c94d895882d700743bd85cd125504a609486330c7613b40e580f28253070c00e83b1075a16c427681cb039203cc277837f04a903a600e877b070a008409683210d02177c353812902d6036c9ed80dd052626b41ae8189128e0e0428e8cbb01d106261d7811303de133c23e416b825a007434085df0d4e04a41c283210ef60eb40c489470fc60d8406b87b913321af44ff826f058e4a544d686d501de205440b870910321edc3f5883d2ce213fc0b5838d044203ca3f1c321025a008407089f5052613644d6835d022607ba340c12d00421a0444993c101c11a0609680212cf103a627687e30da600742ef86a7070a0c843bd83b1075e133c23d9261135a09c41ae86bd01ae241c16881ef0226251c34094130c7627fc07980e903961fd4417925c8d7b0c8409680211332036c1639295102a4a8461586bc8fc71b4c00e86a70bbe0e143bd83af08fa48c43658cbf2ce226644ff80f304de0b1c94a835f039620543db80ef128e0e0450f47d98936274a35bc6b7139e272c3b789be8f6b038444980da8e7b1ed47c5429387620ebc846829324c104a6200802102521cf409246a78d4e1dec3ba8a348f9b1b141d7847c8d7b06244a345cd832a177a2c5c3b10d7a17342c544f1804613c40df47b58f6a286c3ba8a0e8f6b1dfc3bb8a308f670eb42eb845507ad16ae1d783ad0b551e8635f847c8f37008c17296108f070664035474386e208d239ec51d103116a61d883ad0b511c9679e96b721651c86b7190ce8e0b067c375c6eb0e0a286c3b68a168e0b1dcc3bc8a348dd728b4518876f141d0a9e49f8921134e0a9c48046cf87620eb431b91f48d6f1adc51a8777142d1ade3be87711435177e2ef8a2d0efe285a358c02101bd1ab624c89fa8cab1b1432a46a794621dc45164683870208ea340c01d0bbe1dec3b8950f146119ee7e28c0d214118c60cc860d8326036a304cd6b1bf9177e3bd877d141d174e0c5809a8b5318cc2d445c3855a49022d5c5170919167e36c86fd1535165616388a88aff019406f457d84be48d22b6c3ad00ce0f6a079c0f312f513be27789628a47008ca56452193b616d44f144f18baa06e2276c4ed145113be4aa877b12bd13b6513877b1385134e4db89e30ef6279a23bca1d207d113e0989060882f12744e943dd91f212a44f143878db60af416086d925cd007600e8f4d01523a941ee90d32c420e1a1eec3ad21c10e46b7487f703cd00761d690e1003a0f7405983910116434c0e2800f0076523420b864d1e11105e01d84212891007600e83ad07ba02cc1c8808b21a607142d983db001e466c108841704d2256220bc5b30056008c0ef95a3037649ac2b789e3076e16e471c43dd87ba0e448698417089e109c01591ec889f434c1c883dd082e1144096844f00424d6a228c9f92961105e1ee90d3003a105c096815327fe46fa20bc417089f01ec1c8808b003a042405d43dd80f60e44045801d017604241ee8417a1a6008406e80db08d60a3c13c92b087bb0e441d6801d2336434c09692f129610e461c880a51fa90e461c38fd5075a438400e90d3007a17ec6b580a121623a94196839104f2440c6df85851a650e4619694fd0f5a4ac49d487c31bda1ad40f0885110d62c521c3c01d21d90bbe1d683d681ab07943e7401d81aa007405a8023075a105c1d680b501aa0074010839107ba0bbc1c384a5094e283c9e080de870f008c48084a3070e241a177c0b5075a0354177916907220f7420083af07f254b4227848116364612227c02313f6128c1c389fe85df035405a844f05de2fec1c8c9d7092e1294183c9d32b0e23e2177c44f015e11c41778451060e00a432e866b0ca242c401a801d004211dc1c880dd23be03fc96e933488ef04b40a9807d139a4782177c01d05de3e6a229c7c11ced114600e83ad05de4692227c0b5075a00744e883dd01aa175c2214307875a02d406a801d00460c1c20bc9d108860f741c3d2372782) (ReplayFast.packedGroup 6 0x5c71996990ec907b620d952683130eac25892ea82272ffc5fe85b7171503a618d8188804702847f4402188362a5ca7a401d864222ca00bc113003a175c00b401d802e115c011801d004203a40ca8559002e0eb41c983d8804707b4011423d8052517a0f7c44719ee47b20f6c01708ae0a4c0f783f903da09520f7c01d004203a40f785590f4907be00e802101d210041f8879325e907b608985cf002d044e00b845703d9008600e819f02260084318840107e2036427c83f8822700840cc819301b9008e1d783ad09ae110c1a28a0f092e54b44ff401d803a115c00b401d80420eb400b81ef056e008c089801d0e7a175c11e83db24d615fa089c017075a0f6400b82b700ca1e5c16b40238326005c010811304a60bbc36b80db00461ca49e042ef856e005c12982d783de0df2089c017075a044c15b81ef06c10b3e0ca80dc856f00840ca801704a6109406e42938bb615b20f7c017075a07bc20182b705524acc12995850d4613a41b24253875a044a0f7c017075a044c36c86fd00461ac20f6c2ef002d0626359859529c61c7a079c22500564f4a011c3b1075e136200bc05101e6062400b80230f1e115407440238312008c4eb4017936e275c4f580170047278c1ee89d7075a128c4e887b9082d005e3bb801d0046005c010879713ce07b4190831b2d5a264c06988f901b212944e841ed8eee00743cb89e703da23a493788e7114e1bcc8fe89d1293e0b3c168895911f2176454f41eda5920a4c27f850112720dac4e940f3831203cc0f6819900a2134c2cf40f393ce03cc0f687910312275c0cc83dc83db06244eb837313a6127c0cc88f8831307b44ac8189060e278c1b1876b0f461e743c989b713ce27ac37982530ba20b5c1ae81ef12fd0d8e0f68959060e278c028801d01e6279c0cf89b70eea27ac2cf86c509310c1e3cf95b885af03cc3b586a907620ebc47388a7060e2744364847d2496133c2fd871c83df0d8c37980f30ed60ebc1d692c903de1d3a129c3630de60b4c079876b0dbe0ebc1d689db0a4212a4464889911c63464964874f12fe07be27f8621091a094c4e98509127107b60f789e303da0b5c1c789e70f3a00742768775048a27ac3c6897e871f07bc4f189db075e0eb4079876b0f461e4c2ee89b713d62324122889911c625fc96486cf09fe277c2469615238d0b5e27789e701e61e8c4db8245048e25fc4b786cf13be06dc2dc95dd132507b60f789e305ae008c00b802109d613bc4f380f30f461e4c4db89eb03da5ab424c83af0d9219920f6c3630de603cc3b586a907620c841c7883f107a233445386e503da1c7c2d989d10bf6492a277c0510f3a1b0c00e859f13d61dd4276c19f136d13ae0f789e313b613ac276842513cd13b616b8023002e0084079876b0f461e4c2ee89b713d6234c393836324de264c1c780d906425ab2275c1ef13c612664e883078932129c18341ef8a660ebc1d6879f03de03cc4f38799241e23e415793210fb1136613b86c70d490d861b987cd06c1135e1a284432b0e128c35644d38d8a1aec1a244a98d5616d4372448b8cce19743a344558d76167a212c3af0ca9100e362859e87f30ebc365847c874b42941128fc8871b0abc15f81fe868b110c1a284a7094a283a1a2c901068a241a1b0c38d11fa0d8447d438d871a0d8424f89f0871b27ec25289ec86fb0dcc1b2c37d06ca27ec25489fe86fb2404483849d11f90dce20083af07f20eb4246932101f214b21b5c3af075a03e424a43658942127c50743618936125c480435d8c4a0daa074c0e901e6272a1a3c405123d067615b819c830f01bc0c3434589461092199c0bf068d0c0e0ac8da685e3153468742cd882a28ba164c31f12750a9e01583b685271dbc28242918b024f0a138c40d1139094e129837c84df013c2d0425b8d760a420e1c4350b4d03ce38880f28093009c49740478092011a0cec2af0915065e1fa9428830f106c845416b8a9a4dea09cd385074904a61d5962e822701941ec40f381d2044c09480f3137e04e417589b70bae4b4209cc8f7027212944dc4139847a26da079c12901d2044c0e180f3139e16ac4dd819b1372126c47b4129822604a40cb81c30042067406e4129822603cc20083af07f20eb409482bb05660dd41b9836f02d60e5c50d89b3129a14b43608495133a28141879690825304a408982e5074e008409c834506821ed209cc151022604a409c93c106ad04e60c884f08253044c094825b0f3504a608993c109e1044e00e81870ef203cc074826f139e26fc08988190a2e26ec250819b11ed044e00e81870ef203a413789bf031a03a4137801d030e1de44df819501d224dc4d086f7122e0d943a88113105e20c495187e9027213644dc812911ee035c4c882cd252904a61b3827101e603a44e7801d02525432137c01d030e1de4200802104de04b40cf86eb06ea01b40c5819912e624fc092890106520a4c4d382710dee0d9c61582a7105e13fca868767197618ec50581cb130109be0cf8193124106461b782db06660e9a0c3c0f301d2271c5188375030e0b6c0c8828f074d0646074826b138d061e4cc80e9138e061c1938190830f03a44e38999033e09bc0c38587120d06460c9892a830f283c07489c701e628c42008021030e06444a381251256135c14982f113590a4e1ba928c84df03a44e380f31462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1414b298001000a07b408c811d0b1e1bec1b383b08dcb14dc88446cf9d4e02847ec46c3814a3c3235ec505143a3c2a1d7c4b3075d1ae67fd8d231b5a3ff4b298a1d1f651ade401822c8d6700acb0c46b1a96e3f7a357d6671cd11ab6a5b8f988adb056c7a2856d1e851aaea5b8f188d5300f478f46a78836236c434920510a248248f9822106c91a8e25d812982a64f6200ec5e3040e01bc20d803b23de089496787d10faa557c9198ded259a04a44a484490102581c37c824b2b021dbc357801c81d705a445c80eb0fdd1a060ad8f3c8cfb533c7864665ac9e427a32ac0a11cc118feb1689448c63056c78646258836009c6c340218c4a12ec21c854f004118960ad8f448c1b009c20d937f11b635a44348241153117f620d85d9840e021a2e6c15b1cb5052e2f0814a8b4f598c2a78173295603dcb4b457f8afe40822cfc3eb0bb10fd62588537235253aa14ecfc1007a4282140d6d91fc9056e1fa815b02bb546406084c102ba104c0c2818d01b613e414e942e82b7167c2d3803502b602b404f82810b9a17f46b68fe08bfb056c2cf82810b9a02b42e8d6672229173610783f5015a2104100815d0826153c97283a30e224c0c88d428182b6027c0568fc12cce169c1fa80ad02b642a401482808b3f169c0ad859f015a417488c83f5013e056c2cf80ad1fca17349c1913e8b9b00a404f80ad1fca0a0614096868b4f02a40568e9102b70fd420d85a70b9a54640b1844710d24814428943502b6027c50e89fd1ff917362e885a70b9917462e880350b4e08fc1fa841b11b65264434920510a250d4a5c816308fe022c81f867b2a2e473486545d18ba202a404f8e728ba3106c223886910a2547c23f9205286a058c01d9499044a169c1fa80a90ba23a142ebd3a51d3917468e68ece8b4f58840adc0a907ea0574209815b0b4e130406093e32a31169e1fa859f047e11042eb8e8500760a6475188db10d248144289435274a547c0b18e9d08fe47322cfd68907e9137e7e2903f2706432a1fac59f0b9a167c86480a9015a169cb42859f09be428486788db10da1ef4434885110d64b3401d81ed0b1a53cc10f8c2d02c6053ca46844121a23a540f2805d01fe17441f783f50c8a19e43ca8793034117460ad90b31c4e17843aa89fd2195169e05684df083642ac2d3844710d248148f791008b4f5a1426f841b2cce111c20d8441075621ac434920510a248248f9821f0b1a43e450e87550b4e411a2cfc0a90ba2167a2fbc03d1ce517b69b993568ba31744b42832d0836111c43588471d420fe62bb83f88ba3137cb0d8e9e89bf02a426f456da9d621a4428841b0ad916c6a5b902089bf17b42d884df0ba2586c75045b18b62191c26f90ce8bdb191c2d845d189be43ca2d0d33923a5137e05480ad0ba216842d884df1d2a106c223886b0bda599c74e45ed90f228743278e851d4a12cc2a2871529a5137eb0d841b088e21b43de886b10f2137c2efd6672195137e50e864f207e434c25985450e2a136c26f846b02664f3485945dd9cea00f475345d18bf611042e885d68bb3150423885fc8baf39cc01e8e948ba31684b0d85cd813e3f122e2ca1d1d0d161e21c85868b73131420545b18b7216c40548ea28b6316e4054809f015a16c22dcc0ad0b6616e42e2962121a1171604f83ab0b8a3e94a488869240a21ac42385cd0ba201c4a1a838f0252058c82884af26c517469af8fd88b9b5244434920510d64b342f1841b1c4e47bc2e6949110d248148f7886d0f7a21ac42393cd08d64c4c7e245cd95223fa22e2d4910b8a587c7fd45c5a92221a49029369071e444a2dcd685013e02b488290ad2aae3f422d8ce91053239ca2d5c241184d16a610b8d088b4f178428245a1a192167eb108e9a8b2b00a4aaa458ba3f219122c3c4c50bee102a2bfc03d22f115b683394b685270a4c792454daa323cd21d1c43909764bcc2098075093217dc0ae83a31881148e2208521807a3f421c7c2990bc6106ca4888711176189c0149439071d14760398fac8a331104051d0cf01463f4228bd44102490eee36986d50775125e0609427092d0e3e01d949110d25264902838f2869145690c840a8a0b01cca25433f8bd220a200bc017067d0d6e00b835a8a03005c6de44f1802e358a277c0171a4d139600b84e483a7005c0e940fb802e03ea276c01724390f1600b83c489d7005c90944e9802e145226cc0172a01135e00b940489a7005c33e44a9802e18fa251c0172719127600b86fe8933005ca4a4497802e503222ac0172875110e00b888e884b005c475440b802e102a0d5c0170355009600b8024882f12f425f95472b81100e39f840188020804a2744019b5221ac46d4389851e0e221bdc0811bda21ac1bd43f988e20eca1f8c5690c890f761c58bda876320cc2f643af8a824c8c99843ad8aee41f422343938e1a0bf21c8c4710a8252f2140c46b05024c4a1c7d48b0396554ca2f82d507210df6a0b859686f7106ca624373897651f21b5c38b04990d961e991ed0d6a23421b1c1351d050d860d481be86bb06ec0e081a90d961a921a2c0170182009219ec13d12050c1e13982750f4d07460e885c524d10bbe3648e3485af445401e8fe0856f323c644849d190d0a76a3a833d02990a4e208937d05390956481936309965aaa0edc01706f6540440c41d5802e07540ed802484a7) (ReplayFast.packedGroup 6 0x445c7768677288a445223ac00508ea07ec2c285a9292221a490291ef0be6162c00144758836000c002833f08ea177c86690b3291a080c0008d688bbf000c310844108021ccc33b447588ea04b4002833f08221884001844108061cfc8668eed0cee511486544758006106c37785df03f616142d48630867f001434080030dee1af42c281fb0b5216cc001808d067e427c09a90a6867f000c015806f08360eac2238d6923da51ec435820303da11d4268846f1b1a0cfa37bc58503f616a4001841b0dde18c485046818bbe1a0400186bda19204c409a903f0d4e42ca340c0030dee1a0489b81310d791a060028681214d1bde001802b025a001420d91ed28f611ac2b78db30006106c0158d69040642f4001841b005635a434081ec8bbf00142ef90cd0ddf061c00146b38d66000a340c41b291a0004a5b45df80065234a48800128b10016059800486cb187c100808681ef054469d828f021241fa011cb3f1611001600290cf000a008c1b2400586ca001400186810dde32bc2ef914701ee3afa377c5190d030d9400286810c8e42ba340c0030806191c2c7944e86cb0d9434090ce8dd704c450e90748d030d94850800506ca17cc86480032cce0e2434086a9826a04c4b4590ba8d03000c20d8631876242ca2e6c20321650d96001802b000a16cc20d85cd0bbe18c49028851241247cc0e583648c63000c228884510d24d1478184d5214d177e2d986808b1f080c86041ed840642e2002c1ed219e07b400280239ad6008c85045238006106c46d808710d204bc90295e520a1008e46d8869240a2144011945b286a11fc0b190d1239a177a011c5230006106c1dc80231ad2021c00080a11fd204bc3218fb30b1e3ff2011c2030045148e39f8159042e042414782cb01b60d6405080bf072e353cae441ed800a148c0f6800308a21b0c8a380f7217e04bc82e8a1d2cce44fa07bc00308a204b41dc8109051e521c06d846b2cce03dc6dd913f06e642c20f6cd6b03da1a0485541ed8006100c228802b083607b4354909e83db000c20087390e661c4420184110076106c46d8d7b29e651ec0f6886b10e2080c13c82430ade16342da88870be21e246c788af0a6638b2291c0050a46000c201802b083618c484f86d5830e1aa68f6812f08d61956ac7903a8c63000c201858b883635ec10180a11f85001632a90cf0caa18c486690a10076000c46d963f29e607b4434821f0b1a4814a1a90d12192058c002903f26c60cf408483fb0c82162a32ac6310caa1b0c001845122722db409a86a920b91b0e0018451025a00ac20d88db1af6080c43582011b3242fa35ec13520b61aa684f86a782121902340c00300561a9a32ac655214e000c2288135213e04b4015841b28f619f68f6856f1b7119560018451025a00ac20d88db1af621ac1008203108e53440f890b88c6317342f9c0a11f89173605080030056106c46d91ed10d611ac6f68fcb2966563c7d6456d9bda211c0f88483825a52c2202d0510c82427a1c7c1632b8d0cb6208937c85a711ec9e8422d842e593a077c75b1021008636886d52939000e46d80030ada120c196838f02b621a49028851286a547c0b1847f239a587c7b8400391b615b42418021071e000c11f862102b621c44348887240a214490494352a3e47cc10f81cb02c60da4077847f0daa16347a28657080a1d2c7a18d1f1e9a08b42a0871505a620122b6c15b0d86000a241cd23065b1bec00142d38f021e1416987f48043056c7a480030c9a0e3a001c021065a000c46d886910a21bac4fe85f2865b0cb42fd815b08821954786432d80060e3c0ad841b08821aa433e80350c8e1bbc6b685f3088d03ae23c8153263d0086b33800300420e3a001c15b1e86000cb33832d071e188420d83ab266221ac4348879108e48144289209286a547c8f983690906072c34084710b3e0ecc282857701d50cb60ad8f430d02586c001933110d22144a8f847f23e64814438888710d6211c2a0815b0d023d242c680030dee482410f943502c60e3c0ad856d1cb6192420281091e9a1d2c2e695831e75000e0ad8441065a17ec0018f19007a3dba001c15b065a0eac20d87050bf6110431886550a823c4c224800310d63c6c43c88470b3e1af2384c57708e25392196c15b071e1104354864702b619f4196815b0e0b586c79e46ff82a222da33ec15b0cf91bce29b930e8d531aa47ba4655807a1952196cf95065a3dba377cf1d065a3c4a318cf190142399a2e6c28f02a2036c071801f08d657e469d45ad8966580a1c7c15b1e9616b43778631014a02cc37994910b66056c2e6838f0dd7056c375438f871e3cf2379c15b1e3e056c7ba86f3016639b2318c5ad0c611baeb0f8f128c6318c4220803d0d0116b637585ad0dde197c31846fb81661732318c15b0c6200ecb418f388def056c79c46ef8b5a056c377948f1e3a3dcc379d4610052587ca0d940b2a361294a1f46ef82b63d1c0ad86ef0166286472b46ef82b63ce40ad92171e1918fe21d84bb0816054c6038ee48be7056c20d88692c3e214431f8f708b5b16b4b1086808b7317cc2dc45f18be2584a2d6c0a10b9907560ea85ac8dd7056c7a545a781423c32202c4390a621014322458fa98e050c2d34005883604c400283b18406021a1b3c0a51f9504762ac8eea800b236c43587c51bda106c1d581310966)) (q (ReplayFast.packedGroup 6 0xcb408b901509020f5c6569239278248bc4ee851a865b1304001857f040642dc19690e508d617722bfc0030afe17422eec03b0006190c42b887721ce359487645d188220ee41eb916b22da45cc24086e117ce32b430b8a2109f5173e22980031f92124422885df000617441008203216e056439f85dd005640d42e788448ba312442e885dd800645ac2c5906c8ba312442bfc0030afd162e01d85dc8aff1744a7e449188a611442ef8411000617bc21c8499298e153c85b82030c8e431c25d8003077253f41eb87c31cfe148c54b811688a702840784117a02e1b8480d40f18006114c7558035077217bc323912f0836133c208911107b603c424882010c9242c43708523093244b44fe885b278a045a291d3dd13c1045e429885b108e1f0408b82a68923000ca7e92b10f8611ac4288ee513fa44b2229c0031d32162c32384530afe054c00190e7004e12449d687bb0402080c42381f1216d114e2c580031d32000c29188d526c24214100812d109e114c85b45fd8b0a17ce10b84df003e0d222efc6470835177689493a48ba31f0c2e7c8512a3e1204872441b8c9a106c228c0032149106e00190e308a25a141b3858b0006106c84290b68837000c20d8ed3118a04c435390428b17000c863457f8006438a291c0031af2431a228c00321cd106e0018e99218e00d47698cc8880b302c1238ca32cde3292200d5f527010d1603c834487772e945da832115950dee0338bd886cf000c7a0428589da0d6c1424307a3ce287484c42999d2604d474d41cb82623a120adc3671d21000e5eb8002800b21ac223400382b6001420d844700064c04013803500de106c1d5886910da481442883070f7a4824a1a83bb133e016412081c701ce0da4a5d82d51046523c403415b800600140138dad0396056c0528fc483970014001934702b60a640e5837b1fb2427c097888d20a10dee00280032602056c2e641cb8836072c3de949a83970014001930104024d1c0968e76830f0294007415bac420016291818702b61004001808b001e00ec002837b0395100e6c38ea08397000c015841b11b647b4a3d88690d6a48144289209286a47cc1b481cb11a222e46c388088803000c0c3808b02b6003c002841b2c8a1b0c759415b8006061c228812d01160a6400284030802056c0e28a190c9a3b040978ce31d090deeb418e9082b711040c3808b02b6001405d41878006001420d81870ac200ac220857f0809061e14c8003000a100c0c38e93025e3a144468e7286cf080c749429985320d9cb1090c8867f077c9df429986f60a64106800306ce0cfc096841b0b9d0a6614c8367067e586c001860d0262414450e85d086f7000c14c8367067e586c2c5436786f600143598e9485331774001802706ce1ae405282988bbb0d9c291c0051d29045e2b7811686cf0a64359836686f7001474d4299800a000c14c852306f6444c8a58ec7040651421bdc52300060a641bd8005026a3adc69186a886f70cfc2918299000a000c7538ec71d6e080c1bd4523ac421bbc14c85228aff361c2ee4523800600142918ead1d76080ca274523826a3a4a202c03d1d010a6600280030532148c2ef85f3025a04c4aef857f004e189420280ff0a82280a2f9c0030532148c46e80050006106c2ec8ea68bbf444c3128ec68a470a642fd800308361104015803d1b0e1ac214cc2990a4643240968d6b000a000c0ad841b026215fc01385df0dd6460439086e48bbf000c20d82170b9f281c73b457f9cf233e4744807702de4ecc060864107f64aac081810b03a7074c2cb4523853204b4001844100561acc2bf821729ce07c214cc00508820ee41ec8299067e3b1c7668541042e0a3c0a88b11033e066c1ac83bd8e760b6219fc8dd00050a6600284410006056c46293ef08d615bc0a88db32cc9057e084946e803b0834aec400581660a640af81fb003a00140018109077a04b428c833e880b04d409884048a3308041048475a8de427a1dec01d00060a6422890a0867f32bc8504299803a0a64002429d8402443214cc5fb08820a720afc01d21560a640af801d000a000c20d9645067e427c10481350a46444a19fc15f000a000ca2d847f143230b420d96450532022c084801d0c82058c8289673223604c48e691128533000c0af8451003a0a6488b415f803a0014001841b0bf6014c220815f2c8a1b3a14cc0050836000cb22815b2dc6021a0afd117007a3f8a00ec33f08ea0014001841b003a00ec103944f0a32057c14c966711b621a49028851286a0ef40b1847f2a32173c0979071239a41da2e7d14f239a42ea0afc003040e513c0af858b2296599c0979175143a41ba2c5d6670d5114660fd8109051e137c00f94410b9e06f226fc28f02a2036a19fc475000a000c616816311b621c44a4886b1bda022c14c812d067e081ca2790c92a32137c8599397207d137ea8c810900060014103944f08820ee414780db07ae51040ef824d070a262426f4475800a000c103944f0be50cfe14c8003000a081c267944f0d790a66002815f8bfa000a002c0b302be000c2208299025a001488c8281005640c46578847040207c475f429982be1bbc867400582be001414c851882bf02cc23a815f03f616142d4833e82bf11d40af833fa13e4284001841b00561b520afc475067e1044002862100061104201873f02be) (q (ReplayFast.packedGroup 6 0xa2c14a96570bde06bc1a2834102f205dc2968107274505de144817d02ee131416186a5090a4ee20bcc05502f206821a0c105008a008c0d9806b035e0d1430c8333086a014c324926b0c9a17bc49a837703420d041ba837124da0aec32283c10b7e0e7cb628f650f1e1aa4284831519a616ec667450998fe2d842848c748d532e7c18a8bc4873f2b345978b2d16625b2c1cf8ae68b7f49ac85d8503002e030c068950886ef24d421a828903160ddc28887710ea22cbc58083091611144621a8633245a0f3a1bbc1632186093c974838104a50cce0288105086a011436e8649004649ac14582950c9a595c2f78533033e063409285112daa15741998107058611f4352875d276213140ef806706ee55642c68325216e427c8618c0b089a220c2df4325864a1e3c6058329063a32422dfc6a91eca16fc3a787750f2f1db4648474f9862090c64946a995c6090c5834511886a011436e82950c920144b2b86190aba041c23e86a505db037400c8586820f10d424284c3079e18cc29841058c9a02ec6e8804b00ee008c1458051086a041417680d111be23b408342ed8c9a008c17695c1276617bc6e8804b0c9249ac145829500a2595c21a80dd06164ec405f80c308fe077c690924328321a9492881a12b6a1c3c0b1874b0a225784354832d15b643b43bf877916191aa66bf86a92d8a14fc3c746a995b61aa43cb877915b91aa63548793083a14dc0438f9a8a231e643a7810d0a225b123ccd0b721761446226841d0a210bb66e8804b00ee0a2c0288435002e02fc0619419061656d42474105809610d43779544816f24d43cd402380460bb408282bb016e04247708045086a019c0c98183032a556498b86370c660e0c1c982fd0a5a1a6c24747978a7e15147c981ed22691e4e13c8f4c862f1dc418b452580563622011c0b702123b842f7859301b6007c0df861925ee0e4c30b820101c611ac17681df020a193405080450c9210d42fd80672ab24c5c31b86332cfa008c1c2819f0a4a04343c785470f2631bc6294793a5fe427a292c52506cb0d94b604525a162093440689491bda21c429280811f364cc47914365ad9e2d0459e40238f260e0c0be941300450bb608280b702123b842f780a10c9207040de9525144248c410086190c2e007c00d846b05fa036c97b812d0326065423084cd0ebe093c3cd82ed0a8e1e32176d0ed05da15047cd42ed86ca23142109004849f42dc86185470ee1041605b81091dc217bc326879d0c920144082925105da07dcae483a72a96011421a806703060654aac9317066618ccb3e87552462093c49a877121850bb6082812d021201440de95251442064c0c18195034e0bb43cc8333058513162629600816f1e5c05b4231886a08c23cbc4350c9a08c605d804b04611e3686392b11e81149686392b11f2108c6377939e82f310d43198524816f19340bc879702f217bc326879d0c9201443c881bf037a18641c692430176014421a804b09da4adc31b8231079e4ccc07180b7034105e6326878d02f202ea3c6c0f50bde19343ce864900a21e7c92887a1037e06f430c8617248656e402880f50f3e192421a85fb0f2602ec0c6807702f6094c011c7710046043429f96c480471e3401147a1803e54d23cfc0790182237c9d04771994259b4669877119391b7636e8d40862f0c5c8614023804642da3ccc46b038248c449a82010c2e0be43cd87988f3b10d46e88386824b0304092424f926a093c3cdc79b17f231f23cdc79b06360c3c633479b988e0c246274799a16e42ec20e89d9010e3d8a3cbd44d01751e5615a82a92ddd1cf69a28f42821b0cb485b410780ee237c498873c820b041c0f581f720324d240228104820f576c0de801f034e036c08681068f27430c3a8878c8f23007c0d394648f1f430c3a8c78f0ea23e6a3c7c135025e42523c6c33515f22bb457d92a715d5041605f8489020a03d407e432da1060cb47c3475b935e1d6a092cd7702491d9e24295468eb7070c99947558d8a3692354d0971f461aa48eb475182663cda3a7cb0115b20c145844023a176430c29f802283e74edc0f9473d91be1ca61618c5909120f24a8a83e083e7036ca5481c101c207cc929830b87c20f22164c71f179a0b24628830b18d11c9e6d29316864b2c5c56b831f160d0c5e393832518c20c5c64f4325864a0c7c627472797a2300c18d8bda87d30fa4aa5932a8e3f0e14b498bcc8e3b54f462c93168d9f1b3c82147058e76187a37dc70d05f11bde0149622892711ac24994ea8de705f43af852a8dab1b545d346ef8c6e098a375ccd726011b966bb93e88d9f1b3c7e446d5977a1dc45df46cfa3324392361c04b27791af63e387bd29c11ae693393008d67009c98c46b1943a3a12292c525079d1aa609884b3178d1a0623f850a892312cc0998490872312cc09883908caf11ec27b4643882217bc39f86248c63529486b4625805610849b295a507a518360bb938e8bbf10842eec133096611c45cb45d18cae3c8a2e7c203263115fe20e84212011040e14781510206332a249c86b10f21bca248c71923525222229c2172b3d114624e92708837104426084ec86cf0424ac7813d24ae05c4a9b40f18c9a03c4323968908350cb60998f2c81e303c41b3411781523d02078c003077203c42ef845108a612442e784c1028603149ec84930c8e) (ReplayFast.packedGroup 6 0x1b7400b84110bde595c9da92f7097e12f4aa386490c3e22bc12781ab0507019c1cf424f897e011436e84bd2a8e093c14a847b0d99093e25f80450dba12f4aa3926b25a228840de82ad05560fa2123c24f048e253c1218950848f091c1228964849f25ac4a9824112f108c605981cc83e7352ca8983a6839b005c0e684d90c9a08c20e6c1f3039a193415982bb05360864127868f0551093e141824e83e707343268795039a0a6c10c80170c9a0a341c681f3097a0aa624783e12a5e02ea0f9c219082207ca146c1cd05360864141864d086a093c1f0828d18b20dc405d969d07950a3634782af051a123c9fe83c8849f086400b84112cae093a14dc0170bde0a0c208864d2cae10d430f8051276a08c603b823085070af4141424f915e07ce27680ba839b162400b84112cae073415e82b3115e4fcc2768075018507360e685890ade005cb2b85fb0506193412781f3115d093e00b8411049e4fca141c4350bde0b046e88a930c9a08d20f9d577041e50f42df41cd802e19340b0804d03e602ea026c01702b21cfc6d54017809a005c0e680f684bf2fd453641cf96fa2dec3b68b78839b005c0e681cf042e06d40cc860f04be162419b82d8839f066416541cd8c1e073a026c1cd002e013432683e1038607fc2d441cd802e013432682ad08a622942f9404d8c9a013400b86112bea073405d8dd1050909ee261828284ef49ac91c81c0809b005cafa804d018607ce025843503165202074c2e3028d030e32680ba809b03a432681f3002e085c2f780c30c3e0144396804d0bde4bdc00d8d3a8187193400b821701d207cc2c48277039e1cb42668467051e0544061427781d219342f792f7049f13b4118c075017507ce00b82172cae17bc03c93e90f3a132426581cd1aee551c38241cd842e09ec15482b503fe553a026c4cd0d2a118c1f09317295201349a982871a4207320e7c017042e0a3c0dbc15106b105e693586e906a20aac38682fe82ef006c16289c481eb49ac95e81c0811f302c3b8808f01ea1014123966d0ef2329a0a3cd21071a07fc8fd81cf0c89041e10b835906a207041c682e70282348417f869b2a1103d607a85390a8a44b207ad1350a7e44aa074c01702a2005c1fb83f301d20a3c10b80f506ae0d641b7864d0c2216a41a482ff071a0b8c0d387dc81eb005c1478217086a1cec30d834903e6007c06140e9851e10d406081472bd2509c46f83e1053603d46a8930c802f5a1400b40d98592427c86195e106660c5c31d833481a31dccab040cda16e427c861854700470cd45f44017819a008c02280170c9a10d42f780d9036e0a2c0cc81b5036201ac1a295910c92183c0c98191074e57bc0cf818b06ea19141e086f3126a03a485d8503117a034426b40e9ad865b145a483110a11036606680170b120664069c19305b103360748023002e564402281b1068a09dc14581b70c9a1924307810701a6033406c8025032a27140bc8793026d041e30786110c9210d402286dd0b12595c2f78109046205dc083954708fa0bb2118c55d06ee0682074c30b0046005c2c4864d2cae17bc2fd86090c9218443078231032a593412782c923f20e4c17e92f70de226f43c9896712d603a44bb424fa1862714288824e8c13184c00b430b802e008c2c4810905b108c621a80450dba01e49b78608804719341188022818703841f080db038622940dc80150e4d008e00b861100a2193421a80bb0096374427682850046030c05f848f0615008e05d8dd1009601dc26b96d701b6008c3c8460980f21b922dfcd6b0c1234bc9ea8d028a23011421a8633084a0f3a228c6170c2a11440e0439f8f564c5a1b8c1c30e390d0684f95d3089a42da19acc89048630a218fc935062d0c5618a8c91282a1d3a18ac2430e9e1dd4617430f961e2c343b68b0a860b151429f8f93203a4d948ba417d82fa31bc621831518a90a2658b8ef5160d05f658b8aff061e2bba082c33515d62bec1848aec802f193421a8051002e04241f081c31aa24ccc084802381760614a2640178c92008c21a80170c2e1854938849d003606ec30a84350c9249c424e801100ee1c0c38086fd0d26014430b926b0516193495280bb2ab2070c98b8637020a05f40c98183137a14b449a879312e105f600c875501b904160ca819f031a0e0c39440178c92008c935829500a21934b2b8435020a033406c813d0326060c0ca8231008a1b7400b8409004a06b40be9407264e4b020bec93502fa1dc43c9910317165abc5fe417d886a1d2c31991f9079e11fc0be828906660c7c64f830518f90c7e189831f18cd0cce6018c010ef62f6a144c7930226440a0bed0b72176527425884b520c5005e21a86dd052a06bc00b96d702f224d4a0393270a5905e64f78a0d094e23fa082c649004649ac145829500a21934b2b84350bde041402286dd066605e4b6a95c1068205f40bb81a111860e9a0bec28b00a210d402286dd2daa57041a084090bde187c02982950c92595c0be81a124da0e9caf783752c7a1a9406180dd004a117c0d68935073e5b143c78b490a120c4484f8289048230dc6098c3885132f14b588bba82fb0a2c0288435008a1b741a080a100a60a5432496570bde062c94f817d05121c3c35280c3004a06b449a824f0ee21d441cf434181821d220bec0450a2105e61998051020a10d402286dd0046)))) (q (q (ReplayFast.packedGroup 6 0x48408696c50a7e07a2047c0f1002e15bc3268069013627742c48583025203ac090808f051a35dc0c681950336145a090cf8504f20482094c09b13ba02dc0d8954e820f119409440b7837200540358199031e0d64083409b81e2005c05b864d07b65a2420885ef0462187c10080ed0176026c03b843d09da1b643198253097a584c15c8d210702252c26996cd0d824ff2076d1951efe469c0c09162813717bc05b864d002e0f6cb448231045a104430f80bb083613b41c984bd00ee03c4100809b0326067c0cc84f708d60a7c0be926b035e04a4547409b8bde02dc326801707b65a24118822d0822187c05d841b09da0e4c21e80f104020a1c076828d0a66139c271818d03361d4c15a8baf0db616bc04d8383008d0ad68ca8f7f1f6a458a154d3fd04650a1e8cd8f8522d206048d640ed8bde08b4208861f002e0f6cb4480bb083613b41c984bd087a01dc10080f124d6048c9fe8233050e4e7c10f80ed1f0a3b7c8d88a1321610a1e27b846b055103b636b84110c3e080411683db043e16bc0e696130f36134c076876f0eee3242118c017016e193407880bb0b12160c20880d989da367445740b7802e0f7c05b40cd9efa14fc7bc40b781b217bc06682cd0c9a02ec0c580b701ea085c02a40f586ea1b6421e863b0136165c1719352816f03642f780cd059a067c05b801701e203d410082170242040649a81e881eb036432685ef019a0b340c580bb01ea490c0e0935305b6252c1d340f5833217ca06cc0b70bde033416680170c9a03c407a80d90402085c09081010366060c3198bae83073dfc8cf91a722c636c48a941018bde0b3405d843d00ee04049fe8d210c32094a080c0bb087a01dc30c863b04a60e0404d40d981ea206436c864d0bde033416680bb087a02dc00b86330c76040406c81831a420b742cb818d2dd606145474183a6a62ebc9de939f1eca5ad206cc43d2952551406c4101a8aa0a1c1aa8183273e165c690935281eb19342f780cd059a02ec21e80b7002e03c407a8101053608c410081210aba0a32154c29f07760aa49588f7f1cc607947a942a99d86458c0f2910e853f3d84958914885370b740a3423180ee005c07893bf26a65aecb2496cd21b5040614780f58c9a17bc06682cd017602dc00b80f101ea08c4100810102420a340ca817d049f42dc7b090bb03024522090d19b234a3e148d68121218508ce05d81952a8a05f410f81cc846303d405b81078aba0c7a07ac64d0bde033416680bb087a02dc00b80f1042e0d640e0812d032a051c083828d08d6466c8d289d9235902de91f864d0bde033416680bb24d602dc07a8e331a4208cc1c093fd23ed03d607a85ef059a02ec30c84ec81eb49ac07a81c10d1634843b24121826a107404340b78bde193406682cd017610f4091827724d6085c00b81010c3213b410080f102421a3c34580b70999048e1748146816f02ec0b793fd2a464ef4091821f032a02dc0e6d1531ec2427c5098eb882431ba417592bd019a49ac51095248203085c30c84ed0e1a048417c8d2127fa252a066c1cd27d6064c0e693fb043203c400b864d0ade08c408083db051a18ec40c824f2bea0332146c09903d259b4ab041cd8c2203c400b864d0ade08c408083db017613b40e6898d033e24cc0f4ccb7196a1db465941cd8bde005c2c1864d01761844276858901e215bc0348d77039a184c1ed81e901d61574127c935196a31ac1898be8811f0c940ca808e8463466c8d28edf22d20a7c8d641e98bde005c2c1864d01761844276858901e215bc0348d77039a184c0a88354804724d401141cd887a206438682ff057208cca2940699a5a37ec70b8e1b00d238720bcc195151d040600b85890ade03c4309817927d61ba415595f5027e494408090b722a242ec8a4829f1d7105e632686130c2216244c786d7002e160c2b780f1017613b46bb817907260404075412981f61252080d26b131e0b22075d0b71ec2454485d914900d300aca2e40178c8e005a026d3b90f56237a00bc5fb2de6005c02684d9039a01a421a872b0e72006425d80450dba595c352847908d101a62fd96f3002e104402684d9003600640e6830d2cae17bca63951324a2131425d854f09e64b94a898435008a1b740c781830c1a4734ae482e105de06f2026c5fb2de610d40e680450dba005cb2b804d00d21ce439586a5032606646d74069802e0134208806901cb064c0cf84f880d3005c21a81cd008a1b740269657115e064c0cf8656809b10d40e680450dba005c02687392cae1cac352824f003203aa026c017009a093c2038128809b093c00b84110bde0a3430f804d0366073400b806300d206542c94069880e104497a404d809a093c14680e52186006c0de93dd002e10442f7861f040201a4203830d02020b840ca84fb08d64ac48c59079025e2432080c0751e99039612780170822073411885ef051a187c9ee8201086a01144e48633079e4f744e2847f0a662614203807500a610440ca84fb265e11ac072810110ee21bc226878c820312ac25686e312c21b840f487db02010a36127804d0c2616243738231039a005c1868075086a091c0da80672ab218cc4e48793218625dc4b5831b12cd091e03a828d048e1e4c861897712d60c244b442479392271431d8195048e245484f428da11a56244e482472161093e0e68435008a) (ReplayFast.packedGroup 6 0xd02034c0f1002e17bc04b82cd008e186413b806901c9023e04786a480d319342f782cd00d103965f88bd917de1dec067404381d617bc32680230872025c023838701e2005c16680cb01ca02dc02180fd93ca26d43bd89e0808717bc21c84d90816130c084806b2882146c19d828b052a010c23e82cf0de5039600b8047012e17bc32680cb004610e41c380f107ee1864b6a93bf26a603640ea806b0c8a1d7c08740cfa33640448b493651f0903367bc85451ef5025e00b83d7012e02840234097808e005c07885ef0c9a184430980a9016e031c04b85d5036a272440f8190812f184c3088047002e03c42f780b7012e031e2c48583004610e400b80f10bde102c2c384c3020a09ea04bc0111b3605da047c1f703d657245e78043021e121c06380fc808f005c1ef864d008e348404d8023011e033430c809709da05ec03b84390bde1b6431d84e90a3e165c17482e7151d025e07880170046023c2f7809b059a011c06682170c3213ac1ad864d1a421f7c27684c304020e340ef8439028e048c15882ad012e53fc009802d261a06541468edf1bde3e1204bc1b3040201dc10f85af012e0734b0981ab02fa1a9406786cc819b008c0bd864d071a348421c85ef2b8237c4066829b05ba18ec2cb40cd8bde187cae0817b0c9a0b3400b843901e252a4a7f863b272614c4066819508ca1a6c26392ed05fa043411940478046023c04d80e50c3213ac10b835b05fa13b400b80f102f6041c93580d929fe32ac02381298ebe0e0a083c08f004605ec04d80e50c3213b426184eb042e0d6c17e82010c9a17bc1668017087203c49fe94ff0552087c2d7863b1a6e0734b09817d0d4a063ca9286bf051a2ebc8d840e5802e03c40e0935324d653fc06cc5af175e436a066c17b1f51026e011808f00ee136400b80f10ade18441428cff1bf6385c0bf8e2900521514424408f8bde193404782cd0175023e308864d004610e42f780c300ea102c1c3827a80ab07dc021845480471924011968900aa028404d4061a23a14fc890405581e2005c32680550402085c09485ef0046104487080610136067c0c980e52b420fec25f84bd131a0e1caa3808f019a032c1b2812f0a8e41ea047c3d7247e07a2030c01707ae018429985ef01e2005c04d802300aa193430982172bc21044047838b0196271414686390886128c25e82bb092a0ada065d26b07ae48e4917851a80c3193401184110bde03c400b80550c26085c100808f02520e2c03080cb0c660f5c15a8c8f191616d464640cb87ae032c3cb8c8e80c3008c04d801724d603643cd881900c10366935819b07ae48e428d4061a4d6085c3cd8c9f189e0c9c3738e310d16050c17e40558046104400b80f10bde187c2c1858901b2008c3268055082217bc30f85890b0603941fd8387115d01562f780f1002e193401184110c3e023c05b80610a66015408395e10716034c5f0877917bd041e2c485830822005c0788159275613e423084bf115e354c6968dfb0c86385a030c5ef01e2005c32680230822187c05b85890b060154030818d032a0f5c08386d9103222bc0c88355275e110c0da8246820f17bc07880170822187c04780b70b12160c60589c9062a18f420584bd09c6140445781059aa634b46fd86251c2d01864e287710db222bc22140558bde10444ee861e8047026c054809b01421934030802301e2005c10b8201050e04040948105033e064c0c5819902f201541b281cf035a09540838f2f1e2a05947954179a4d6263c35f80e2820b03c400b8201042e0a1c0c18129020205e440c81af036206340ca8633020a06b448181071e5e0cb47bd8f2b083a1242082c10503662b420dbd11d1ea6341c88741b1802e03c42f786190c66023c1c58c9b193216d464e41afa4d615743cd417981e2005c1008217050e04040c185ef0c32023c094838b02f21dc40ca830f035a3cfc083c135020e46420d6cf6b026a457a06dd52301b505e61c586df02f2077c1b5880f1292228c43887890e3211348c84179a4d606f42b4855d0daa326c2db8c988253452485b8f61020f15fc6bd40618136028403040fb81ee48d2034c0f70219018601185ef0812026c326801701e201a436c88190c66584c030819f03320dd408380670afa57240d680fb0435041e9a995cc80c30484204812900c2064493581ad004a041c0bc810d02021574199417980c6019c0bc835483230b24a2a9149216e3d847f5810d26c904a609096d5038249ac07b810d03060f5cb664101860a57847bc919322ba36c48c8406981e2005c326809b00460484aa096d5081201a40cf812900ce04ac9358100825717bc0df929907e104a62f793bf26a607543a18644824303dc0904069804609dc034410d81a642d2034c55d126a1dc2011c6130136028400b806910321b6404d802303260dd40cc812907ae0432094c1b506ae0992086d4df00d60b6c9a84023802e0f5c01140d381a6428a011c0f1002e01a432685ef0c22023c31d855d004503ae00b83d681a7080c79f40b7a3363e148b48625202101a600b83d700d1023e88e8f53221e18947ed40698c26193400b809b13ba16242b780f100d206d403180d3036e03ac0908323051a0654144406981e2005c2b7864d00d2026c4ee85890b0602dc04781930316067c0cc82db0322510403594df025601040eb83972d6a)) (q (ReplayFast.packedGroup 6 0x14fc214874d10e221a428788bb10c6163491e83cf07d61a02065c203115a53f2063c16302ca1532061c3ff260102dea8b809d9112530a04dc13704bd02660a08126811f1bec9288079081501b605f84de80d305440af40158c8e0052033c9dd04ed018e219819c808f207c0ed40438b0617c2006c071001901062bb872280470144305401b80e2164200bc541286500563248041002a064c9f540158bf603c400b8023002a010412d80430e7e006c03b80a509b20434307861701420f6c92180ed17de2fac2dd8b88803717ec078801700460054021873f0082018c26c801b008e19340f940638bf603c400b8023002a010c39f872b00825b74023864d021a0a1c1eb80170bf603c401180150c2e193439f810d04b6018c31a809b00d1018e2fd80f1002e008c00a825b0bde25b45f78bf309ca1dcc5f44043808602842fd80f1002e008c00a804300ee019c3078041014a10f412d85ef07b6436c30b861500c613b41ad8099071a348405b84c300d9019e02180a1002e17ec0788023002a010c3078041014a10f403b85ef0c2a13b44c680e900c7185c0e0834308a1010e02085fb01e2005c0118015008610e432680c30c1e018c0f58617011e0d0c09586d900cd023e30b8251246a2044938812a80cf1cec3968343072e0d8404740638c1e185c30a8062808717ec078801700460054020864d0176011c021861700ce067c090809d021a04045f4409d8c9a02ec02380f68087011c07880170bf6008c00a80410c9a438430b81bb038215a41a1810d020201a40cf81128083010c0238219008201d426c85fb01e2005c0118015082a10e42dc93eb069a06fc0d3801f0382193420080c7013a229406f40c78082010c20a843900ea17ec0788017004600542dc84d90802011c10c93eb069a06fc00f81c11a8e010c023804100ea13642fd80f1002e008c00a8415087216e49f5834d0bde193410c81bf0ad2069c0e0926307b63484452823527f619142128a8e808701042fd80f1002e008c00a80430e7e1364326810d07ae185c4b640438086028400b83d70bf603c400b8023002a011c020864d0086185c30a806324c6031c0678f8501ee09e2063c6150c2e005c07885ef01ee04345f78bd912da1dfc3ba8be909d22fca031c4390bde07040dd86c7070e006c0d485b90a29010e32680410872011c2fd80f1002e008c00a85ef07b602ec03b804321b6185c30a85b90816130c031838d1a42026403680b78c2e1a3439d929b021a026e5f58bef0b6a2fb204cc2b1058207fa036c6a52c2616942d78395295253fa031c3db175e4d4c2d794fe808749ac94b92630d76114c0e087450c3a0d6a020c0630432210403193eb025a19342fd80f1002e008c00a80430e2201b402080a900c501069fd92631a42525c020406da33646b41fa91a480830f6c020806c80c717ec0788017004600540219263008e018c04c90e10c2e03c400b85fb0046005439f864d021a01dc2f7843d09ca026a04cc5fb01e2005c01180150c2e03c400b804700c619342fd8023002a1cfc021926301760434143824f013614cc04c409b882217bc32685fb01e2005c01180150e7e093c05b806101360e2c36c86390c6625acb0993b4816f0f740db40638bf603c400b8023002a185c03180a10bf603c400b8023002a1934870804324c63484a4b855d07b624cc03640638c9a03c400b80430176018c0868287049e040404cc1b707160dea031c28f0aba193405d8047037e06a400d85fb01e2005c01180150e5a1cec30a864d0086498c023812100c618e4033809901a201b66598c890eea0262031c5fb01e2005c01185ef070e102c352846108c6018c45e4041a1c2010486a404381e2005c2fd8023002a1c440238617038249ac02196bb277e4d4c03a964900d9026e1c58bdf0ee62f8a04bd5c30b562e9a036d3eb025a02a40ab83db2d9a46548d383f5233d010e021843d00ee011c2fd80f1002e008c00a8617038249ac32685ef0b520434228828709ca02841ed8be917de1dfc5ec4043808e17ec07880170046005430b81c124d619340dd856900da0434143824f00d22e3404b838b0085025e5ee85b7170d01b602385a880d346548d391631efe15fc77e40478bf603c400b80230c1e0052021c061036d01062a2853f2339008e6b58e14802b192407580f1002e17bc04d82cd012e193403680230086187c10b80a10872011c10080b7002a06cc0ee92352a26064c0cc819f00d2038a00ac5ef002e025c04d864d00da008c021861f042e028421c83870b861e0c00880150082102c6a582c30986067c99086f280d311ac034829e813701b405080970c9a01b40218023087217bc05480c7070e00442c48583002e17bc04d83d70f05026e21c81eb03a24a6407786450ebe023a04bc01707ae184403680230086186404b818b033e03ec9604097a6a61e0a036c0430046005c07885ef247e0f7c04b864d01360b3430f82172486036405d84ed02f653fc261819f00da204a04bc04300460fcc30880970c3205ec07a819f2725025e20a80c280d30d940f481ad25620332023c5c3131e4b54172868d2bde514a021c649008e0284023804300ce17bc32680230872025c034861f070e010c0d98217040203c400b82cd016e13ac0ef8047179e032c07e840b072601543af8129051a087c299819502fa) (q (ReplayFast.packedGroup 6 0x37c00c80eb01e2011402881290ce61ccc20880f3216e085c0d983030dba105a079c67302521ccc20885592b42080ca7e87c3208604bc5e586ce81d7037c0158019015243ac86a80f323de080410181010fa242dc42381592cd1037e00a80df1c4603aa080c10121d103ae0bf90e881bf3f2400a8019015243a47a790e703f6193c87680eb02b21a9c07b80df0e22060a07bc56f0212096a075c02b21d245343e192050f9620dc103806f0752087485b838b0e2e435406f803b286a15bc0b181bb277e07040d194c104fe1e9c8218111066102062ac83d502b206cc70c83a10e6e0ce4aac845f17aa0d642e3859b0d9649843d2406ba776404201bc435008a55646c58a9f249e01aa00cc0a90142006401b90c880ab1084a7584b1001a21a201bc0191e7a03dc00c80eb006e400c02a80031fee04240c681292cbe21ac6f687352afe3fa202ac0f72006433c33985e325b63fa40018ff702a2015201bc03701d6006407b8109010206340bb408181ee1084094873506ce073404096830a82000482740818762453a01bc0f701d60064867867302120634103800322ce37d46fc810f22c200dc50e808081d703dc00c8015219e03ac1038541089a21ac1b38ded26ce3eca075c019002a433c07b8421046604aa02bc207006e01fa00cc01900ae03dc0758f1908420544084844710d60a3c42380e308d61cf2075c0f70006006402b8151021200ac0758055200e10842fe8d87024d0156084804500a903ae02b8151021204a414780e305b211ac362967f2a99006602b810901d6006202ac0ef07aa172c0ee40198322015c0a8810901ee014426f828f0026006400f80e305b21a2436286bf0d920d24a91805503f60e5c094867302461d5c3d2855305050776aac83cd086612243d5886701b903ae2fe87350251015e0758f4301d6015c00a80f7005607748118fed083e09420eec0f701d607b49b240eb80ae005407b81910d3a0d9c0758f110bba3c2a075c1dd1ed203acb1141dd8d3a588c2ee80012d063cd20c7d58f2d4611ac0c74191ada603da089c2251e95015e08480f700060774089818d00ae3dec0c891a082270774084818d01ee000c0f98367024e08b409a871b0225077607b821b03ba09941b381f71e863d3cb5c81ea84cb42fc7f68f6301fa455a0eec21b01ee0d9c0ee8d791e75077614f871b03ba099478641dd826a4b6c1f581dc853f35e478f85df1e65086e46b8ebf1e9107de10d8f9683d700ac03e8fd703ed077638d847109c221fc440852f264a34d4abf857704ca3c72089c02b1fe6176207bc0a9218e028407b8f40813b02749ef40f783ba044c3b5812903d6161414f820301ed0a7ea7e922704960e2c07bc0f7216d07ae00a829e83bb438c089876b025219d47118dc9055904a633c80150ced00de3e580370f85044e86380a1022604a47c8865b1f1a193c7c78f17075203c47bc8f8706ce0772094c1130252081c15490e88253044c0948d79237a03c40f541298c9e35e48df41139e82044c33b86730e6a42dc84290e28227005408982070251044e8dd811311a904a600a92b108e204a48dd42ada32e044c9ff42a98cb643b214fc3a521d5032e1c580ca8537000c7e3428d826204d482a86a7216d0a26210841d1e350a1e0c680031fb50a1607e90aa84f703c40bb421984323d1a13bc5470dc2472498542658842111c4358847259a21e41d686070b3e3e5212fd4fd0f8e49144c1948684b70a3c06d4183840e060c88690ee8307060c8724255844a43d2129d11725ae44da128c2031ad1093e2e790be848f11c41d7423587360e5c161423382621762118d10d1c3106460c8915e845b000c79580570a8252bc2d6421b80564c648104219888e21ac4238577075a0ecc0ffc71103d107de7a794e9203d07ce8a48f6100ae4b5a0f5d19101e6404a0eec1dd1e5907a6235889083bb12cc09b41db875604da0ebc4a10a150756001962a83a3108468a41cfa99a52420e6c1cd229604bc83741cd826a113a0e4c20322b106fe09a905d217e06e603c8b4c836f000c7ed911f0a76519c0b2815d20a506d6423815103e106ce1f783fb060506c610290b2806f252445d9205006d06be7fb914920d606b664b87c3272d06ae92c8e18833f49247e7419d82ca07ba0cac001274906460158d86831f058c0f7418d83f633a20c4c423220d060e86a858b208505fe7a790e682f311c49c3933882ef000c8624171886a582a0afc7d1000e20a200dc3a900364da20a3c03b00e2108c99c818910f6202a087c2070006457c29b84b129d6043c43591491bda04241478ee101030204098906a826f006c8f7412b86ce40fa04ac095001904a646791b8824f000c86e40959dd2141c04a412380063cfa090c9f32601044e09a8131217e1a9c84440e18f5658cc070410f826a55241b1409982e20bcc04c4107896214d438d84da820b27cc99a4101840e3d0207ec4212c8903ee983933481eb11ec23c84f081e307ec077c10919d103b698c902a81d70004b4140e99ee200f478d40e5840e4b8201bc2070bc60894216869704ba485477491ef012a560431581c9238e00dc1b6939a80371f5c00d40df8056081c6db914c81b351dc3b087070815034600a8f4a819b10dc025874d083a14fc43480cd0a1e218c10f858d256e53641e740cf825e4d1a066c4370096) (ReplayFast.packedGroup 6 0x11bc26a84d1105217ac10588010ffe20e43f588030da21b4c15082a3054a00840b4862f28ce08aa088d49110d637b4a58841f005247b4ace856f1f9604b4235841f1af608042ca823d03be49d2084c01d1e86107c54840fd805e024ca3c802f005229bc04980f3894a57ac3e840ed814a0074301869d00521ab400e86030d3a00a4a5b85e3292221c445d862710d2481443592cd00520f4c2b9857b23da0ea46988f1900e200bc2ca823d00824cdca7d8f6705aa181c1b480e7044e1bd43434091882601d424c85f5086a055cb43854f25ca065c277848506e50076850801d1d29020609c8e8880ff1abc72b401d815a02947e2807f01223cf486480810882005432986b32d660564134801c819f3c740768f312d4a3e72048c0a521a2033c03f90c91e7a3f1407985fb083e009c01780fd06021acca48945f2aaa21a416a92052bae0244113822901ce082c4008d911b2a1fd207ec0f32af24d1c9808663219a42cc869831d065209da07bc54f097610440a988e525ca1cac23c8211097610ccaae92f32a8e0962079cfc5004e107c22080f3073a559c2ac866e81e7107c3928d68819f01fc868865f1f8a432479e81530b66033c017841f004e55ecaa8945f040203c60ef80ff28dd033e00180f11c1a459409c80ce81e3107c013957b29220824434886d1bd2379cade40cf9c12382c83a90bf0092033a077c0031f0103b629d8f9c81bf107c82740d382e64eba051c53b1f3d01fe03f90a081373d7c0668f58811f087c984406588420192043c2f90e16023a041c7150ba101fe056807e8103110400a90ce80ff01fc79e8e950106107c04090b28107029422080830e4a4c046f6886b010e026c998900081374c046f6886b004e531438d92fa810f4cc47f44083802a4342040c135138101fe1078f3d014a0834725839d0e2237ac0408e9500fe107ca62886b1bda598481f40818006133c50e8cdf0102124c8b0407f9c9608341ce8deb0e06133c03f81f51ae638f43348740810301e466f80c10c820bcc46f8689266501fe725871102a2110403f8015003a077c01395551f8901fe0139077096604c41a74045875612c409b4037843a026a00cc0a1010e02a402280370712011400c807f0146020c03f803702b2011400c80d31c4619d470c829d0101034e001802b1fb64c64a7482011b3221aa041c07f006e011400c80831e1e3d5c21094c508e221ac42383b303f6054407b408380fe006404196d31fbd020e015807f008a006421080f103a901fe01b804500323d54898807f03f60564084851904bd01fe00c8f55225611c414688c4806f011400c8037014600dc00c804500fe005484f802b01e2000c069806880ff0064022807f0106028e0fd800301de3d4a041c02b01063f9475f9318810700ac92f931902120a1a03fc019213e01142d98dcf1b9a3f747aa913124be020c89580a3216219d438b86211c464474015807f25c63af495887c30bca179c2bd846d240a214445a920923e6226c16340a380560064898864f0ab244cc2f192e303fe4ac2041c02b026a1c6c041922b0f920fac90f933e808b006485080450252006401b80a3002a037c054869d0152156439984112b423c9c787815311225114235819d1eb1037e05480a302521cd401b8019008a028c00a869d1eae3c3c84f818f0bba3c9a051c673006e011409480190006028c0548f531a4a3c3c7ad8f5d0842111c996886900024814048813902c63c9c4218a2a814700dc00c804501523c3c7ad8f5d1eae10843848446808b0114043c019214101ae09c9050808b01ac0948735003201ac04390a502523f04015842103560112043c06b025200648978fe30842021c00a80a304a5021e00c912f050a450a035c0370032427c0158fc1084253a48f6886b08d637b403e812f0ca901a698c8d6900cb107c7f340458056108407e962723d900de8528019814200dc00c827b00c9006605480371e7a019400c8129006e0114339806b0cf63f142e6946c808b019400c8129006e005486780691f8a011421a86dd040e156421084472632021c4348001025a48140488163021204e442181a1074242cc86581ad207d01a601b817700cb431c01bc0a100d2037c01b80f101d900de06f8069003202a4094855901e6056470c83a10e6e01ac2358673024600dc03281630b4e10840f7406580ca0682079c0190252156406f8069015203cc34e86730e663c340548113088e21a490294fb0002043e0f491ec81e704a405480150436169c0548f4908421564054821881db02a409140df80d2045a035c015014501a605080df00d201ac078829a80d701a403580df003204a433980a301da080c7e140ed80562f2cabd8d69083a03b2075c41d03a101a606f80eb03f603bc0fd800301524d941008069021903ae03580df003204a4339873301464d94100858f17a65242051c4110e6615640288217298e550c1818bd50ed212fc25e95c10f4a1b5caa3406b81be000c00c801501d603cc051810f1c46193c035410f846204a2051c207014503ce07580df000603cc7118fc681e7037c00c80a9002a086c07580f3014503ae00a80df000603ac7119365040e4372075c01901be03ac210802b035604a2075c015005603aa080c203106903ce958846b005635a420e8f4f1fe6116c81340eb8842361c12740df9f92))))) (q (q (q (ReplayFast.packedGroup 6 0x54077c14309824a3ca13808705f210fc349813880ff339c09c807f1cc503b603280ad000a3a4c0328005003a396c0648441014a003c00a80ec819304bc7424043802e12ec2a780ef0086050c0b980d32cc6031406491f92d8e14b429583fd052d03be0028e9280870194056801d00ca010c00286031cb5010e00b8065000a083c0218ea081db073c75140438822110400a854f0976054c47293f525ca11e43959255042203bc219865f01da218402186a481df084420884bb08824bcc169865f08160f844b689190622268a076c00319fd005e03280ad002d026e0078e5a802f001472d8017000a00742b0806480d3399c3018ef0802f0194056801d000a005c50e8e5b0882005414c94b1039e37b477995bb1df5005e0328005003a3a14220801500d2026c737802b002d026e05281cf1cce091c72b40699d1a04c40998e5e802f005c7794065800a3a42030c0fd0109001600e800500c2019407780692162110401e8029013603dc996844710d248147e0802f022203b207bc441050244fc017853f2a36519c435886d02ca211c3de814520b903b62ca823d266e52640e382d506d2079c35b87f680cb03b4107854f00ca0e8c04d406581da0014220801d00c200f4014806523da11ac067d6872cc901a60028441003a018401e80ed0052083c2ac809b02ae033c07791ed088e350c23588690ade0beca538c4109ee481439880f7115e01a432785a300064494996912280d3110403482910ce503de6a28dd52a2e35c2067c413088200f4014820f2d0e0bc4235802100ca47b204dc00508820074030966480d3110401e8003224a3f6c088912680c303b40308069000a007407b809b0882005433b81570052110400a80cf23da11ac00184cf1082185c27b92a90336037400987ab01be06dc89040df879e17241e4409b800a03b40308441003a005407b80cf0e6600a40ab8559022d01a604f8061800a03dc076801d00c2110400a80cf013619dc22385b310d248140348f591e1e545c1c7933680d3111c43687bd10d248144358ded1a8615bc01491ed08d610442208015011a01a4a58820128e2427c09780df29065a54a8c40df9f5e35bca5d409b82a6110400a80cf024d018600280f7000603b400e809b1ea6110400a8003224e033c0148153111a414c09390b100c2037c089910a824f00a42ac8733022f496427b409b800a03dc2208015013645047af80cf01da00740148153111a043c82f90b10a7e442c8278113a3da350c100812f08d615bcb12909e81370014220801501ee033c076801d0052054c446810f2162367c8f68d43019a21ac04d846b0ade41646f694b129fa4b7c09782010cc9043e2ac8733021d03de07b801d000a03b425d8441002a055cb43809f27b211ac03290b126264914b1440f781da001407b801c81fb104421d80770b720054ada837f0ec608dc0ec865b04c503dea63909f0976104422080151dca054c50e846b27b24c4c858924510da367c7af905f01e704bc46240ed800a03b485340ef8882108420e82d681db1bdc00e40cf883e10748a040c791aa04c482f40a3883e10748f54005814a0012048c4390866403a002c0ad00090086209815725ca5a1c2a784bb00ea10e497984ef012205aa002c021003a00140518441001e00540758003019e35ec223820110d621c46f68da9110e52c439f80ed001e1cfc38881c50882005433180c720723fd418e8276818f003c331873f0e22071407780030a76031c8088d6702723efa077c12f1f8503b6a5890091aaa42ec09781391f6d033e0e28441001e005407586b30402198c2d983e100ce16546a181df0b7615bc5d793bf26a6278407640a381463c32063c6e10e9a1e02051c00500420074051802f051200a422391ed10d211ac9028f45274a0a4a051c01d0042001406382890052028c99680cf135203ca063c005004200740778021003a194c7d080c701e503be08880a39f3e028ca33816302ca572a002c021003a03bc00780051796104422080150976153c716886b1b690016210800f082212ec2a78e2d000903be786800302260084220820f01fa045c0778441024e00541f080f6824f12ec2a7843325e6045c21084411f4e55b4a89933702c6054c3ad826b0341045e0018f3f0c4211041f080f71e9103f60898021003a03f408b40ef9f06005407741178976153c334865308423e9c7d588e52bda112a07ec113003a16cc21080fd01e6089c21080290b2a08f4a1c8d4323da0b5435a81e70ff21fdc33f96e881e71084a33953101e64cda089c01d0c063c3400e802908424cb40178113088e165411e949910d2071c16a920503ce4cdc3fb83690d6d044e00e86031e1a04462f1841f292221c445d862710d24814014932d005e165411e943929324cdc07382d50452089c90540418bc6107ca4888711176189c43592cd005247b42358d430a9e224438896071e1a347c0204109a3aa00548e94083a1e6005487a4021815a00742208021002a061c0528f430042007422080150052020ca528f1e810700a42a08471294a4d7c0418a248043029401040ed97560092010c01d004203b487a941f00522a440758a1d07223ef2076c021003a00a434e86ac8043107c076801d00520ea4084806f001e071404694912b3a15c42bc886b10e235ec8f68ded117652c408894b3026a) (ReplayFast.packedGroup 6 0xa40028017004a590c98983b70d6a11acac9802f00e2110411f803d075202ec0a7864f0072151c2268595047a21cc0f080ff01ba02f40d287b0807352948ef4025a94a477200bc00500ca110411f803d00063f1c0328009000a005c012803900aa110411f803d01062104100819e810700240028065088208fc01e8017004a00e47e9843500aa193c2ce8fd3010610747e6408390820804223886b10e24b344a488871f9a14ec0b08fd51f8601ce38b838b0c0e092c3c285e1011d0156220823f007a3f4c7868441047e00f401493351b0e3d3c6f6841d204e21ac327930b205900e6012801700ca1104002823f007a002401c80410a9e12ec03a841302ae5a1c24c84f908d617843889313109a14bc30382011a3501060028065088208fcb3240398a9e12ec0018091005200e479080750826055cb438089081613e423582010bc21c4492393128073361c1038ff325621c448e2402580ca001437b8441047e00f47e540178882019402080048013009400b8043044a002493f86d319da00e2012c04300ca110411f80090bed005e0328ea10013005c00280650052107c8f6846b292221ac9668441047e00f4aab8041001257f425784c1075214747b340098052107c8f6846b292221b43de886b108e21a402a813f00ea05140609359005a002401282df051e12bc0d3874880ab00a420f91ed08d6524443687bd10d64b34aab83a91f963e94b0493cd1f61010611f852080730894b3d80710006107c1d494912d063d9c93f8871000200e445d83d323da3ba42bd85732a561174940401780ca005c0018055008201cc0418e6319ce04e2039c065002e110411f8055008200f40418e6d19ca338472c8e57044a59ec0398003083e0ea4b418f6724fe000401c84b709720f4ca95857b2b8901fe0328ea08083000c220823f007a555c020807f1a3a04e478a4041a92221a4aab8441047e00f41d4807f1e3e3c2c2f19605008203a203fd5570052110411f803d083e361c7e840558882019400b823f007a01fc04c809b1cda399c72b8a1d00aa39a204dc065002e01fc0414099802e019403f83a9010639b47338fa51cb1020e015841f00ca100a03fd49110d637b4aab8029088208fc01e841f0d5645342d84065ad0a110400a80651d4601fc0328e5a80ff00ac03f841f29220f4c8f6886b0ade11ac6f694b1025a36ca03fc04300ca396c11f802b02b655ea032c08300ca01fcb4481228107020cb44807e81070194041807f2d12026c00295570131026e04f8029083e47b4235949100fe10440328ee5021e3d140668f4c8133019478640838882034203fc083013201fc0024099813201940148441002a027cb118f988133019420f8029013e3ca204bc0970ac9019603280050006110400a90df000608fc014841f292255ec6a191ed10d615bc2358ded268e04b46d9807b021901960028441002a019404d80a3013200a498c92b108d6028c2088441002a0604772902a814700a4a4895572af621ac10082031b521cfc7e1409b800a028c100809b00ca08fc220801500c243f420e844710d636a4062c73f0b1d028e00293011bda21ac3e387bd2562026c032823f088200540308d7b089a10742a384a5014639ec32d91e481370194002823f00521104a48957b10d608041018da90e7e1ccc13c80cd00c242ea032c00500ca01fc04140999fa6025e21094e90b2a21a4120963480ff107caab8029296e3f2a032c0970132019403f8201005211042fd9623021253b40da886a80ff11042fd930100fe4ac204bc0052922107c6a1856f005255ec8f6809900ca10dc2208015012e0f84aae8d3a812f21c445d86b510d6107c0258437011a01bc2fd83a9088216cc32d855d126a11b4034821f0486174c04b85db1911026604c8083888217ec37b80828133110400295b5043e00a420f94911a8647b4435887110da22ec3d787bd013216cc0f28e7b04c61634b0b40998d6a023403785fb075211b4034c0690bd220a4316862b0df2157c42f40698da21b4c317406580d2001403280050052110400a85fb013210740c094b70391026685d8e2f021101fe6f6886b29da11c40844069800a2874220801500ca3704462847121e9019601494912af621ac423935f03d9010e03280ad002f010c00b8065000a0074034807f08820054109873f1b0a111c001886b1b52398a03fc00301d901a60348d7d00063b5496b8e6280d3000c76a8e6308e2150451986b080870194056801700ca001400e820f00d2010c03f80a502820ea40078ce71cae39bc73680711ece12bc06280990f3d01fe10980a501361cfc08e94c701d603f44358da900fd026e72d80a5143a084c07581c50b6611041f086631afe157407e886b108e0a9c0338269196616ec5d64069888200740028065002e01a40888015014a026a088c0a50136056439f94c70426198c0758e8501fa21ac43488471b52481481a8e57032a39a207ed491088a3bec29f8f0880d30194002801d00d2010e052804280d30194002801d01fa01a4052811081fb005c0328005003a3a140a88e5b042600ac07e8ef32ca64ab40f841118752003c7428e6f1f4a39b207ec41f005619f4ace40f78982052424b40438086396a076ce630c063b6a021c441002a003a00bc065000a007400b804301da02b407b888d013503de208888d0882)) (q (ReplayFast.packedGroup 6 0x34ac2ab840d0cc2115c7bb80670dc2278401c805c810702e405a8075085e054c7878d251cba3d44038842d00863d7409c8f271a4a1034330845721621b8429180391eb201fe29e80b680eb3ce403a8e571e2a48440148f1280eb485c73181e50f9e00a47b540438aee010a036c53d0139019600190e30c42054c00f80ad27d619ca031c0031d31018605a8e5a80870ea42f18043244901767bb86211ee21d3429e8cd5141a0362021c84d108a14bc4129473095e541201cc4bb00464b92019c4330976102a018c6830a4d00b600190e2803f000c7a0401d8b42468200bc0b30031000e00b84410032000a00bc0b30005004e1a485632a9d00166949140800700140018e94801704c43584009a40a0252001c009000a00740018017003e002c7b59163040e0794a18957d142637bc20e8ff7043e00b4a7f91608017001400e80090072081c01393350f8e37b43de886b0016004c0f28e252afa284c9a0949100ba0b446a68d4906be00c4019822e8027001400e80090072002c00b8fff004e5a02005c009000a007401c93350f8e1ef43e192030f9614bc0138207086e004c0f28e25286203ec509934100ba0b441f283e7083a4bec10f835f001600c401986050efa4adcada86c30aea058c6ff8e0120e22f1c08f87e102320c84470883a80270024002801d00724cd46f6886b002e004ca76917e8027004c00b84410dde56d2009c005003a002401c8207002e010c00991888087010c01cc01f000a3cf200fc00502ee005c002801d001217ec00f841302ae023c210803903ca111c438886910da02244a492050f7a080412694c900ba0e140b180ff034215640b3401f8072001400e81e5011e1084004844710da1ef402e80ff10d24814a6481630106365c11f90c910d621e42fd801704fa11041f092570386150481f801f0b5a42ca00fc14f042a01b426f828f279a08d400f83590d3e10641a44039800a433400bc0170072027c0318005003a0024041859d0c9e10d403a806500c205840d8853b29da434c435887100fe42ca030c06300ea10742cc80050012193c030844910d621a443c92052a2e53240b190c91b26434c6cb903f1a5204fc2358125052a4d6203ac0052195018e00b809102c2027c01c8005003a08fc00485fb0082058403a84bb0866104c205823904de153cb43815725e64b9424e84ef0bf21d64350859b0b0215ac03182c303f257ca048c0052192020c00280090a825834435886d10f21ef450e903f096616b432790b321a64f3438a968e811f027c0324083813e001400e823f0cf63334032c0051f890186220864f1269005e0028003218a001479e8009000a007400b80e5266a37b443594e920064c2c327900480ab07840304017800a3cf40048005003a4cd46f6886b040e005ca18841d2306193c9859184802f01540048005003a56d410393350f96252410f824b02f637b4435804b086e01dc2fd823f2862113408d88c70e221df403280170c9e39f42a0917c80cb14cc8c7854122f612ec04282f12b420b84846914f043a1c7a030c6592a5501560028f3d0087002400280e5003900260048039800a05da012c23f0175002600480051d2900867e782252201005eafb84a8801300140049685219d002600290cf000a00740048441002a4344aab8fc48013001486780050882005400490d0802750c45099183043e56d2004c009083e001400e8f3d2196111ca1880cd0b9a1cd48694009883e111c4358ded000a3cf400e823f08820184864966108ed001600280031d2e00e400b8161001210d40128039002e104c0098421000a0194021932d088e33bc000886901ee481474280210bad010e02180051d3d010e00180051d2e005c01c81610012167421a804300aa193c0128013084200142238e9d1d4a3a4c43588710a76081403fd2cd1292221c0394055801200e400b806502c201060288020802f009400b8042801300240028ea28073001474d8025007200149824039804a004c210844710d6211c43c8005075228742cf85051d090096002807e802f004c2108005088e21ac6f68dc51cb5004e0328441008608fc2fb8005800a005c0328009004a004c02080390842111c4349205266e058c00190d92a2e54648204039847a10842238869240a4cdc0b18595005e53ec1208871110e252443592cd01fe590c989846b0052564c01c805502c2024404190f92a2e411a041c4350b3a193c0479517010502460a592b881074134041903c811f43fc85d8083894a01ca02ad0fb2a2e495c82440398842111c4349205266e058c11e80ff21fa495ca8b904a8027005c00180290c62001400b802f084200942238869240a53ec01c823d01fe590c989846b0882020c0a780dd00261eac02a4083800a005c210809724f9015698b817107c1009600280172c864c4c2358065088208fc06780170052000c3188017000a009411e8421088e21a4902933701ce058c438888710e603fc01794990b2a09140f18223044250e40149643076e15cc989846b00e20194220823f007a02ec01c950b029e015406e85530c9e02fc69b81a107c2070c1cc405581fe11ac01483a9029e037405e87b10f521fcc9af84a70da238fc2528786807300a4a528254804b001400b9643262611ac11f80650882033c0148005002e564c0328025294a4762012c0650012) (q (ReplayFast.packedGroup 6 0x1f444228093000207c2024c08b001601ec00d961d075201842168071282212bc259924d01a10116093808b001601ec00d8013085a01c41d485e3008a4d7c42288250966287405680ce808b002c03080ad011d004e00580af0145002e030808b008a012400980890bf60234034800b011601140248013011217ec04680cb00d300ac1d48225085a01c49b480d50fa21f5442388bb00d20eda065c0890092022c022801300c2032ca638e9a8197089474d8e931796032c752408981160114009802b00920894030842d01124da405587d1040215b4080408980563a846788ced00ad004e00980890cba022c0228049044a08fc030842d1d2a1c8405540898116011402480611d2a009c06a90cc8077009c06a8e05007501260b4804908e2004c05c808b008a00ac9a2884f0f8205dc0b480490116011400980b9192a01842e2404980260224045804500c21974024408981160114030801302d202e4044847100564d1442787c11d2205de01788d5256201644cf812d026a080407f81df08e902260458045002605a403080490a26022401790a7017700ac2a884bb081a054c7728e2d08d61eec9588059133e08040788ebe8113022c022816900c201242898e908027018400980a301125874031408980c2022c02280130146022405d820302b6531c01640bb844a10b40558062811300ac112823f085a05dc04440138116011403080a30026022c28980ba8027022c02280a3005601840248471268a213c99280132ca628740674013811601840518045041e01242389345108a21441f0818f0c4207141089569032202dc219955d1aa2392c00983490e5a1d9c1e34191811601840518045009211c49a2884f264a056c09a94b0831f028c045804500c2022c00780ba801310b40044189875606220c6c103065502ce91780b282d7192c00a41159bda1baa079d5db06b9019e21d837c801b10b400640238c2a008a024c169085a019c2a880b901e63ac489b8ddb1bae103425d8e2d00921eec3e884fc81e702e42a88e91143a0454853903b0976531c472909f08d603ca08aca1d085a01c408a8153008642b208ac02f075210b403890572272178c912811527e1019e0b483e1017607140078211143a00b407294c70cc6054c0ad8067013204bc5504169814602e48504045808a006c0b4816b1e79050e041961d028505a611f8038808b3ce405c801e800f001c013936901aa1f443e98ded10aa4cd48f189fd235d001e0038ef71db23bfc0228eee800f08942168071242e3b5c76a8edb02d212c434b825d000e16dc4134187a4be4c020c1c02701a9060694987610e0e13ca0bfc019017505de0558173840e049a0b5d61d1cb5002e00588d482c702ac77b4089811e02240b18057025501a69a2846d08e601a20b4cea91db633f467d8056826f44f489181372672055e260813b9c5a214a09bd13d2246162c82d40f9804e4f8207ac01900c502ce9358a2101c501fe04c807f01c901460598062809f049c30180a28077380c02b9186807302d400c40339ea23dd47b8816b1eed006e00d8033015e00b2019cf430037018401980af2d0a025c20980ad02ae018c01c81270c42006c2ac86748037006c0514039815a02f2019cf0d0072007c0308e5b0066197405c81530aae05a401d805102e2013a028c5570172054c206842f07a2354433380510022563444884f51882140425e82910e5e13c47f78295205e03840de85cb078d00460a9847900220384929848f05160a3c15d80f9074e0682008cd5107920f1c008859b01e9013e206817680771034310803b1ea610bc1e8866702e642c201dc9fd0b16216cae387d726a900ce01c801f0cba00ca018c0310a5100ce00f840d02a64b940308e5b0172155c79c8033007605da019c01f0072054c0308e5b0172103477284791e7208942ab843109764bcc97284ff005e18841e8866700a208e44be8c2915c603d401984ef093a159c2f08301068e4804a21955f0276013c3f28235111630943bb813680774da43e988550f7a089421884bb085a188401d94b91eea11fca0d85290a4e127c25082390d061e2c61a41779f02006c7b54169881a05a47b841738e9a036629e89d501b232da0b8d12923dd00ee2f18225007647bcaaf87d30e962154a90852682d708942f18d1082d33d6400d8f9e8007000c1a5416780063b4a0b1c0031a01058600191ca82b7000c85b414b80063e3a0a4c0031f1905160018da08287000c732414180063e4209bc0030a9104ae0018ee6824f000c87441258006470a091c0032261047e0019110823b000c899411b800646fa08cc003236d045e0018f888227000c771411180063b12087c00322dd0436001915c8213000c8b540fd800645ca07dc0031ff103de001917081db000c8de40eb800644b2074c0031b45039e001906c81cb000c82140d180063a2a067c00320a9033600191c0817b000c85240b780064352051c003218d027600190e48137000c8734099800643b204bc0031f91025600190ea8123000c88e408f80063aaa044c0031a09020e0018f6c80eb000c7aa406580063f72030c0b5002d00e603280af00723d0a02ec6ed0f4900e603280af00ca00e47a3401b80524da43e8884726ee006a01cc0b9016a01d40418f0d007201840f280290f9d00e621780b502a639845e482010e42) (ReplayFast.packedGroup 6 0x4abca8b909080db155ca9281531b5e564403680dc80ff01640358049041e022c007805300fe378489f842b0026235409881be80ff01fc044c081109e48949af8651226d0206014802f264a1f04980818729624d3c02d8201025a03c203fc0290ca201fc3e88ded108e4c040c3820102b207c203fc07d109e489489e8ddd2a2e04e482d407d805200bc99287c12602061c9a7805b04020564078406b9e920124328805900d625d47a3406d817e5422035c04901723ce202cc05700b23a82030c7150a86095a02cc05700b20184024406987864ac2030c061040e233c3288e9e80c3180c748401da9fa1f0c4288d7900390176892913902f244fa02cce5b00af02d4024404f81720126051804f003e01240938027005e02f4103914d0f5a4ac4a9487c70ade11ac0b380ff0f7a49140a99487133e4cec10e833e80a300a40a8828f116e036c23580ff2729013e07a8049809e007a022c027266a079435e403180023a8a00dc4bb0a9610c4018801b27964aca021c48d181236ba019c207003d006e2a584bb269a55c2006c0011e95002e00090d08013003c08e4007812a0006003800900160034019802b08e20004017935f2c3a231442781350f82427c4cf805903be03fc1654001801200cc238800b0056133c000817900c2006c09681cb2bbe01e40608e9719e62d2c14c40018002010c05a8e9c8087002c006808b00f605fa019c00d0116002c00484cf000e000421686210cf600cc01392ef0fa21f4c6f6885500fa594c09681350146577c86589fd218a010c06a865d2199010e6e39051213e01e40608103255656ca019c00d006602d474a403380320442006c0b90019006e6639370801b002c0068027005e0024267800701464d7c46a884f025a04d43e0815b00b2392c14780ff0779003605c805080170024005800d003602bc79c961d1e79006e00680af1cb602d4006c0072d0a002c00c8009028601d2005c0b9015a007a004c0070bf6022c00d8009011a002c006803300d2429a019c00d00c23a6a006c007001a002c045801b001202342fd8001006601a432e81530aae42a48558661016642c401dc53d0dc2115c659403380020184003800d1d3a00cc112817119e63a5c33081391d4a01b4742403380c2002c748400d8016022c00d8061000e002404685fb00c601a405e400b817200b400580070116018400086210822198c031807f2a320304077818509bd002e05c80010139002605180090cba001a004c08b00360184051800b017200340049112801b188404580070cf6003401393c70fa621544fe803301aa381c8b186610272462c03690728067188404580070cf6371c8878661027242c40369050801b188404580070cf633e47658ea70cc2485c7688ec300da0202005c0a300c2022c00d800700023b2401380b9222a035432e917e80133b1c0c19176800f001c057800a800f001c0048045001a00ccb0e8ea08067002485680070066022c007403380123d22006c0450012022c00383a9001600042168071003600ac0068013006600bc034936904e609d49c840338012011475040138116003c89c8de11d66155c20681530022417426081391c5a4b1c8924011805e00ac0b280c327ee03e4a838201025e03fc0ef946f217d00360458ef91c8201a4007913e8013001c1d48001085a01c42f1804500920024238800d00560044a11895702f204d43e18845229a4d7c1078ea9213e33d40dc81ca802300ac854961d0065003600380450092002423885e30752002c000842d00e20034258853512ae0fb4422871507f24d7c73886671cd50036734961d1eb10026003808b003600ac0098009000e0034009808b0036429c003820f0bc6002c000842d0c42155c20681530076199c858853d0e9a428c21783d10022060465b403b875201c499c8853108e20a498d93448027022c00d802b000210b40098225040e02ac019cd0d1a16015a009c00121510036003808b003600ac0068013001345343e587c311760022009c00700163a44853842d00e2054c02190aa801b022c00d800700160004216800d044a081c4678162801b10b40388eaf226a44f40a98042800f002c05790cf000e0124022842d1d2a428411282070155001e0248007008a002c0008e61005e199c01940078bc6011400080070092003474a803b2141003621680711ee239847a88f7309624da40af80d4800f022c02286210036012404480070ce20564005840d0aae000431083a10e6e3864181814d097e0a3c23d835305fe1da4155805c800f002c022808b00360124044840d0aae00340358013000e4a3cad082f729050226763803b222501ae022808b0036012492f800d011200ec6e3909f035a01aa044ccf91d6e3a9c09c82251d120324460400780920034045801b008a002c00080130112001c8894089818204f42ad840d27cd012605c800a808b02d40054013808a12d4828822500250116045804503b606ba022d11712b6443a009d06b10b241ca006c0012195002e045818f00f6006c051800b001a004c095961d0245004e045807b0036000400983a900e2178c4ab884526be018a009c0eb2c3a044a006c0ad031d002e054818e80030004b42800a8003002c057808b001601ec00d8013075201842168045044a587409585e30092056c0aa8215143a03442598505001a)))) (q (q (ReplayFast.packedGroup 6 0x1c07480e502de19049d980c102160fec95581d2800f009c0a884b30262594c46a87c901fa487c2a18edd09ba1c44235868506b10016001802d02b604d446a80a28007027c00f40018016001c0088009004e0014001800126be23546bc884f026a1f049a794e101fe077c00682cb0b1e427a003c0030002434400680090022000c00090f5000a001c207800302a600740098ee517964b9423c801a803b054c0038557004e014c002840f085e197400984bb1dca4b9471692f308d611e439587bb2562538410081df04ce551c0794013800a001c32e808b0006009c000805900261eec3e894e103ca479401093c68027001400180011bda045406293008023001c0018001015e3d2a006c0b9000d002601880b5000d00160028003000202bc04a40078006001a002c00d00ae0014008800b0e22000c000808b001200740358012803b022c0008003001e01f404580010006003c004802b003a37141038f4f0f8e35e43d691db0f7a3bcc2b794e103be0144245401d841e3794040913b00f203046bc8b4b24bd00260b080ed1b920022009d1b323ba051c0444011801a015c0008003000a012486880030002022c0078011002646cc8a38f0504da013c8f3401382a60004001808b001e10342ab801d1b8a081c3e192b110a211ac1389483002601fca948e472355007600080030116003c20685571d6a00748a0804102ae01fa008c08b0002000c00780451e0a00bc05d91e7085600040018e5102a6004409c9098808b022c0008003001e0114206806d1dc901163888557081a022c0008003001e011433390fd0056000c000842b00b2371410387cb0f861f1c9588887240a1ef42359483006200bca9480ab2a2e016c25384a5048a1e2484e4031800600c202cc003000242ba022c55701160004001800f081a017401780bb0006000405f9141000600046f29145244a04e442283e320bd01060018001224e4ce48a040058016003402c8041000a01c4001800123ba022c0079147016a01147824071881a02d400080032b4242640158f051122054c23592e5076a479c1f18844800b003402c804100e60014035c02b000600040358dc5040e1f0c3e392b11af221443de91a3016a109c2868ef280d7180c01583a90006000403891272276109c238936102f221144259141243e287482f81310966149430084e0800b010402c800d00e6180c01580030002001405a8a1d00d602046e282071e9e1eb43e392b11af2476c2b787bd08d63bcc33394e1269e077c07f84a5094e0efca924081818e44ea002c04100b20034039802b0006000405a80051b8a081c3e187c7256235e490287bd08d63bcc9a780ff255e4754a8b9092800b180c015800300023ad489d935f08e235e4040800480e7180c039400d80060032005c003001502269ff8131060d0206100925f051e553203fc003000201fc6e282070f86030c428816513fa420203fc0030002449c2c5905e80fb3c148ee9147008b01149af406b81160004001800f07a201f40358d7880fb44ec7a791da80e7000c000889100db11ac958806b840e42ba02eceb51e9e3c0202cc041000600040b080f70296180c08e8207256235e4235889101d9010600180010081013e047885b2671001600180011096213c90f9325229a0014858404188b20102022c08f109d01060b080f70296180c08e8675040e15646bc80ec8027011474e400382d6004c0578127000602bc0094003809e000c0098a1d00b2010401680a302b61c6c07284b3026652fa02cc013009e01b405140038146013c0098059015a193c02e806d02b6000c035406d829e00a410a81f1109e1f049a780f129c101ae04e80bd01ca0264a8b858b0a7a1f443ea80b7259a252444384350b3a01ca02ec059002602b4327805d02b601b42ae89350e8e01f4035811f01fa0e2c64f818b0332495a035c04f00ba01b4035815a80fb1c5c38d811a80db0574009405d80ba004a035c02d08e24d7c425921f020e027202ec13f2ad60fcc3208185269501660278013015a028c05e89750135013e00980a900c5011674b858b1d0900de22b845900b1004e00990cf002600dc02b804f0092194402290a080b314f484740459d2a011486640379e7a004e024805900d6004c02e808b001e00dc00e808f109e4d7c03681e50ca24762036c08f109e00a4017805b28121eec0968ded01264c0201bc5510116003c0148207229a4ac49ea95290f8e11ac2b780ff0f7a53840ef86512a4a0144ac8803680bb0124009805900d6022c007805d143a417400e8c9522710176045800f0112007601780ba80270164035804900fe004c02e802901920074080808f02a2213c049405d805245343e387bd29c2077c10392b12a52126c3e188512a3e481407f93d50ade11ac6bc805d233a545c957904480bb194403640138116003c014805300fa449402e913f084e133c009407d80fa0204427885b26be447c4fe913480fb155c206807d109e4894328813680ff0164035804900fe0234064808f109e583a047d3250906023a064c557081a194405fc02902a6023c427934508d613d425e80932a5203fc06e80e3017e4cf2049c20103e20402047c029264a1f0498094e1269e08040788100811b00a44ba8207229a4ac49ea95291af21f0c3e3846b0ade03fc90287bd29c2077c328806d23a2) (ReplayFast.packedGroup 6 0x2009c04b0001004604f8000801f0294000400b814e0002003c0770003001c000801d0cba01aa003c00102d601cc020800b0c4200e4003400b82a600742ab80030002019433085b3003a02cc01d805280030074011801d016a01fc010801b002200040078097003a1034001855700ce002c02c842f07a21944333801300ea0362005c00300ce00742ab8009005601bc206803513fa108c240938910a611ac6f6884729060a9c046800b0bfe4c02010c07f003a02d4008801b004200b411f800927aa4ac4980856f08d61f0c4288025003a002403d801b081a0044001855702a6563427a8c41006227f401b80330112015c026803f0dfe017c14a85a3115d00fe69088a50bd900de328801c8063000c008801d0ca20172012c021001200b498087cb0a5e1f0c958846d08e611ac9ea83a9003a000c0398557004a224438894d7015a02ec02d91e900f9009600e8557047e1034a41846b00610086011801c8037008400d40118042007403f8011013602bc03c800f007d004600e80b500fe002401285b3003a000c0a9804700b6004401b80448023054c00e80af00f2009404b80a90156155c001840d009253f495893d50f8e11ac2b787bd1122563427a80112906310473d8731115e42fc03e84a5093606a4b09812f078a2c7a024c20122b60402023c01d015e01e40018009244a213c992933500ce011c85888cf030e08048ad4047803a054c2d9876b006f02cc01b4021803a008c010804181720072010c041018a008400486b900fd010604c8471006300c49584025803a02c4012403f9e9e0252018c0c5008100b61038040804b003c03c4021816a0072003c0070035004e00990b10cd6013a009c66d0cce022a003c021000e01cc06380790bc600b400440078012031c03c80730082008401280c1002601b4035840f00fe10a425880070bc2079421484b1004e14d49af887d1af22134422884f0e2208043d788630f82187c73d856f0b7a170431181d6805b10a4258800700fd0096267800d0cba0102010c00300c9004e26780b9001900462aa94f6801301440314003800601fc00180c700f2002450e88d5018e01e4098808e8013000c0088003001200740108003017200fc04b4009804200b400980030012103417880b924be01a403840098042000c00480308043008401f802d0026009420682f10202000c772846b2562199c0244021807e00b40098025081a0bc408080030042233c03f40218202000c01040258006005c03d8024807f00b43518012805b000c00d40138006004c00d4023815e01e2009c0030026004603c80af0021004e00880b90006004c0628011081a3b9423592b100fd004e009800300810086034809880270084a638003010200442a780b900da080c00980d3011e04bc029838b0976008c0c9896b0cba49ec01f89c48047575430b890e8043531c00180810022153c05c806d040610c425d92f30046032403f4013881a10c4023808706f255c2008c0030039002630180928007029c001400580524e22001c0c30006133c00240038006021436c874b0042004406180a102f610ec03b80090772012c05292b719d6087c3b1869b0d161a6400684d3007a03f407b811f021e3a542f18207266a009c9718a130f961c4c2978949117607f412480550c5100260618009001a00b406184bb0a9e251423f80a5023a024408f8013007900b60508062801300240164013882204ec1974009847e00240618012810b030c042800c8043029c0a24011814e0084065801108fe030c050809f014a599474a810f01ee047c041810d2a764cd2010c021017e032c22f80c3002611f2010c0bf019600440bd85531a6e030c34880a500424aca008d50301860294006817b0aa634dc0088008817f030c05280a3017e00f2065c55302f6515c06180a70019030e05380a5002a0022017c0c3005d01d685880750e9a019a028c0a700a1032620684bb0a9634e2063c0af003900fe51095af007d0316103806c818705cc05e40198032007a060c4cf001902fe62d800c8003000413040bb8002357a056c0011ab502ae0008d5c815300046b0409b8002408204cc0012001025e0008fe4812b00047ef4093800203ea047c0011f5902360008fae811700047f1408980023562040c0011f8501fe0008fc480fb00047dd407980023c3203ac0011fcd01ce0008fd280e300047ec406d80023f02035c0011f9d019e0008fe080cb00047e6405d8002409a02dc001205101660008fda80af0004805405380023f52028c0011ce5013e0009032809300047ff4045800240da020c0011fa100ce0008d5680630004032400d80020032017c07500660522010c2bf05760abca158066803b000404b401b80023f2a00cc2030179004e0a98411087605ec25d808525ca4be49ec823b0566004620880770c7d00360028096801712d40c44005814a0012003c06f075221749af4005805a000c00380050032018c04a80bd0206002ca65816f0c824ecc060833d05e6042c1fd80e900ee074a005c02700de0394259965300161f0c0939631016d002e6e8802702a20a3c09896530f9614bc4a4800b2b6a087c093820703fa535c0b6824b0ade1c440ef83852b4e0bd40c6400b886e012c070952f2d4e0f3a004c03d0145001e001800502a20064aef8063051e040c39a821700ee)) (q (ReplayFast.packedGroup 4 0x2002c003002e0024002800d0022007c012800f02420462007c015002e0024001802107ce108c0118125275a003c06687150051008600b800900060084013801526024eb43e587c30f8e1f2429788510f7a487c4fe850d024a033403080298c9e43fa012c015005d007e008801e801f005c004802725c50016008800f08d600a40128003077200544158017001200d400284810139009600b83b90006054c02183d9001e00440148025007e00f2014c0170012000c01b8127005604240828082804b156423d8153005a4f643998735097e056c17e817d0516035c0208a8e801f054c0518037283a005c004801100060ee401b80151056003c2578025007200a4101815b00760c62014c02926024ac43e187c710a21ef4286400f806e10441dc801707b2000c0a980430022239427d873f02b6003ca9993c10c2e2f92020d5910cb64b6201cc0170012000c08b814b0f7e0502012c0170012000c01180250f7e00e201fc003021200b407384b5002e002400a865b01ee1efc07e4019806e028a007c00f003100f60078128805f003c01740019c56000201dc00f2dbd00e600790b0806f0004007803c8067003ca154031a56e0002016c88d000100ae007811e804b003c08e4007800e102a011c00f01d5008600780bc803b05d4000401b886e) (q (ReplayFast.packedGroup 1 0x5400c4001801a00640a980010006004c00d80df000e00740198030800f10449cc848f25be118c00340018002001405b4001802e0f8400c80150006) (ReplayFast.packedGroup 0 0x2c00280b70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34632 : (runProg 6 (evenMask 217) (s34632,get4 s34632 0) p34632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h80 h82 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R Z7134 u98 98),(R u1 Z3 1)⟩,⟨Z1095,Z4644,Z1095,Z1095⟩,⟨(R u101 Z1898 101),Z5491,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,(R Z6551 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3749,Z7368,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1330 u10 10),(R Z4992 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2175 44),Z5695,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2923 57),Z6745,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4096,(R (R Z7628 u21 21) u85 85),(R (R Z586 u10 10) u16 16)⟩,⟨Z1500,Z5131,Z1500,Z1500⟩,⟨Z2388,Z5997,Z2388,Z2388⟩,⟨(R u121 Z3137 121),Z6879,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z770,Z4396,(R Z7760 u98 98),Z770⟩,⟨(R u91 Z1598 91),Z5304,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2571 82),Z6290,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨(R Z3285 u56 56),Z7006,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7160,(R u65 Z32 65)⟩,⟨Z1154,Z4686,Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z5527,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3792,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1373 27),Z5033,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u44 Z2233 44),Z5737,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2943 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,Z4164,Z7655,Z660⟩,⟨Z1516,Z5166,Z1516,Z1516⟩,⟨Z2425,(R (R Z6050 u21 21) u85 85),Z2425,Z2425⟩,⟨Z3181,Z6899,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z826 80),Z4472,Z7784,(R u80 Z826 80)⟩,⟨(R u80 Z1648 80),Z5358,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2630,(R (R Z6418 u21 21) u85 85),Z2630,Z2630⟩,⟨(R u120 Z3308 120),Z7029,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7323 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1202,Z4912,Z1202,Z1202⟩,⟨Z2011,Z5587,Z2011,Z2011⟩,⟨Z2850,Z6677,Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3837,(R (R Z7586 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),Z5067,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R Z5782 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),Z6837,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4230,Z7680,(R u80 Z700 80)⟩,⟨Z1537,Z5192,Z1537,Z1537⟩,⟨(R u44 Z2446 44),(R (R Z6117 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3205,(R (R Z6963 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4530,Z7808,(R u82 (R Z935 u66 66) 82)⟩,⟨Z1799,Z5406,Z1799,Z1799⟩,⟨(R (R Z2673 u36 36) u56 56),Z6449,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3359,(R (R Z7095 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3665,(R Z7343 u98 98),(R u72 Z173 72)⟩,⟨(R u120 Z1242 120),Z4939,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u121 Z2096 121),Z5636,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2899 120),(R Z6721 u98 98),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3879,(R (R Z7604 u21 21) u85 85),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1424 91),Z5103,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),Z5953,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3069 44),Z6857,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z717,Z4306,(R Z7736 u98 98),Z717⟩,⟨(R u27 Z1559 27),Z5251,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),Z6160,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3258,Z6983,Z3258,Z3258⟩⟩,⟨⟨Z995,(R Z4578 u36 36),Z7842,Z995⟩,⟨(R (R Z1870 u98 98) u108 108),Z5462,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2700,Z6484,Z2700,Z2700⟩,⟨Z3443,Z7113,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z7140,(R u1 Z8 1)⟩,⟨Z1115,Z4652,Z1115,Z1115⟩,⟨(R u101 Z1903 101),Z5496,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6557 u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z298 u66 66),Z3757,Z7374,(R Z298 u66 66)⟩,⟨(R u74 Z1345 74),Z4997,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2211,(R Z5710 u36 36),Z2211,Z2211⟩,⟨(R u121 Z2930 121),(R Z6769 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4116,Z7637,(R u80 (R u74 Z602 74) 80)⟩,⟨Z1504,Z5141,Z1504,Z1504⟩,⟨Z2401,Z6005,Z2401,Z2401⟩,⟨(R u121 Z3144 121),Z6883,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4414,(R Z7764 u98 98),(R u80 Z810 80)⟩,⟨Z1617,(R Z5317 u36 36),Z1617,Z1617⟩,⟨(R u82 Z2585 82),(R (R Z6405 u21 21) u85 85),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨(R Z3290 u56 56),Z7011,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7164,(R u1 Z39 1)⟩,⟨Z1168,Z4704,Z1168,Z1168⟩,⟨(R u37 Z1972 37),(R Z5544 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2828 u56 56),Z6600,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3810,(R (R Z7573 u21 21) u85 85),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1378 91),Z5039,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2242 44),(R Z5760 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),Z6820,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4178,Z7659,Z669⟩,⟨Z1520,Z5172,Z1520,Z1520⟩,⟨Z2430,(R Z6062 u98 98),Z2430,Z2430⟩,⟨Z3187,Z6921,Z3187,Z3187⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4490,Z7788,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5370,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2641,(R (R Z6429 u21 21) u85 85),Z2641,Z2641⟩,⟨Z3319,Z7035,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7329 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4916,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5593,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2887 120),Z6694,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R (R (R Z7591 u21 21) u85 85) u98 98),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z5076,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z5793,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),(R Z6843 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4246,(R Z7688 u98 98),(R u74 Z704 74)⟩,⟨Z1543,Z5214,Z1543,Z1543⟩,⟨(R Z2459 u16 16),(R Z6129 u98 98),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3210,(R (R Z6968 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u27 Z945 27),Z4546,Z7812,(R u27 Z945 27)⟩,⟨Z1813,(R Z5421 u36 36),Z1813,Z1813⟩,⟨(R u120 Z2679 120),Z6458,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3376,(R (R Z7099 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z187,Z3689,Z7351,Z187⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4949,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2112,Z5661,Z2112,Z2112⟩,⟨(R u120 Z2903 120),Z6726,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3886,(R (R Z7609 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5112,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z5958,Z2367,Z2367⟩,⟨Z3100,Z6861,Z3100,Z3100⟩⟩,⟨⟨(R Z747 u16 16),Z4322,(R Z7740 u98 98),(R Z747 u16 16)⟩,⟨(R u27 Z1570 27),(R Z5270 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R (R Z6241 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3263,Z6990,Z3263,Z3263⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4586 u36 36),Z7847,(R Z1013 u18 18)⟩,⟨(R u37 Z1881 37),(R Z5466 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2712 37),(R Z6495 u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3456,(R Z7118 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z7144,(R u65 Z24 65)⟩,⟨(R u82 Z1134 82),Z4665,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1939 101),Z5509,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2791 120),(R Z6566 u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3775,Z7384,(R Z322 u8 8)⟩,⟨(R u82 Z1351 82),(R Z5014 u36 36),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2220 u108 108),(R Z5715 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,Z4134,(R Z7644 u98 98),Z619⟩,⟨Z1508,(R Z5150 u36 36),Z1508,Z1508⟩,⟨Z2407,Z6016,Z2407,Z2407⟩,⟨Z3158,Z6890,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z815 80),Z4428,Z7770,(R u80 Z815 80)⟩,⟨(R Z1629 u16 16),Z5328,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2600,(R (R (R Z6409 u21 21) u85 85) u98 98),Z2600,Z2600⟩,⟨Z3297,Z7015,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7168,(R u1 Z90 1)⟩,⟨Z1193,Z4728,Z1193,Z1193⟩,⟨(R u101 Z1986 101),(R Z5550 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2834 120),Z6611,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u72 Z395 72),Z3816,(R (R Z7577 u21 21) u85 85),(R u72 Z395 72)⟩,⟨(R u91 Z1382 91),Z5045,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),(R Z5767 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z6825,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z680,Z4202,Z7664,Z680⟩,⟨Z1526,Z5177,Z1526,Z1526⟩,⟨Z2434,Z6077,Z2434,Z2434⟩,⟨Z3196,Z6928,Z3196,Z3196⟩⟩,⟨⟨(R u82 Z918 82),Z4508,Z7793,(R u82 Z918 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R (R Z6437 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3327,Z7057,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z7333 u98 98),Z139⟩,⟨Z1232,Z4923,Z1232,Z1232⟩,⟨(R u120 (R u72 Z2047 72) 120),Z5606,(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R u120 Z2891 120),Z6704,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u74 Z495 74),Z3862,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u74 Z495 74)⟩,⟨(R u27 Z1400 27),Z5083,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2336,Z5844,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6847 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4258,Z7699,(R u80 (R u74 Z709 74) 80)⟩,⟨Z1548,Z5228,Z1548,Z1548⟩,⟨(R u80 Z2470 80),Z6134,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3234,(R Z6972 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z971 91),(R Z4556 u36 36),Z7833,(R u91 Z971 91)⟩,⟨Z1850,Z5436,Z1850,Z1850⟩,⟨(R u120 Z2686 120),Z6469,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3384,(R (R Z7104 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3694,(R Z7357 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4967,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2128 44),(R Z5671 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 Z2907 120),Z6730,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4070,(R (R Z7619 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1470,Z5119,Z1470,Z1470⟩,⟨Z2374,(R (R Z5979 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3105,Z6871,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z753 80),Z4342,(R Z7746 u98 98),(R u80 Z753 80)⟩,⟨(R u91 Z1584 91),Z5289,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2544,Z6248,Z2544,Z2544⟩,⟨Z3268,(R Z6996 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u82 Z1026 82),Z4596,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1890 101),(R Z5471 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6513,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3465,Z7124,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7149,(R u65 Z28 65)⟩,⟨(R u82 Z1140 82),Z4670,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1958,(R Z5522 u36 36),Z1958,Z1958⟩,⟨(R u120 Z2795 120),Z6577,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3784,Z7395,(R u72 Z334 72)⟩,⟨(R u27 Z1364 27),Z5022,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2226 44),Z5732,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),(R (R Z6810 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,(R Z4150 u36 36),(R Z7649 u98 98),Z640⟩,⟨Z1512,(R Z5156 u36 36),Z1512,Z1512⟩,⟨Z2415,Z6026,Z2415,Z2415⟩,⟨Z3174,Z6895,Z3174,Z3174⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4460,Z7774,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1642 80),Z5340,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2621,(R (R Z6413 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3302,Z7025,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7172,(R u1 Z100 1)⟩,⟨(R Z1197 u85 85),Z4905,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1998 101),Z5571,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2840 120),Z6627,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3823,(R (R Z7582 u21 21) u85 85),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1387 91),Z5060,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R Z5774 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2956 57),Z6830,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4216 u36 36),Z7675,(R (R Z694 u10 10) u16 16)⟩,⟨Z1531,Z5184,Z1531,Z1531⟩,⟨Z2438,Z6092,Z2438,Z2438⟩,⟨Z3201,(R (R Z6959 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4520,Z7804,(R u82 (R Z930 u66 66) 82)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨Z2656,(R (R Z6442 u21 21) u85 85),Z2656,Z2656⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3649,Z7338,(R (R Z163 u8 8) u36 36)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4931,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5618,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u120 Z2895 120),Z6715,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3873,(R (R Z7600 u21 21) u85 85),(R u74 Z504 74)⟩,⟨(R u27 Z1404 27),Z5095,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6852,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4276 u36 36),Z7721,(R u80 Z713 80)⟩,⟨Z1552,Z5242,Z1552,Z1552⟩,⟨(R u80 Z2477 80),Z6156,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3247,Z6977,Z3247,Z3247⟩⟩,⟨⟨(R u91 Z980 91),(R Z4566 u36 36),Z7837,(R u91 Z980 91)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5454 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u120 Z2691 120),Z6478,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3433,(R Z7108 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3743,(R Z7361 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4984,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2150 74),Z5688,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 Z2911 120),(R Z6738 u98 98),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4084 u36 36),(R (R Z7623 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),Z5124,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,(R Z5992 u98 98),Z2379,Z2379⟩,⟨(R u57 Z3117 57),Z6875,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4378,(R Z7756 u98 98),(R u80 Z758 80)⟩,⟨(R u91 Z1591 91),Z5295,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2555,Z6269,Z2555,Z2555⟩,⟨Z3276,Z7001,Z3276,Z3276⟩⟩,⟨⟨(R u82 Z1030 82),Z4622,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1894 101),Z5481,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),(R Z6535 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3509,(R Z7129 u98 98),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7135 u98 98),(R u1 Z4 1)⟩,⟨Z1109,Z4646,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z5492,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6553 u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3750,Z7371,(R Z272 u38 38)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4994,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2179 44),Z5699,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2924 57),Z6746,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4098,(R (R Z7629 u21 21) u85 85),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨Z2389,Z5998,Z2389,Z2389⟩,⟨(R u121 Z3138 121),Z6880,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4398,(R Z7761 u98 98),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1603,Z5305,Z1603,Z1603⟩,⟨(R u82 Z2574 82),Z6292,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R Z3286 u56 56),Z7007,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,Z7161,(R u65 Z33 65)⟩,⟨Z1156,Z4688,Z1156,Z1156⟩,⟨(R u37 Z1969 37),Z5529,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,Z6593,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z385 72),Z3795,(R (R Z7569 u21 21) u85 85),(R u72 Z385 72)⟩,⟨(R u27 Z1375 27),Z5034,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u44 Z2235 44),Z5750,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2944 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z665,Z4166,Z7656,Z665⟩,⟨Z1517,Z5167,Z1517,Z1517⟩,⟨Z2426,(R (R Z6052 u21 21) u85 85),Z2426,Z2426⟩,⟨Z3182,Z6900,Z3182,Z3182⟩⟩,⟨⟨Z830,(R Z4474 u36 36),Z7785,Z830⟩,⟨(R u80 Z1651 80),Z5360,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2632,(R (R Z6420 u21 21) u85 85),Z2632,Z2632⟩,⟨(R u120 Z3310 120),Z7030,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7324 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1203,Z4913,Z1203,Z1203⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5588 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2852,Z6682,Z2852,Z2852⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3839,(R (R Z7587 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),Z5070,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z5787 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),(R Z6839 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4236,Z7682,(R u80 Z701 80)⟩,⟨Z1539,Z5196,Z1539,Z1539⟩,⟨(R u44 Z2447 44),(R (R Z6118 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3206,(R (R Z6965 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z936,Z4536,Z7809,Z936⟩,⟨Z1800,Z5409,Z1800,Z1800⟩,⟨(R u120 Z2674 120),Z6452,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3372,(R (R Z7096 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3666,Z7347,(R u72 Z184 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z4940,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u121 Z2102 121),Z5644,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2900 120),Z6722,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3880,(R (R Z7606 u21 21) u85 85),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1425 91),(R Z5105 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,Z5954,Z2356,Z2356⟩,⟨(R u44 Z3071 44),Z6858,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z724,Z4308,(R Z7737 u98 98),Z724⟩,⟨(R u27 Z1560 27),Z5252,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6162,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,Z6986,Z3259,Z3259⟩⟩,⟨⟨Z1006,(R Z4580 u36 36),Z7843,Z1006⟩,⟨(R u37 Z1878 37),Z5463,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2703 37),Z6486,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3451,Z7114,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7141,(R u1 Z9 1)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4656,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1904 101),Z5506,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2781 120),(R Z6559 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z300,Z3759,Z7375,Z300⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4999,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2214,(R Z5711 u36 36),Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z6771,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4122,Z7638,(R u80 (R u74 Z603 74) 80)⟩,⟨Z1505,Z5145,Z1505,Z1505⟩,⟨Z2403,Z6009,Z2403,Z2403⟩,⟨(R u121 Z3149 121),Z6885,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4416,(R Z7765 u98 98),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1621,Z5320,Z1621,Z1621⟩,⟨(R Z2588 u98 98),(R (R Z6406 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3291,Z7012,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z7165,(R u1 Z42 1)⟩,⟨(R Z1169 u21 21),Z4722,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1973 37),(R Z5545 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),Z6605,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3811,(R (R Z7574 u21 21) u85 85),(R u72 Z392 72)⟩,⟨(R u91 Z1379 91),Z5040,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5761 u36 36),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2948 57),Z6821,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z670,Z4180,Z7661,Z670⟩,⟨Z1521,Z5173,Z1521,Z1521⟩,⟨Z2431,(R Z6064 u98 98),Z2431,Z2431⟩,⟨Z3192,Z6923,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z910 82),Z4502,Z7789,(R u82 Z910 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5372,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2642,(R (R Z6434 u21 21) u85 85),Z2642,Z2642⟩,⟨Z3321,Z7036,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z7330 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4918,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5595,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2888 120),Z6695,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u74 Z489 74),Z3859,(R (R (R Z7592 u21 21) u85 85) u98 98),(R u74 Z489 74)⟩,⟨(R u27 Z1397 27),(R Z5078 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z5799,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),(R Z6844 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z706,Z4250,(R Z7691 u98 98),Z706⟩,⟨Z1544,Z5215,Z1544,Z1544⟩,⟨Z2463,(R Z6130 u98 98),Z2463,Z2463⟩,⟨Z3211,(R (R Z6969 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z954 27),Z4548,Z7815,(R u27 Z954 27)⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨(R u120 Z2680 120),Z6460,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3378,(R (R Z7101 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3690,(R Z7353 u98 98),(R Z191 u66 66)⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4957,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2117,(R Z5665 u36 36),Z2117,Z2117⟩,⟨(R u120 Z2904 120),Z6727,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3890,(R (R Z7610 u21 21) u85 85),(R u27 Z524 27)⟩,⟨(R u91 Z1430 91),Z5115,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z5965,Z2368,Z2368⟩,⟨(R Z3101 u108 108),Z6862,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z749 u16 16),Z4326,(R Z7743 u98 98),(R Z749 u16 16)⟩,⟨(R u27 Z1571 27),(R Z5276 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),(R (R Z6242 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3264,(R Z6992 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4588 u36 36),Z7848,(R u82 Z1018 82)⟩,⟨(R u37 Z1885 37),(R Z5467 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),Z6509,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3460,Z7119,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,Z7146,(R u65 Z25 65)⟩,⟨Z1136,Z4666,Z1136,Z1136⟩,⟨(R u101 Z1940 101),(R Z5511 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2792 120),(R Z6568 u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3776,Z7386,(R Z323 u8 8)⟩,⟨(R u74 Z1352 74),(R Z5018 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2221 u108 108),(R Z5716 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z621,Z4138,(R Z7646 u98 98),Z621⟩,⟨Z1509,(R Z5152 u36 36),Z1509,Z1509⟩,⟨Z2409,Z6018,Z2409,Z2409⟩,⟨Z3169,(R Z6891 u98 98),Z3169,Z3169⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4432 u36 36),Z7771,(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1630 u16 16),Z5333,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2616,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2616,Z2616⟩,⟨(R u120 Z3298 120),Z7022,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7169,(R u1 Z91 1)⟩,⟨Z1194,Z4730,Z1194,Z1194⟩,⟨(R u101 Z1995 101),Z5567,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2837 120),Z6621,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3817,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1383 91),Z5048,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),(R Z5771 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z6826,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z681,Z4206,Z7665,Z681⟩,⟨Z1527,Z5178,Z1527,Z1527⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨Z3198,Z6929,Z3198,Z3198⟩⟩,⟨⟨(R u82 Z920 82),Z4512,Z7794,(R u82 Z920 82)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5379 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,(R (R Z6438 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3337,(R Z7058 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7334,Z141⟩,⟨(R u72 Z1233 72),Z4924,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u120 (R u72 Z2053 72) 120),(R Z5610 u36 36),(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨(R u120 Z2892 120),Z6706,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u74 Z497 74),Z3864,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u74 Z497 74)⟩,⟨(R u27 Z1401 27),Z5085,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z5850,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6848,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4270,Z7701,(R u80 (R u74 Z710 74) 80)⟩,⟨Z1549,Z5235,Z1549,Z1549⟩,⟨(R u80 Z2471 80),Z6136,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3240,Z6973,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z973 91),(R Z4560 u36 36),Z7834,(R u91 Z973 91)⟩,⟨Z1851,Z5441,Z1851,Z1851⟩,⟨Z2687,Z6473,Z2687,Z2687⟩,⟨Z3385,(R (R Z7105 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3696,(R Z7358 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4977,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2131 44),Z5675,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u120 Z2908 120),(R (R Z6735 u21 21) u85 85),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4074,(R (R Z7620 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1476,Z5120,Z1476,Z1476⟩,⟨Z2376,(R (R Z5980 u21 21) u85 85),Z2376,Z2376⟩,⟨(R u57 Z3106 57),Z6872,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4344,(R Z7747 u98 98),(R u80 Z754 80)⟩,⟨(R u91 Z1585 91),Z5290,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,Z6249,Z2547,Z2547⟩,⟨Z3270,(R Z6997 u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u82 Z1027 82),Z4598,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1891 101),(R Z5472 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6526,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3477,Z7125,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3568,Z7151,(R u65 Z29 65)⟩,⟨Z1141,Z4672,Z1141,Z1141⟩,⟨(R u37 Z1959 37),Z5523,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨Z352,Z3786,Z7396,Z352⟩,⟨(R u27 Z1367 27),Z5026,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2227 44),Z5733,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),(R (R Z6812 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,(R Z4152 u36 36),(R Z7650 u98 98),Z642⟩,⟨Z1513,Z5158,Z1513,Z1513⟩,⟨Z2416,Z6030,Z2416,Z2416⟩,⟨Z3178,Z6896,Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4464,Z7775,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u80 Z1644 80),Z5347,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2623,(R (R Z6414 u21 21) u85 85),Z2623,Z2623⟩,⟨Z3303,Z7026,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R (R Z7320 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z4907,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1999 101),Z5572,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2841 120),Z6666,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u72 Z402 72),Z3824,(R (R Z7583 u21 21) u85 85),(R u72 Z402 72)⟩,⟨(R u91 Z1388 91),Z5061,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R Z5776 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),Z6833,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4222,Z7676,(R (R Z697 u10 10) u16 16)⟩,⟨Z1532,Z5185,Z1532,Z1532⟩,⟨(R u44 Z2440 44),Z6094,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3202,(R (R Z6960 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4524,Z7805,(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1786 u36 36),Z5400,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2662,(R (R Z6445 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3352,Z7065,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3651,Z7339,(R (R Z164 u8 8) u36 36)⟩,⟨Z1238,Z4932,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z5625,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2896 120),(R (R Z6718 u21 21) u85 85),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3874,(R (R Z7601 u21 21) u85 85),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1421 91),Z5099,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z5860,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6853,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4290,Z7724,(R u74 Z714 74)⟩,⟨Z1553,Z5244,Z1553,Z1553⟩,⟨(R u80 Z2481 80),Z6157,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3251,Z6978,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z982 91),(R Z4568 u36 36),Z7838,(R u91 Z982 91)⟩,⟨(R Z1867 u98 98),Z5457,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2692 120),Z6479,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3436,Z7109,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z247,Z3745,Z7362,Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4985,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2162 74),Z5690,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2915 57),Z6742,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4088,(R (R Z7624 u21 21) u85 85),(R u91 Z558 91)⟩,⟨Z1496,Z5125,Z1496,Z1496⟩,⟨Z2380,Z5993,Z2380,Z2380⟩,⟨(R u57 Z3123 57),Z6876,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4380,(R Z7757 u98 98),(R u80 Z759 80)⟩,⟨(R u91 Z1592 91),Z5296,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,Z6273,Z2558,Z2558⟩,⟨Z3277,Z7003,Z3277,Z3277⟩⟩,⟨⟨(R u82 Z1031 82),Z4624,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1895 101),Z5487,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,(R Z6536 u98 98),Z2753,Z2753⟩,⟨Z3512,(R Z7131 u98 98),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R Z7136 u98 98),(R u1 Z5 1)⟩,⟨Z1110,Z4648,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z5493,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6555 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3754,Z7372,(R u72 Z287 72)⟩,⟨(R (R Z1332 u10 10) u18 18),Z4995,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨Z2207,Z5705,Z2207,Z2207⟩,⟨(R u57 Z2925 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4104,(R (R Z7630 u21 21) u85 85),(R u74 Z593 74)⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨Z2392,Z5999,Z2392,Z2392⟩,⟨(R u121 Z3142 121),Z6881,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4410,(R Z7762 u98 98),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1606,Z5310,Z1606,Z1606⟩,⟨(R u82 Z2580 82),(R (R Z6401 u21 21) u85 85),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R Z3288 u56 56),Z7008,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3575,Z7162,(R (R u65 Z34 65) u66 66)⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z5532 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z6595,Z2824,Z2824⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3799,(R (R Z7570 u21 21) u85 85),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u27 Z1376 27),Z5036,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u44 Z2236 44),Z5751,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2945 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,Z4170,Z7657,Z666⟩,⟨Z1518,Z5169,Z1518,Z1518⟩,⟨Z2427,Z6056,Z2427,Z2427⟩,⟨Z3183,(R (R Z6919 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4486,Z7786,(R (R Z852 u18 18) u21 21)⟩,⟨(R u80 Z1652 80),(R Z5363 u36 36),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2633,(R (R Z6425 u21 21) u85 85),Z2633,Z2633⟩,⟨Z3313,Z7032,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R Z7326 u21 21) u85 85),(R u65 Z118 65)⟩,⟨Z1206,Z4914,Z1206,Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5589,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z6689,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),Z3841,(R (R (R Z7588 u21 21) u85 85) u98 98),(R u65 Z443 65)⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z5788 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),(R Z6840 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4242,Z7683,(R u74 Z702 74)⟩,⟨Z1540,Z5201,Z1540,Z1540⟩,⟨Z2449,Z6124,Z2449,Z2449⟩,⟨Z3207,(R (R Z6966 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z938 27),Z4542,Z7810,(R u27 Z938 27)⟩,⟨Z1811,Z5415,Z1811,Z1811⟩,⟨Z2677,(R Z6454 u98 98),Z2677,Z2677⟩,⟨Z3373,(R (R (R Z7097 u21 21) u85 85) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3668,Z7349,(R u72 Z185 72)⟩,⟨(R u72 Z1244 72),Z4945,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2106 121),Z5650,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2901 120),Z6723,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z512,Z3881,(R (R Z7607 u21 21) u85 85),Z512⟩,⟨(R u91 Z1427 91),Z5107,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z5955,Z2358,Z2358⟩,⟨Z3074,Z6859,Z3074,Z3074⟩⟩,⟨⟨Z739,Z4314,(R Z7738 u98 98),Z739⟩,⟨(R u27 Z1564 27),Z5253,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),Z6166,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3260,Z6988,Z3260,Z3260⟩⟩,⟨⟨Z1008,(R Z4582 u36 36),Z7844,Z1008⟩,⟨(R u37 Z1879 37),(R Z5464 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),Z6488,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3452,Z7115,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z7142,(R u1 Z11 1)⟩,⟨(R u82 Z1132 82),Z4662,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1933 101),Z5507,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2783 120),(R Z6560 u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z318,Z3763,Z7376,Z318⟩,⟨(R u82 Z1348 82),Z5000,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2217 u108 108),(R Z5712 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2932 121),Z6773,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4126,Z7640,(R u74 Z605 74)⟩,⟨Z1506,Z5146,Z1506,Z1506⟩,⟨Z2404,Z6011,Z2404,Z2404⟩,⟨(R u121 Z3150 121),(R (R Z6888 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4418,(R Z7767 u98 98),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1627 u16 16),Z5321,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2594,(R (R Z6407 u21 21) u85 85),Z2594,Z2594⟩,⟨(R u120 Z3292 120),Z7013,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7166,Z88⟩,⟨(R Z1170 u21 21),Z4724,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1974 37),(R Z5546 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),Z6607,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3813,(R (R Z7575 u21 21) u85 85),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u91 Z1380 91),Z5042,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5765 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2950 57),Z6823,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4182,Z7662,Z671⟩,⟨Z1522,Z5175,Z1522,Z1522⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3193,Z6924,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z911 82),Z4504,Z7790,(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,(R (R Z6435 u21 21) u85 85),Z2644,Z2644⟩,⟨Z3322,(R (R Z7055 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z7331 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4919,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5596,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2889 120),Z6698,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u74 Z491 74),Z3860,(R (R (R Z7593 u21 21) u85 85) u98 98),(R u74 Z491 74)⟩,⟨(R u27 Z1398 27),Z5081,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z5820,Z2325,Z2325⟩,⟨Z2998,(R Z6845 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z707,Z4252,(R Z7694 u98 98),Z707⟩,⟨Z1545,Z5221,Z1545,Z1545⟩,⟨Z2464,(R Z6131 u98 98),Z2464,Z2464⟩,⟨Z3219,(R (R Z6970 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z964 91),Z4550,Z7816,(R u91 Z964 91)⟩,⟨Z1815,Z5431,Z1815,Z1815⟩,⟨(R u120 Z2684 120),Z6461,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3380,(R (R Z7102 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3691,(R Z7354 u98 98),Z194⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨(R u44 Z2119 44),(R Z5669 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u120 Z2905 120),Z6728,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u27 Z529 27),Z3891,(R (R Z7611 u21 21) u85 85),(R u27 Z529 27)⟩,⟨Z1446,Z5116,Z1446,Z1446⟩,⟨Z2369,(R (R Z5977 u21 21) u85 85),Z2369,Z2369⟩,⟨(R Z3102 u108 108),Z6869,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4330 u36 36),(R Z7744 u98 98),(R u80 Z751 80)⟩,⟨(R u27 Z1572 27),Z5278,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z6245,Z2537,Z2537⟩,⟨Z3265,(R Z6993 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u82 Z1019 82),Z4592,Z7852,(R u82 Z1019 82)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5468 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2722 u21 21),Z6510,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3462,Z7122,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7147,(R u65 Z26 65)⟩,⟨(R u82 Z1138 82),Z4667,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1941 101),Z5514,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2793 120),Z6570,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3780,Z7387,(R Z324 u8 8)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5020 u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2222,Z5718,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R (R (R Z6808 u21 21) u85 85) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z622,Z4142,(R Z7647 u98 98),Z622⟩,⟨Z1510,(R Z5154 u36 36),Z1510,Z1510⟩,⟨Z2411,Z6020,Z2411,Z2411⟩,⟨Z3172,Z6892,Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4446,Z7772,(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1632 u16 16),Z5337,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2618,(R (R (R Z6411 u21 21) u85 85) u98 98),Z2618,Z2618⟩,⟨(R u120 Z3299 120),Z7023,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,Z7170,(R u1 Z92 1)⟩,⟨(R Z1195 u85 85),Z4732,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1996 101),Z5569,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2838 120),Z6623,(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3818,(R (R Z7579 u21 21) u85 85),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1384 91),Z5049,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R Z5772 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2954 57),Z6827,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4210,Z7673,Z691⟩,⟨Z1528,Z5180,Z1528,Z1528⟩,⟨(R u44 Z2436 44),Z6082,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3199,Z6930,Z3199,Z3199⟩⟩,⟨⟨(R u82 Z924 82),(R Z4514 u36 36),Z7795,(R u82 Z924 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5380 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,(R (R Z6439 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3339,Z7059,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z155,Z3645,Z7335,Z155⟩,⟨(R u120 Z1234 120),Z4925,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 Z2054 120),(R Z5615 u36 36),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2893 120),Z6710,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u74 Z498 74),Z3866,(R (R Z7597 u21 21) u85 85),(R u74 Z498 74)⟩,⟨(R u27 Z1402 27),Z5086,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6850,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4272,Z7702,(R u80 Z711 80)⟩,⟨Z1550,Z5240,Z1550,Z1550⟩,⟨Z2475,Z6152,Z2475,Z2475⟩,⟨Z3245,Z6974,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z977 91),(R Z4562 u36 36),Z7835,(R u91 Z977 91)⟩,⟨Z1854,Z5443,Z1854,Z1854⟩,⟨Z2688,Z6476,Z2688,Z2688⟩,⟨Z3388,(R (R Z7106 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3713,(R Z7359 u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4979,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,Z5680,Z2134,Z2134⟩,⟨(R u120 Z2909 120),Z6736,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4076,(R (R Z7621 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1477,Z5121,Z1477,Z1477⟩,⟨Z2377,Z5984,Z2377,Z2377⟩,⟨(R u57 Z3111 57),Z6873,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4346,(R Z7754 u98 98),(R u80 Z755 80)⟩,⟨(R u91 Z1586 91),Z5292,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2552,Z6251,Z2552,Z2552⟩,⟨Z3271,(R Z6998 u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u82 Z1028 82),Z4612,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1892 101),Z5474,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),(R Z6533 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3479,Z7126,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3569,Z7158,(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z4674,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),Z5525,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2799,Z6584,Z2799,Z2799⟩⟩,⟨⟨(R u72 Z380 72),Z3787,Z7397,(R u72 Z380 72)⟩,⟨(R u27 Z1369 27),Z5027,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 Z2229 44),Z5735,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2941 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z4154,Z7652,Z643⟩,⟨Z1514,Z5162,Z1514,Z1514⟩,⟨Z2418,Z6032,Z2418,Z2418⟩,⟨Z3179,Z6897,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z822 80),Z4468,Z7782,(R u80 Z822 80)⟩,⟨(R u80 Z1646 80),Z5349,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2626,(R (R Z6416 u21 21) u85 85),Z2626,Z2626⟩,⟨(R u120 Z3304 120),Z7027,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7321 u21 21) u85 85),(R u1 Z104 1)⟩,⟨Z1199,Z4908,Z1199,Z1199⟩,⟨(R u101 Z2000 101),Z5578,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2842 120),Z6670,(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z406,Z3830,(R (R Z7584 u21 21) u85 85),Z406⟩,⟨(R u91 Z1389 91),Z5065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R Z5778 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z6835,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4226,Z7678,(R u80 (R u74 Z698 74) 80)⟩,⟨Z1533,Z5190,Z1533,Z1533⟩,⟨(R u44 Z2441 44),Z6098,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3203,(R (R (R Z6961 u21 21) u85 85) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4526,Z7806,(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1787 u36 36),Z5401,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6446 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3353,Z7066,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3661,Z7340,(R (R Z166 u8 8) u36 36)⟩,⟨(R u120 Z1240 120),Z4934,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u57 Z2070 57),Z5633,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2897 120),Z6719,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3875,(R (R Z7602 u21 21) u85 85),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z5100,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z5866,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6854,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4296,(R Z7733 u98 98),(R u74 Z715 74)⟩,⟨(R u27 Z1554 27),Z5245,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2482 u108 108),Z6158,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3252,Z6979,Z3252,Z3252⟩⟩,⟨⟨Z985,(R Z4570 u36 36),Z7840,Z985⟩,⟨(R (R Z1868 u98 98) u108 108),Z5459,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2693,Z6480,Z2693,Z2693⟩,⟨Z3437,Z7110,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3746,Z7365,(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4986,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5691,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2918 57),Z6743,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z560,Z4092,(R (R Z7625 u21 21) u85 85),Z560⟩,⟨(R Z1498 u85 85),Z5127,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,Z5995,Z2381,Z2381⟩,⟨(R u121 Z3132 121),Z6877,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4382 u36 36),(R Z7758 u98 98),(R u80 Z760 80)⟩,⟨(R u91 Z1596 91),Z5297,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u18 18),Z6285,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3280,Z7004,Z3280,Z3280⟩⟩,⟨⟨Z1035,Z4626,Z1035,Z1035⟩,⟨(R u101 Z1896 101),Z5488,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,(R Z6538 u98 98),Z2758,Z2758⟩,⟨Z3515,(R Z7132 u98 98),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z7139,(R u1 Z7 1)⟩,⟨Z1111,Z4650,Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z5494,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6556 u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z289 72),Z3756,Z7373,(R u72 Z289 72)⟩,⟨(R u82 Z1344 82),Z4996,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2209,(R Z5709 u36 36),Z2209,Z2209⟩,⟨(R u57 Z2929 57),Z6767,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4112,(R (R Z7631 u21 21) u85 85),(R u80 Z596 80)⟩,⟨Z1503,(R Z5138 u36 36),Z1503,Z1503⟩,⟨Z2398,Z6000,Z2398,Z2398⟩,⟨(R u121 Z3143 121),Z6882,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4412,(R Z7763 u98 98),(R u80 Z809 80)⟩,⟨Z1608,Z5316,Z1608,Z1608⟩,⟨(R u82 Z2582 82),(R (R Z6402 u21 21) u85 85),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R Z3289 u56 56),Z7010,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7163,(R u1 Z36 1)⟩,⟨Z1167,Z4700,Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z5535,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),Z6598,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3809,(R (R Z7572 u21 21) u85 85),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1377 27),Z5037,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2239 44),Z5752,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2946,(R Z6819 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z668,Z4172,Z7658,Z668⟩,⟨Z1519,Z5170,Z1519,Z1519⟩,⟨Z2429,Z6058,Z2429,Z2429⟩,⟨Z3184,Z6920,Z3184,Z3184⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4488,Z7787,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1654,Z5366,Z1654,Z1654⟩,⟨Z2639,(R (R Z6426 u21 21) u85 85),Z2639,Z2639⟩,⟨Z3317,Z7034,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R (R Z7328 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1212,Z4915,Z1212,Z1212⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5591,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2886 120),Z6691,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R (R (R Z7589 u21 21) u85 85) u98 98),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),Z5075,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z5789,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),(R Z6842 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4244,Z7685,(R u74 Z703 74)⟩,⟨Z1541,Z5205,Z1541,Z1541⟩,⟨(R u44 Z2452 44),Z6126,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3208,(R (R Z6967 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u27 Z941 27),Z4544,Z7811,(R u27 Z941 27)⟩,⟨Z1812,Z5417,Z1812,Z1812⟩,⟨(R u120 Z2678 120),(R Z6456 u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3375,(R (R Z7098 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3670,Z7350,(R u72 Z186 72)⟩,⟨(R u120 Z1245 120),Z4947,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u121 Z2109 121),Z5656,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2902 120),Z6725,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3882,(R (R Z7608 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z5108,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2359,Z5956,Z2359,Z2359⟩,⟨(R Z3099 u108 108),Z6860,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z745 u16 16),Z4318,(R Z7739 u98 98),(R Z745 u16 16)⟩,⟨(R u27 Z1565 27),Z5255,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6168,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3262,Z6989,Z3262,Z3262⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4584 u36 36),Z7846,(R Z1011 u18 18)⟩,⟨(R u37 Z1880 37),(R Z5465 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R Z6493 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3454,Z7116,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,Z7143,(R u1 Z18 1)⟩,⟨(R u82 Z1133 82),Z4664,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1934 101),Z5508,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2790 120),(R Z6562 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3764,Z7383,(R Z321 u8 8)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z5013 u36 36),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2219 u108 108),(R Z5714 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),Z6776,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4130,(R Z7643 u98 98),(R u80 Z608 80)⟩,⟨Z1507,Z5147,Z1507,Z1507⟩,⟨Z2406,Z6014,Z2406,Z2406⟩,⟨Z3155,Z6889,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4420,(R Z7768 u98 98),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1628,Z5327,Z1628,Z1628⟩,⟨Z2597,(R (R Z6408 u21 21) u85 85),Z2597,Z2597⟩,⟨(R u120 Z3295 120),Z7014,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z7167,(R u1 Z89 1)⟩,⟨(R Z1174 u21 21),Z4726,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1985 101),(R Z5548 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2831 u56 56),Z6609,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3814,(R (R Z7576 u21 21) u85 85),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1381 91),Z5044,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R Z5766 u36 36),Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z6824,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,Z4186,Z7663,Z679⟩,⟨Z1525,Z5176,Z1525,Z1525⟩,⟨Z2433,Z6070,Z2433,Z2433⟩,⟨Z3194,Z6927,Z3194,Z3194⟩⟩,⟨⟨(R u82 Z914 82),Z4506,Z7791,(R u82 Z914 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,(R (R Z6436 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3326,Z7056,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7332,(R u65 Z130 65)⟩,⟨(R u120 Z1231 120),Z4921,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2045 120),Z5601,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R u120 Z2890 120),Z6702,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u74 Z492 74),Z3861,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u74 Z492 74)⟩,⟨(R u27 Z1399 27),Z5082,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6846 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4254,(R Z7695 u98 98),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1547,Z5227,Z1547,Z1547⟩,⟨(R u80 Z2465 80),(R Z6132 u98 98),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3233,Z6971,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z967 91),Z4552,Z7817,(R u91 Z967 91)⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨(R u120 Z2685 120),Z6463,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3382,(R (R Z7103 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3692,(R Z7356 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4963,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2122,(R Z5670 u36 36),Z2122,Z2122⟩,⟨(R u120 Z2906 120),Z6729,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4050,(R (R Z7618 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R Z1469 u21 21),(R Z5117 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R (R Z5978 u21 21) u85 85),Z2371,Z2371⟩,⟨(R Z3103 u108 108),Z6870,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4332 u36 36),(R Z7745 u98 98),(R u80 Z752 80)⟩,⟨(R u91 Z1580 91),Z5285,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6247,Z2541,Z2541⟩,⟨Z3267,(R Z6995 u98 98),Z3267,Z3267⟩⟩,⟨⟨Z1025,Z4594,Z1025,Z1025⟩,⟨(R u101 Z1889 101),(R Z5470 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6512,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3463,Z7123,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z7148,(R u65 Z27 65)⟩,⟨(R u82 Z1139 82),Z4668,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1957 u98 98),Z5516,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 Z2794 120),Z6572,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3783,Z7391,(R u72 Z332 72)⟩,⟨(R u27 Z1363 27),Z5021,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2224 44),Z5725,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2938 121),(R (R Z6809 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,Z4148,(R Z7648 u98 98),Z639⟩,⟨Z1511,(R Z5155 u36 36),Z1511,Z1511⟩,⟨Z2414,Z6022,Z2414,Z2414⟩,⟨Z3173,Z6893,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z819 80),Z4458,Z7773,(R u80 Z819 80)⟩,⟨(R u80 Z1635 80),Z5339,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2619,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2619,Z2619⟩,⟨(R u120 Z3301 120),Z7024,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3603,Z7171,(R u1 Z99 1)⟩,⟨(R Z1196 u85 85),Z4904,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1997 101),Z5570,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2839 120),Z6625,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u72 Z398 72),Z3820,(R (R Z7580 u21 21) u85 85),(R u72 Z398 72)⟩,⟨(R u91 Z1385 91),Z5054,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),(R Z5773 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2955 57),(R Z6829 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4212,Z7674,(R (R Z692 u10 10) u16 16)⟩,⟨Z1529,Z5181,Z1529,Z1529⟩,⟨Z2437,Z6090,Z2437,Z2437⟩,⟨Z3200,Z6931,Z3200,Z3200⟩⟩,⟨⟨(R u82 Z927 82),(R Z4516 u36 36),Z7803,(R u82 Z927 82)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5381 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2651,(R (R Z6441 u21 21) u85 85),Z2651,Z2651⟩,⟨Z3341,Z7063,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3647,Z7337,(R Z162 u8 8)⟩,⟨(R u120 Z1236 120),Z4930,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 (R u72 Z2056 72) 120),(R Z5616 u36 36),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2894 120),Z6713,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3868,(R (R Z7599 u21 21) u85 85),(R u74 Z501 74)⟩,⟨(R u27 Z1403 27),(R Z5092 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6851,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4274 u36 36),Z7719,(R u80 Z712 80)⟩,⟨Z1551,Z5241,Z1551,Z1551⟩,⟨(R u80 Z2476 80),Z6154,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3246,Z6976,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z979 91),(R Z4564 u36 36),Z7836,(R u91 Z979 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5452,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u120 Z2690 120),Z6477,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3729,(R Z7360 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4983,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2142 u10 10),Z5687,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u120 Z2910 120),Z6737,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R (R Z7622 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),Z5122,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,(R Z5990 u98 98),Z2378,Z2378⟩,⟨(R u57 Z3112 57),Z6874,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4362,(R Z7755 u98 98),(R u80 Z757 80)⟩,⟨(R u91 Z1590 91),Z5293,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2553,Z6261,Z2553,Z2553⟩,⟨Z3274,(R Z7000 u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u82 Z1029 82),Z4616,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1893 101),Z5478,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),(R Z6534 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3508,(R Z7128 u98 98),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,Z7159,(R u65 Z31 65)⟩,⟨Z1148,Z4682,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z5526,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z6586,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3789,(R (R Z7567 u21 21) u85 85),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1371 27),Z5029,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2230 44),Z5736,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2942 121),(R (R Z6814 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z644,Z4162,Z7654,Z644⟩,⟨Z1515,Z5165,Z1515,Z1515⟩,⟨Z2420,(R (R Z6049 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3180,Z6898,Z3180,Z3180⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4470,Z7783,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1647,Z5356,Z1647,Z1647⟩,⟨Z2627,(R (R Z6417 u21 21) u85 85),Z2627,Z2627⟩,⟨(R u120 Z3307 120),Z7028,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R (R Z7322 u21 21) u85 85) u98 98),(R u65 Z115 65)⟩,⟨Z1201,Z4909,Z1201,Z1201⟩,⟨Z2009,Z5579,Z2009,Z2009⟩,⟨Z2847,Z6671,Z2847,Z2847⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3835,(R (R Z7585 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z5066,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R Z5780 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),Z6836,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4228,Z7679,(R u80 Z699 80)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨Z2443,Z6100,Z2443,Z2443⟩,⟨Z3204,(R (R Z6962 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4528,Z7807,(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1788 u36 36),Z5402,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6448 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3357,Z7067,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3663,Z7341,(R (R Z167 u8 8) u36 36)⟩,⟨(R u72 Z1241 72),Z4935,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2093 121),Z5635,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2898 120),Z6720,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3876,(R (R Z7603 u21 21) u85 85),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z5102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R (R Z5902 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z6855,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z716 74),Z4304,(R Z7735 u98 98),(R u74 Z716 74)⟩,⟨(R u27 Z1558 27),Z5249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z6159,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,Z6980,Z3257,Z3257⟩⟩,⟨⟨Z989,(R Z4572 u36 36),Z7841,Z989⟩,⟨(R Z1869 u108 108),Z5461,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2697,Z6482,Z2697,Z2697⟩,⟨Z3441,Z7112,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3747,Z7367,(R (R Z270 u8 8) u38 38)⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨Z2170,Z5692,Z2170,Z2170⟩,⟨(R u57 Z2920 57),Z6744,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z565,Z4094,(R (R Z7626 u21 21) u85 85),Z565⟩,⟨(R Z1499 u85 85),(R Z5128 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨(R u121 Z3136 121),Z6878,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z768,(R Z4384 u36 36),(R Z7759 u98 98),Z768⟩,⟨(R u91 Z1597 91),Z5300,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2565 u18 18),Z6289,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3283,Z7005,Z3283,Z3283⟩⟩,⟨⟨Z1040,Z4640,Z1040,Z1040⟩,⟨(R u101 Z1897 101),Z5489,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2760,(R Z6549 u98 98),Z2760,Z2760⟩,⟨Z3527,(R Z7133 u98 98),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34632 ok34632)
