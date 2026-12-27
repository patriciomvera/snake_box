import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s28024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 9150449844055423057960) (lf 57727649128457) (lf 57727649128457)) (node (lf 178127595274309) (lf 12013387790) (lf 178127595274309) (lf 178127595274309)) (node (lf 8121131109) (lf 792723697592205326) (lf 8121131109) (lf 8121131109))) (node (node (lf 147337511018500) (lf 131952938975276) (lf 147337511018500) (lf 147337511018500)) (node (lf 1062952877763625100) (lf 9372026947921477763116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810525) (lf 1112510067393658948) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8707745992987516633114) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404224882845128286226) (lf 139653010145376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515671) (lf 9298239982621621616704) (lf 1515671) (lf 1515671)) (node (lf 8707908163813707907236) (lf 693629116787933192) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211529) (lf 990882085357715492) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454621) (lf 9297996768450533867548) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 9372081032898448162936) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314358828) (lf 6051252709085342334988) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 140753327095916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 8486511172588747358248) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839309448) (lf 1112496870838009888) (lf 127556839309448) (lf 127556839309448)) (node (lf 16443547829) (lf 12616957966) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 954873083842953262) (lf 26941189365801) (lf 26941189365801)) (node (lf 138553499295956) (lf 1112518865097424988) (lf 138553499295956) (lf 138553499295956)) (node (lf 2105473) (lf 8117306070738196004896) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477261) (lf 6420241640352802766872) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 1035953272043389028) (lf 4362543145) (lf 4362543145)) (node (lf 57731273498665) (lf 9445471630853560107016) (lf 57731273498665) (lf 57731273498665)) (node (lf 3358995) (lf 8560280138883256778800) (lf 3358995) (lf 3358995))) (node (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 1062947927477813256) (lf 4362592303) (lf 4362592303)) (node (lf 13503584177088541540398) (lf 7231916387398939181068) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3342667))) (node (node (node (lf 1006706695) (lf 138548935098396) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 8486285994806401679404) (lf 3288702989) (lf 3288702989)) (node (lf 6241820741) (lf 1062939679261089828) (lf 6241820741) (lf 6241820741)) (node (lf 1121531563521933496) (lf 15838576654) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954862087519223940) (lf 138550948364346) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132504104607917) (lf 9297996781644673400884) (lf 132504104607917) (lf 132504104607917)) (node (lf 6778806307) (lf 1153051258992459884) (lf 6778806307) (lf 6778806307)) (node (lf 70926889394241) (lf 8117450185926272122912) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14832378013) (lf 6862945485923151052828) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 8855473099850629562452) (lf 1531963) (lf 1531963)) (node (lf 136904835915977) (lf 8707745983091911983112) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 129754989428796) (lf 3309861) (lf 3309861))) (node (node (lf 125905692598437) (lf 7822176178857304195102) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1112510063635562508) (lf 17114325167) (lf 17114325167)) (node (lf 141303419347177) (lf 120955675049996) (lf 141303419347177) (lf 141303419347177)) (lf 3539303))) (node (node (node (lf 1188972293469052932) (lf 123156577386536) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926403915789) (lf 963880282963492908) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 1044933531652653104) (lf 6510272597) (lf 6510272597)) (node (lf 70926889492541) (lf 8117306067439661121562) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143619768329) (lf 16644636792) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 8486529196882861523002) (lf 1466515) (lf 1466515)) (node (lf 128108474425541) (lf 738665108095483912) (lf 128108474425541) (lf 128108474425541)) (node (lf 141303956250817) (lf 96768029491236) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 87971601793174) (lf 8486276978811053899804) (lf 87971601793174) (lf 87971601793174)) (node (lf 33539064504365) (lf 9372026976508780085344) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579047833768) (lf 720652908340822028) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473717) (lf 9445777908613570691140) (lf 3473717) (lf 3473717))) (node (node (lf 11745435815) (lf 900815594260381736) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 103366105989134) (lf 141300197744801) (lf 141300197744801)) (node (lf 2007267) (lf 846761396367736846) (lf 2007267) (lf 2007267)) (lf 3441009)))) (node (node (node (node (lf 286727) (lf 3473789) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 1008916278968844328) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 1112492472388780058) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389566549) (lf 11006148622) (lf 8389566549) (lf 8389566549))) (node (node (lf 10470137988) (lf 98967723868206) (lf 10470137988) (lf 10470137988)) (node (lf 7449485359) (lf 7084360467899201519662) (lf 7449485359) (lf 7449485359)) (node (lf 53332555767837) (lf 16577495108) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513899808129212) (lf 8707854079378573721626) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 9372081002112122585152) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 140748495257636) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079196) (lf 1008916278163537948) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557138605) (lf 74770213355528) (lf 106115557138605) (lf 106115557138605)) (node (lf 138554573168868) (lf 8117288045344570212364) (lf 138554573168868) (lf 138554573168868)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9150611973642008690728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1974473) (lf 1112516662047604768) (lf 1974473) (lf 1974473)) (node (lf 974951) (lf 990899676335603726) (lf 974951) (lf 974951))) (node (node (lf 10537345157) (lf 131953475846196) (lf 10537345157) (lf 10537345157)) (node (lf 35737416605737) (lf 1080973873409556526) (lf 35737416605737) (lf 35737416605737)) (node (lf 1135030266232471708) (lf 2023534) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023841345) (lf 738678307201253408) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10478164998020239958042) (lf 1080973871933161496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120639529) (lf 1117019164847833190) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642341) (lf 8560081958509419560968) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 129754184122416) (lf 3277083) (lf 3277083))) (node (node (lf 55528894308389) (lf 9150611967044938924060) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 98415686041612) (lf 4228341791) (lf 4228341791)) (node (lf 62129856946225) (lf 8707655913298387664908) (lf 62129856946225) (lf 62129856946225)) (lf 3195229))) (node (node (node (lf 1543626759) (lf 13423067166) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 9297969755648862617644) (lf 7315234853) (lf 7315234853)) (node (lf 14832804051) (lf 98417297440804) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 127550731649038) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 123158187999296) (lf 5838675991) (lf 5838675991)) (node (lf 1080961229026328744) (lf 9150449853951027707962) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 126459139874978) (lf 5903588682303826657288) (lf 126459139874978) (lf 126459139874978)) (node (lf 70926084087873) (lf 120957017227296) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 14832345229) (lf 8486258964412544385052) (lf 14832345229) (lf 14832345229)) (node (lf 105016045559963) (lf 9298239993616737894484) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506789388489) (lf 8707854069482969071624) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 1044938475025793084) (lf 3162411) (lf 3162411))) (node (node (lf 125906229436549) (lf 8855392005370522796062) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 1112516660705427468) (lf 35738221944865) (lf 35738221944865)) (node (lf 141303419347121) (lf 9445723834631716569100) (lf 141303419347121) (lf 141303419347121)) (lf 3195245))) (node (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 1117002670294368300) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510272537) (lf 135801498091568) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 8117360110635189665818) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805780631) (lf 125358553464916) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 9298276008120105762874) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 125909316706469) (lf 990866690986328072) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482770506746634698944) (lf 103365099356196) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 104464276209814) (lf 9371720694350722990108) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723570860077) (lf 9298194966416557129828) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449960547) (lf 9395355660) (lf 7449960547) (lf 7449960547)) (node (lf 3522871) (lf 129757136912476) (lf 3522871) (lf 3522871))) (node (node (lf 15503515811) (lf 8486285992607378423848) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 120958292295694) (lf 141300197728417) (lf 141300197728417)) (node (lf 2023651) (lf 1044919782924828686) (lf 2023651) (lf 2023651)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 1117002670025932840) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276696404100) (lf 1112516661644951578) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16980582645) (lf 1153011673150554126) (lf 16980582645) (lf 16980582645))) (node (node (lf 148436083138566) (lf 116559910174766) (lf 148436083138566) (lf 148436083138566)) (node (lf 7449468943) (lf 7896044228741662457902) (lf 7449468943) (lf 7449468943)) (node (lf 12839366271999406669852) (lf 1112518863486812228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634747966) (lf 129752707727386) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102265185853586) (lf 138553901154406) (lf 102265185853586) (lf 102265185853586)) (node (lf 1368215) (lf 1135023667752697940) (lf 1368215) (lf 1368215)) (node (lf 135255501365474) (lf 8707583853505326350344) (lf 135255501365474) (lf 135255501365474)) (node (lf 3293453) (lf 1153011673151160356) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1117002669220626460) (lf 2617548835) (lf 2617548835)) (node (lf 7084401006900703232156) (lf 1112485874110955528) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135039063399366828) (lf 720652913575460876) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 13423050780) (lf 13221568645) (lf 13221568645)) (node (lf 3959808045) (lf 9371981909726180720680) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 846775147242684452) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 107759522054158) (lf 2023655) (lf 2023655))) (node (node (lf 14295441541) (lf 105565599039546) (lf 14295441541) (lf 14295441541)) (node (lf 11216124835161333678124) (lf 9150611976940543574062) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 70925010313249) (lf 127555362209896) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023743073) (lf 8560081971703559094304) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10537361549) (lf 9150539907251877609496) (lf 10537361549) (lf 10537361549)) (node (lf 12416622745) (lf 1144046260170244208) (lf 12416622745) (lf 12416622745)) (node (lf 13282196226605860044900) (lf 8117414143935113560072) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 107764756545596) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044026257412) (lf 9150620974244193681436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 1112477078286237708) (lf 12953575611) (lf 12953575611)) (node (lf 70926084186217) (lf 8560136003903971360780) (lf 70926084186217) (lf 70926084186217)) (lf 3342685))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 9297996777246626889772) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443482325) (lf 846775148047990832) (lf 16443482325) (lf 16443482325)) (node (lf 17114833147) (lf 140746079191054) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429659287) (lf 136352327729216) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 963880283903017018) (lf 1466419) (lf 1466419)) (node (lf 59930430971973) (lf 7231754255613330292744) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002305) (lf 127554087092256) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 9371702679952213475356) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 9372081013107238862932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 128108474212521) (lf 129751499767816) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309867) (lf 8707854102468317904964) (lf 3309867) (lf 3309867))) (node (node (lf 8412526037914533249156) (lf 9298239963929923944478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1153019920293822476) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145137) (lf 140746884644876) (lf 16175145137) (lf 16175145137)) (lf 3342701))) (node (node (node (lf 756688309476966532) (lf 98967589650476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868889) (lf 1112510066856788028) (lf 8120868889) (lf 8120868889)) (node (lf 141304224768221) (lf 8117414153830718210074) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12416458905) (lf 139652204838996) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 1144024269400817728) (lf 16443154597) (lf 16443154597)) (node (lf 134705812644037) (lf 74774172778504) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195139) (lf 8117450188125295378468) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 9150368772665060474908) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 9372063007504822370404) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941613) (lf 6936669403027247153164) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 1044956067211837532) (lf 3277117) (lf 3277117))) (node (node (lf 8486285992611741450374) (lf 6862999535715749363752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 1466382) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056403) (lf 792721498568917006) (lf 2056403) (lf 2056403)) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 3309953) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 8855392010868080934952) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012101) (lf 846764694902824992) (lf 15638012101) (lf 15638012101)) (node (lf 16980549861) (lf 1062946276330831886) (lf 16980549861) (lf 16980549861))) (node (node (lf 10109185075051814371347) (lf 131953073193006) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12752126127) (lf 900825490267832366) (lf 12752126127) (lf 12752126127)) (node (lf 139103322218709) (lf 14765416540) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153061709118619838) (lf 9445795899922336022554) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129505521691) (lf 139654083887216) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 1117010368754810966) (lf 1515577) (lf 1515577)) (node (lf 135255434215590) (lf 8117306057544056471560) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244303) (lf 107763951239216) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 12013600776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61030076833839) (lf 90169349013516) (lf 61030076833839) (lf 61030076833839)) (lf 3195211))) (node (node (node (lf 1351813) (lf 125354795368476) (lf 1351813) (lf 1351813)) (node (lf 1342130966965354530) (lf 9372080988917983051816) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 117661972979858) (lf 990890335318802468) (lf 117661972979858) (lf 117661972979858)) (node (lf 113643749955258445950943288) (lf 1062970465587003406) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810733705035399300) (lf 125356808634426) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030849709) (lf 9371981913024715604014) (lf 132503030849709) (lf 132503030849709)) (node (lf 141302345474209) (lf 1153049056546578536) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590881) (lf 103364830920736) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121506572230797) (lf 6862900449926877265948) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 9150548947436481200212) (lf 16711688377) (lf 16711688377)) (node (lf 136904835916005) (lf 846751504118808584) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244321) (lf 8560280145480326545468) (lf 3244321) (lf 3244321))) (node (node (lf 99517413499043) (lf 9372026939125384740892) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 846775145632071692) (lf 12819325103) (lf 12819325103)) (node (lf 13577380161132323242088) (lf 8560172032700990390284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457381))) (node (node (node (lf 1188963496369373188) (lf 98967321215016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 8855301941074556616748) (lf 59927477755949) (lf 59927477755949)) (node (lf 16510542034) (lf 990888683031461936) (lf 16510542034) (lf 16510542034)) (node (lf 2072701) (lf 87971265249306) (lf 2072701) (lf 2072701))) (node (node (lf 14429708439) (lf 15034024032) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 8486457139288823463994) (lf 417811) (lf 417811)) (node (lf 59930162274341) (lf 8707493781512778776584) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 1044923081863004192) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10551816850933027127318) (lf 900814493943431196) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1548349) (lf 9150612004428334268512) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063176) (lf 9445777875628221857800) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309873) (lf 13154238532) (lf 3309873) (lf 3309873))) (node (node (lf 3154452519) (lf 8412490009113151242280) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 98417296834574) (lf 106115691421857) (lf 106115691421857)) (node (lf 958563) (lf 1062926485256241164) (lf 958563) (lf 958563)) (lf 3285391))) (node (node (node (lf 900812294652502150) (lf 117659287601196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 846773498580074636) (lf 8486529189186280128556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8255152219) (lf 1112516663926652988) (lf 8255152219) (lf 8255152219)) (node (lf 141304224653533) (lf 846761399723458586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 9371954901322555981888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307497435301) (lf 8117261021547782684680) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 9445615761434799013924) (lf 3416479) (lf 3416479))) (node (node (lf 10625756967207516209176) (lf 8264979100320919928860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919687724) (lf 9298276032309361573990) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13429788193594314408036) (lf 8559982881516640485388) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 129757942218856) (lf 3408193) (lf 3408193))) (node (node (lf 26940786647049) (lf 900822191330246696) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 127555362160654) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1728691) (lf 10737680398) (lf 1728691) (lf 1728691)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 9298023796645367906344) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 178126521409540) (lf 140746078707726) (lf 178126521409540) (lf 178126521409540)) (node (lf 8121131093) (lf 846766893925957646) (lf 8121131093) (lf 8121131093))) (node (node (lf 147337511141389) (lf 136350985551916) (lf 147337511141389) (lf 147337511141389)) (node (lf 8707709976289488437388) (lf 9298276000423524368428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 68725987057755) (lf 13153894451) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 882790196742488090) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023609) (lf 9372026958916594040896) (lf 2023609) (lf 2023609)) (node (lf 9003056068993060733092) (lf 6051252706886319079432) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454617) (lf 9371783744745506291740) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665325) (lf 16576307214) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104396091621) (lf 6493974566855176880140) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 17180917870) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 9298167911833444024360) (lf 128105521160329) (lf 128105521160329)) (node (lf 876635) (lf 1112510064977739808) (lf 876635) (lf 876635)) (node (lf 16443416757) (lf 1044938474622779406) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147957907) (lf 105565196386356) (lf 12147957907) (lf 12147957907)) (node (lf 62125695688749) (lf 1008916279371497518) (lf 62125695688749) (lf 62125695688749)) (node (lf 123160135106716) (lf 16577790056) (lf 123160135106716) (lf 123160135106716)) (node (lf 70927023841401) (lf 90170691190816) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51129505521677) (lf 963880281621315608) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 1080989268317175908) (lf 4362543129) (lf 4362543129)) (node (lf 66528037642343) (lf 7231916385199915925512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391763) (lf 8707854091473201627184) (lf 3391763) (lf 3391763))) (node (node (lf 55528088969251) (lf 9298167905236374257692) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 1112518859460280328) (lf 4362592287) (lf 4362592287)) (node (lf 1974385) (lf 8117360102938608271372) (lf 1974385) (lf 1974385)) (lf 3211609))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (node (lf 7315267629) (lf 9297942734051098345516) (lf 7315267629) (lf 7315267629)) (node (lf 7852499029) (lf 1062947929356861476) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315186360) (lf 901134) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954862087519273092) (lf 139650460008506) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132504104607913) (lf 9150449850652492824628) (lf 132504104607913) (lf 132504104607913)) (node (lf 15504023779) (lf 140749501890670) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 107762877497376) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 103914654638221) (lf 900812294920142876) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124059) (lf 9150621005030519259220) (lf 4094124059) (lf 4094124059)) (node (lf 136904835915945) (lf 882780301137838088) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375401) (lf 12617367612) (lf 3375401) (lf 3375401))) (node (node (lf 125906229469349) (lf 900815593589293086) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 16175177961) (lf 8560280119092047478796) (lf 16175177961) (lf 16175177961)) (lf 3228009))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 1026930677746794540) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 1062947930162167856) (lf 8120885333) (lf 8120885333)) (node (lf 70926889361469) (lf 90170288537626) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1677910025) (lf 16913072252) (lf 1677910025) (lf 1677910025)) (node (lf 1482805) (lf 9298185936127558189114) (lf 1482805) (lf 1482805)) (node (lf 128108474425509) (lf 792708304429236232) (lf 128108474425509) (lf 128108474425509)) (node (lf 141303956119745) (lf 8707655926492527198244) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 855771900802187414) (lf 8855211860285916020764) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504349) (lf 9372063005305799114848) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052578913616040) (lf 792710503452491788) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 1062957271581818948) (lf 3359031) (lf 3359031))) (node (node (lf 11342766215) (lf 7822203205952626606120) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 135802302988302) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007251) (lf 882790193923571726) (lf 2007251) (lf 2007251)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 1026930677478359080) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554284229) (lf 1112510064575086618) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389566517) (lf 1044925280483049486) (lf 8389566517) (lf 8389566517))) (node (node (lf 11543879812) (lf 102266258800686) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060967) (lf 9150395804158429397038) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057693) (lf 1044942877702815812) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 990876587799576602) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 1008922878186094676) (lf 1564839) (lf 1564839)) (node (lf 7449944167) (lf 8117288043145546956808) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 8707908128071660404772) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079192) (lf 1026930676673052700) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557138589) (lf 98415417606152) (lf 106115557138589) (lf 106115557138589)) (node (lf 131957302001836) (lf 87970325725196) (lf 131957302001836) (lf 131957302001836)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 8855473075661373751336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1974497) (lf 806241101328810020) (lf 1974497) (lf 1974497)) (node (lf 974935) (lf 13153894414) (lf 974935) (lf 974935))) (node (node (lf 12147990681) (lf 136351522422836) (lf 12147990681) (lf 12147990681)) (node (lf 62125695672361) (lf 1117002670428586030) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 7231916398394055458848) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10805813403) (lf 1117002668952191000) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 1135033563357347942) (lf 8120639513) (lf 8120639513)) (node (lf 62129454227497) (lf 8707655911099364409352) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293467) (lf 11812061232) (lf 3293467) (lf 3293467))) (node (node (lf 55528894341157) (lf 9298185919634883772444) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 135799081385996) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202601) (lf 792710507613519884) (lf 70926084202601) (lf 70926084202601)) (lf 3244381))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 7084387488397454164012) (lf 4094009357) (lf 4094009357)) (node (lf 14295916741) (lf 1153011673150677028) (lf 14295916741) (lf 14295916741)) (node (lf 8523833435) (lf 1153049056546455566) (lf 8523833435) (lf 8523833435))) (node (node (lf 2080563219) (lf 125357211287616) (lf 2080563219) (lf 2080563219)) (node (lf 1080969475564880044) (lf 9298023806540972556346) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 116061638501487749844697152) (lf 8560280130087163756576) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 14832607389) (lf 8855193845887406506012) (lf 14832607389) (lf 14832607389)) (node (lf 138001528627387) (lf 9372026969911710318676) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506789388457) (lf 990866692194926600) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195179) (lf 1062952873535307836) (lf 3195179) (lf 3195179))) (node (node (lf 6641602578041397330052) (lf 9150539910550412492830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 1062947927746248716) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175177905) (lf 127552744914956) (lf 16175177905) (lf 16175177905)) (lf 3244397))) (node (node (node (lf 110511187370117) (lf 138549740404776) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 1144024268058640428) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120885273) (lf 1112496872717058108) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 96767358402586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893321) (lf 126458065109076) (lf 10268893321) (lf 10268893321)) (node (lf 12685090997) (lf 9372080998813587701818) (lf 12685090997) (lf 12685090997)) (node (lf 134706081112293) (lf 9126920200) (lf 134706081112293) (lf 134706081112293)) (node (lf 9482770504547611443392) (lf 8560136017098110894116) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 9371981942711529554020) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255299691) (lf 1044912086343335948) (lf 8255299691) (lf 8255299691)) (node (lf 3359035) (lf 14764851292) (lf 3359035) (lf 3359035))) (node (node (lf 11745419399) (lf 9150368779262130241576) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 120954265763854) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023635) (lf 1062934181702746126) (lf 2023635) (lf 2023635)) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 1135017068535447592) (lf 101716705222821) (lf 101716705222821)) (node (lf 125358554259588) (lf 806234503990509600) (lf 125358554259588) (lf 125358554259588)) (node (lf 16712114405) (lf 882802288551657486) (lf 16712114405) (lf 16712114405))) (node (node (lf 148437156880390) (lf 123156980039726) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026049777679) (lf 8264979110216524578862) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492374438441861148) (lf 107764152909892) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14093889002893577470014) (lf 10335666202) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 1008923977697722454) (lf 2023591) (lf 2023591)) (node (lf 1108013067185963174) (lf 6493992579054663139336) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3326221) (lf 103365904662576) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 1135017067730141212) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 846775145363636232) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826572574823) (lf 6493992581253686394892) (lf 69826572574823) (lf 69826572574823)) (lf 3293511))) (node (node (node (lf 1155205) (lf 116558702215196) (lf 1155205) (lf 1155205)) (node (lf 1342104577880981538) (lf 9150666016837537234984) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5704933395) (lf 846766897885577252) (lf 5704933395) (lf 5704933395)) (node (lf 2023639) (lf 1153029265336860686) (lf 2023639) (lf 2023639))) (node (node (lf 14295670937) (lf 13423296570) (lf 14295670937) (lf 14295670937)) (node (lf 11216124835161333661736) (lf 9371972905825460846638) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8657838113) (lf 135805256188008) (lf 8657838113) (lf 8657838113)) (node (lf 70927023743041) (lf 8707655924293503942688) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12684861595) (lf 8265105198911463276568) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 1135043458961997944) (lf 16711622837) (lf 16711622837)) (node (lf 13282160193960349040680) (lf 103363220307976) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 8560172059089269456956) (lf 3440927) (lf 3440927))) (node (node (lf 95119098552483) (lf 9298194926834138529820) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 806234502648332300) (lf 12953575599) (lf 12953575599)) (node (lf 62129722695729) (lf 846753703142064140) (lf 62129722695729) (lf 62129722695729)) (lf 3318163))) (node (node (node (lf 91269532549255) (lf 139648580960286) (lf 91269532549255) (lf 91269532549255)) (node (lf 26941055082509) (lf 900825490133614636) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416773) (lf 882803945067020336) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 6051252716781923729434) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 138551351017536) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 1035937877941076026) (lf 434227) (lf 434227)) (node (lf 59930430971941) (lf 8117197971152999383048) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 129753110380576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 18144022454287) (lf 6420241642551826022428) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803273) (lf 9127706632) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326251) (lf 990899677543759940) (lf 3326251) (lf 3326251))) (node (node (lf 8412526040113556504708) (lf 9372080983420424912926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 84665818103822) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248952497) (lf 8707908114877520871436) (lf 17248952497) (lf 17248952497)) (lf 3162479))) (node (node (node (lf 900803497552822404) (lf 102266124582956) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 9298113870836938735660) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967193) (lf 12616958003) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180253) (lf 103364428267546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416393353) (lf 126458199326806) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 8412724209487914467392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705812644005) (lf 6493947543058389352456) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227907) (lf 107763145932836) (lf 3227907) (lf 3227907))) (node (node (lf 10625612834976808796184) (lf 9297942725255005323292) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 9372081021903331885156) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930661) (lf 7231817308207136849932) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309885) (lf 9445777921807710224476) (lf 3309885) (lf 3309885))) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 974862) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056371) (lf 846764694902669326) (lf 2056371) (lf 2056371)) (lf 3408249)))) (node (node (node (node (lf 89070240841860) (lf 95667712540696) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104447385737) (lf 9150539916047970631720) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 846775146974248992) (lf 13490495625) (lf 13490495625)) (node (lf 16980549845) (lf 96764405612558) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237139) (lf 136351119769646) (lf 1237139) (lf 1237139)) (node (lf 104465417232550) (lf 8412580084404233699374) (lf 104465417232550) (lf 104465417232550)) (node (lf 123709890928797) (lf 16577691740) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153061709118619838) (lf 6493992592248802672672) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 33537051025421) (lf 138555109113976) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 1035951073020133472) (lf 4362543157) (lf 4362543157)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841)) (node (lf 3260687) (lf 8707746005082144538672) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 9298113862040845713436) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 16577003528) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826438291503) (lf 8560027917512914272268) (lf 69826438291503) (lf 69826438291503)) (lf 3244363))) (node (node (node (lf 1613957) (lf 126454307012636) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 900815594528817196) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 16577232932) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284712) (lf 120953661784078) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 954848893111255172) (lf 126456320278586) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607919) (lf 9298276001523035996206) (lf 132504104607919) (lf 132504104607919)) (node (lf 17248821409) (lf 1153057309863182440) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590849) (lf 8560136014899087638560) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 121508719730843) (lf 8412426952121298173980) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 8412724220483030745172) (lf 12416524441) (lf 12416524441)) (node (lf 128108608659625) (lf 8117450172732132589576) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277089) (lf 8707854098070271393852) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436579) (lf 9298275991627431346204) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1112492471449255948) (lf 12819325087) (lf 12819325087)) (node (lf 111225898279995991999184944) (lf 8707745985290935238668) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3359079))) (node (node (node (lf 1188972292462395396) (lf 102265856147496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 9150449846254446313516) (lf 59926672416781) (lf 59926672416781)) (node (lf 135254360342678) (lf 1112510066051481648) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727732019293) (lf 8560009910810986151962) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642887) (lf 15302459492) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 8855392020763685584954) (lf 1482931) (lf 1482931)) (node (lf 107598678076773038304280612) (lf 630578722004631560) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751809) (lf 6936768495413189017636) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88521357615255) (lf 7822194192156302082076) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 9298185957018279116896) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150666052579048063144) (lf 1062924286232985608) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326257) (lf 140750642741316) (lf 3326257) (lf 3326257))) (node (node (lf 6912548903) (lf 8486276985408123666472) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 96760446189582) (lf 141300197744829) (lf 141300197744829)) (node (lf 111830139851395718072385586) (lf 1152998479011627020) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309935))) (node (node (node (lf 900812294652502148) (lf 123156845821996) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025444) (lf 9150611975841031946284) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869851) (lf 1062952878165819452) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653501) (lf 8117450182627737239578) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 17044376608787) (lf 131956428636256) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515699) (lf 9298185939426093072448) (lf 1515699) (lf 1515699)) (node (lf 134705543946405) (lf 84671522357256) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 120957285662756) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910169) (lf 8412553052910864777244) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 9298276037806919712880) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429734148749317144620) (lf 8707556834106585333772) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 15570157672) (lf 3440961) (lf 3440961))) (node (node (lf 57727649128485) (lf 7822257249148155150376) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933327044768) (lf 135805256138766) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9224480056518695862450) (lf 1044923081459761166) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 89464347826474012186542088) (lf 9371810772940340330536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 178127595151364) (lf 140749501890574) (lf 178127595151364) (lf 178127595151364)) (node (lf 8121131061) (lf 882795691481792526) (lf 8121131061) (lf 8121131061))) (node (node (lf 1206988891270258692) (lf 138550008840236) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 13154803780) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 120956614574106) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404369013426501156891) (lf 131956697071716) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564851) (lf 9298276011418640646208) (lf 1564851) (lf 1564851)) (node (lf 9003074083391570215076) (lf 6493974564656153624584) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681))) (node (node (lf 864779649745649816) (lf 954873082634993692) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021045) (lf 806221308240166920) (lf 139100906021045) (lf 139100906021045)) (node (lf 132507057823917) (lf 6936696424625011425292) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227973) (lf 1153049056546504808) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 8486529186987256873000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 22146793562) (lf 12013797408) (lf 22146793562) (lf 22146793562)) (node (lf 991351) (lf 1062952873400696846) (lf 991351) (lf 991351))) (node (node (lf 14295441555) (lf 125356405981236) (lf 14295441555) (lf 14295441555)) (node (lf 35737416622121) (lf 1026930677881012270) (lf 35737416622121) (lf 35737416622121)) (node (lf 138553499295900) (lf 901171) (lf 138553499295900) (lf 138553499295900)) (node (lf 70927023841393) (lf 8560027928508030550048) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 51131384602653) (lf 1008916277895102488) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 1117018065336205412) (lf 8120705081) (lf 8120705081)) (node (lf 62129454243881) (lf 8117360100739585015816) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162395) (lf 990888682427482160) (lf 3162395) (lf 3162395))) (node (node (lf 55528357404707) (lf 9371954881531346681884) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523358271) (lf 98415418392584) (lf 8523358271) (lf 8523358271)) (node (lf 62129856946281) (lf 96766418878476) (lf 62129856946281) (lf 62129856946281)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 92369580261406) (lf 2617319431) (lf 2617319431)) (node (lf 4094009381) (lf 6862999537914772619308) (lf 4094009381) (lf 4094009381)) (node (lf 7852433477) (lf 1062939679999754276) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 17180917774) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 13423345728) (lf 1237015) (lf 1237015)) (node (lf 864788446912544936) (lf 9298023803242437673012) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15369789603) (lf 630578715562180616) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089857) (lf 8560172043696106668064) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 121508719763613) (lf 7822176177757792567324) (lf 121508719763613) (lf 121508719763613)) (node (lf 8254873627) (lf 9298194957620464107604) (lf 8254873627) (lf 8254873627)) (node (lf 128108608430249) (lf 120955406614536) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457321) (lf 140750105870396) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499013) (lf 9297942726354516951070) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 132507057856689) (lf 8707854071681992327180) (lf 132507057856689) (lf 132507057856689)) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 1035937877001551916) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 1112518862144634928) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 8707601877799440515098) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797321) (lf 17047289982) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 9298194943326812946490) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130307497681093) (lf 846751500762988552) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303419248833) (lf 792723701753053220) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 104464343359642) (lf 9150359765465805717532) (lf 104464343359642) (lf 104464343359642)) (node (lf 68723570860085) (lf 8855473108646722584676) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 882782497342078988) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 1153029265337204804) (lf 3408183) (lf 3408183))) (node (node (lf 15503532199) (lf 8264925063722461151272) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 107764152565774) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007219) (lf 990876586591076366) (lf 2007219) (lf 2007219)) (lf 3482023)))) (node (node (node (node (lf 1161947396767268868) (lf 3359103) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 97318121824393) (lf 1035937876733116456) (lf 97318121824393) (lf 97318121824393)) (node (lf 116561655931012) (lf 12013748250) (lf 116561655931012) (lf 116561655931012)) (node (lf 7852564565) (lf 1062939679260966926) (lf 7852564565) (lf 7852564565))) (node (node (lf 11544002701) (lf 105564793733166) (lf 11544002701) (lf 11544002701)) (node (lf 61027123601455) (lf 9297969756748374245422) (lf 61027123601455) (lf 61027123601455)) (node (lf 68725718556701) (lf 1112516664463523908) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 9445723842328297963546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86871888846994) (lf 131956831289446) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564823) (lf 1080980472224153684) (lf 1564823) (lf 1564823)) (node (lf 7449927779) (lf 87970057289736) (lf 7449927779) (lf 7449927779)) (node (lf 3244301) (lf 1044925280886259748) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062808) (lf 1035937875927810076) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472885) (lf 806234502379896840) (lf 139101174472885) (lf 139101174472885)) (node (lf 138554573168812) (lf 8560009903114404757516) (lf 138554573168812) (lf 138554573168812)) (lf 3162439))) (node (node (node (lf 1122437) (lf 94568469331996) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 9150620980841263448104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16175079625) (lf 792723702357032996) (lf 16175079625) (lf 16175079625)) (node (lf 2040055) (lf 1044942872669356046) (lf 2040055) (lf 2040055))) (node (node (lf 14295474329) (lf 138550545711156) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446953) (lf 9150539919346505515054) (lf 62126769446953) (lf 62126769446953)) (node (lf 8657838173) (lf 17181892736) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 8117360113933724549152) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 103914654638235) (lf 7896161310237346398232) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 1117024662405972080) (lf 12953526453) (lf 12953526453)) (node (lf 66527500738601) (lf 792708308590264328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326235) (lf 140749300564016) (lf 3326235) (lf 3326235))) (node (node (lf 88253503491431971867082756) (lf 9371972895929856196636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 806229005090111500) (lf 4228243487) (lf 4228243487)) (node (lf 62129856913457) (lf 8117414146134136815628) (lf 62129856913457) (lf 62129856913457)) (lf 3277149))) (node (node (node (lf 122887) (lf 131951999451166) (lf 122887) (lf 122887)) (node (lf 7315365933) (lf 7822257251347178405932) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206597) (lf 1153019921904435236) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523833403) (lf 129749754937358) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838725143) (lf 126456722931776) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880040) (lf 9371810782835944980538) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 59930162520133) (lf 6493884492663606050824) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304359002361) (lf 8707854082677108604960) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 121508719730829) (lf 9150341751067296202780) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 9298276022413756923988) (lf 138001394393243) (lf 138001394393243)) (node (lf 136904835899593) (lf 9445723832432693313544) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 120959433146436) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113757855906) (lf 9298113863140357341214) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567457) (lf 1112518859728715788) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248952553) (lf 129751768203276) (lf 17248952553) (lf 17248952553)) (lf 3260781))) (node (node (node (lf 110512261111941) (lf 139649252048936) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812916909) (lf 8265096202707324796972) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120967253) (lf 990895278289027123) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 8707655920994969059354) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88520954929289) (lf 131955623329876) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622757) (lf 1080973874617516096) (lf 12416622757) (lf 12416622757)) (node (lf 130307766132933) (lf 1044909887320080392) (lf 130307766132933) (lf 130307766132933)) (node (lf 9482761497348356702400) (lf 8707709969688055742500) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 35736342749213) (lf 7084333436405832597532) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977645) (lf 9150666049822886068324) (lf 35738221977645) (lf 35738221977645)) (node (lf 909419) (lf 5903651734897633214476) (lf 909419) (lf 909419)) (node (lf 3391803) (lf 140752253354076) (lf 3391803) (lf 3391803))) (node (node (lf 15503581351) (lf 9297942731852075089960) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 135804450734094) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023603) (lf 84669777526798) (lf 2023603) (lf 2023603)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 1144024267790204968) (lf 97318121808009) (lf 97318121808009)) (node (lf 21878194182) (lf 738678307805233184) (lf 21878194182) (lf 21878194182)) (node (lf 16712114389) (lf 990888681219162126) (lf 16712114389) (lf 16712114389))) (node (node (lf 148437157003279) (lf 125356003328046) (lf 148437157003279) (lf 148437157003279)) (node (lf 104465417232550) (lf 9150422825756193669166) (lf 104465417232550) (lf 104465417232550)) (node (lf 12839492372788973043740) (lf 135802840268868) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985919) (lf 1044919783328120858) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 18143888236557) (lf 136355548954736) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 1035945575461994582) (lf 2023575) (lf 2023575)) (node (lf 1108013067185963174) (lf 6936714436824497684488) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162383) (lf 8707709976285125509168) (lf 3162383) (lf 3162383))) (node (node (lf 6644080675) (lf 8412670146501176623132) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401697948) (lf 882803942382665736) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856897071) (lf 7231862344203410636812) (lf 62129856897071) (lf 62129856897071)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160048162) (lf 9298239969427482083368) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 882803944261713956) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 14764703758) (lf 2039929) (lf 2039929))) (node (node (lf 14295474309) (lf 116560715481146) (lf 14295474309) (lf 14295474309)) (node (lf 97318524526761) (lf 9150620984139798331438) (lf 97318524526761) (lf 97318524526761)) (node (lf 17248821469) (lf 1153049056546455603) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 7231970441589584003104) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14832345243) (lf 9150548914451132366872) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 1144050658216755320) (lf 12953526441) (lf 12953526441)) (node (lf 13282196226605860044840) (lf 8560136001704948105224) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178785) (lf 882808888440160316) (lf 3178785) (lf 3178785))) (node (node (lf 99517145063587) (lf 9150666010240467468316) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 1112479277309526028) (lf 12953575583) (lf 12953575583)) (node (lf 70926084186161) (lf 8117450174931155845132) (lf 70926084186161) (lf 70926084186161)) (lf 3514795))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 7896071249239915102252) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364932) (lf 1112496871911751728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114816699) (lf 6936696432321592819738) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429642899) (lf 139650862661696) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 1135017069743407162) (lf 483379) (lf 483379)) (node (lf 57731139018789) (lf 76974940848136) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358904001) (lf 10738319392) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 18144022421519) (lf 6641602571436743295004) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450842) (lf 9150621006130030886998) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 132506789159081) (lf 140746616209416) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178801) (lf 127556503011396) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113757855876) (lf 900814494748737576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 87964353036302) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153054011597586608) (lf 1044912086746726412) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3211631))) (node (node (node (lf 900812293645844612) (lf 13423181868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956256280) (lf 12617441340) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105067180221) (lf 8560136011600552755226) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715631349897) (lf 138552827412566) (lf 101715631349897) (lf 101715631349897)) (node (lf 466983) (lf 8855446067257749012544) (lf 466983) (lf 466983)) (node (lf 128108474179749) (lf 6936669400828223897608) (lf 128108474179749) (lf 128108474179749)) (node (lf 3252619) (lf 8707745998485074772004) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884652056) (lf 900822190524940316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 9150666050922397696102) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930605) (lf 8117261023746805940236) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1062970465721352284) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 9297969753449839362088) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 2023438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859795) (lf 882793492458504206) (lf 1859795) (lf 1859795)) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 13423018008) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 9298113868637915480104) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 846764698862321696) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980549813) (lf 882808885621522446) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 12752117926) (lf 8486367060699206123566) (lf 12752117926) (lf 12752117926)) (node (lf 139103322218653) (lf 1112516666074136668) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754603131070) (lf 6936714450018637217824) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 51129237069837) (lf 139654620758136) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 1117015866312949856) (lf 3825639465) (lf 3825639465)) (node (lf 62129454243941) (lf 8560027915313891016712) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293455) (lf 882802291370393648) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 8412724189696705167388) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 1044933528968298504) (lf 1564735) (lf 1564735)) (node (lf 13503521126143666995246) (lf 8707601870102859120652) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260747))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 7822203208151649861676) (lf 3288703013) (lf 3288703013)) (node (lf 6241820755) (lf 1044933530847346724) (lf 6241820755) (lf 6241820755)) (node (lf 9445854497302812360888) (lf 1153042459476590606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954862087519273106) (lf 131953878499386) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106114751766697) (lf 9372080992216517935150) (lf 106114751766697) (lf 106114751766697)) (node (lf 140752589652128) (lf 129754385465452) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889525345) (lf 8707709967489032486944) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10805813389) (lf 6346436651858344083484) (lf 10805813389) (lf 10805813389)) (node (lf 16711622825) (lf 9150593983432754987092) (lf 16711622825) (lf 16711622825)) (node (lf 136905372803303) (lf 107761266884616) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 990895279497248828) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 9372062967922403770396) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 882803942651101196) (lf 17114325179) (lf 17114325179)) (node (lf 13577312605488510992432) (lf 882782500161093644) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408231))) (node (node (node (lf 9740061028098481635332) (lf 105564391079976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 9298023798844391161900) (lf 33538124849165) (lf 33538124849165)) (node (lf 135254360342678) (lf 12013928496) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727732019261) (lf 8707583863400931000346) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7895918115861830975622) (lf 15436677222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 9150539925943575281722) (lf 1532083) (lf 1532083)) (node (lf 107598678058756990325784612) (lf 693629111150690312) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224686273) (lf 7231916400593078714404) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 105014166282395) (lf 8264916049926136627228) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 9150621011627589025888) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855486620552901755048) (lf 9445795890026731372552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391797) (lf 8707908145663846449220) (lf 3391797) (lf 3391797))) (node (node (lf 6912598055) (lf 6641611585233067819048) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 98418102239246) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023669) (lf 738675003700232206) (lf 2023669) (lf 2023669)) (lf 3342703))) (node (node (node (lf 1155085) (lf 125355869110316) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 9371972904725949218860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8255135771) (lf 1112518862949941308) (lf 8255135771) (lf 8255135771)) (node (lf 141304224522429) (lf 107762474844186) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 32437673631771) (lf 136354475212896) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 9371981922920320254016) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229124) (lf 8559982879317617229832) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 8560280132286187012132) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454623) (lf 8855274910680699322396) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714816837451367415836) (lf 9372063014101892137072) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13429788193594314407980) (lf 693631315811188748) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 140753058660456) (lf 3522881) (lf 3522881))) (node (node (lf 31338833158153) (lf 9297996775047603634216) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602263833815416992) (lf 129754385448974) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007157) (lf 1062937480237678606) (lf 2007157) (lf 2007157)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582280) (lf 954873083440300072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1459221260487139332) (lf 1112485875318915098) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8389566565) (lf 990882084149297166) (lf 8389566565) (lf 8389566565))) (node (node (lf 94568470126724) (lf 139649520484396) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719375) (lf 6862999539014284247086) (lf 3288719375) (lf 3288719375)) (node (lf 68725987057749) (lf 13154312260) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345000124) (lf 8560280126788628873242) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466535) (lf 9372062987713613070400) (lf 1466535) (lf 1466535)) (node (lf 9003074085041038983332) (lf 6936696422425988169736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326217) (lf 11006754852) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821505688) (lf 963880281889751068) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100906021037) (lf 1112466082901360648) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104127590573) (lf 7231844329804901122060) (lf 139104127590573) (lf 139104127590573)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 8855464068462118993960) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1843401) (lf 1044933530578911264) (lf 1843401) (lf 1843401)) (node (lf 1040503) (lf 103361475477518) (lf 1040503) (lf 1040503))) (node (node (lf 14295474323) (lf 126455917625396) (lf 14295474323) (lf 14295474323)) (node (lf 62125695688745) (lf 1035937877135769646) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553297895580) (lf 1466478) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023841377) (lf 8707601881097975398432) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51131384569869) (lf 1035937875659374616) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 1080990367828803686) (lf 3825541145) (lf 3825541145)) (node (lf 66527500754985) (lf 96766150443016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195163) (lf 127555160834096) (lf 3195163) (lf 3195163))) (node (node (lf 55528357437477) (lf 8486529180390187106332) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 1153019920025387016) (lf 4228341807) (lf 4228341807)) (node (lf 70926084202605) (lf 8560081960708442816524) (lf 70926084202605) (lf 70926084202605)) (lf 3178845))) (node (node (node (lf 73735) (lf 95668115193886) (lf 73735) (lf 73735)) (node (lf 3020201997) (lf 7084360466799689891884) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785989) (lf 1112518861339328548) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523849851) (lf 1062977062656868366) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579607) (lf 116561118134336) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 9371810779537410097204) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 8707745996286051516448) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12684861581) (lf 8412471988117571960860) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558541550665754) (lf 9150666041026793046100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 8560280116893024223240) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522857) (lf 8707908141265799938108) (lf 3522857) (lf 3522857))) (node (node (lf 125906229502117) (lf 8412670147600688250910) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010401) (lf 1044933529236733964) (lf 35738222010401) (lf 35738222010401)) (node (lf 17248952557) (lf 990868891218182156) (lf 17248952557) (lf 17248952557)) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 131952670539816) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390243469) (lf 1080973873275338796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967255) (lf 98418102747184) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 7231916395095520575514) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825475609) (lf 123159530176596) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136882) (lf 9298239979323086733370) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 130307497681061) (lf 882780298318823432) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171700960) (lf 7231970443788607258660) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 104464343359638) (lf 9297933718055750565916) (lf 104464343359638) (lf 104464343359638)) (node (lf 33539064438813) (lf 9150621013826612281444) (lf 33539064438813) (lf 33539064438813)) (node (lf 893035) (lf 990868890009583628) (lf 893035) (lf 893035)) (node (lf 3424567) (lf 127558113624156) (lf 3424567) (lf 3424567))) (node (node (lf 11745419427) (lf 8412499016312405999656) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 120952453488654) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056439) (lf 10334978062) (lf 2056439) (lf 2056439)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 1080973873006903336) (lf 128104984289447) (lf 128104984289447)) (node (lf 125357748953220) (lf 16577151002) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852564533) (lf 90167335747598) (lf 7852564533) (lf 7852564533))) (node (node (lf 1215997190170861574) (lf 13423198254) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026184060943) (lf 7084387489496965791790) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441861204) (lf 1062957276212330564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089087) (lf 127553684439066) (lf 2089087) (lf 2089087))) (node (node (lf 102265051635858) (lf 136354877866086) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023615) (lf 1117009269243183188) (lf 2023615) (lf 2023615)) (node (lf 108203214782563847118798886) (lf 8560009900915381501960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 9445777891021384646692) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1080973872201596956) (lf 1335331) (lf 1335331)) (node (lf 139101174472877) (lf 806241099449761800) (lf 139101174472877) (lf 139101174472877)) (node (lf 138554371768492) (lf 8707583855704349605900) (lf 138554371768492) (lf 138554371768492)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 95667980976156) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 9298194933431208296488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16107962568) (lf 846766893926080548) (lf 16107962568) (lf 16107962568)) (node (lf 2089207) (lf 1062957271447273486) (lf 2089207) (lf 2089207))) (node (node (lf 12147957893) (lf 139650057355316) (lf 12147957893) (lf 12147957893)) (node (lf 11216124826914795126824) (lf 8486529190285791756334) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510321697) (lf 1062977067421630568) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808577) (lf 96767761055776) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121506840682651) (lf 8265096191712208519192) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 1135039060915486832) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642281) (lf 7231970428395444469768) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 8117450201319434911804) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 8855473069064303984668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 1112473779751305228) (lf 8523341871) (lf 8523341871)) (node (lf 70926084202545) (lf 103363488743436) (lf 70926084202545) (lf 70926084202545)) (lf 3293533))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 9150422824656682041388) (lf 7315234829) (lf 7315234829)) (node (lf 14832804037) (lf 1153011673151234084) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 1153051255569743886) (lf 8255135803) (lf 8255135803))) (node (node (lf 10671562903) (lf 131954281152576) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 954873084648259642) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 59930162520101) (lf 6936606350433440595976) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002337) (lf 990879886334459936) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8117414157133615939724) (lf 9297915703657241051164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844221082) (lf 9372062998708729348180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835899561) (lf 127552476479496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260715) (lf 8560280149878373056580) (lf 3260715) (lf 3260715))) (node (node (lf 8412490009117514285188) (lf 9298194927933650157598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 98415686828044) (lf 70922862469153) (lf 70922862469153)) (node (lf 141303419314353) (lf 9396142092) (lf 141303419314353) (lf 141303419314353)) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 95669054717996) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 8486457131592242069548) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510256153) (lf 990895280101228604) (lf 6510256153) (lf 6510256153)) (node (lf 141304224768237) (lf 7231970438291049119770) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10805780617) (lf 138552693194836) (lf 10805780617) (lf 10805780617)) (node (lf 12685058213) (lf 1117002671636545600) (lf 12685058213) (lf 12685058213)) (node (lf 130307766132901) (lf 1062924286097997832) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162371) (lf 846766897281597476) (lf 3162371) (lf 3162371))) (node (node (lf 35736342749209) (lf 8855220867485170778140) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 9298276031209849946212) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007723) (lf 6051225687487578062860) (lf 1007723) (lf 1007723)) (node (lf 3522875) (lf 8707908158857985982556) (lf 3522875) (lf 3522875))) (node (node (lf 15503515783) (lf 9371729708147047514152) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 417806) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056419) (lf 738678302235164686) (lf 2056419) (lf 2056419)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 8486457129393218813992) (lf 128104984289445) (lf 128104984289445)) (node (lf 21878325254) (lf 1112485875721568288) (lf 21878325254) (lf 21878325254)) (node (lf 16712114357) (lf 11811553294) (lf 16712114357) (lf 16712114357))) (node (node (lf 1215997190170861574) (lf 126455514972206) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11812593830) (lf 9297996778346138517550) (lf 11812593830) (lf 11812593830)) (node (lf 12839492374438441811996) (lf 1153029268759904324) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140754603163894) (lf 1062934181837635610) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 33537319477275) (lf 138554572243056) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1080981571735781462) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 135255501365414) (lf 7231862342004387381256) (lf 135255501365414) (lf 135255501365414)) (node (lf 3211535) (lf 8117450194722365145136) (lf 3211535) (lf 3211535))) (node (node (lf 319523) (lf 8486457122796149047324) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 990890333439754248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69826572574767) (lf 8117306059743079727116) (lf 69826572574767) (lf 69826572574767)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 9298275998224501112872) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430134419) (lf 1112496871106445348) (lf 14430134419) (lf 14430134419)) (node (lf 8658034793) (lf 1044956066809085966) (lf 8658034793) (lf 8658034793))) (node (node (lf 14295670941) (lf 123157785346106) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 9298194936729743179822) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304993) (lf 1153049059969204328) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590897) (lf 8117414157129253093408) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 103914386186381) (lf 9150593950447406153752) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 8265105231896812109908) (lf 12953526425) (lf 12953526425)) (node (lf 13282196226605860028456) (lf 8707709954294892953608) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211553) (lf 120958896275516) (lf 3211553) (lf 3211553))) (node (node (lf 125905424130211) (lf 9298239962830412316700) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 806241099718197260) (lf 17114341567) (lf 17114341567)) (node (lf 70926084153393) (lf 107761535320076) (lf 70926084153393) (lf 70926084153393)) (lf 3391845))) (node (node (node (lf 9740061028098481635332) (lf 95668786282536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 8412580083304722071596) (lf 33538393350157) (lf 33538393350157)) (node (lf 712787) (lf 990888681219186736) (lf 712787) (lf 712787)) (node (lf 139654890217658) (lf 8117288053041151606810) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10671546503) (lf 14362935382) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 8412670162993851039802) (lf 417827) (lf 417827)) (node (lf 64328745918501) (lf 8559919828922833928200) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304358772929) (lf 8707908125872637149216) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 34636831121423) (lf 6862963500321660567580) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004372998078618) (lf 9372081014206750490710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904835670185) (lf 8707908112678497615880) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211569) (lf 129755526299716) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 7822194198753371848744) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 90163376324622) (lf 106115691421873) (lf 106115691421873)) (node (lf 1007733) (lf 9445777877827245113356) (lf 1007733) (lf 1007733)) (lf 3244399))) (node (node (node (lf 7379454317793297612932) (lf 116559775957036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 9298167914032467279916) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241869907) (lf 1044938479656304700) (lf 6241869907) (lf 6241869907)) (node (lf 139105067049149) (lf 8707709964190497603610) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278472) (lf 125359358771296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516135) (lf 9150593972437638709312) (lf 516135) (lf 516135)) (node (lf 134706081079493) (lf 7231817306008113594376) (lf 134706081079493) (lf 134706081079493)) (node (lf 3318163) (lf 882795694300626980) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225564) (lf 7822257242551085383708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 9298240003512342544486) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68726792429613) (lf 84671790792716) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 1153042459476738140) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663433) (lf 7084387486198430908456) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545760) (lf 127550328561678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859763) (lf 990879885126008846) (lf 1859763) (lf 1859763)) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 128105521225897) (lf 9371900844932887904296) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012041) (lf 1112492472791433248) (lf 15638012041) (lf 15638012041)) (node (lf 16443547861) (lf 990895278289027086) (lf 16443547861) (lf 16443547861))) (node (node (lf 1728659) (lf 139649654702126) (lf 1728659) (lf 1728659)) (node (lf 1450033) (lf 9298023799943902789678) (lf 1450033) (lf 1450033)) (node (lf 139103053717661) (lf 1062970470351863900) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204511772862) (lf 7231862355198526914592) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 51131384569883) (lf 139654889193596) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 1135030264822464608) (lf 8120639541) (lf 8120639541)) (node (lf 66527500755045) (lf 8707601867903835865096) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326223) (lf 120958090969136) (lf 3326223) (lf 3326223))) (node (node (lf 1017911383462019235) (lf 8855446047466539712540) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592315) (lf 1112516660436992008) (lf 4362592315) (lf 4362592315)) (node (lf 13503584177088541573166) (lf 738667312084975628) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3293515))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 8412499018511429255212) (lf 4094042157) (lf 4094042157)) (node (lf 5704933445) (lf 1044925281490239524) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284664) (lf 15570108430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087250788484) (lf 136351925076026) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132503030833321) (lf 7084387492795500675124) (lf 132503030833321) (lf 132503030833321)) (node (lf 6913040483) (lf 135805524623468) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525313) (lf 846764698258341920) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12684894365) (lf 6420223628153316507676) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 9298185950421209350228) (lf 16711622809) (lf 16711622809)) (node (lf 132506789404841) (lf 8560172030501967134728) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 127555966140476) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 9372080982320913285148) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1112496869495832588) (lf 12819226783) (lf 12819226783)) (node (lf 13577380161132323209264) (lf 9445615748240659480588) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3424615))) (node (node (node (lf 1188972293469052934) (lf 13423149096) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477723173) (lf 954873083708735532) (lf 59927477723173) (lf 59927477723173)) (node (lf 16510541974) (lf 16577331248) (lf 16510541974) (lf 16510541974)) (node (lf 70926889492573) (lf 7231862351899992031258) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253401) (lf 16107765872) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 9298113878533520130106) (lf 1466531) (lf 1466531)) (node (lf 130307766132963) (lf 720650709317566472) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224555201) (lf 8117360116132747804708) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 855771900802187414) (lf 8412490002516081475612) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311931) (lf 9150666047623862812768) (lf 68723839311931) (lf 68723839311931)) (node (lf 9150634525732254580904) (lf 1152996279988371464) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 1044942873072304196) (lf 3424565) (lf 3424565))) (node (node (lf 11342766243) (lf 7084333443002902364200) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 103358119960590) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056437) (lf 792718200033984526) (lf 2056437) (lf 2056437)) (lf 3375473))) (node (node (node (lf 147336437276676) (lf 126455380754476) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877965025420) (lf 9298239971626505338924) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12765696388745191374874) (lf 103366106398780) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664527037) (lf 8560172040397571784730) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515687) (lf 9150666030031676768320) (lf 1515687) (lf 1515687)) (node (lf 9003074085041039229092) (lf 8707556831907562078216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 8707854084876131860516) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893785) (lf 9150422815860589019164) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 9372081028500401651824) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788191944845590572) (lf 9445426597056309575692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 15838593132) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 8265006128515753967656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 135805524606990) (lf 1613893) (lf 1613893)) (node (lf 8389599349) (lf 87968312459278) (lf 8389599349) (lf 8389599349)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df43d44eb78ac6158426185189b5b00bc10d81d49ae339546c28d71023236b272ace55022a048c7384e559d6e047472a50db8402017a86cc70121af1ffc38550d5807a103a864c01f21911f66868807e8f5b1eb43ec8786a16342c46e0811f1aed42c608d81271d0928e6334857c946f28dc51186ad14711d268588748a1a700b403850d18e161ffc3808e5781ca01626bace570242045c0928d749caf395c093811f1ad9395e6c4811b1cad232646a88c90d5a2342258c4b109250d4e16e8352a19f426c0b950cd87920ac23dfc7f70f7d1d6e3ba875aa1970bb40e550c984023eca3f3c7e70bb5430e8618106a18f005c0e750c5802e072a861c00b04714306265857a8e0b1f6438250bf804e13447e950bd895e124285dc2012173039402f406181ca05d202fc0610002017a85bc44120913fe60678ff8a16b1c3c84d8178a16700ec20950b18ffa1e02857c7830e6d0d4616e83508e4b1c943fe8734a15b00ac03a4177879205da855c2430af942a60a084a2a14f00bc07a821900f54296308868aa147194c1a849f593fa0d6c4fa506da0da1d22850cfd70f8d427e0778072a13b106c83c47718fb21dc2389c7750e25426e3ec873aa1331d5c15850978e921ff43aa50958ffe1ea222ec63308b9424e0928492a1230274086508f803e0202846c3070bee144a3e2c7c50809422e0a2818ca113007c02d47298fb21ca2843c03100ed3f6e0fd8fdaa10b41f404042c584ca0b12841c66904c6049c2be8f8f010542063b187ae87df0f841f78316a0ff0b8416f801aa0fb3e3c2be507b83f206b27ecc01f04023f623acc7b30eb141e601d844f081941de0ed81be8f9f3e3c2bd47638f661f3a22dc33b01ed035606a845a8d3718bc1de8762869f18bc34d42f385ba0e0c179834f007206e483ac09d003541ce32386270d4a165c348506385ba418a838c09120df016438ac71520db1ff437f506b86020bf40b450698082419e040870b0ffe1c0402c47a18f421092832c4b70949418e1dd834ea0c30edc1fa463f8c5a18fa7f2c62d1fc91c0e3f787028c8718b419c85530c8540de3168642901b40dc406505f8e2e1f263ff87c89f5f18b47d7505da0560b9a82dc33f1f5d41661db86d507f50d1e16a80fd068d415e16a8346a0ab0c0417e815ea0a71ddc828c80f10190cf6316833d0c79413e0c083f8a087410c04047838ffe1e0a826c78d0f8d412e7c98708a093009c822807e9fcb155c7f250478102411620190438e261dd43c550418622057a81fc7910fde1c623b5cf9901291d7e3fb875e8ebb203c3b5451583ca145237cc6f90eba0b9a81ec4df0bf540ee0b282e6a0630ed41fd4feb8c3240c27d2c20305f23e943a1473389e607420acc15905f23fac39942e785a60b9a81cc62f0ca21a5a81bc80f0fe140ce81982068e8b1f943a247f58fee1fd281ac6190d0d40ce3a287e50ff140c62c1868482cb40a43f9416182c20c340b2477d8ffe1cda37dc6fb0ef940be7438dc3022a3b2a816c62d0c2e0ccc31e502b8ef240a6402875c8ec7195434d46fd8dfa1d8c17c47bb901e1eea3f1c7e50fc5409e2f98316a04b18bc1e0869ca0471944341826d0d0d40863298682a03f0b6c179501d848e09246d4501b9dc6093c6c950198f76203c3a14699849e159c2be42998ca21a6214bc29706160a62346c2dd06a2179c18b46898d1a177c344501785ba194c1aa50158c5a184c49850138c321a2c808c5ef09fd403e16e834ea01718b4805500d8c361a2a499c2f91f4a1dda283c62d1265140631881e9098e144a1fec5010bc2141a1fcc3fd05fa0fe24ffca0513fe1ab4500500b867a18543204b6195f22d843628b62a0130bf4185822aa00f2bfc5bd86a916f940166b48e35024e3882801c141089e128a800c61f09f93ffe19d822c827b04f47fd4ffd815a3fee01980889ff30cdc0bd80f69fef0fb41ef83168f8b1e2429986f78dee1f127fac2751fe700d40454fd59fa23f547f8c7cb0f0b1fbc3c24fef8066052404447a38672190a23ac4750f061ffc3d14fed806e103a7f5c7f70ecd3fa63168fe49fcf00dc0454fe5867a190a49bc5df0be2115249ac267011508be0f28516845308a417f822e92630cf4320492f925e24c449a8461126d3f8e19f864292670cfc320492f925a24cc231892e925b119c236892c9fc307b47efc4c30a253f76309863a9fb700941298fd981020abc38587ff0ead3f5e3fe87489fab134401184049fa7020437ac70d0dea1e142024fd189a215ea7e7c70f1f9b1f643d64fcb89b210127e4c4d9005210127e3c02103fe016a3a8c6f70ea13f1607780b89f8700a420281b11f831e243a0c7b30e811d2e3ff874a9f7f01347dec28f01253eee0498f919f221d2a7dcc1df044d3ede334857e9f6b00a40fc8fb3808e016a7d8c56d051208d27d7c6110c7d3eb600b80131f57088403a478d8ffa1e327d4c5a90af53e9e2b3857a9f4b203c3b14fa3842a01d27d0c7490ffa1c227cfc04d01253e7610d80749f37142c5324f998e123e5e3fe87149f2b03b418b4f938ffa1c927c8c7ff0e2d3e3e3e787b30e211cfe3f7873e9f1b18c40f28316946707b428c4a2d94662dd42958a2c946714742908a329f1714745964f8981a2116a5aac21f041e0c5a315c6290c562d527c3c31b06b60f420dfc4bf0a1d06ce0d981bf0035) (q (ReplayFast.packedGroup 6 0x4d48fcc09d021d47de0ea911d8e02435c88e51f58376006a80cc56d04691f9e0ed90190fcd47ce13481ce8e4b11ec0a981030e4a05d2868c04121a1456e23d815322b6040a8f8c0f321f147be00b81d0a3db3e4404a51eb82a202428f4c0eb062d479e2e2858aa3cb01340a981151f3302447cc807ea3c715942ca857aa3c30eec3bf51df866203da8eec0e52241476e37a807ea3b309d401a8086a3af094c04051d58cf23eba8d8c6172361474e086810f23a312940ae877ea39f13b483951c5a38a3e7a8e6c50b16290cd619a8226a397027405c81b5836a006a311c0b90c4602ea8e4c4b90949471e013825309aa3f4a8e2c71721ae02028e1c02723570a1c8d58f9ea38302e405d91bf8c46407a8dec0ef223d46ee2e486790b1946e612391398ada064c89c51b7899610128dac78f0ada1d9a8d9d1410e2a015a8d8c3330c7d46be00c81ce818713e486a40bd8186004405e51ad84a607e484790d9211146ae38b90d72353090404051a7848e02028d2c01f03fe45c48889088a347091c847519ba1ae466a8d0d0d90101136e3de87b309b5467e01c81cf003202ea8cec3b90efd43268cc90c8a33709048474fb584a63ed48ccd0d9211d465e1239195a11e1c248c9cf9720ed464627c911aa31f002420b518d843a01c28c5c6790b111fbe38887090ea23e5c3f75189804a064c0428fa11f61461e3f691858e2e435c041518384de3f9a8c0c709010945fe01e84f9082540f637686eb0cab194434f43bd877a195434f44eb89d640f23dcc5ad1fb11e6626d87b90f3145f67d08234a2f717142815179a2521e9a7cac47b020d03d607a8f94a2ef1e2c8bac71300fd45be26a916ea2e71e343c0517189aa10128b7c40522db142c3c0878d082d45ae2e284ef0b1514c629a81a70a6145a63c790d700fd459e3c686fea2cb008c3c29134a2c700240474267806a099c04351618f0a100a8afc0d301ae006a8aecf970121456e394871b01214566251843b0805455e04b8f910469455632f85b50b01454e00a8072a2a3064c11a514f881a453630f84fe925b0a1c7dd892ca2971c8c3e35149a28a08d28a3d0f900e145163a987a0a28700dc044514180823ef289fc3f1031544f6295805aa27704ac8485139852208d289bc027226b1104201513388f6041240bc44b0bf51dbe3b78816a26315f4897c42309253e1e0958f86a25b13a427d85fa8a7314e426184fea25703b410e512988f61c8a893c50b082d449620b859d22471f6c3c9511f805e447a890c04100b1447e10a8070a2070f74881511d803e01fa869c0ef21a5446e01d844f082544660138402a22f0104048511584b6423a851c0e901e20c5a83bc0411f4b0a440494f8b8082024a7c3c09d017524b62b38287046d206632a83bd06a1203e0038090900b006405c48038aca0a3c2cf421d841a087418b47ff809a10523fec0410e121fde7cb80928fdf024c00482348fdb0a1c7cf47eb850e024a3f4c01f1f491f9e31490768fcb08f480e47d388e624b20dfc629037d143e314850e8c73189431c46938c4e1a4a348c6270d211ed628f8f8a85cb0b4c17242e985a60ba23cdc39f1f0d1dfe16e90a28edf1dfc3b747478efe1d1a398c77f0e611dd63fb879a85f31fdc17c47538eea1d4a396c7750e591c7e3ba871e8ecf1ffc3b3400d8ffe003239ec7ff0e7911fe3da847e8f731f943dc47c3900a1f9a378c8050de11ede40288028f6720143db476d900a1db204cc80f01311e963d988188ee71ecc3b946f38fde1bca3cfc7ef0f851e463f787908e471ff439146ef8ffa1bba3cec7fd0fa5176e3f685da8f371fa42ed47998fd6176a23fc7a508fd10963ce84248f2f1e6c21247678f3210923b2c79f08491c8e3cb842485f31d9c17c47218eca0be204cc72101311bc63918098801b1bc400646f38de60032377c6ef001941ce018840ea0b718b482d46438dc2190a28ac3af20e510de318851481ab10dc06a42998c5e0a627efc6311fbd3f8e3168fe29fbb18b47ee47a38c5a1e8a498c62d12613f863188fe0845f18c411746978c5e1a5a1abc2dd06ad0d5616e83548d3f18bc34f46418c5a190231ec62d0c7918ee316863a8d3b18bc34e4a338c6228ca28cc6310a31144631885108a2718c428945178c62145a0cfc2df033d3e263198f8888b318cc22c445f8c66117a846c5ed211940562a790148c57189431551138876128a29bc6370a6d44463c18700889b00f4226910f89f6104a886c63712291f6e3d987daa217138427885faa2130fc4883510582264412883c141220b03bc0c6470b8ffe1c2a87bc0ef21ed440e1f590f8a20300e40e750ff809a1c0438b878f00b2016c0488093082a03241d681d91f4943ee013826109b23f4a385c70b21f543f6380871700b2024406f8151030d43e602790f8a1f7093c04050f18ffe1c2c87850f980a20c5a87bd0ef017543d62b2859e9f4b422402c83271f4943ce2858530a1e3093c04250ef802a01c280cd019040543b67f8857aa1d700ac04450e988ca0162383c7750e0d01ee110807980f2003c03d50e78c321a12872c0e5095e05e20eac0471cad07360ea80130399438e0058106a1c3009c7e950dfa10215fa852c223062d1cae3a8872a8ed30be43bf87688e771ba485286ea8e4f1ffc39347058e0a1cea86ec019017d1ea619a83f28efb) (ReplayFast.packedGroup 6 0xac2998c12301054cbe0c98fb0a65b00948eb42b383f2094c159404580860112995c04300ad4ca60c98238a64f04c40435323a2820a3c99153258fd64c8e92582aea63300d498c414d829a3fea990c1471ff54c7e0988ffaa63b00d4138808aa6370f2409290e4a63309c404346638796198a93cc56d24f14c5e28f88688df31c8430786f8a61f4c3c0495315809a449a0aac56d22510126024815501214c4e0778078a6231e5438f921aa18f003c863530f8e3a1f6c2cf530d809a449c3ca871f01251f762ce87530fb914462618510a6170a4451d53098066022a983c47b02a60412982c02b01154c0e37f8fa59f2e3e927d9c0471f66459c89346638cc60dea980c13f0319422e1f2908aa5ff05740c252fd8ea208e297dc343023e041a09cc13921d54be6050815b02194bde0928176a5eb0bbc0e552f3827e0fa41cd52f1841606640e5528d842a0b3a174c31f05d148f6334856520f90e3e1c786889f971a0425b814509493f0e2b3923c8ad715942b587988ecb159c1268343084a1d943948751020e002c94642e380523f2c3c487510ec613640c982490ace3f0c946857f05c60d0432c8398811b09dc046410388f6046408152ef8046100a0cbc197037d469602091a4a5db011c20b52eb84b602028fbc15322c5444e08991128f5b007c09191f6891f100c3d6848ea2eb124c8ba87b0a5574aac04252e98f561e1420052e782464b969558082a5c700dc2094045808a1bf286ec03921ba074a970c21503994b7e01191dca5bb080c3b082e8a5b70d4408752d9834e3a9a96bc115250d0cde19b83f6a5ab0c3417e80f6906b20fc41984631069419e020801f20cd4b4e41f846d106d4b4601c80bf259f00640e851efa3de01c291ac02d246a01c2966c45d0fa5261e2318986a59707cc02f52c984ba0212963c4990c361a0a959c3c30d3945768ae8e051c161344706515da2ba135426c8e46a2bb38bc2698e2c8657189419580c705f1298e05880a5003529768968a11807a104a506d2b31422148c5064a4b8082457402d4a4994ce298c2948a68948f093c1258f46948b291452e8a4906b62942522ca4514960d945234a4586be0dbc52252c5819e05a2961c027010141be020906f01254b06431852f12094afe5ec804117194af633e84a8a3b713442024edb804e476a6cdc52711c12c6613182611db52c4e5898f1504ba3b8a589c25704a63bb2495c87b10f2119c44149259b3613646e949238c8e49d433687b7102111ce2398923124a119c495492388d611a458e44739626248c2398b18a5770bec32052b9809a025a90ec60524394ade3fa87e0935f149c4d752b58eba2002959c52f0a4a2ca2823c027208d4ac6020805aa55f00e405c4b53813602e259ec05320fd2ce62a08640966f13442698c34925f3e5c7cf47d3925e1f4c59b846908ca2cf259bcb3908de2d4a3e9c4710fa611ac59b4a0b94164abc591852d16594abe295852f1649282e5078a110a52282a956c25b0b5215f2407c80f02054aae7e78490a553013420b52a7a522423a8b1c243050e0ac43ab87550e963e5c8b19224811f0ac43ab875521ae3e5c0408001011d4a9608e8836a547035c0678072a543009c92f529f9f9a125a94ec02b242941f683e8084a5370f9416552998f5a125294bc0f107d6063294ac4030f5a1242949c0ef005a0f741f283eb238243e404d918ca523007c0208f8b0122422402c83ad018e0a840ec87e8a51f03cc175c2eb01714a362b38238a517011c20a5289823a4a1e013807ea50b072c0e7854720594a0e34e869705fa177c31f52818aae24c293fc01b20fe079c18b527d875e1a4293dc00f002e074a93cc289046d1ba637586e90c2224c2928c02509a6494293bc64d20ad49d63238690a4e749cc5088a0d0a3e282a939d2730a5a149c59052739652148459247e78e1a435c3c28fcb0fce1012938c02504c20202299c53324df1bdc3c9526d87861a7a935c6590b1949a639187c70af924d601a8934a4cf0f0c1a74197832e077411a47e7808e1c043c7805900b6105c19387e68ec31d143b05219a4324242932c0330292021a40bc453102d498e0989090a4c3007c92fc12300fd45768ae86fea4bb10947e6848ea4b718b42ad52598de61c328e4c6792391111e22385faa4af0fc4167525582a60242916d1270aca48b2929c193035d49462bd924f9f1e0202926c47b0ecd492e7cb8754a4930a1c7cb8fd71f7a002491252478e963ec2922c01500ed490e0119134925b090c49652418e2e1e0c20152298c4248a291fc00900b548f62d98fd4a4571c8c9154fc19f8206ba91dc0232473110485e87ad080548de0f982c8a46b005405f514b8ace090c8a5857aa46700a426c8406a46311ec85e522f809a0242916c7910f2d48ae3d390bca453071c80f51cf883a473a913c28f012948962b382430469488e2b38234a443043c8f0810ca43f086c0e8521d863e18e290dc2911f3d445e0a89116a4330eec08752178f6e19aa90ac26f0115484e12a8fa8926724cc1e852118522455a907c7c91f51483638f87b0a4170a447c8d1391f223e7a230c4610829482627a81d0a17b110485e520789b23ea2902c43b22c1480e016844f223602ec060862101e6407a900c15121213ea62b28fa8a14b084485251ff8c3213fa37ac6f5010947f609190b6a3f7))) (q (q (ReplayFast.packedGroup 6 0xdf617082dd021d0de606980cf255d0dde750811d1ca50b6601c81cd03a607cc00c92af0182037c21d805f22224bba16bc1070476009c04087110ea24f8465242d38882411a083c10727aa0b645f384b717062f6c16b8bdf04ae009c04087110e1a1dcc3c282d30b1e132c203843b09410b4e16a82d30cb219e41bc83cb18050b665c193d517b60b5c5ef825705aa0b4c0138127010a1c443b9866306fa300c32c93b885af041c9ea82d71f962f9a16bd3d5020e2e0c5ed82d905ae0b4c0138f9517a604ac120809d01021c24377803f008e2e24077802d251e427c4388071083e006c1778fb8820f4f545ea8b8317b60ddc5ef8955020e2f9a4aad3d517062f6c5ea837717be0b4c7ca812317a604cc1208fa112aa0bbc5eb91d70ee3132c2c74377804e0dda083cb8327aa2f6c16c82d5004e1a048258bd3022a01fc3848f93020e108c3b8504ba0964eb2900c13324014fbe04e813327dd4fc604e93ef80720bbc0604fa185aa0b4c4aa838512ad1dc616a82d7004e09047d091a886ef095c1bb877101012e0e2e593d517062e2416c82d7004e162c26584050f02011c37753d383da3ebc2ad53bd8c42407a9ddc5df0bde140a9b8c8a70b2622ba970c39302120e6a92dc63124b52fde37786fe9707172c9ea92e117062f5c10a93d317ee0b24652850b0b1616347f08679121a16ac6014b83a7aa2e0c9b88bdf05b20b4416b802704ba4eec0408113023604843848bd317aa1bbc01f93bca6e3172c99f92e1a7de4b849ea8bdf024e42da970d3ef0b964f547ca8bd3013a2e0c16892e109963b6c0918bd527ae04b49b8821ca5c34f549f892e10b214fc6016822127ae2f540919259007e3eaa9f7d3d517cd4eee013807f0e221dcc16a82d304ba4eec1be84cb0cb21642970cf9517a62fdc9f78133013a13540878bd7070a4b829f7cf9505a22e0c5e98133013a043c9478edb0692048c87c93bd17a93f060148fc0a47b098c91e515b8232456a8e5c03923951c9608c8724a6df40e49b751ed852247b2999c23f266549461309250a2df00a48b75189848246229f6c0231cad200e2d48802a7a709a49e94fab883e3eaa83dc02120f5059618f8164a5f711ec97d530782324c1a9b0c6b726c13f0e1218fc29633096c58c528f805a4a3a8b8c02922e145ae134916a81330b6404c46f185b21bc29f5c41f1f5946761da919ca6d714749b552f1805e4bc2871c3a521c50ba630282e89673185459c5277875649da876d0ed08094d761c6935ca7d31b6482d53e7806e103206ac63301a94f962e5858ca7ab009c6528291009a4f529f1c2ef03994f8616a82d727bf15b411c53dd8d02163a9edc26d23cd475e01391d6a7b3247446a86bb123d4f5e1f282ce9f433e8411c53d585b20b5c379871901254bf6388856d25f94f4e11085c5005e13bc0e681cf0332066c2c886790a324f468d8855aa79f132c2c553bb804e09749dd8080a79b0ecc19b86df0b194f2e0678166a7930f3c15853c78482411a9e2c6812759475e8eb825327771c443a093baa787056c0c253c1843601e29dfc24722914a263c0913686ef095c1bb504b84824e3a7cac11d2512412c7ca52ff805a427c077812b2256440c97f4f87805a03bc7c34f9585b20b547ca525985b20b5c0139259250d4d660179358a6a3107c03d85d104424d4421753bd813a043c84883bb005a03bc97c918ca5eb00e497a53bb85ae0b4c01281b0a22744648899286a773171c2c653b7806e021a9dac13521214ece20d9072a0f70b5c169907a86ef0b54169812106ed4ec63a8871d0fd54ebe2d9857a86ef0f241bb520784aa481a9d6c13b094d04b6096834902ba042a895d3ad00e644ac03a53ad80a2013c07a821d00f1427e016909ea757054414280969f4700bc7d153a98c7e4e9e2f086130a32157219fc33f0c7d4e9628587c4a747054c0b08848a743142c1488aa68e7f1cfc3a6539f850a3e2a9cec7810f163e5c3839290a7371e0c8ac5399808243f29cbc441049e411a9cac0a300354e4e5aa82cea7234594386538f8876411a9c6c23b0b154e2e12d90bea713185431d538780ae00240d7538388324e0a91bc285246d4e161408874a70713d486a53818a1623729bfc4f90b9609a42c5537d883213b42074fc19f8210129bdc783226946de8db858aa6f3106483c522d809a48b29bbc43508b14dd62b285a50af54d7e14b888ea33b05ec19b4387870e46720b2d35f02ca48729b9c09d02154dc60ad913aa6df1a7434d83b7072d4db6324866c85cf183c1734d719aea35c29b5c1dd0b2a06fa9b4c3290c714d2e1d5934aa6cf3e84911536585de074a9b1c5cb0b151d7e336875f100d4a0630a9280a6c317fc2978638a6bf1814172535d865a4d6e30e901e86731b6c19c8faea6b308540e753578c2218ea9aad05124e94d4e2cb86b30c9a49f23afc75f05cd4d460c182cea1c71aa4349c6470d2508ce7eb8f93046e08cc21190e2a3db47b489c534f86220a7288ec01f0082447402d534d89963b6a9a5c64d0d250cce30b83330c814d261998617203d1dc63b8870ea68f0a1416653458cf209fa9a1c5ef09f94d062e4867b0b194cfe340858ca30f09048c3506186721b4c830533d8c2a141a99dcf5d26733efc81fc04d207e449a99bc8e1266b3f8c7f48078a66711ec1a192fb0e5649e204ac0952496) (ReplayFast.packedGroup 6 0x107c989543da87a4bd23f3c0270fcd4b4612792d100ba009c7228e0909b249a472152d1849e1744968944f096e10bc20f8ceaa89f174410b910525a24ff49e8d3d119c94ff620f807b81de01ea9e8c027247a33a234cc5a728610dee34c83430d920dea968c5d1042e441471085d1042e441402e8571004e4b443c58713010a044c08d81271c6a12dc8548451094a1a1432991fb1bcd4b460138403248610ec71a90a9896e42a2934c5a727f94606149908ea27f438482384cb08764f44968510587ca46027e9c4cb1fa50176a27805d049e518c25d85d307e2009c882806f059a0a148e251098c5a18bc375510587e2009c0c6913f0226054404287091c773e5c917405d849e513c25d805d07e215c401383ff1c764574202878b0e2644140424e3ba89e174c02e83f1004e4a341328e3b1c4613442b390ed0b4a389a71dc05d004e49b471d91091c6e13449344e3b80ba38ec884c4bb2212513a71dce370b4a38ea9f1c26527c50a4e02087090e1a3e5c381809101260a4c02c524f804e493aa32c18d019e0622a31c5d30ce1513e02e83ff2883174c2108670a68f09947d04233a2ba093c870405d80ba173c20f867080bb08cc02e90fb1a354b1614887ef8fde0202338c4bb085d12e604087110e121d447cb92c48467093c11984b90b9e19c2962d44f012508ce1278233042e01742e783f1097610bc166841f050a12ec0138d450882100c3c0878b1f2e1c4c04292b902260e1e0a881888467085c02e85cf07e2009c25d842f059e0b3420f823b04ca0a14672823319ba49b4674812f070e517a936c027247b1104750c1271d41460613282cea227049c91e50058fd218642b14be784ca4bd23f4c5630ac2130c2824293818e0eb414987e884670d0c08d8233230101762e783f1097601745f38beb17db435c3c1911297d70104380871721123e2c0f9934697cf01742e784bb085e0fc45f3823b04c2098c16782170aae51047014be78b9e017425d8671885e517c0a083878ce2173c1f88189031a128c93686eb0aae0b3416780a5077e0e1c08792c480bb173c25d842f07e2017411d82cb059e155c32ac6eb07831bb411bc3c10ca903c6089818880bb173c25d83f1004e020402e87090e1a01047cb8703211201640f980df059a4eac0c5405d8b9e12ec28d83f1004e01742018fc9080a490c21f8445099a2fa45f68e0717ce38ec5f58569042e00e416682cf050a099470f82370e120214089811b031206346f283bf019e03c404e90a30c9f07ac93f42379fae48fc327823680bb12ec1f880270f161c4c0428113031a037c38387890ea2173c023805d03e60b34142900527fe3822802c3f10b9e0b3c03e8265200951862208d4c8963197c258545f804e1284252843b02263a82a2ec13b0949481e1779206a51704d425350e9a516011c874545b8236045475e52bd82964af27e8c5650b4a3f428edc02723b551660a084a8a8af08047d954558336006a9e4c5b5279115ae0a284a88ad315a42b55453865a0c5aa28c4cb21c13e760178f9ca89f0024911544d813e115293cc34324f1512e0059148a4d3159c876425984b211ec9345449851215b4a23c19322912f5626a823d17a9511685280f500f1124e334811f0925510e3688298a88319f4376543f87660a527c4c4051fe215fa21ac4351f1202e2a1ec019255d48fe2b287229f83008c7e484d904aa07e43c58fc10e0e48faa1dc119247711ec91d54398dca0fe2934c66924d14a7e1db869c8c9f193c1a1847f0bb51e1e94f8786a86f1e0c92154358f161c1c85c44c983361322855c56721554b2e14492caa867490c79d54318aca15f2a17c4411a6144c612c8669024a44c2a16c3c9051208fc158542b818200640e95429888235228fcc13123f1136e25f84db0a1d509e9f9878885db03cc176410380063e4c08154258ec61602a11cfd72449508626c84d11d49507e1b78164a83b13649fe541b8e96488a050c0a10035506601484d904aa43b2a0bc2db05be0742a0ac0030205504e0a38086a8230b6c16f85e50bee13f40e8540f805a03ac04d80baa81b142c8d742198432082c18b540b88a217eaa04c133021d501e067831685db0bb495750cd84b24332a02c3bb0729500e3c6912681bb03ac04d80dc8cdb1dd42be88070cd950067e487890ea24ffe2b3824922a14ff62b290ec8ecb11ec08f8764a7f7110476552cb847e4b2a8d7c56d235d432e017821921954fe608b8176a7e709543b1856727e64fd29fbc25914714fd61218fa6a7e71d443a09253054e45429f0c47b27c149a62b285a924d14f8608c8490a7ab033c050810ca1430a2412190a0a5fb1d8c2bf52ef8f921d5a965c3c9022e0d0c15882330ea9481e04e8133255d42865c490a1240d475e26c82550af546be144859ca2230ed41f950dd839247d2825c011235d411616d82df03a5406610982ed03993f3e03e8e559aea39527e5c903120a148c4834fb9804e04747dc8fcf01093ee623d811d09253e86177813f1f2b0f941cd4eef9dde046c0938e8a9ddf39e408e8f3c9d9f3afc0938ece9d4341140424e53804e046c1a192fd01093296123824b1ddd300e23d8cfa97bf0fac10f82ce97b709b45ebc6810b212f560c98fc097a709b499f4b89832640625c1c24b1a6925561238ea490e30bbc86e81cd01be4b2a331c047224d)) (q (ReplayFast.packedGroup 6 0x51f60ab82c528f2055c16285d10476085c107843328f70f94165829d061a0efc1dc8053030a0e4405780a30b16137c0cf801aa8f3174411d93d527ae10ca162c23b1bfa0b141194efd848e3bf25fbc23b07fe40045fb5477813a101420184cb087616440878385870a0302a3ac2471cc151ce1238efea8e3091c7324eeb842a3baa9f8c2471d4d4f5627793e289c72ffc5fe8113022a048c6f58e390466138c9f8510380e2440c167445ba40e4f5422d546f85de04540918de91c6e4b8690393b50d023fe4970546da2b2065a934c78b0e0e395a92cc2471a31494e09182470b8a2f4c7034eeb848e3baa8f8c2471d3942fe3c0878b1f2e1c1c3e04d15848e3452776c157048e3bb2802c2471c050b6626582d89f3b009c89f81f325610b161778039042e072c0cc813f058a0f9468ecf9d072131161238d1c9883055c5fbc2471e152f5e1238e0a8f834ac43b4d2371f151cbe1238d1e8867091c6f743c78bd6115204ccc4518822fac68f400d8082026402d87010f060034219840281f7055c11940998082016c380800d149603ec065812901321cba119c2471c1903ee0208a4b00b603ec5fb41978b8a2f5a0abc24f217e47c412790050466009c9298121010a1c44384870d0e1e1d447cb878d0f0a426c202840324d201349178f9f25521ffc024925902ae0774314856724361184232819702f21f041e38768a4d3401471f5253804e388c8f280811cea1c243868f970f0a48bc0a89137276a3ce28f8c05d200a3b428cfc02d00ea47c403c50eda8ca0b2416783b31fee0cda802c24f24a6401401782210ba2107c2178fab28d601e40288eb727d249a223ed1b10c7e184c0e8404b8092054c23e817301221f0c1e3804b0e4143862028403099610ec8cf4cb5805a3eaa119c23324a608548764233a00a093c11990e10ace519c65a42338ae20ffc1199005a4a6093c2b883ff0ba2107c110842f00f24014934546b8c6218b42b05269a1c249a446f546982664242a33c0272589519616d82df039551860759146a8a74ed40a8922ea00b4fa4802545186f203daa1ec4050806132c21d938ea1db093c876542f8882351a9e8cf9f0b2a4aa29c7c03904ca0bbc0a5942aa4a7093c929523da7a2411ca17802701021c247cb8f9f052248f2929d253004e33ac25c82911aa54b461a091fb19b94a467d7863f0c2a129a945c3e3059947869da91fb23c24a2a934c57311c5494e1279181004e020482387090f1a01746fc924fa0d2481623287fea303009c040870d0e06011c9f6516185b6514a8acc4cb080a1e2c38393eca27f009c9f182ef25ea132c00c8405255e1e2c06f8707224143ee0728c4aa1ef0994438500180720bbc9f192f50032066c80080c089c74f8c8fd844908a2138c877c34d0bf543b6a2893e282cb1a8c0b24fb981be481a7c4c68f11921abc35a88fc893f127c345473f89b24ffc39f92529f0b40f437489310bbe1a7a787c56509a2169487647498e922e2274ac3f10ba60b2a078c0f10109356632c945e997713647c442c587ca0b1257dcb5b16de1b1c57d4cb9a49e15ea65ac4d909a23c323e7d08f0aca1f3a5cfc65f0d311f3e26c87ce884b10945cecfcd09291cce2f886828b630a4c03f457d973e2e7418b437b87ca12dc0c4839728ba0eec25b946502d2062202ec57d0e66017412785b1217e0dea627c215218e46f21bdd0ef03420a7c013837b1e8a3e1465d8cb7196a32e48c08d59237a440c9368c4e86f70dec32c86610cbe3ce43b9c14120c90dee0138f0f0226050409580850e221d8c3b986991e923dc474a837b1f713c3e7bd8039004e1a6478787cb042a481487b4f0f804e159434c85a70fa241f4389908f1e1e12dc8ac45b1849e017401390fb227e134420287890f161d8c3898085022616c47a281270ace38f47c48fa78cb241922d8c5b11f4d44fe3998e3ea1f7093c2be90ef804e0f94132813f05de3e541c88659068200e42b38f890996074c00c818f018208e421d91610e994316881911ea0e300e40778215218a447a7cec3b9053915e62b285a70af13c462b285a50af1312e02090708afb0174399824f0afa312c8704c4f9ab2313c7b94f0f9a6a049c6a34c4f896e441a625c02709b213447878eeb0102198438887630d323c322bec24f21c204fc127802709b213447879047010210ec38887631e1a169c2b2857d1896197c77e4c4b896e128a1f5c0ef005a06341f582bd21de4702619c2ef287930be00c801301812fae380871725211cce12787328fcf0b6c16e83908e674b4428d805d053e009c39987e727fa43ec6908c4f1896460478847e78ba20a7c9fe8f9d0fce0f9487d8027185e169c2b28beb1a323a8432f84031fe215f25f5d08f21ae2faa617c2d31e011f9e28d8571004e1a243f39269271e136468a8c33185e4602750c4411a3135362f2863f0fd11cce968805d004e085c2e8910528ce3d143998f9d1a9a423c834870901be1e3489f85092551353601394611d423532a33c2170ba24414968805d053e15c43998f9d0d121f9c9c791951a654e3e2d394668fcf1f9c1698f3c8fcf146c91e87e7211d48f6013923d1a953e769c790a88e67174410b841f27d600bc7ce842f214e01e40288183059a0a741878eb723621ccc31f5159804e169c2b2857d20fa1f2c089878522b1519e3308916a89f) (ReplayFast.packedGroup 6 0x37ca3ecc13f07ca06323bfd1fb276a0eec5ed877f0b1116c60069047088238d416385c5004e0034040870d0f0a101426587110ea22f6c2d8918119ca25543ec8cf092ab063c0c98ce10072085c8f947d99ca64b449ef45b1801a411c21d90a9004e020438687030e121e348748cde858f003416381570b623de2397c0ef218a4a4a2d8c221005a174420f8fab00f2014407984e305a6055c7b444f387620b32271c42f28d612d49d48eb6890b15b4a3343e382ae3902163c00d07c600340ab8cef004e0204823870d058e1c0c0ea8dfc87c70f8c0ab8d5087c7009c834908f0e12411c3c69204858f10ec22090a91c71065e01680ef2205016e868807e801b092c02d8f3f032e172c02d800d02d608ec1638221083e0b241678079279a10ba163c19700b60034710916b1a2a009c652820d81ca0a44837419780b6003411d815718fa389463d8f470ba2065c69b82210909065e01380410fb204540918e771e7602669da815121f5016e11d800d0132172c02d8197279e3b6a0cbc23b058e172c091820d042a0bbc16482cf25e2065a163c5cb005a08847d582c9059e01440cbc3d70539026602d823b02ae0ffc04c82471e16085480093e3020f044c9a640998442174420f93eb059e51ac97a83d707c60f9c6a6919e80b7003411d8027053e016c04c85cb020e065c16390491db601fc21d84cb0e1a2f6c38184e321ee50ba271cc45004e44740d38c3f05263c32163c23b004e044c08a8123041a00e417782c70f161c1c7ce8cfd25c2351a163c40528ee132c5ed8e86841b2f4c77e41978132016c006823b004e33b40cb90491db601fc21d84cb0e1a1c0c12388711c15065e11d946f17ad026602d81571ef1016e006823b0ba2016c0f98217041a02640cb823b004e2554958911d0dfe044c08a81231f2e51d488b90908133085c04c420d80b6085c0ab872f001a016c0f9821701f6055c88e84e30b61016e2e8800d0476016c9ea84f3041a065e16390491db6132c0cb82471d410b1e0918bd324b10836006802700821f64013823b12aa1744091811500824f5411d802728ea456404e8591281219ec1a48381058e0a7417f820c92ab0104a3644f3a7aa0266929823b1db6132c0cb8247216e381a02dc00d0476055c02d809900720bbca3292f527c6006426284cb09e63b6c0898115024644fc0608cff1a922e8c22490ef23f502660ab872f02ae003402d802709c616c476d807f223a435c0d380988b63055c091947289c7010401384e31d2204543ec44e3a76a054401390fa858b0454744405b82ae009c67784e31db601fc265870d27c61c0c70681a72171003611d8157001a016c1628ebb183e306c11085d1090b107c16482cf0766467a162c02d047603bc9a88f4718f231dc2e58eeb220504b604e80ff825602e202dc00d058a016c75d821723e1016e0f9823b02ae009c07f8d351c463d1c02085cb00b604b438094371e7103fe0f9823b004e174410b8e21194a3454020812d00b61bfc7cb878d25523e7c2cc80270082447402d8a4b217e044c380815108061d9c84880ff090a39c2162c00d004e0a7c1628d071be6306460e85b102263b6c88e807f034e0a4c75f45b1801a37cc60e8c190476009c8f881a11d7e0a448378beb01be1e0c87042c58476055c01382c51a6a388c7a385cb217e46da162c23b0ba22f7c16482cf07ba0fc416285b109de08322d8c5d102ae009c7128d37025a42fca1942c58476174416783f107ba0b241428bdf004e3bb4802820d099610143c08f971f1634ca106c59127a60a72096c027215210ec85f8402801b055c006812d058a08541068955027e16c24aac2c5042a04b44aa45b1847603bc1f281851882172ca3c82ca858b08ec2d8813f058916c6016812d0476309c6148ed70b960b2416783d707c6451c0758955062e079c97a42c581de0f949eb8079034b10b40c6412d805a08ec11093510ba2107c9f58fab059e51ac97a83d707c643e41238c12801b04b40068113027e343c6fd911d1db607cc26581a727c63a92006c12d001a0694096823b004e0b140f985b11a1e4ac437f8f9720ee3b622d8c5cb07ca0b2c0f085b105de34722d8c5cb07ca10ce16581e120120a72162c5cb04764f5c687913f12a906962e5823b1bf62fe45fd83e527ae0b2c0f08bd705de3e841c8867507720d5c8519206801b04b411d815707fe355c723800d223a3b6c0f981a720023c2a006c157004e0b140f992b10e021e0c20284032486132c21d8f6f271e3c2c0d2800c858b055c5fb412d858a04b42198113027e305410b85b0982b174411d93d527ae16c611d8107053e091c0138d03182a16c47544433825a0b142e8823b188e085c219820f042e1744a3d4d5f8b26357a623c12d058a174411d93d527ae10ce123823b020e009c6818c15271a132c9ce8404825b0b140ab812d022604fc688911d1db607cc26581a727c63a9a096c2c50ba2055c09692d903e6085c88e872e825b51f411d81570866085ca38809d27e20f9409687e72786091c62353c3841e2d5485193c2a8e3055ca38811d28e53976766811d1cb910ce21982c4a5b308ec0ab93d71a2244fc88e92d91db551f616285d102ae10cc10b820f04764fc41f284b705960624a3cc3bf053910ce2e8823b02ae4f5c688913f27e10b160ab82c528fa04fca3c82170865)))) (q (q (q (ReplayFast.packedGroup 6 0x2e26098914294d7450c0168073015a4f9a533c0252591294e2b68193277d283e3e3857a941b18dc594482188d620823eec56d0fba2e224ecc4d30e910346068845e932f064c9ef495584c60984773494584d6504a080c72b02011cfe01482490e7d23e65d78bad062d2316017946490e313549d247e78f0a101a3b8cdb1022e36323a4ca7913b2149c53d42c582460b121bbc12306ed126e24d80be8de732f465f83168de3091c621467d804e1e0c3b884048cef2c344948471165917ae3a491708b631a04a2e45998cfa51722b7c5e7204d137e09f82ef07210f8e1258d0685e325546fb81211c3d08ce224809f017504161778104841328345968b270a4e283a082c03904110126006804904660f8a005c101020a002c21182388467137c01380810e121e3482381570466009c040870902ae3b4c7cb91e505e1137e01380810e121e34823843b02ae42a4119c4410465116e22d811b024e3a2222dce77023a3cea1bdd39101090bc6a298e9085b325144cb8527133108ce98a8f74832f01348b7404b88764902024c04b046600e411d800d0a36055c0248215032e3b6c2659359218e07340cd819900e2144c05581a59056148441d4197807208ec10a946507fe044c2b7945b0426092c63e8e7723f64ed41dd83510bbe17bc27e901926b2431c0cc831701d6447a024c00d0a3608ec02482330096065c0d24213842604840938ecc84273af40918f3a834b055c1258f40832f055c0138197034a3b6c03f904909961c3421d870321ee50a20d2c2ef0072055c0138113034a3e7438087830413101420184cb087650aa0d2cd11024635220cbc2ef02ae009c1ff814b287a40043c581f304261c4c38392b100fe344408a8cff276a5144903404b846600e411d800d0a360ffc02580ef042a313c838946500f2132c1788edb09fa044c2f481970e5e0692025c00d04760124119820900960b6411d820902ae092c85b8f3a85b3055c16c8d49024e34da16cc1570496010479d9433023a1e0473b8f9723d644ea025c00d009208cc11d820902ae012c0a0823b0412055c01383ff00820b6426584050f0612dc87e42d98476146c80c84b717ae174c81b824b0b463d2c7a2856d0c6e0a4444d930f05763e22104c51b07fe04fc1f28fa105de15bc80087e70722082432982d900720ffc22d8019013e074c30c84fd0d0611542f484bb1d2a0dec05e445b8172030430d84550d0617ac25d8e9506f7428c1df818885b304fc1f282ef07221f9c0ab8027287a1e2c3838f9d174612dc0c4908b0776428a119c24702ae3c1207dce3b0f0101260ab837b1c7203ec6fe823302463b6c26582d919de08549f1804885b3055c1bd8e3901f637f4091904908763b6c26592a10e1a1c0c119823b10e2012207dc15706f638e411d80fb05b233bc627907109960bbc76d81271c490b6607d815706f638e411d804902ae003428d83ff027e0bbc80081f305b2009c2028edb0f1604743838deb1f72017a1bdc23b001a146c0ab83ff04660dec024814b0add0dee0ab845b02ae2ffc5fe8bf707fe003428d8bd70476003428d81570ba63934727837b1bfa137c0168233042a142c2598637266e10b447c88fd0a024a122b7c2152001137e0ab800d0ba60dec22dc049001a146c0ab83ff08b63b6c824843b09bd116e0a58dfd047604541198deb08b640021bdc23b0092050425b8e4f0a360dec1f287d90cee06247f18f890c6e499c48e44df89964e3c8ae44518f221d32218c5c50592479c2c684df27d228cc2b043eba4fe07ac18b42c785fe309a083c591020e12920dfc87505822312025c24b1a6d01261258e24801b009c00682c70b6211440258fd30ade0fac0ab9047004e02043868785080a1834384878d1f2e4fec02692a90ffe3e7c8f2804903ba10c424284db037e064c3de86f10de515be1f585cb0efe009c76891e51d1d0fae1f5904708823d9a1f5c5cb17b6050425b858b04d20faa2a7c0070201012e00680271fa61144006804b004e020482387090e1a1e343818c1d285d012e22885b1058e00341ff85cb17ae1dfc5ed82d7004e020438687030e121e348238c1d00951146163800d004e01f42e28451005a2f7a228c2c70b6200340138c1b08a23f4c2e280270102411c388858b0ea209a42208c1488a300340138fd3001a0b1c2d88c1b08a2171416b8bdb0efe012e0138081208e1c24386870f1f2e1e343c2909b080a183495487ff245e3e7c31484bf03ba10c41d68c4100961c8c2cc81bf0f7a15bc3e1404b886234cc6868cfb08ca012a228c02708a2311c20287810f161e34389808502263114954923d0b8a09b41f293d70aa2153ca318a6714a629a49b786c51abe29aa622c4511889311e22884cb188b4f6c91e44518b8a009c8548141087611442248bd3080641943c586730e260214620877f06fa137c5cd85fa988334cc08d8cfa987f416c19c818c9837003460d4c2785fa0a7260ec02721d1306e013908f18331c3438190470e121e348744c159a9646e468c4beb813a04ac08745b1801a0b1c2d88beb1c7d2fde0778141096e1cbc0c64beb805a009c03e85c517bf088420f8fab00f601e4217946b002a014475b80f327d2138c2c4858d097a132c13686e3080a0b343c5829d0e260ee41df8085022239525ebc4b71497108421745b18b6238fa4aac123024e) (ReplayFast.packedGroup 6 0x3efc38b87830f92283479892431a664c1411d828f053e3fd47a082970b522e7c44c85cd1e8928361378419270600dc7f68ee926fa132c9098f40808f09bc0258f37141a34cc00f8ca51e7e38847a191410e2e435c996807f1dd24e0c0234eb98f1e1e5486b87070e3e4cb49534ca59e862834699801f28ae09ba578c565255928361378a0d1e62106c83984cb15e23cfc9c191cf1dd23d04996802527e61c42578ca0d1e62388420d9073099609bc5788f4104b624be7a18fa9051e24bc3e34af19c4209bc57b8ee91e8616b41478fda941b09bc9e3804b08823cda3e0c44102463294950426f9e2628347a087c104de36ba3e0c7c115e23cc23e0ca0d1e821f0475c804b1e6e460c6d790cf00963cdc3e08eb9141a3d048c18daf0246030c7a18ee91c42009403f8f4b8e2239ce3a891b8941b39cc7988a0d1dd224d46d787c11d72012c79b8f4b219f106c3d68d329e97012c3e08e731e623cdc75c84af141a3ba49c18f3f21aa14447a185a50a162c9c58d85d3097939ce5068ee9126a055c6d74a0d84923d0c9058e208f831f0409e8dae8f8338845788f311e8601347398f3f224e142c3c7879521ae1c1c38f8a0d083610a4699801f211e08ec3e04a0d8076518c2078f4518e614445064e739e862bc4798803b00963cdc20c938326fa518c03d8ee91e823d14699802118eb09842d385651e9531ce7ee938921652bc6710804b1e6e3d0c026913722da00321d6c6370a162ca2048c71521b5012e710804b1d7204f46d78141096e0eb421d844f1e62009c5788d3301de061c0a8804d01212bc60258eb9027a36bc1d6844f1e62009c21d8141096e0104201878321f90eb602590a91d71012e7f7804b1b5d03262e58048809738840258e7301923cc409cc02723c90326710804b1ce6054c83c841b1a66007c87d4099a19e1c6a025ce21075a3cc406480991a6604e46d78027276a027409a921902a2059c917804b281d02661d68f3101923ae40118098882f007c1279068882b093c96243ad9c423d0c9bc8f3f064f4c4498a41598b0647fa097c6371e89032609784b7276a47448fd40479e6234cc091811d24863cc4023802318e631d43c0878b1f2e1e343838415082e016484480c903b60c9c7108f9f245e0eb40ac4a81883e17343384a7f8022454a530ca8114fe2bc252fca5f14d2118c5305181910222142b9887c830b03bc09f8184a2ef18dc5965171824e299a8acc025010144fe12b926ca25f11049e3511fa62a448c87bc5a50a1615942ce4b198022005403a4b1396322c4a009c017002601d2803c25304b63bfa580c3b3077e062a53fca7f1602401a582ca8127b12c0653f8b0095032c148038a7f15012c1635586b30d4a2c12580c6bf170129fe36286af14fd2a0635586a3160129fe35d8b7e94b3296453f86a915011f9e01387e6924b43dc49247e78fce0212881c02722ee101a87bc4d109aa3672046c1470119309e6138718a1df2fb438b50e98062027409a844f24060e161c293aca1c3132c97144b984b60a1c25c50c59f2e3ef221cc5fb089610e2149c7091f2e450414950c38e5a1e8285fc5650b524fda851c5a9219902469208090a12f490c011804124d104de09b9318a0e3054c917505b81061c4438787631f9a40de897857e870b052c04e838523f5409e11e9448a00b14bc90e47618d76507a172c2e50ec2081229ec53d0c7640dc2f082ff0a25302604e82ed078e302401790f9200a03ac18b81990035401604e8937240e4b6a1e3c5dd078d30262fc85e508a92be608e8c0895ef13e49d9499f937226d4356899e8d932be43648af70d662d8a364c6b10d922c1a57cc6c50d861aac57c4fd380724d927e2c6a311a53ee67c489009f43506c38b4f9d849e12127a5c65f21093d1e08e807e9e7701040a9915b0006312a3a9c6150c7d1cb63968753218503fe01682db05c203bc07f4f0d8bca17e416d82e108aa0302785c0051f613bf60168fc49ddb04fc16e82db07ca09b41c8456b8d0215aa5eac1fb17a93bae16f82db007207420a1c14301193b661208484987b09046304777987a46e46584045808a1dda768c5230a5e219275fd097055d3af6120824718553a9646e859311c93a861208bca9ca70a247294e778d3e1b9a72ac06900c6006a3bac43d0ee9394e1438c009c9f00f41398cfe9b5b09cc2778dac9c7701348ab4e2583f208f442a4e0b85ba0b6c6afc8a311620d944694d4da496433269bc4d911b5347601b907e8de309843784d1584961212686c269118933fe16f82db09f2074a678c2df05b64822677d1a50019231610a88c499bf0b7c170803b003530c6123824b186132fe1ad905d0f350df609d837c869b02741a69408975f04945d74ca58e1e3f34257849698fb1c8c9444c7b9e1e3f4400094030f8d313e1178511188f14040e74c45822a39ea620c14b0d02113c2534805900a4bd24a2c0331289309e38193ec983b0fb41664c1b849a488a3f3c7e70e19305632c849697ef09145fb426f84de4c225efc02117bd2ffe04e9408836306c41b2899697ef0d0c4cb44b188f604642584bdf83fe3eca5d6c02117592f6e32f85788a67142c2d281ff09a614cc9764bd7a24e41342bd42038652080a5d7c669092d2eb60ea826123411f5e2b2859d0faa1f5c3a58791231e488a5d1d46504d2504229ac6f70a69)) (q (ReplayFast.packedGroup 6 0x251479f803301160ad406283251fde485434485d30d424c7c80b829f02de0b543678651085e1a2c2a285fd0c721fec37d831f0f3622240ee88a6863f222c0ee88ba85ab0c9416a831915820d6c461859711150c664448597115d0b562df87e10fbe1fd48288639243a175c444927d115d05be49a89451e7e03141e28fef0066485434485d30c6a0c94350829f202605bc37582d50b7e1f843fa8639243a180445242d5845e109c752416f8c6a0f1434486cf0ca210bc806868b0bc640f4186900908ba01bc3e940c59fde251401992150d12174c350931f202e022c49a829f018a0ad415e8f3f111a233c45888a302de234418f82d5243a07743fc88cd0fc616fc2cb88d50d9e10bc2a2822e85ab146c2949013119505be1d388cf0d121a8436686d911aa10bc32685970aae083c809822f1196147446640c59fde251401992150d12174c98f9017011624d40b780c506320ca418e935b11561b6c451416f8d121a8414f885d10ce216c36882b70db621b442b8869075619342cb820f0a3614a48098862818b3fbc4a28033242a1a242e986a1263e405c044829f018a233c45882cd02de234416a87f120a20f5436783c087ab1a849a588d48657035400d80db08bd0b5629790050c72228c30180b7118d05be46786890d421b3436c88d50e7617bc51988cd269614942c9816e818b3fbc4a28033242a1a242e986a1263e405c0458935027a1b4415b86df26ba1b6c1f68161018a2454427891d1136165c7218e9302a63b52062c0c511162264444889f2696203480240c5853e031446188bd1142165c2978fdb200903160ec931f027a058414f82d5074e031447d884d12324d2c409832b08da208c7fe88ec818b0e9c16a81d90a5e031432683cd8b2e083e348816f8b7e031e3f18814818b14bc3128853115e40143f887f90dfa1d1406280c7040e209c02a80f6819b00cc0458fef027a0f3448d84f30ba2245c0b785d9019905be192832911a60af443540cd89e6174448b851b079a246c312803301124c7c0458945053e04f428787f10ff21f8c2df816f11a60adc15e889d10d611940ee859703b22304488891f05aa0e9c1db86fd018a058c42880cd0d3e17c447a416f853e13cc28d85d1122e00cc04483cd1236143c3fc87e30b7e1fec37d87450fe21894045894502de24442ca8593113a247c15a881910d623040ed82d50f360e7c37e8207115a0f54070913c82df0a7c279851b0ba2245c0198089079a246c28787f90fc616fc3fd86fb263e022c4a28935041e227415a846511821e6c1cf88ad07aa02ac412816f0b79083e1e28917053e0a142cb82cd123e083c10f88190a3223042f0879b21f913ce1e6891b0066022c14f88e30852245c279886b056a0af444e88d3064a1b1430785290a46242448884c3086d183e48b81dd045e2442287c639243a180c45680b711dd07760ee85950a1d176635086c3097a23fa287c5bf0fc21efc3fa850f0bb218e2279c945263e238c21481f308ca23041e6891b122e14bc27945bda2522142279c4f31d1d14e67e6874e89e70d0c0234465a01e0ee427943cd91c624d44a29349115a0a7c1e6854d22a6183c48443cd926a25149a488ad0066022c90a829f027a119443582bf056a0af49408917113a234c18d85391222165480a890925c614749b587bd0f7640a43ef82e70b7e16f41e694211d8914e621b85e1126111962328539121214ac29089171222174c29e453987fa184c29c8c731222174c292891688cb4d244568f03035224241fe86130812141c47780bf104a035423288f4a2a7146c2ab854d0a8221ac4848911063a06a40ed92dca27b02ac4125129a63e04f40b050fda03e22b2868c30b05fa0892867c27b01151ec639687b08e0b04643928153000605d438291dca17b007c8b492a8a0af10ec60a503f889e42a281dc3b507e9407681f9070a037092489c47e784c21f9a7f9c1950ddd3f6e95b85be9e8719243358f41a56a415a2f8c5ef0be2117418885189e7f0cbc9ad4abf85b60cbc18b437386e60da455f4ac18c0a40ec90e436da03a406a1aec35d06e20db45604f3785fe0c4407b45358a6a1e4a798c1f91e2b0804781426f849609ba774c23d265d389604e921899e300f46784cff807a33fa06ec04f01b9388619493609b5f1c0c3c2913d080934ce38b90d726592f8e25792e48207054c257844108f642f494a81030f4d2f5604e9219181128368689260925f44a4384925f0002000c8ad48619c062f8c5f0912c84df093c1208f14835f00043f5404b84aa06ba023c04b1e82011c7a285c7141a3cfc137829f1c420a5c7a182910b5a2262025ce25047609bc0258f3110c24ecc265892f1c4121866998a0d1e7e09bc712823b1e8608a6a2b8663000a491c3c7404b9c4a08ec5068f3f18f63d0a023c04b1e6e1a8486780471e821a2432f8fda808f433c5068f3f04de38940238daf053e012c79b8ff51dd207ec5ea8f311fe6106c11484ad10c13fce21785851fd92f561378a0d1e7e011c6d78ff517aa3ba2712ca0d008e36bc137829f260a3fcc69982291c4a3ba2867c0471b5e012c350813d09793f6e25688fe9e2700dc9be4ca5a28250dc38b4a0d808e36bc137804b1e6e38847a18fbf0e2e1f243a58783141a3cc49218d33260a08ec65291391dd132960238daf00963cdc1378f431c42) (ReplayFast.packedGroup 6 0x3b4443346458c4a191415d81ed0db203320f6c3b30c6207b48b046d98c8a0aec312851b1fc221a448a869b8a4a243a322c1a9117e191434d888282bf043c0af46cf876a0f749b98d708d3708c444d468d830603da322c62506ea146c0e382c1019a0d4428b462586ea08548ef837503860b0c0d2833105b60f747c68fca834b0dd428d80b306620b6c26581a50586085431283dd1f1a1a6c50884208c4b06941ba821523bd069636884cb06ea06940dc82c1019a15141a8806500a506961ba803909960dd43688625034a10b40e78199019a18c487641a586ea132c0e781990c4a06a4322919d0156132c82581cf0166099c08581a50a3614020d2c4a31ae20692322c62509960dd40d480b305b63fdc31880cd01561b7413384a90bfa1914346462589961b3c31246d191c214b442f46cf86ea0b0486380b314220f7428d80ef0a8a10840cc91610c6249ca312c3dd09960334308c6310be30d448b043758662407c2f085dd01564d749a493bd0a3606a416d85f122c23fdc1db86110d9e144c1ba862515c2269c5b38b6916d60d9c3518f448c4b1894483437586ea3d143688521262d1b46487852d145e1a8c51846cf8662407c2f09349277a146c161822b0a2601bc353c69b164a2c842918b228d371ed446e461186624d249de851b0c220b0c15e822b00de2922308c0ab0662407c2f0935d26924ef428d8513019a0b0430887488d1b259428f89608be302bc0558331277a4d2405180b303524d7480f83c106a2033416080870616177c2f886450c23011c346851f0a5a1842346ca8312ca0dac5274645808e0dd6322836906ea2504296897e8c8b19141b3894f0a5a26ea322cae50a4227f22f8c0cd058217c40c183f10e9219142f7837506ce2b8a322cf45069e18e431289028c732dc45b786a716b1189629388628be3033416083370dca12a408780471aea17be4d5897b06d2257a1a8c1e90b7906a619883b106a217bc80f40cd819a28b45b681a916cd16f60f7854486a30ec419882db015617c41a885e70b7a43e47fc4613891a122c47344db8c0e15cc2cd84da8c2325244ed8375145d0ebe30988dd0a4e26445558b35161e2c745348b3309160ebc2cd86090c21184e434886513c228244a18a13142a275450383af0b3612242ff861186ea248a2dec331076216f42a2460f83d61512300c2630cd2416a2fec5fd17622f040928bba8bfb17f46388121184517f60918127183d17c61d89091201d17be2ef83508bb3175c41b84871065175e42088ef091223fa2dfc95d12ce121c4ad45bd83321a322abd0dd27790c5e19882db062e078e0f181df0a8b02bc9ca43c183c60f022a1c649075649d44088243242d14763269051051249f2287c3331fd24e2491a44f3803e283221bc45314b90fb60068db087ab18ec7ee86110b110f36930812321690f060ef801a874b131400d43a189b21f9a069c69b078605840b380d3021d05be0b78edf1e2a34620b7c16f1e4207e46a3416f83f607fc69240c589b2134c7a7408982de0e8406280890cd204f401992151fde022c11d83a5126a3bec0c98e3502a601341e08f6a82df0e8406280890cd23fbc98f8e84811304f401992151fde4c7c0458089022603141d083a5126a05ba1e0c56d242105be11d816f03263c120b7c16f1d22054c720416f87823a5c6f5856d02dd0f061a18f691e0a3dfc72091330e5644e21d2ced30cd23b221d0c945008d0e7e148911e864b0d0c73f431f8bbe404218cc4c5033d0ba684a87c9206d0b565ce87cc856b11049748496846f00a465d420f93a227142cb89d283bb17d42f0845483531494514416f852238ea066c0cd02de289c28f8a2a82df14b42938b64819b14bc29185291449031698f803301163fbc4a29215126a033434490170ba603140b781a9122a22f49a4804706b622a20d4c29f0d121a84107868b0ba6077415a81a8841f1864308831f117e241c18d82e883531a242f78651041e08dc32886450bde06a41cf83a1111506a635082d50352247444f88c30db216541ad842f0aae3d2216ac319079a226c16a88968633247448982d58a8610da11bc6890d42146c809843705aa147445d8897046e244a16ac8b9112a242c11bc79b20a64d4a107c6510c8a3cfc34486a111120c6445783a124fa083c409851b0f7e08bc80988a726d622920eec3c50d12174c350829f059a08dc18f868b0bde07741cf82d5269221641e08a330a4a229a16ac2d511550c7e308861d115508de34486a1063608dc34586190c2222fc48382e98f360d6c173d02b05cd08de34481dd06b6011a0eec6510c8a17bc350885b11860e9451988bb0a4a06a62c9820e82df03141e28fef128a00cc90a86890ba61a8498f9017126a0a7c31a816f059a0c7c11b81dd10b640143f9902905d206a445c90130c321a2c2f78505146610642b04237a02e0c7c1928237073e0e9445088c30c3a194434542378d121a8416a88590a5e0f0434585fd0bc218e43fc87e30b7e08dc5199370878317bc3228651115e083c5198593114d0c7e34486a1117a077445482d5858e4d6a0eec32503b905be06283251fde251401992150d12174c350931f202e24d414f8f3f02de22f40ee88a882df24d44a28f3f018a0c947f78033242a1a24350931f202e0a7c0b7851b0a52404c45c88a503bb181465f416f926a))) (q (q (ReplayFast.packedGroup 6 0x6fa1f6c36912b90f7e2e8833106ea407c2ee80b3277a42cc9a480a301563fec27a8267037e04bc0d482db07be0fc47fb80f700de01940af83250ab607a42a24325864a003431283ec87bf099c055837526924d741ef864f0c8a0cc405993bd21663fec0978dd1001a3d6a327c33106ea407c2ef83b7069d191637e86b70d4626e21efc375269202ac133883e86eb099c0558375236219141ef883e8c8b02ac13380b31065173e05180af056e0ecc18b43df88da0f7c13380ab106d155e4bb897f08da25e21efc37523620cc413380ab037e060c34685f500de151421680af016606e40cc90ed0c6620d21bac331037e0fc407b8065014601bc1ef812f05b615142ab81991fee0dd42e786448c4b18946c64645a4b6328a27ac1a9014602ac9b982d982f6057a133c64505b2044c22d826705b204bc3b883dd015e028c27a831718f2304408d8bc8862f0cc48b083170c9e0b22317cd791b62047c6e144f5885206fa133c5d104cd116e0578086866f206419b8af918e10cde093811b1815099e3678113037e06a419887bd0c424ef40dd854d09de13d43f0830f0bce18bc40687df0d161b9c8ce833726e6099c40c882500ba116a412cc6b024e320240cc313061e2f0447c811f17751f7e19886cf0f7a4ef40dd86210fc220342f380a309de044c0df80b309521a141f887df21b920360df83310bea15123f0c3310d9e1ef49de81bb0fc11f9e08c8de08fc30b6416483b30c1e4582367c2d9022606a4059833105b6085c79f8221203e1a3405785dd0952021c3678b548f7b0b6416d925b0f7a156c9a49101236206647fb47bd8f7a0b6608980b305b2060c7fd84a3066248a40d4812f05820b641ee817b07e21f8415e91b10fce2094406811f178220646e1480d866235e440688f8904b04bc5dd8db110334584406c3510ab51f9e16c81a902f61f84077823b01be1f9c093811d19ea007c8348de08fcf0b640d4817b0fc203bc11d80df0fce046c67c801f20d237923f3cd31003e41a470f47e182264dca3efc06501ed0b6608980b305b219147fd87bf894e35c2322c1130352028c08742d9822606a4051810f02260cc49ad8267038a0b640598339894635c216cc113037e04bc0d483310d1a17d436f919d26e63eac3b841bf83520ce405582d9078a20c40df8367116518966b586451af1157e08d81271d0d0dd6651916085b3189405583390662407c09781a901660b642af818302f60fc49b98f4504ce17446d883751cea3ce425692a48abf0cc431281a90672407c0558267025e0b042e885cb0ba636c48ce8a4726e61dc441644158aca105216cc3310c4a0ce4160901f058604bc88081990026157c16c91608abf18b4318855f18f1189619c8625015e0b040558087025e06a43df87df1b623ce43f085d323391f869b98e75023a20c23efc5d106711efe05580a30352043c19c861d0c4a06a405580af0582021c85881ce8c4b188405986170c3a178419c82c3058204bc0d480ab23f63fbc25481830dca0cdc18586d50ee214642af4339825e06a405983310672187430b8621015618948fd8fef0f7e20c23e6c95b12ee0da44cd47bf8952060c3b88563044203da3dac9251b711896312842e8e4b087407b46258672188405780ab0c2e17740d482db0c4a158c15e8b55010e1c9236ac1cf008d1896044812f030602ac05181a902be4dcc312421d843a467a19cc339030610ba19cc33101ee0cc436a81a923f602ac80f812f0166099c19c86258ee220c2192ce7f1e663b1471683250c490ce61988339042a1ed42b087bd83da0b2219cc63f06721b8c25447b5842a51ac16d81c7233e158c1ef863e8ee31ed43b88d788f6b1ed473a81211cb51ed608d81151d751b5636a87b48f7713bc2b147b5835202ac19b8331203e099c392c6cf10611bf64db89bb0d5626fa35ec99f0dfa1af435289a48dfb26ec36189a28db326144c9848713110ebe1a183ae8dab0cc480f86d5042a03da36ac331014602ac80f812f0352037c36a946b193a30a4133810f17f62f242578c1123ca000c39246d585b60f7c8cf91de8c8b0d0c312c15312710ebe1258956825f146c199812e839f264c4ba836912b106960d281c91292148c4a541c98a5e26ba0d2c94d136a14944d8415f876a057a097c6fd0852072405581a90db21bf416086450c4a02cc0e7868f034a04bc35086dd075d0dd683c84a90dba3fac2c1934285b30f7496a41a586ea146c0d284c305b2028c86e41cf86ea069405580a303521bf416086450c4a146c0e784c321ba0b660f78512839f239436a812f839e0b64097879b9286149c4c642d995a6149c4fc41cf93aa149c532412f86ce04ba0e4c375034a18840558331039206a437e86450c4a02cc0e782d90beb019434642d98dca060c19b830b0a363f7c16c845d0bea172c20684fc85b31b9416082d90f3623ac2938a068f37118c56886371e8a0d9c52f42d9930e0b620e7c18306620dd407b842d1f4506960d483750dfa0b043228625034a02cc16d90c7015e02ac0e7826703321cec485879b03061b9419b842d1f464b523cdc8f711721ab43cd846d13291e6e160879b1e8a0d9c43e479b87e23fdc36e84a90bf91cee31783b722c11cae35686b916e51bf636c83750c4a0b240d281c72582191236cc6450c4a0aec0f686d90a5e1bee293890c8db3) (ReplayFast.packedGroup 6 0x7ac6bc81231cb507ae0f5902e835318b46078cad035205fa133cc451d8107ae08c811d1b19078e034838d0712163a0dec3df0bb106a60d481bd01fa20dc35c8840837b230435c88b68353212c35c885082ff20fc45f80fd109d05ee4158839034e20b20afcda3047a365a097cec91b8204547424129895a3742063c1830dca0fea055c9ab132a121c4ce406980d2078c198812f00d20c2c1f9817f02f606a405580c726b602bc05193730252011c735811f02363c7c7f78da482530c2c1f9817b02fe06641fa86dd0db6060c09481bd26e603440238367027a0cdc9a2892a825307ac00d40c781560cc4097806906160fcc0bf817b03060fd40d480b30952031c9a490610dc24dcc094815f054e0f7c13342a78332183a133c1bd06d639c407e8847108a0a9c42641bd90b622f4153888a82bf0cc4097806906160fcc0cc817f030602cc25483130352011c1b58545037e0f7c46188bd1116165c7924129866204bc034830b07e606a40bd817f030602cc25480ab118204a42eb815e82530cc409780690616031c9a4819907ea1b84094886a82bf06f407e88508253028c05780690626245c00d82a7037e2272063c0c7025206a445f8331025e01a418583f3030606a423688b68253031c198812f00d20c2c1f9818301560fd4350817b04ce1234304836b02be202c3988128864b0ea41a3412982d604a407e83751095099e198812f00d20c2c1f9818311fe128c06341bda6e639a2063c0b311de0cc4097806906160fcc0bf8183016612a447380ab066204bc034830b07e605fc0bd81a90166122c06389cb15ba03f41b593731ce1031e055848b066204bc034830b07ea1a841f9817b035202cc2ff80c7037a149c133836b008d099e059835115b106f6350848b0bfe4da43f987b7116a057e1b5936c818f27044fd83a901fa0dac3248f4126d902ae055812f00d20cc418583f302fe060c059815f106d02ae0558331025e01a418583f507e605fc0eb831303524d2483086e10db606840cc8333018e15140df81bd0a9a210441e882f108620e426d883a837b157491486d4818f06642de40ab8a360ccc0558331025e01a418583f302fe193a055c51b066204bc034830b07e605fc9de81bb066602ac2a281ef08521b3a055c51b06660d440d24069818e146c19980c7014604bc055851b0662089c7ff806900c606d2055c0c701560c9432781bd0852031c28d80ab064a3f7c36741bd818e146c0558325034a3f7c19280ab018e069428d8331037a407c2f08512837b0c9405580c7141606940598a11037a031c28d873b025e0cc413385f50a021512133c6e707f203bc52541bd825e06f2063c331018e187413386db0c7d099e09780c7037b099c0de80ab064a02cc41b846d1065099e0c181cf8dbe0fe20dec3250156268419280ab0166057a063c0c7008d057e3b88832818f073c39d86fd018e06f4097815f01de099c1fc415f815602cc192815f066203dc1f0879a84cf1b9c05580b309520cc491482670b8209fa133cf671b963c9c89f90b31ea9073e19880c701560c940af830f05b6185c9a481b90c7e0fbc07b854500ca20c20dec0c701560c940af82670e7604bc0d4818309ea0fe435086e3105e0cc4059839d2452073c19c89ad132a26a43df83af128e06f4868806f13150ce619c883c875f4da43f890510d250ce619880b3073a48a40e788430ae6165c28a88150fc616e20e7c981137e25cc4cd89ab136e26ec326860d0b2e1a4440987f526d2253c07b806f1325031e19c86fd01560c94133873b025e06a40e784cb008e1f7c2f783af030613d41fc85910d421f84063857704de36a2063c96912c6165c28a8573018e16ea1d7c0b30f9a1f7c25483ed0fc2121c6d183af1cd11f864c0823112cd17be023823f064a02ac416451d854220aa0e7c1cf008d0da64b3895b12d2255c4a98965127a1824351851d0fe24da20e7c0ab064a057c0d480b30bde1f340e7818307c20fb48d8846d06d1073e19893bd0376073a2a6c54d0665073e0d4832501560cc407b854500ca073a1b4c97f13760da44b247df92d625cc1b489528f7f180c30489ba840b0ca40ec82048f7b14bc9b4479b906646c4969477188da20fa37ec0ab1ff50fb64bc83ed13451b3e3cd89908c9f20e441f852d10551916023823f1b510ce605583388c4b146c289927289eb060ca1c43398352057c1da9372864b057c1da81a902264dcc059812f064a060c1fc86df0672044c0af90eb25a90ce608987be864b044c0af83b5035202cc192937309ea0ce2309c6130912123458f46139616122c58845578aae12242458b3e8aaf2cec2468b5a8337066c2fd44f582260c9419890eb01ed0f7e08986130bad0c960d4815f076a0c941ef44a388da246a1efc11326e604f419b437588da213a19bd0b1008d0c9608980b30945057e198812f07e645840d4817b02fe4dcc0c1862d0c660fd4059815f066e0c947f784a90cf22eec13f826f12550cde607811b023e2f147f78c9a82bf18b40af4325827a0cda133c12f287d058e0bd83b502c506fe1d981eb22c1057e2ab80470686303a097c3df06620dd405993bd2166028c0558ffb09ea099c09781a9037e0fc40af8324837f0f7c198837501664ef485980ab1ff613d4133812f035246740df80ef064906fe1ef833106ea02cc9de90b30842)) (q (ReplayFast.packedGroup 6 0x25821b5c9650f7a24f41628958834b0694198806906b20e341bf838b0712042c05986a10dca1b5c1b6836b137e0ddc3f883af129e0b144c943778c9a0eac82882310d2225cc2c981ed13650dae32485750cd61efc2ff8998834b0cc40348359071a0dfc1c58389021602cc35086e50dae0db440388090fea1f8c1b581f306ee0ebc710823112e207b40d283a6875f1b9403483db0d4202cc085838b071a26ec171899a874f0aac7108575136226f42c985ba86ef2594710896686d7200482882db066201a41ac838d06fe0e2c1c4810b01661a841ed86e50dae0db41bb836b12d224f41d592751f1a164c4b04377929e26fc7c683ab0c9a1a442c989b286d72004828833100d20d641c6837f07160e2408580b30d421b9436b836d06ee25441b583ab24ea07b42c9894886ef0cc4034838b058a20c21b6c95712fa26044c1897712fe15d432387bf0cd6201c3fa8e2112820b144ba436b846224fa101c2ab0a5e0ca417187f90e8a1f8c1018a9703da2b940ed820700aa1a32101c52f0556165c0ec85bb0492080a18bc2311579083e034838d06b20eac326832524ee1a4407c8163041e27440f68593139d0b8e034838d0c061ef49b485270c222dda150c64d0eba0c9493b82a113990b16037868c82bf057c03483e703060e241c5833101ee0bbc1b3817f02710a8607c816282bf01a405180af0dae1b94059810b07120dfc1c683590662057a0f1c40d0a05057e1b5888310ee031c231863310f1042e035854d021504e60af8241048e3b7a07ec08d276e1412063c3b3037e49fa035c0b300d502ae30986d880d702bc03483890716021c150806b08220bbc09c81e3071a02ac06380fd030606f207ecd8f1b0e13646c040c783c604e403482ef00d602bc20883890716021c05580fd05420e3419882db02d606f416283e707b61b8c37280c722c203dc3da919f03ca1a9a162c33100d20e341bf838b0712078c035813905de02bc20882a1010e02ac07e816b05b62ffc16283d70e490b161628d951ae636ec6df8da10232095432f8966858b20c408c8d7b09b235ba07ecbcd176a13645df40ab80d20e341c582a10156060c0578389010e01ac20880a302720dfc16c9373058a361c6b68441132a271c07e8ad6858b23a42208d731aca04640a9893a854301ac46d806b015e104403482ef02720d9c0f183890716021c6e28db509b2365a133c24306d905fe015808682f70b1472e413980d601a41c6838b071205ec0bf813903060d9c0f1837f01460bbc16c93731062048c1bb82611cb905fe442882d091a21da063c0c7074d05ee03588db00d20e341c4806b10ea099c0358069071205ec43a4139827201a41c483a900d20e2c1c681bd02fd099e2bb88e282ff04e40358069071a2364471817b0aee0ebc483417b86ce078c03482ef28e504e6035810b8c2e18b4034833105b60ccc31f83e907b603dc8b080c58422467a035c36703c601a41c4838b06fe0e341ac833100d6185c321863f06661a841f483e70dc61b4c2a080f7015e0bbc20e8087018a0d441b4887d110a21cc443887f1102181c1d585931245031604381bd1b2e37141718db480d701a41c4833102fe01ac34683a880d705fc0bd806907120e2c1bf838d00de01ac04380c506d2060c9d9841f085a028c08582c9021e07b406681390b9d042e19883fb073a0edc1ef40c582fe042c1b381e300d20e241c680c51e460ea42169180818b05fc03582a106ce078c034838907160dfc1f280a305de043c02493b3083e099c7788f51018a257a150c06907120e2c043836703c637141778d9705c64ecc6da417f821605ec1b381e300d20e241c5838d062e0a841f0806f00d605fc04383ed1b92368c6e283e50aee362417784b31b2e069c51143ed86ce078c03482ef07da0984a3943ed849e3bfa1f0c36703c601a41c4838b066203dc05782ef07ca021c76f8f2304c2368a0bfc0690716078c085831700de028c177837f05b2043c1c6817f11ee0ebe23688e884cf0124133431783c601a41c4838b06fe0cc40c1868d00de01ac98293b3083e10b405182ef06da0f5c164810f03da033409c8316854301a41c5838d037902ae2ab80aa82170d9c0f1806907120e2c1c6810b030602bc177808705410da62df8369075e29da1b4c48d091629b2150c3a9037a0f82085c29f02f60d9c0f1806907120e2c1bf838d06b20cc407b83fb015e028c177806f073a0ed41db83b3010e042c1b4817f07c206f4150841f085a0fb428e882e87db12340f588ed0a5223a2150c86b054222721f0d00707c10da61b481bd085a0f7e440888310aa14bc1ba4369875210b41b4417b86ce078c034838907160e3419883e907ce03dc05782ef00de05ec1ef83a9010e0d440de83e19b8a09546cb43df87120e2c04382ef06da0ea21d7c48914e50ea643d888308da21da0bdc06907d20f6c372806907120ea41778611019a3c0c1c580af010e0d9c1bf8bff02f50ea62ad925b0be10e9e2b18f8d0ab10dd64428883110e21542ff86a3075d05fe48d8869120e05fc2bb81a71cc90dae1b4886f074e21ca1b4c86f1102221444188870b2e17fc352892286cf01a41c6838b0166129a09ccc29191a2f24608813917f50d46120836c833b0b6c8b090f9033a006a1a3c18323bd0ce6793824106d10a9e177819f0a8905ee0bd81eba05e) (ReplayFast.packedGroup 6 0x7c40f985a30be6179418282fb0a9615542e685c30406086c1038c6719862e9415083f50d0a021e0438c7e8543319c1188bcf211e1c443ac8e53055d08c601a8271208908961e58661153d081e2d181f10a9615542e685c30406086c183830505360c241708053040e394c0d9886e840f0c1c184805305c22f7414881b31475080e18382fb044a4ecc18285f3069e07cc14d8309040e080c3798c491a6e324a101c2030412083c26c81a917b1083e0d48be4841306a45fe420798ce30ac6298c6309b2080e48188950b36242a0f8c53f211907b6144888e83d700bca0b41e387960ac20ebc04d2189070e0a989c2837b0b6c1708efc835301340d2c28f2649067616e82db13ea0b7416d835f06de27c20c1d3f520be1faa0bfc4d91915043e59b890310fa241c15f8527021d058e9fa87c70fa23e5c38981af25d504e62658307060a0bec184857d09a613445c681391729057e2658bf909a613445ec8be5027300f4a0b412f8e964542087c86910ca147c431410b9e620c1c18282fb061215f40fd8b8c81f300d4a0b40c797ca33c45ec40af915a0d6c46040878796382a037caf30d762d62034c06f066203dc031c06907120e2c22d806907ca0d9c031810b07120e2c1c680b305de021a037c0ef00dd02ae028807480df01a4177806e81471bec48a406f8166018c0348065257a01bc1f3810b07120e2c1c68087837a04e41d4406f80d20e241c5817e80cb01a4177806480d7009c821840680cb01ac31080b3015e021c03285030836078a032c06906fe0e24035833102be031c043838b01f2028c05780b300de018c085838d0bd2130c2628bff01560edc1eb801b00ca043c36783391b95043e2548163025d02ae16d916121f207c2043c2db066201a41bf838b00d6028c0af80af071a0e24085806300de02cc2a4810f07f60e7482c80870a360e341c483750a920e2c1c684a9015604e2097c4a906d204ba0b1c1bd0271043e1eb872505b2043c0d4415f80d602bc059806f021618840348389071a058c206815e82c7107c034837f07160cc403580a3071a0e24310810b00c601bc05980af02c60e24310838d0306163427f418387ae17a40ce416389520fec18583b5076e4dcc0b180f9030601947ef820903d61af40de8f7283070c2c0eb41638616058c03281d682c71584261858d02c501be0358331038601bc0d2842f00c701a41c5838d030602cc03181c883af0c6400d41c9894e12f20d2c2c30a960fec185822682c71034282415f8b1a1fa41fe40fda2f6141207cd3b7011a0ff2063c3b305760fea031c1830166042c034838906fe1a841f386d702be069407c8063091a031c07e863102c6275c53a8a71149a29bc71083ab0b264d543f84163891a0dfc1ac85750392080c5ff8c0681fb031c0af81a500c6123407c86d700d20f6c1f386a1030602cc085838906fe0d648b081d7068e01540b185750392080c07e89fb15ba3884194852f206503f610385ff169e03f493b8b430eda07b440885151559081e324866b1e86201c1d587f5169e388450f4203823204746c1808d1d65072615582a31436287c4fd89e30bfe07b42a18593142d058e4eb8a7514e2293471083290a5e191c2ff83ab0fe21fe43f990510e8a1edc34882070b5219aa063c183066203dc198806907b60b6c7c6815f034a018c24680b311d601a41c58389014602bc19882c507b6057c0d2806301f21b5c350818301660dfc1ac80c707824582063c17f091a031c4788acf01fb0eac2c992770ede49d2063c119023a2ec2031c06907b60f9c059806b071a0cc406380fd143a070c05780a30782458411285e900c60a9a07ec06906b20e340c180b3034a031c1bf8adf0dae2d44150874302162d341c48a7301f20f6c19882ab065214bc07b8055040e075c0ed91610c622d12063c0f90dae1b9403483db0d42042c1c4837f071a0cc40638a5115d22bac07e820313f903f6034838d06fe031c19882c515a9031e36b806907b6042c1c680fd1702031c8b0863308c62d5a063c31300d20e341c48a85066202bc05180c7062d03f607c81a502be1b5c372806907b61a840c1806b07120e2c1ac83ab0c9a058c3f881c90d2220443b692770232047407e820f22c103f631085e917620bbc07e420f83060cc418980f700d20bbc05180af07b6060c035862107120e2c198819d01fa36420e4c10b00d20e342cb859303920b8c55d81ed16f10726034838d0662244416d81ed1f1a27b20b1c75d20a2083a07cc1a502be1b5c37286a10166042c034837f071a0d6411881c90fe21d7482880f9091a2dfc1078ae681f32d2c56d864d24ee0c9407c8163139108c65bd848d168d07260d2815f0dca01a4059838d06620724118848d14320b1458642318dca28d41628b2e839301a41c680b30dca07240d2815f07b61a849b48527046212343088b4084631b9403483db0d4202cc1c682e31691072630185ff1691069636b86e500d21a84059810b07120e2c1bf838d06b20cc41b681a512c60724118896e839301a41ac838b0d421b94198838d06fe0e2408580b30dae0db40d289b5137226dc1b587f10bfe07b40e4894b058a263a0e4c1c926d10dae828934a834b0cc40348359071a0dfc1c58389021602cc35086e50dae0db40d2896512ce25a42ff864907560dac3f890510d2214542c9895303da))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef48ca8be482c700ac2e580fd172a01245c2410f805617442e580fd194e168c0b181a9021e3d5c1508c4317fa46945e5410f8056174417d908d0bca174c31e85cb0bee13fc2d18ca701fa058c08781a9860e0c1417d8309195e322c2be8bc70f9e3c0a0b1c02b0ba2172c01d85e50bee13fc214840e81fb0c1c18482090056174401585f70be61794183830505f6423407e8b951916172c2e9893509fa323c1a7863d192e08ac61a89d924e607fc160826b085a1a140b140fd805617dc2f28271034203f42e5830705f609c40d0822b005217940d4863d060a17cc1a7908d194e00ac2d182a509aa49cc3a48f0f085a0b0413582a119821a140ff8162854b00a4a0e8cae84e300ac2e582a504e224d478142a5926a310a150c5cb174109c6653802b0b4615947ea8935171906a62e9802a82ff120c91f416393fe28dc35486bb0d822d8a0afc01f28ad04e60138f0e81f32cdc0bf40c78e5618e2043c521256100ae62e8307060a0a6c2f985e505f60c2406380870a36394c01580f90de6171c1a7863d0272330a07cc0c7010e394c18383050536058a015c5a30352031c04380f902be394c18383050536058c01542038836223a0b1c50b112d00ae2b8851b060e0c1414d820303d6132c0158163179d00ae01590eb2822106c2068225815a01e2101c5710a3617dc2f284ff189207ec26989e682bf031c07c808703520c1c182829b1ca6300428589e9148207ec5ec81eb099616145fe90f7241e1f5207cc0c7010e146c0d48307060a0a6c2f985e505f603e40af8bfd1716171c100834f0c7a30140d989ef054227ac21686ad13c9057e063808703520c1c182829b02be08040d9885682bf03e406380870a360c1c182829b0be6179417d8ba517420a3c2e3834f0c7a2e9c09cc2a1085a224c44d86ad113d03e606380870a3606a42d180f902be080c5d28139170a15942bd87c70fa23e5c3898fbd00020202101c201008206945e78e531fb1057e6008b8b02be2ea48478f8f1f5103e606380870a3615c40d48307060a0a6c2fb85e50612080c07c84fd0413014c68e42038a36168c08582030412134c62492bf034908262b8851b0bca17dc27f810b1ca6279a101cc01171614cc5ec40c7860e17dc28c40878352168c183830505f60c2406380870b9a171c6588bf90afa32bc147914100824c9438b871d0216435c3e487590562423c5e380f9006a132ca328581125a09c41af8c76810f031c0d48307060a0a6c2d182fb040610b415385d5054a152420c83f5058a021c5d2828f0449021e2f285f30d0a08240438cc2854f0c1c182829b0b46179417d83090b8632c45fc857d0c7a32dc0d980410ada224c44d86ad261d0a96101842d018e06a418383050536168c2fc83090baa152420c855308ba18ac16282a51742082465e42a5860e0c1414d82a7174a2e9c5ca828f0aca0a94a0c8b85263a2e32153c3090bf211741048c9312560a9c7e0827118910a9e649802305a22f3c8238eb9249d0826020828f034a082415881f9054d0b166008bfd17ca1594a0c8eeb17b10a962b282a527063e745ca42a7a2821c5c38e90d70f921f6c84782a7189a310c1e78b9f1006304c61c86b5096e224a153c2a70aca200c1628bd1218203e2162c6a90d310a9e6608bcb079600d4023827128c90a965c68025210a456438887590fb60ac43548802844b2e845d385f30bca0c1417d8b9307ea1a14112420980821fdc3aa4203860a0c1c14d81b3111d031e06382090405083e2f282fb0c7d08260d983050b860c1c14d886f04fa09ec102c14721d5080e6588bf903b73c0c77487510e3a3efa0b2c27d10dd031e02a81a9060e0c1414d82fb005e07aca328585018e05946588bf9282231dc147841b081a076c0ec931307e5076e16e82db11120d6c44541d98be6179416e82db15122a3c1b28363153e127c4b6416583420c1c182829b0be6179417d82dd05b617342a383f50d0a05940ce89df15122a3c54e8a9f063a182c101419d85ba0b6c0ce832103b62a3454b8abb156e0d6c30281d883b70c8416e82db040a2ad454a8a8b03b60d7c30582e4840b0b7416d86bb0ec23d141af8a86833b27744f5876113d905960b282a5033a31fc1478be082cb0c142f9834f05ba0b6c0b28b07158e2c245668afd140a0ca42ff820386ca07660ed82e482cb059446981d905ba0b6c1018ac315920c74305836505c9080e2ff82050d461d1c3fd936882cb0b7416d89f313ee2804501836502c9031e0d481eb005e51942c284cb0342168c13882032706168c1048c0117fa031c5d4856d197108262d18209179e2f2c2b69249141d08262d18163197a12147ab420397f232bc0b18bc683e3142c63341b39ca6319c1488bdc835307c4183820303e60c1414d85a30bca06cc2e3833d041206a41078e5305432a9c51d8aab0b0a147c552420f860e0c1414d8c6727422f72104c2fb04060c1c113822d005e019c83f41b385f60c1c101822d044e00bc2fb85e505c2082420d806709fa06cc8224209840607c417d8307044e07cc182829b0b4606a410481c1041e319c5ee850b05222902107c1c11ca621ba104c5a303e6080c17d8307045a06a49d9820918ce314c63d8c6284134ecc150820f18f60822150d3b3060e0c1417d83090de6324c26888da840f31ec5f241a998c232c40d48bf88407) (q (ReplayFast.packedGroup 6 0x421a05ac10920c502c681c858c815310ec870407380e60144027944480e701cc03a821101e901ae0158053190900ae015819d178500ae62e8049060a0c2416e8163007202a405a802b03e212dc8fd90a902d202c40c3402b8152019c17d830905b603dc05e806700a6317401581ab00a610ec01581d30b1a162411d84cb00d502d605481630072019c0298c5d0bca0bec2fc830905b6120422a80bd01be03dc7768c31004e02d40d3812720d22f820d3c02706f502d60338b98815307ac0b18039016a02a40ec81130bca0c1417d90b703e212dc0a5849d096a0fdc31f81a683e3019c62e8b9717d233bc61c41eb82c602d4054842703b331742f282fb0bf20c24006851b0c824b320d5c1ab1495058e033816283a717942fc849908a906ce2b687a080f715943d0406f848e1212036c291048e17aa033cca703a642342fb85e500a601ec2818c5d036600ac0f581f300ce01bc3538bf91e0601b4148873f03b101b65fc8f030ada2f1c1488025048e1fba033c1eb00ce01b483f41eb994e074c84685f70bca014c03d85030366317401582fb0c8203345fc8f03001a0a445e3940103b34a7465741d398ba00ac18383050bda107c11081d280f731740158307060a17b403d41b398ba00ac18383050bda06cc03dc21500f6107c0e9ceb7053a074a0d9c053033a2ef462e8be5194e00ac18383050bda30d414e81b3083e088475b81d3885e0b34371820e836746e43a68791262a322a0d5c51b001906760448c5c80f7014c62e8d0d042a00bca08405398ba014c015841b20f203f4018840d087601ec64c82e105ba0c241828167022210bc2558c2503561e9c7cb8bf120e2303203dc5f3060a1a7c015842f0bca0bec0de946300f604fc0c0863d0d0e06720d5c12305ba0b84248847b02223032029c3070612014c66f41a9822a054c41441a78be60c141a7819d8056298465541438082091c8cc8fc68217243c41088f281fb02245e140f9883a01ea063c23b227101be2f292ba805701bc07e810b18c603e4630802b0476031c615824f049a2edc02380350462152ca3240c781fa01bc08580c718c5042e03780f901fa170c63040fd805608f408580fd01f2170c781410b8056090c07e802b047a310a07ec0fd1fea170c07c806f005630f45e340fd8056042c03e80fc8217042c0a1802b04760b7c16d81a70a9606740e941a7805608ec16f82db0396067601a82431795050e037802b04760c1c17d822d0339042e015823b005e519410d80f900de00ac11d8c3d260a2f1a07cc02b01f20904015823b021601bc07c8ebd19fe146c18382fb05b6314c0138c67028608b45c781cd099610143c08f9720ee2f720a1c10b00de03e4015823b1d7a33fc62980270b4600bca32904503e207cc26587c4821703e4037802b0216093c631410b81f201f401580fd84b63a8207cc51b01f203f40a1806f005608ec18382fb04862edc0858c2a828701bc015823b060e0bec6218bcb02170674982822c81fb03e407e806f176e3fd461540fd81f2168c07e8bcf1752142c0269127224646ba07ec51b05f617942e3863d060a01bc015823b060e0a54982822d1fea3124626810b051218dc4f540f981f201bc015823d048a314207cc0f9034e050c07e41a780de00ac11e8bb681fb146c17d80f90b8e0c142f9834f00de00ac11d8307052a42340d0822705ba0b6c1fd83930b0606cc16d8209034e06ac4ee40f980de00ac063823d18c5031e124802a80df00ac2e5808900de031c1248bca818f00ac2e5806f03421bc2037c0890ba217942e985f30b9600ac11d82dd05b601bc6218bcb033a0b0c125804707260e440a5868280df174c2e585f30bca031c34180c70112172c2e8802b047603e40ce82c300de00ac11d82dd05b6052c1c840c78112172c2e8802b04760b7416d80fd033a0b0c1c9824f018d06762fb85e505be0b6c0e581cd007a13f207ec089005603e61278bb2818f09345dc4087804641dc38b87190f061c0c043840480df17cc2f285cb0ba61a12015cca7005617dc2f985e5060a0bec07e85d10b96174c846834f0c7a01bc462930509fe4ecc0d481eb01f229e453e8a7b0b361abc51f82bb14ad01be01585d1211a0bec2f285d30c7a0c142f9834f0b96329c15c82c100de2ff46608caf0a160a4454e8ab90d5e2ad2037c02b01fa17442f285d30b96329c2d185f70be606740ec84ff276603e403786590d0a160413587c71fae031c1488206818f2fe43bb8bc680df00ac2e881d901fa172c2f285f709fe4ecc07c8ca70ba607ac0ce82bf05820bec31e83050be60d3c183806f085a1894150406f95f6031c03741eb996e31ec64b41d9833a329c01582bf01fa17442f285d30b9617cc0d0802f04ca07ac5d18685083608ac0ec827085430a445fc42718be617e4148886084570a4460241d98cc2238a0cecca70aca00ac15f82c1057203f42e8908d060a17cc2e9834f0b9601542d1822b034200bc13281eb1746132c20d840d0af61f1c3ce90f70bca17cc34282fb0c7a31dc0ce81d8845717dc2f284ff2766082407ccb3701f23c0a104c2fb0bca18f44f38a9b15622acc55786af0a4e32da087c7fd211d03f608780fd007a058e1838309167903f601585cb01fa058c0d4cf5700922f2a0b1c02b0ba203f40b18c8b02ae2f1a0b1c0fd194e15942d181631faa) (ReplayFast.packedGroup 6 0xd843648b030d5a2bfa2aacaed165a1abc59842938526423a2a9c13f01de30ca29fc5530a7e245435689188aa7240447e86ab11f50df62d6940c813f0df404f429584860a52150c23d05410ec61d88ece8a9b3f742a6419b9c9e066a133c57104cd0a562d48294854316b4150410980a20422291d15f02d1082e46f88e10a46237207ac011255d0196017831105fe082c9788065228d03b67158ec302a639f2031c0ed00c64bc407a452b8a56154c35f86c51235154e46886b711a515368168fe9039915264648f891f721b1c48e453f8d861ac448e452f8a7e23fa1afc35f0a5e1b14359891c8a5f245435789188a57245c48a86bb119d0f5e9ec83d71f8a2342264c187207606321d4c6d111b50dbe057836e86e3238c47086a311c90dbe7a28f8927b10d7e46788d10d562352176c4c9075214bc2958906815f357c057835f06de22820ccc62f0abe39d408e8f38823f00e4a0b81d10032066405c82ed23d1046e7a2811b023e372208dc12702363a321b0c6c916c22d7c3578af4823f047c6bf435d86ba29141b88ac506c22b2a1aec3c506ba29122a3c09d00722f54060454580824ac438a80928a8700cc99342e585ca423a2a0c70d0e064ac229fc8fb0d6e23f229dd1650e9914b60208fc68a531cdc39a87271f2e203a293c02d20e9147e0fd8536835f06bc04040e980720bbc09f80e916a50fa60a080ef005e027497c8e2505da0fa228ec127023a3782221c4430ee90f061e082268a2b11ec08e92aa8a273e1c095913b02ba3022282c02d28c1140e08d91868a0313bc13984a700323f4a27fd0a5233d13f604e812b238113d67a3925f1cb1136e0918be28147028c297869a8993219c431852910d1130e04e829f00a600f413282ef093e5154274927a8597047467d41e384ae078a0f0c189031a078416544b9889e4782254c2652001129e177813f255d128e00d8518893f0d3440b93ee833713e40cd43b18246048479e43178d020c5a1cdc0d50fa5027e04f93ef069a502a170c44f05c247821abc681029609cc177839907360ec41ab444da442163a223d13b1aed104e226803d08261324223449d88d62382249c47b0925004600892ce887b110c21e87c2893309b494d43f38a160fca248cf231fea3b7a246cd1709a63502245c55124ad12269bd8716890f094402343ef808e4bec6f541bf89a20fba0d9c11f0365005e00b804f037e072a241c1311bd911b66e58dcd239e3352097c12f0fd9002e393874b00150ba612f8669024a0ba2097c23d050e04bc38b446388960d34885445d8cd200dc9f3840f0876132c86f8bae88b719a4849445588762eba20ecfbf051e3532208c28924491006008924487ef04943f343f3809a0fca0bfd08502fe1c220cdc2730336163a034c31100d24bc21fac74b2371074e86b874b03a50fce148856d22490f7e1ef914687df110420043ed848a44e21f4c219228d0f9e1448005244908fe2b68289047e4ccc23d944a877f0efc820829a860300a4180421f843e4a2a0d9c56d08f60d0c39681b287c313e42c843df81d601a2135c28903f208f413543db82564dca179c1e50a763f7a086d14f20e5033e04e803323f20434712816705c6033c06b862305e602e21ebc6a90d5e246a1d7c04d22b6000c8f243aba78a47820f7c60b0ebd006e0f481ef00350ea6482852d12290e9e08a918520e10e7663d8edc87270e4c7b78f230b5a3dd21c9c3931e42169479243938b5216cc7b843919ef63de47938e3f1b960e3612d828f004e47121c5d2331fe2475a1c4c24b008d0e1601386f486ff36243348d8486f706f43974377847e49e21b9c26d26810196031806486e30dc41b9432188360c821bac3b728850db600f90fe8527007c149436ba8d63ada081c119020503fe07f92fe85330f0c14c4347868e0a441448e1286d33e5c3c693d086cf007c837427ba64209ea0e2c201046106ae22081aa837306e40e2801a833f006c1d290dd033d0d8e027845c86b73c0c130825f1b610d4605e944d01710d3e01c82ef04e604fc40243479e3a0a1c718433d9e8a095c796433b8666402c05f41e18676078219cc2431b050cc6865801905d9028602780a086534154888423584b60a1c25c8567000a00049d88234864b099c1a887e51b390c86018840c863b094c16943198cf60bbc13992f283c307840b1431784e6164216ec02725d5066e33a867f22fe13e4225819b05b90c162888b14860307ec43842fb8b8610ba172c23b0cf90b8e18082fd02cd0b8601d844f07090b7e285851116e90b761398fd285b743443d442d983f2008411842d1848e47b2162c29104923e42104c56504110b0e12d8fa90f8e1f447cb87131f7a00049754087a0ee1c743ed8719003e01042b68291010e36bc2ce42bb826a4ed47128166845709540fc822a806b00d411f8046806b08ec1208d8f047a3a9c01a9412813f027c01c814b05de112406042b9a546059a153c5ad04024c8a152caa9204a2cc2150c50b05121f7214ac50b05121f5a138c669248611043c3426b9d7e3ba2118c04125621c547de422d80764df2115c5a9264508462b285a517ad083e130908e841316949284207a3721d343c8931483e313e42c541eba486464c3c041d98832103a0e9c2411e1646a20d5c027023a069e23d9294833b19a48ba4163877e501a084c0310782))) (q (q (ReplayFast.packedGroup 6 0x35aa339c2df0ccf198499c8dca8cc30c9c6d343f387e6369a16fc02f042a138c33385cb04d20b3c62791bb0f460b7c13482150b960b2416783b3053e019c5e4866085bf03346e885ab0c6e0b7a333cd6908ae138e10a802f083e17447d584e32781176e1488096834b0dd40d285db1ad1102e20c84ed0815197662581531aed17fe98193ec8bb733546cc857980420832286c3271e0509561938cd6834b14346b48da5051e3e7c38b874b0bfd012e0fd85ad04aa012c00081a4809707ec14785ad04aa012a286cd69005a143420f85d104423eac2adc07909c7014407984e28a1b4274284cdb708ff11fc6cc44eb873e3c0a23fc04d22de372a22bcdcb073e373211bc25f09b215940268fc9046e1e243c086670cba1d8c7cb878d0e461ffc95484570a1a478c2ed809702a611fa232c7890ea2406a048d14101ca0242224d0f324de4c521c5c02126064772108c04d04210dd614c8ec9027a370414cc29906e908ae6848ec704563a7a1bdc5a907150dd67f78d8a86c3340c688838b1a090a6609e8d6906f61a1466a8299096e05041ba868b056f4e0c6db4299853e01ac0a090a908760a642e89065096e10bc20c85088533050483290a926ee112425b9297239219cc8ea82990ba22f4c5e280471ba213ac1b0877f23ce0af415b84651aee0a441a18a93152a119c54845098cb201046db8dcd0046100c3c487810ec63e5c3c692a90a121a346e88c3f0af2132c26c855b042e3662346c3f103c2062411d81512862165404b468b875236921bacda505b2366214cc4b720ca0a641ba81888d0b107c25b8141005a03bc8839065278229fc9ae80b886f70dec3428df7064e3b2a343c5ab22191a1609e837b1ace0c9c6e1467da766106c28888dc86f70dec33e464ba672192a33ecfef0cf919fe7d287808cfb36341938d6086f704f41bd8dca8753008c8a0939b0e2d0dee1d484b706f619fc99c8cc528ae008c33e467f864e358a1bdc5cf06f519f68018d648753372c33e866b0ba619fc21083a9270119fe21490788cfb0a7c1bd45cf8b9e193a1d4c511045e14f41d4404b834a0abc004804b0ead19d67e487890ec63e9c788443388660b3a335c4b7085e42a422784208c8b0504322437b828212dc7f791070cea19ac6d38bc906f519d66b18bab06f519ae25b814101de061c0a893150f2a1c7c14892b88bdb36ec2f68d648cc3019414e464fa62a35a2182c32108364ecc9bb83048c9b40247c2464b9d623acc1cf8df08c8f086c3dd464586f6441a321c14101de441c0c383dd02d118fe0e98f188c7b074c758437784ea150c1bb45c98b92495a0f0c3f124ae44240f0462985423aaa254c133095106fe6e581bf1b81012e39e804a861b0c349a7462784be011a308c215262510f621e87208aa709942a945a1a66216843f745298a524bda2fbc6071e051686002917c8b3f00ec056840c83070a1c0c193f48b3b4c7475d456b84760aa49db811321c915a60eb91148a8b0a1c2fb43779cb20ddc0468eb4897f023477342a38e96184211cced919d5045608a8cfa828b0a8c1558544820304042b487670b3e167432584bf0f31040631386290b41002e0a2826d0d023e5484580b30ad5001e0a9800b0e2e49540048007020208e231cccd500ba3542319c047049e048475946318cc6372a2e2c5c5272504662b381188c5f2c0414e462d87f20d82307c60f1ab518ae0128d1e8c4b3e84049457d965a15f44944623858e190222dd3ff1b310eae1488f70849b113c1d54119823211ec126845a84f709ec7f341bb837602fa310d321008d185e08e847b0c2d187686b8727282a497a30bc56d04960d0c86146138eca3962308c3ed008d0fae16383ea8c1f181c68f42498aca0a4412494468c1330bc7e9445b8c12116a306c03f08c1182e23d856d228a2fda304c3430f61181e0128f4b234d151e09982ef0a8d16ee2dd94688c0b16a485f828f0fa21d6c86646038cd2136491986030f12108c97e4603a53248ca20ec5a9083901ee23d807a8bff373c7748d988bf3113ca2c4219805e086403845f7851239222fac25b03ae02022f9c47b1aed17c6121826f0c89075e0eb87088bdf345402345618cea16321e5c3cb0ac1122601484891f7d143e7f1850e8bdb0a3c88f45eb9fc646c47f48fdd23dd15661a385588bcb1a241a686828b7300a42dc45e1a36a4c522ecc1d70f011096220842488c319a423d924d0e461e3c3d38460870b13441c245d781de4c022e7c7930fb60df22cbc7811f2e489a0e9c28f0ada09040e987ef0e2e165a1dbc3b71ced17068b993148a471e5438f92b882cf04d40b340198032148a2dfc12d20d516f62d29112827704ec9da85bb9c4a4f2c90345b989b2509c919438b8aca0e2a282c3150a090ae671282b882cf4244712940f02cd060e0c187c70012508a2cbc0011f790ede37683b70dcd06be12081ae809707ec269804a8afb11ac58b44358ca215f2060c0d5086a03022c9c0e520cd02ae7ef82f30155160e12a8582892b054c9fc44618926118424a458f8b5209aa2c1cfa90f8e3f5c7744581a44e1c7c03d457d8d16403488745778ec642aa1f0c26907c107c613481f08aeb465c78145739d523c040918d9e8ac70f3c2b0c2890482074c84c455f82a24ed40764559852e22622abd03906bd0d8636483610aae1b1c35a8b7c8aaf) (ReplayFast.packedGroup 6 0x11c2318c02811f04ac19b808f01e20fd4639838106e1114621388de8703172c98a878f0f2a435c38f8451211e08ec1c044518b961a1c98a878f0e9646e469043f58b9612ec1f8864d073b0b341b6c6230ca903c627b84532165023e01d836d01e231cc04783719e06465c6a742cb8a7e40e4297408fa62a142c3ca870706e2023c296809d1aaa18dc2d582cb16e90dc63438f0881e312ec1f8839d0c9a0b3411d828501e2043c6a740f181e2447c00f862a86db00ec2e98c730852103420784530a220c7c34b868327020dc47be42cb8036145a047c025262a142c3c787930f2a435c37b87070a5a0b2c0428261011e357219bc41b06424ddc0779463271200ec9d980ab03fe3c0c65180ff1d1e11ec1b641ff8a164734594846b124d04ae01d812b0ba210649be9463066e237a095c12b03fd0e7625d83f10c9a495a0ffc50d232e07fa095c03b08364ecca3180ab0256172c7b38f6d0a1616ac593412b8836518c9d98fdd01de0c849bb84730d220c7c1ee8697085604aa1c0c01f0ed23eca078d3150a461e3c0a890d701e10cde7b485a71ed907fe1038d46832f447c6a4412b9ece0e047b640c7853e01ac00c81a51b320e740ff83f5032e11442e58db71ba2031c0148441095a0cdc095926b091d04ae5e2847b1aee04ac89d8e2525f205f42e243378b9610bc9f291e70cb2132c2a882b527ae0cdc81a865317d511462e594630892031e6db8cd50a76031a224c48b23cd07fe1ce803b26fa372c1ce803b26fa11246cc8cd503fe11446e886310a1616ac31b853488a3172c25d83f10c9a17243188451018d112601d937d0b9615c420d9463266a01542368dd10b5645da1cec1a51b320e742248cd5034a37346db8465248511266cc83f5a7fa065e0cb8dca873b0e7401d8d990752372c2e8841903b210bca31840d09e212ac21d8dcd1ba2159432f85a7165e49742f285f2875333542998dcc873b4ff4077841b27660c843489463266a132c18f861f26ee0f74341869708e610ac1ce8b051bad065e0cb8db6873b37442d5863708910e062d5855486db0a44529433d809a45bc00642998082070a118c01f0829023e2d586370a61012e74f82d91d55006600c82310096120414c833d00de023a19ed3791d560cf438b855f244d0cf61fa8e9e8463012c9bc84810532181c11842a98ba200b47d58221083e156a118c51b001a3a7a025d3790a36120414c804b07020e748cb801f096e3bcc16b836d051e450411883670e2e1c7486b878305ca1e9484791190cb21a0433c82ab055211c419e436d985a2fb41b6439d89020a640258381096e05049bc9197003e1ab41d4839c820310fc2228100873b3e7477143818d0a4de435a93790d0a01bc69180819a663efa025c4b702824de428d8481053217449fe9297001a419469e804b2392475481c853f232e3be2025c01f2732435c779820f1ead006624082990032012c04083811e0601bc762438181020e04036862887030204357408f9db23a6a040d09d0102007c3548eb117be3a6a040cd0f26723412025c4810532012c19385748097120414c804b0d26120414c82071d45012e84e8d0f040e340a00cc4810532020481f8019232e007c78186a9010e3b7200cd03f0032012c047838105423b6469f43819a5201b4691408f896e050401680ef220e08cc0c391c9078a054435b84590fa610ec108828f04a6023c82385ad0b5e3d82108cf1922321e043c68189a62a3c9a025cf0326723b8200cd03f0282006401281890422012c2fa8d568097471c0258d40842334a46918d2b09aa19d20c4c4b7028203bc8838187078a05440c4828f04a6489c04787170b5216b486b92c31eb9062679382110d31006681f80191a2e009c3534019a07e12dc0a0802d01de441c0c3839d076a41941c0935d17fe006405c4081896e05042408299207e002c2468081003e01249cc86a31ead020600f804927323bd486b808112aa0f943ec818901be054435c400b896e050494b86a1001600b40778645030e13f418a830f02d11236321903f0d7601242468d3e8c8712dc0a09297005a03bc32287d909fa0c5432146bb896e1aec02486a11876191235dcd17186e191235cc01f189511c6238846f0d951ade816938901791ad66898ed91a2d1ac625b842e8d5f3a6c76c8e9e8d5b3b742fa8ef48d533cc411846a79a2617d468f46a3a1ae083a246cd41091a09849ba87c71fae46e2350c4b70b96292a34dce730f11084613084d304211a660cb8f1a873b3c0c589933907391a4e0068ec48d2300c420d810d0bd244aa346cfef03491a2e04485cf1ccd19ce010804103f246ca327c15310910ca61ac816b02a6211c194888c844b43ac982841b06424ecc0e0822481330f240a981170132489a2ffd01d19e50e761ce8ee28a47148c98a42df80820b7a2e7c0410bfd06960d28dc083870a447dd901a834b0dd40e181a486bb09a433c93b88387070c6b442df984e45020e1c2df2706070c0268cd50bfe36da16fcdcb0522013404987190f22193a156d0e7160a0d747a241c39ad205ac16f85cf083e070c27785c304361eec18b86731b4a0a5c2e1828f155227841568a988ce7170c1fc86db0b11070e2e7841f05be070c3394599896a16620e1c28f02d6373420e8047027605846bb8297038519ce16f8da48b9f0b7c3398d630b9e)) (q (ReplayFast.packedGroup 6 0x5ac05183870739085e1d6816b00320da410b85d1220a146c0d080a3070e321c69e8c83008e098c149436982d6028c1c383691b6e0e7611881d31a450da61ce848102d600641b483e504ca0f0409f934705de137c1e1c6530d06186c30c8608878309941e04369875a0da41ce43c1853e01ac09f8128877b007c9cc439d82d60dd40518387046234f21c3c13d02d6028c00c8387073a3c6c077933b083e4f021cec16b003205541c3816b01460e746dc85ed1b410e1e0b5801901460eac1c38f56875708540178a81083e0eaa1c3c16b003208542a98387075a0da60b580a3008e3d5498a904d06d10eb60b580a31b6d0eae7d593eb0ba2429c028847d06d50e1e0b580a31eae0e1c0b5837501460e7611a8f18870f05ac05183871ea2324425b8644870f05ac00c80a31e9a138c1cf8f5485ab15943348424828b42fc33482d48203009c1479141038a043c0a287170e3a1e0c3ed8405020244621b7c5ad1aad0db67ce8f228657066c2a34309826616ea067c131019d0c060128c7484bf097c30142e5805e17aa160c3090a090af67f186b684170a7c2f840cd899603320e3d0d705c9005e0078016837716b418041998bb244da0c5c47b0bc1060633f924282ab086ca27411b9ba615b40cc40a3811e0cf49c180a303a603561938f26817f4ce46a740b5a6723dba051c33d011e0a7c03580b501b6062c9bf938318e60a9401e815501464354206851126ee035425688d90856238405f88dd11be1b1494f90250b2a2a6206acf7d041602fc2d183bd0d3a046c1e183da81474e0c63980a3095a109c21482ca81470a949c18c7302aa007c01e8181189e03542168f7d01463eca06ad383007a0a9463981550302071c9bb80d501a20cac0dd8a10838f24ac1278f80831717742f185df086d05569c18d55095a353c31b85ab02aa2cb42158b1c82ab109c6aa85ab0c6e12b42148b5e8237007c240818102360f949a3902109bd046e240811b1e8a01fc889870902aa3a620c0c23b232902fe1e080be81b74e0c25d83f10ba6036c50883ad201618541ce40dba70613ec0c540bfa702353a05ad383007a02d40e38a11081a45fc27d818b18e642a41b7818101aa034422f80bf01b647d20e3d383016a0a94227845326ee071c27c84090316104c7b68c73070d071e9c1844f26ee114c86a90190c820e6c0e3842d0b160b020e3c39b26c6060615e892b03020f9409f936f0a9106061938a46816b4e0c152803d047609a413280b51422103427d81c72152104c0c58689057a419c06f8c73017a0fd421681810a55062e25d836c816b09a49c182a5007a113c2298413016a0ccc9c485070c8212ec1f885bf031502d69c19377089e02d420494631eda0e1e47088d70c6e11ac1d58366816b113c1328269270643541d68689016a0dbe21682c1857a11442d585a71edd0af61938f72816b02d4160929f057a0bb429f8f72816b02d406f80ad070e1ae205ac18d031602dc05a92b306dd104e6a4839f1a8d0fd63e980d5017d0f0646e88e111ae2394235859b06cd0db61f885d306da3a540e082cc875b4e0c01e84bb07e2174c1cd86eb0dda0eb4134826508690eb688486550dd61bb41668651045e104a1cdc4bb07e2174c32a8e94832f065c6a3438185220d9a1b4c5650b4a098c51c433d811e0da49c1833d15ee372c98a87930f2a1f6c38f8381228236921c0c37d199906666bc8481033236c21b8d3391ba50da69bf833da706115a152c41b0c2106660cc846083c317cc91641298976174c0f0408f803201cc3038ea28103106c2e5842f06e612f2039c0191b1501b623180468033006404781290102074c03681a51b3201cc19e8ca519a901ce0d2828f1b6e11041bd8a81083e2f0c5e28dd11b9a16bc2e182a5161a2aa4347802d00e60bf41d987530aa9020600c808f0252369478f8ee106d23c62036c06d0a120204156406d9b4a3c640368ee106d31a6c89b406d9e323c840368ede867b0b6466842ada6723c0a05dc6b7073602ea094c08f0252074c1568019011e04a4035833d1dc2465c693433da7660c848e78a811e5a3b840128f1f18be3ca42b282610b4e197c889907d008e04742318e6a855b023c09481d305590cde99c8f66855b023c1568d271dc22f7c79342ad88364ecc1908031055a02ac30f832f0c763cb41d68f26865f171c3384129834a3664094832f1b4a0b6466a432fa7662a042658da51ba20a3c02a851b08da2f6c3e38fd708b504a66cc812919aa0b6466a8bdf1b4d04a66d2828f08364ecc288832126ee0694156812909764e2407781ff1b9504a621785c702520a5c44942ad86424ddc01893b308360c7c077909f14fe01e402883c1202a0cd417e832f08e61a7c05c812d097604fc1a985d505060ab2103c28f02df090408740c782de0e4c06380250256081c1299322840f3c841048f22825734942fa8d48818f3bfc76f85691a31023e00c80c7011e04ac28d800d27fa0cf4779412b8256081c006806d066d081e1038f54867b465c69e4207840e0cde7818ef3004e11042e0840282573bec19e8f4c811f031c14f806b003204ac04785d1083210bc255946327fa0cdc00f88df06d21c2437f908f00fe4ac411d812703e64f5c023433780764df46aa8d1b004a0cdc2d38d50866f00ec20c840d03b24df421d8d511736159432f911324ba) (ReplayFast.packedGroup 6 0xa7c0358019042a4ecc190841b00263e8c2888079007e02b4059933d0396099406686cf18523aec76b856d0202118472c40cd80fa3f3c2fe8100805f00ac03e808f003200bc57b91911a1500be015807d011e4e0c00c802f015334441cf8d0e805f00ac03e808f2706006484e8ecd073e3b2a015c089019a00ac054802f034a425c07b8d9522d6033401581a50152425c020829101261c643c886631b7103de0158579015103ce1f6906d1f8d033601785cb03e200bc01580a9008200ec1c5937d0a1902a604480a906ea00ac02080190302361a054c02f23060cf2017c089005d020692187811f2e1c8c23d8e59222e498a03ac669024a12bc01091dd0e02425417480a9092d00be6e6802b034a00bc06690971b6d01662619207062a0c0c07b402f80b200ac03a9383034a12bc0728055003202046e585a5005e4b549e590910b3e10a421388fa810300ac02c9383034a01d407284af0e0a05aa03ac0592706020202ccdcd034a0164015808f212e36dc01581a5011e03942578705007603f420c81d9081a01d407980210cba2f1423140f3976a118c6b740758076076426581a5011e12bc6cc802123ba1c04174804680b300ac02a8dcb07523662017c823103a10b440f402b80ea24d466a8075053e0164015802f042a03cc2e58269029f0b3c16483b3058e0a7418983df25e103ce03a8215005e053c49a81a509020a7c02c802b003206242e8841f1f564f0458c842f28d6014402780f3097a467c7fb82cd02c60ee408881031aed062603a8215029e24d40d2805907fe040c0c4816b0952011a0c4c07500b224d40a78189064e374a0c4c1a5095e11045d787af0f561d443c28403000a0a4460d416b834a35ec0f08d78829f01d449a80cd8032362a051c4cb019a0ccc0e640758112028c02c8cd50ba2107c110802d00f201d406f805106d618d40d28441011e12bc6cc802908ea44d2051c08908fe016602c8935056e016449a8db700b24dfc02c893501460a4466b911f19b1028e07e8935034a00e410a93b30642106c57b80ab00f22c6400980ad0166072c13280a302020c3c2f392da820338948cf40818032363c1cf8d8c80b3016404480811b6e022404784af0902006401d80fd08320764206937d087601cc6658b8719b2406c3a78fcd175e4f846678463198d01ce20c803b081a112c0ec84e109e217441108fab085e01e458c946b00a2013c1b18439097a467c1b586951fee4fa403986568103022402c8db70112020412a4097a2f24f82040c0890902006404b80811b32372c98a82a30f1d025e044803b012e0c8421d841b276602ac07e914d0bd21314050821d0202046e0998e2482030a040808dd31b3a011c1228f9a8203023c257810106b636c478191390a722eba080c2811f36189c275409788364ecc055848100320404040814f1ae2025c6e54101811e04046e9901d1af504060f082c51e05028e2408019029e35c4026811b012f142c4c6407387720b32031d1790925016604481a4803305ac0c4806300e601f400c8101004e110404b8041248641243c581270e0e011c844805903e6037c1a740978312025c0b5807300fa006408080a300c6120411c80650a26074c04b80631cd6062c7934101812e05ac039807d014618fa04bc16b00e601f400c8063031209a404b80410b96040492187810f163e5c3838f8b246e4222080c18902d601cc03e80a30032025c02a916b2882172c134854d1eaa1a1c7ad4097831205ac039807d003209a405185cb038a45aca20854d1a9e1a1c6aa407382d606240398ff50146040402a809700c60da46db4101831201cc7fa8cd500e606247fa809700ca199a04bc06302d604040208073126a028c6db92430f021e147cb856d05221e5c04b847b02a2111a080c18900e624d40e28cd480e705ac09e807280c706242b8816b06ea01f400c81a100c60b5c108829303c6040414880871a2a0d9c790804701be1402149c18902d60dd403181e3038f41dc68a8717008e1a040e341e382d60dd403181e3042208e611c8d26842306240b5837500fa00640f180630146085c6a280870019078e0c4816b06ea01f400c806503c6084419b8f1e8423078c0c4816b06ea01f400c8065005e018c05184b701de05040c391c902a202ec21d91190b2e08420f1c18902d60dd403e8019038b09a42e58215251a0b241ee91bd00a20a72031c06302d60dd403e8019014606247a68d3d0282007c8e48f5b042e3c641a39141038a16bc38e8f550eb2170c277831703c6011a10bd16b0d4106fe83584c880cb2a0420f85c309de086c85387bb1f5e1622031c16b06ea01f400c80a3031232247a68c85096e018c78c93391eaa107c17d4063896e09a42e5821506ba0b3c16483dd00c6019431741999aa232947944189827a062410b81bf05260e1c0cc8f28870f06246e64293837e06240b58375042e3ca47b484b721de3efa0dfc189042e01246e64189842e3e7410b8189037e0a4c1b4ccd5194a3692149c21702d63e741ba41bf82d6085c02e83750312159431c804124861e047cb872308f635dc89d81510bb5062610b816b00320a4c1b48155090206240df436982d600640aa816b06ea0a4c10b8189871a0e440c4878f0f06476a149c21702d6006402e83ab06ea12040dfcdcb0b8206fa10bc13d02d6028c7ab83ad042e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ca462f82090c0201b47934005806e001401a807d03d60dd201ac037002e00640258035000a360c02f81c71d59017e0f58004806f173c0024035806a00dc025c005051e32940b78374806f00d4002801700323acc2b2803700fa02041ba4037800a006401a80171d66008c20a8d82806b001402093ed0e021e0c86b802301ca312c0a8909705be005c00c8035006e4ed478f4037800a0b7c01180e51896054c1ff868a806b008c0d29287211e044c11d86331e5204141334005806e00640028017006a3aac8a087170e9602a46c383770032001400b8035009500de00c8005002e00d475591410e2e1f240548d8706ea0154763822b217e4c7475a403580be00d403a82d91fea00dc9be82ac806b02449c1807522821c5c3e4871f00be02a40028375003202641538b89006a01ec72c40998b3a42fc76b409180ea450438b87c900be02a4002837500320b6475390bf26423a7203ac05f000a005c00c807501223fd474d4091806e4df45ef8eb080eb006400b80051d660a6474d805f01520dd45c4931d0c26011a02fc00501520cf200ec28f261a3632002c0e5003a017c03a91410e36426c002809123b209d404c80e51e764c6c0794091800a01d48a0871b21360394339805f003a02a40b18ef1263612fa002c07522821c6438191dd000a1c743ac87170e96017c00e80fd03020a3c98e8091019a49920c0c0fd00ea450438d909b00be4c6c0a7d31d008d03f603a91410e321c0c8ee80050e2e1d2c0728673003a104477a405f803a03940548017034a3684257828f22821c5c38c874b0e06477402f8005052e224c4478fb1085a0aac2ac4099811a150c0a48f2f013239ea079c08d0a8639ba048cf5121463cba03ac0171e3200760728075003a3c4c07980910ce63fd478140f380ea00747fa8075003a3c4c0208017011a011c77080f31e4d007603a80e50152069407e8091228219cc38c871b0e06426c8ee931b003a4df47818bc9033636c207ec0750152005c106801d26fa198203ac01701fa01d49c18fef03020a3c04891410e3a1d640a783931ede433498e8f38829f450438c870323ba0014072805f0e36426c38b874b029d06069c1801701a901d607e80e50152058c03a91410ce61c5c38c871b0e961c0c84d91dd00be00140a784111dfd053e2b58fb080eb005c03a8041029d01d631080171dc201d4794416b802e09ea07ec0a901fa4e0c0b580912282374c38b87190e961c0c1f391dc82d703f49c180a9002e36a46d385a507e503f602a80170032039407e828f012219cc7818419103a223c96a8f37053503f6054801701f9058e240868c829f3c8c0e18ede81fb01046c981c31b51033611d8fb08153005c00c80fd0152081c75540a980fa023c00b801927060c9c31e402f80023aca015c0011e35005e19380cd002e053c017802b015234fc242800104762e0c6ab85cb267d02a60a780a9005e00ac8b580011aa1033619380a92706053c01780cd26fe355a00bc327005600bc054814f002e03340068d3f22d6350200bc327029e02a4017802b002e4e0c6a38123095e000490d8d570e2e45fc2e583e1212a415a0a7c02b01fa005a054c02b002e02a407ec0e5070103de07284af079900be02a802f015101a67c79374805f00ac14f8067019a00bc07b832701fa17440348265008e34547ab40fd80923d7207bc29f00ce09a42e58068805f033410a802b002e4e0c9d9841b15ee13ec03c80130a0e00bc2b68291213a3dbc2d0823b25ea291a066c02b00030a4420a824f000a000431240a980560c9c05480f701fa003406640fd8056005c19380a901ee35142fb85d1095e048c2b6829101fa183c276937d0816007421d925f0fde1c3c11d8fcd182a164207ec291082a093c0029367266103de015801701ee048c257814f0ba2088420f807901be03f4012925f0e121c3c7cb909b02f20f141668285012600fc65a40fd81ee006401580fd029e107c11080790ba210bc0b1816b086208ec2428ef282d700ac0068ef482c7107c11080790ba251ac58c829f00ce00ac00b807d0ae21594497802d233e03ac059828102363e7472f414f8bee00aa07ec0730bed03de01580190c0e3c0c039800d1de101ce14f806700e502a607b82a9064e00ac00b9379001a02a207bc3270056005c781802501ee0b44037841502a634fc6ab824d19f903de015909d001a3d52066c6071a2d02a668b82d102a2054c9da8cf6814b09b42b040878642146c052933d1caa00be20d851b10be366c33e4017805601f400c808f005e021c0068ec5002e45ac7634017805608c400b40878056005c03e808f005e006406682690b96021c05440a39db644740f9851b0996311c05140a9803e41dc148871706ce435c06f80a91d6a481c99f84f51d81033600b802b003e00bc00c8049082a3b1a00bc017005e00ac00c800d1d8502ce16482cf07660faa00bc02b003201f4047802f016609a42e58017004e146c01c829f00d6313c0348421262a3e6c3c783e30f064cfc89a8d0a80d300e410a814e802f0a7c0358c211a12085416482cf061a0ecc00b829d00d20862059c02f00560064024839f1d8d00be015807d011e4dfc015807d011e4e0c017801f00320c9c20a8ed68153092c087402f805601f4047937f005601f40479383003202a40178481005601f40479383007a) (ReplayFast.packedGroup 6 0xac220856d012e39aa031c0350032012e0678542806b00ac01a8081006a018c02584af0056110403d8d768097001c031804b090200d40368bc50656366411e920123d901b600b806306d200aa025c06d006a018c02584af051e011c1e48017052e001c00c86670b86107c2778a991546073c2c4406d802e0a5c01a8063051e09e46cc804704a221ba025c02b002e0da201ac0070056005c00c806d005a012c0d2807500de024c340814b02c200d413982ef06ae0cc497880c107320d2c06e856e812739a414881530ed64b5a037c09d02664a3c0498c5b065601ba049c133276a16c43408e25096a3cb406983fb25220f5a037c06f1dbd01d602581a50bde00aa025c063009501b600b8007005600146668b9123fa34940368d13052e0a44242823b07124f740a584e7105e027c08a406d80de00aa003c06d00fa058c036800700ea0a3c00280170032024c6a490eb260a04c40a3823b1d12011c0a983c9012a0ca41c983bf083e193a049c06d000e01d401584af088201ec0498e91026243aa049c02b000e005c0cc406d805601d40368481010101b603a802b00da020676c81a480db001c03a802b095e110403d806d1db235ea036c06d010200ac1ff80930a8e011a049c02b0882001c0498dcc80db005c0368074812704948244081800e01d401580051db23362003c081000e120402f40078126020401580750b52159414783ff000a005c6a2930521d608ec0898131028e0a5c04c8891087e111420e8e7118da31bc0a992490306001c8b183450f8e13341e7866c8133051c09889371ffa403405b835510362274444888b01ce0d9432481ef1ce20f3c8fb4093810200ac03a800508820dec302809321d6051c0234093829e346a040c02b00ea02042408092810300ac03a808101270e340d24081805601d42b284af0882025c0408ed91aed0206015807501020ffc00b80930a8e01b2049c09300e902060158005002e02040d2802702550206015856500ea00142578441012e02041c68cc6810301d40028081005611041bd80190612001468d407580ea3fbc00b802b00ea02640028d2b21d63c8c08181311cd9026604c807481531ca42a740998132044c002801721d6349a04ccfef0056005c04c84411e3d026600b80051a4e43ac0a380470132035400b8297083e4f047fe82911121026601580171dc2097c62c8c57046d01d603a80171e5101d603a8481034a3e740154075802e3694015801706da018e8fe802b805601d403180a9051e005c04c841b26bd018e03180751e2600ac054c005002e00641478d3d21d604c414b80ed014f05844234099800a02fa03ac09900ea069204cc063005602640e98db6813312bc1478005002e00ec9be809915ee030c14b8893085a22642d681d319ad026699c803b26fa076a031c02b000a018c04c80a71a8243ac0898131028e052474080471ea2054c23d84af0a51029e053809900c601f4015800502c634ec8758147083a3cba053c09900c600ac0028605014e4c7469790eb026202a2053c605014e43ac0988147015339bc0a9847b0b01029e1628d168133018c0158005013208946a882251fde4c7400280a7083a34c2053c60527064c7400293391a6902660b580628123132c0c140638056018c6db807583a600aa031c28f000a018c0d280752706024426582c301520262048d38322364ecc0cb407580c6069400b801900ea024426582c3014e02a684e80b4814f005c04884cb0586026600293391aad024688d93b3018d01d601d841903b24de420684cb0586327c77f8ca12312084c231817a80c701d49c180912766132c03181d306e1024e1478017052e09fc105886e812301d49c184af051e001400b82971126024444c85a906dd0246216888e81031814667825b03ae4cc203dc15327c248349134075802e01b6147803e80c716a40c1403f852e0c940b2402b800a005c015803f011a011c0318d23260a43ac13a813102923b747338f1707da0d0c3a78729260d018e019937d00c643ac9d98321083614442258ffd014e29ac03c833b06c607fc00b8f2680c700cc9be806c807f00ac00b803f00c63fbc78b4063802e001402f8d25260a4ecc190841b1ffa01e40e0827a80bf01f4346403f8056001400b84af007e348c78d90eb0aca04c40a38e6700c6011a01fc03f044a00fc9c18005002e34a45c485fe807f120400b805f21d64ecc190841b0262051c21d844b1ffa02dc0538a6b008e01e4084803f06c60bcc80a810b00ea0c7c8098227066a0bf41a980ae80eb01e425780170a96237c2ca80930e2e42545d78f2880bf001400b8d2b1a262e24679847b049100ae00b802b00be3c6401d937d00da005c84e8f1e80db005c00283271a51017e00b8da5090200ac00b800500be01b46918c55068e15b42d0892f0496399c195804680db2bdc5c8819b071215b414885a080bf005c01ac6071dc100ae00b8035034a00ac0028017000234ac84e8f22806b00d4025c0171b4900d600b803500020ebc7364035802e00d4015801718ba00140008d2b18ca4ecc20d84e9093e0a5c13f826f261500d60028017006a3c6420d84191a56344c1048d28806b005c01a804b00761034192843b09b611ec0008e6c80973c6c7338565125d00d609184af002e3c6401d840f006a103201bc601008d00d62658c5d1dc2)) (q (ReplayFast.packedGroup 6 0x6c0258fdd1f0612cc165404b86ba19e49dd84a1076e18544988641058e307200ec0010032019c0b084271091006e01b801b075e022a00dcd771d0a47f473e40198096006c00c80370002007200cc2e10031006e00d8019000e000457b93b30642139421d8037013a01346548ca71ed63c1c40b8123004a0d3403f8f99008e1c440a8825d0ea2044426d834108464ca200dc0070032464487440198002006c02c8f59000201b4013807b25be164c38080190476091c3c18113076204142b9407ba3fa352a036c0011b8e425c66d4059a76a0544000801b006e3d64000802721f6354a00dc01b010d00fe8e18f248037001c00d8359013a04d49da802d1c4a0aec17193cb0622035c05c91c1033e06e4226401b800e027409a91fb276a00b471282bb27960c4406b80b9033e011c1c193dc800f001c01f807b00da011c000801b00de022c02c8e9280db012c036408b80023daa041c0011aa501ee7f7806d806e001c03682410002164c6a9406d807e001c000807b011a023c120808b00da3dd474b84af02a6187439b849480db001c000803f00f602340478241011635c4041870f21360244257806c8123000424a8e8b0cd218043e084cb27663a0a045cf3d1cf212bc23d81ab09b6022c79a408f800237646e38d7d1b6612bc02c408d80f600fc003800100ce427401b8241008e0f2409080830e1e426c0bb817308de41247ac407b807e001c000807b1b9e09041d880471efe000403780830e1e3f347b58baf087611041908f5880f701ec01f802d013a04d49da82bb02ce02e417180d7237e472c038407b81be01ec0008dcf095e120401f800700020904998870f008e426c1e483b102f101ee06f803f000e000407582bb1b8e01ec79e83b10792020c387909b00de05e2045c43b064101b66e3807b074e3a2a01fc001007e019c0b08007053e0a5c02fc287108d00fe0998ffb00be481c01f800680bf001c14f805f25aa3cdc14d813300da4f2c1438001108e20bc0b68f6b1b9e03dc6a9405f8116106c02f408b80da021e00080371ed602068fe802a807f0a7c143803e80f73dd412d8dc6803b00747b5407588362072037c4af1ed501b60a6806d02c200040a58dcf03523a4a036c007053e4ed42cc806d05c640c2036c007053e0a5c0a58e250b324ed409d82bb27960b8c192827d01b24a44036806f02e20a1c4a9406f94aa11ac52d406d853e0a5c143892080cf054c7494063888216e202fc133005a0ae4a34405b88b20344119405989261df424a404f8046312a003c017000e022401bc0011b9d001e003801b80023dfa003c007002f000479540078092001c000801b002e3a0a00dc01b006b106c9d180011d25006e127801a805f3a4c6a9801f23c9006e0008593074e340200cc01f00b5001e00380010032006c015c0011eb1006e03393b3213a132c274801b18d23c9424f84af024600da00dd3830836085403c8013010e167c65981008033001c033800100323bdc78e92710e123e5c00d94531ea5006e77b8c9500fa12bc091801b1ebe0ff426988390c0204cc79a401b805a027420f82210ba23eb48cf80a102360a04059401980ce0004795909d08364ecc016809d00fa01cc08685e9074a013c127821d02364e12003c001000e34b478e82e109e63c92003c0190002006c0038d428037000402c801b000e12e46a5401b800212bc09184f31a72098c300933109961c3c5088fcd08a900660008019003a0b8400d401d800213cc6a9401b9a962eb478040199dee2eb46a14017849e0e9a003c0e5082d001610790d90a590006003800106ea074c00c8007002e3aba000c0070032000400d801d011a001487581311fea396423d823f204e3a72002c01b003a02340008007000a0064683804b047e396200ec01b0002001c00c801d21d604c40a38e59047e011a00ec01b0002001c0028017003234442d4801d1a12492422087c706c242fc98e8d06803b34442d480330306132c0ec864b1a1d006e0008481000e001400b8019011e0a5c01581d319922bdc6c384410036396411f8d8505de36b400e401b8032001c0028cc9011e0a3c00e809d15ee00e42e184ef0436107c2ae801b0a320774550402b802e0a5c003808f007200041478481000a00640e98d8f19920ce42b285a9005e361c220802b05de00d472c847b2296452426584d1031e487c6c640358032005c0038001000a074c6c7802f1b0e0ce46648035011d00ae6c7833904fe0dfc0158a3c806b16a45d8828f0306492426584d10f8e1d546c690bf21560ac410d8d850cb20f1409982ef072a0d2408f402f8032001c6c785a9000a332404893b28003001c00280170032341400090eb0262051c72c8047005e3acc7fa860b1d3500be00380190002001400b8d0521d604c472c847b028e011c089856505aa3aac20d860d14d5000600c8007000a005c682808f1b0615b40178e5908f600047598af718fa3aaa017c019000e005c6c1808f000a341460b8481005e2bdc19585ef1d5500be00c8007002e00bc6c1402b926e40345214007800e15c400b8019006a00cc046806300560a5c02f806d051e01bc0a980a680df15b47fa812f1cc101b60238e69011612442b682910686054c08b823b032645448ab80a90e9d00ae0318007006a00ac257844100da01ec7fa84891cc501b600b8063095e) (ReplayFast.packedGroup 6 0x27e0008ce6813300047094097800237e204ac0011c7d024e0008cea81230004715408f80023902046c0011c89022e0008e4c810f00047244083800233b2040c0011c9501fe0008e2c80f700046fd40758002383a037c0011c1901b60008dee80d7000470840698002381a033c0011c5101960008e08802f00045fa4015a4c21c3c84d8016801f005400780b880c319dc9bb857c80b7016402785a3085e16bc00084b51c8901660008e16809f000471a404d809e01640268001053e0a5c144805b1c6e01843e48fd1040638a2030c7d506f9017e2e68aa880b7107c144829f26bd0166027804d00be000402c8e39000238dc14f805b0b8e38f414b82a11c0e018413982751c3e0f2c6b34061851221ba02fc001009e016471c85c300b70a7c14b82891131016600085ad053e38dc20f829703d9013e0008ce8809b000411d804d260a09046b3404d84764c241208cd2809706fc0c3404188360cba01fc4c7094500f62b282631f6d00e6288822f141500de0008e46805f12bc08c4023804a008a015c1270339008e13084d300d2021200ccbaf210242fa00bc4af00c1002e2d482b121c643d2003d31b215e490a002c5a9217e4bbca164001800e0014015801f000246ac79540058056001c002800b045a00042e581f11e0e050c7bd40078002354c002800b045a001c20d832101de0cbc9bb8c7300ea127446b400b80023d6400b802b0016007c921878b0e2646a40008007000a00ac0058017216e049c00f92430f161c1c89080df256207cc00c80230e26468c7724023869e011a00cc00b0056007c00b92430f161c1c95881f30f023e5c169823b000a172c9cf82c8802f002c0158023002e0104000802e802f008c0158005000e000400b8f53068e3c7425b8141052e00f48e48e830032170c27783170a063cd200ccf6500323d7a00bc023001600ac0008f6b000e001425b81410072007c02d801723361c0438b91212562037c0f98201048200dc82385c309de10ec8c580f523621f4a01ec141013a16c48e940378a8a3e2a011c0011eb2008c015800b00aa00140038001001a146c8d286a11e01008e00380050b96002c0158055000209a410b916b1ea651047b88f77016215341af853f007205f41f280a322763bba00cc2bd0c6e226a005c0011aa600047ac802b0046002c00c8441006e44643c58713265a005a01bc0011e0d008e0008f5900023dac011800b005a001c342803e8047002c016800701de006409e80050002371c6de8d9f1b5612dc0a08685005247246ea8ddb017613542db843b0046101a005c0070032001400093fd0016022c0158f59000e00142e58001088244643c0878b1f2e1c4c0268f0722e2011c1f284992756061200cc0011aa6001c09e8001007a012c240801d0a2600dc77790b70031012e002803d000e019401c800100563d6401fc00701de00140008027007e12dc0a091c9017610ec20187810f163e5c38981af002d00f600381c5000900ae003813d006d00668c38f1c800b013c0008f7f005600149c180370002017c0208019005f005c8d68f06803300ac9c18419000e00042e894630d6200ec0ec84f101163c1c7c182610cbe043c43a88e3050a0e3c811804b0d12087c7d74005806e01640028001005e3dec00c8016805f000411a8d2c800b00dc01580070002017c0178f6b19523dec0028f07007a011c1318669024e423c88e90bd0e2214942909424807b4d1c1e0803c805f00ac01b805900be001c00f84b70cd617e42d18659005d017e041805980023dfc02c80011b9e08d479540598002001c0158059053e01ac20d946306424ddc9d980670d120a9407c80ef266a1a4418f847307ba1a5c215805e80cf0004003802b053e01ac20d946306424ecc1f282a501f203bc09f81850bae4cd4348831f00f24acc1dd92c7072e0afc02fcb051f05016684e802b8056013e09e8006805700ac0008f7f006e013c01b800100b2017c7b18d43003e001c25b81410e160ef202fc0011efe017c16e825b0e12411c3c68083240a419a02fc049002d01660008f59006e001c25b814101de42a40c3843b02a203ec88c404fa72e022a025c8e50aaa1acc3558aee807b00f42f18732807b00f414f806b07ca09949a3813f05de137c3298683225a114ca1540358aee1eba017c567049e4212011c7890dee366428f8dd0803b03bc01c813f01d20bbc2538f0d017a0d4400a83c70c3608641ec94050309006e09f82ea8033007c88a82010a81001e00380011da9001e00c800700360004037808b010603943828e9280373fbc00c8007006e00040174007800e006401a4007803200040338161000e006c041802b01ca013a00dc41f0002019c4244007800e00640b08089052e0004033805f002d001e00380190002019c0b0804b0036171c011401b8002001c00c81610036019c01b80810116462c00e404b803200040338161009610b4424404b810e0004003801902c2006c03384b5003b3e0c426801d10a640e42c4401d8d561a94427935710a1006e003801902c2007400d85c70002019c011cf830966212a00dc01d0032000403381610036012c04180e51896008c7ac404b800243ac0a4806f1095006e00e84cb000e0064000801b006e0204045804b0b0e19e434080b11fba18b47c1404b80021284252843b0226440c7ac401b8002))) (q (q (ReplayFast.packedGroup 6 0x55c02c4009801600cc04980210176007c05c804524be1c443b18111001200f42678111008a007c92f870f1f9a1c343818123095e005485c8e5701ee00ac5d783a303ea07f402184790879002604980210176002c0228033017203dc05d856504c2007c022925f0e221d8c02b874100120bdc17a81f503220f4482e81ac801302ec022812300120e8c00a40578cca135c2bf4009803e497c387909b0e1a1c0c388874102460984070800900ae07f41e8877b0ef20be425781750196038c32d847922e9038e92f87091fe6048c13080e308864b9a071c26108ee1bbc0ca81a30f86199482d4045811a025c04a809100b21064a314009801201140fe831b0359011602283d081c30c8c0708932801702e40198565004202ec049801f222a096c2d49083210a1c44386865f0ec61d643a087030af603cc005907b056607e4157828d0216039c0d6800900ae039488a87110eb216a415981f90e1a1c0c00f80570646096c157828d0aca1d0483d80f3210a197c84183d30ef6038c17c40e7803e0c6c07480e70df103a618d82e707a5002e01980b90b52008405d825b0aca024c88a87110ec615ec3a8800b09821042005c033017216a401080bb04b6159404991150e221d8c2bd870d0f0a007c842866500161ecc07440f3851607dc15740e985121ee492184dc801702e401985650b52008405d8093222a096c38887db0eb2007c84288110512002a073c0e12655037e09f83e504ca0bbc26f934702520f0a019c08f004202ec019851b045a02440068441278e0162019c021017602e4049809502be198c02c878f0b961e0c89b809103e2024c05c8021017602540af80590f5a025c331878f21ae172c0329171008e09b41f28432804300848a180210172001400c80930212022409e81050206490c003878b008e1c1c98c90b903f201ba010c13d003202e40028093028e011c08180890066041406f810901ca4c6c39b87390e7a1c0c86d80372706076403784cb004207e4243938681bf02e400280190206024c0448105028e001c02340db9fde02ea06ac02527e5034e38887510e82064c0d8404d896a19e402640d18402033ea1a924280ff01fc7f282e50a7a03440fd8a20819b0124084409f804e007c04f40a584b6356484240838b96029202fd38300810136083823b28bd010699080330112433a018c05f095a023405c810f009a02ec01894630082023c02480910836106404980950a66036c032404180be12b404680310172013405d84ab06e6011c125861701b20104134806522e21c443a8899706822faa020c3f10ba6518c1cd858d0b92112436686e8806302e402680bb095a023402f80590062023c2e380410476095c2c6867b008d010602c804d0176010404990c9211e025438687852486015611680908083013405d80411502024404a926d0376011c18c8064806302e402680bb095a023402f825b00aa024c54080950272142c048830508364ecc190803108d2119c055861f124e141c594405584b616a42b2801f00a9017e257809680ab05fc88a404d8032001404740358112026200cc0b901124c2409e8019263e00d402a8fef009a09dc023823f01b100d613b823b006a011a00cc27500ca09dc0238019047600d67f7931f01fa06cc0744019803207e4049401985120a5c13a827710ae0b6c44683c9012d001600280350b5209ac00281a1006a020c00c805f099613647f6809e80bf00142c1803581120162002c131025600640028035019e017c06680d12876037a066c05f003200d40678005026204ac49a8099287603a202fc019006a033c00281310256017c49a81370132011c09284af04e1017e06a8035a63e00d4095801900be034c12c80e680bf00d402f81310256046c066923b01e5033609880070255017e01a85a9000a04c409980ec806b4c7407d85a9053e0014098812b0032020c06880cd01be00d4035829705123f0c02f8f0281f716a414f8005026204ac00c813701060344066829704860a247e18f0300be01ac9e492ef173d0016002931d00c9001600280fb01ab022406a40fb926a0162067c0fb126a0332002c13102560064067800501a5033e098812b048600140679383045202c2099d2cb015d04be259808c803300640978131827a025a054c5a50b4e020200ccfef009e43ac089813d028e04c40448133088200640548e59018e11ec0a24133815e03b412c8098803312bc2b28441026603a400c80f2826711ec915412f8256159420d9305047612bc22e862082573fbc0274083852a020c2c78064810704ac06680832142106404f412b8836107c03f90a11e0500d632f803509610006000851c82430004241411f80020fba08dc00107ed045e00082f0822b00048ae411180022fba087c00117e1042e0008bf282130004717410580023862081c0011bf903f60008e1481f7000467140f58002389a079c0011bc103b60008de281d700046f640e98002377a073c00119b9037e0008ddc81bb00046f440d98002379a06bc00117f503560008e0081a7000467240d180023812067c0011c0503360008ce0818f00046f840c1800237d205fc0011bd502f60008e36817700046b440b98002390a05bc0011c3502d60008e50816700046ff40b18002388a057c0011c3902a60008df2814f00046fb40a3800238ca050c0011c61) (ReplayFast.packedGroup 6 0x6405d80930012002c05c40078076001c11785110a2e42cc20782ff16720bb2003c007009d002e0af80fd17be07c40344007800215c401980b90836142c59385ab0b5a0164190844b00024ecc27284cb15ee106c07880190176005c04680650cde020c25d80250b1a2cac02381170476034c5334003812a00042e585c7000e028403380030146142c31b84ad0016003c21693351651003e000800b0b9602642e38b1b00fe2d72005c0710a2d001e00085cb003202ec003841b0126002401580b8800f00042e38c730076030c20785110b0a00042e385cb003202ec00380b7016a01d431b825314d1001e00085c70b96006405d850b1f362ca431b8f2d04a601aa002c019009a02ea001c001003202ec0498009005500060018001000e42749bc8093003e02e400280210129001604b8003207e001a000c001025602ea001c00701b6000c002804900b1000e0028003006a026400680ba800b024414f80070006004c00584b702821a140778051220e035c3b98005066a4d7400790d28017004c00180070172023c00d800b003a008c14f800100b6036c120807d004e011401491b1250600bc10d82230ea63ebc0e4814b209e0a0c52c808c805f00b49d3833f00ee100424d800e80530dac10d90a100c9009e03d85630101008e213801d803610bc20f80948017029c25a80db004e00dc04385a90015006e06d82410036173404a401b88560a7c2ea841f25861c443b188d928be04bc32c80b315e2040a009c00701b6024c013808f04b6306488a40078002013a002c4b7220e05040778187076a06f401683e920d605a416090f9013606d41bc40038006024400280bb009204141278139016d0016001800101123fbc07e4003800602ec047938b0121000e0958001800202ec09e80130a36006c0018093000a001c01a80c10b6612bc85d8701212a1f2489880af263a04549fa40058026006c0018093000202ec09e8089020a040c06881088007006c00080bb027a0814875931f022600140818109017e11ec91892390f4e000c7c9811e800b000405d90eb02264c7c102801b002604f40028023003a19a407a4023818202bc01780ec803b134401882b48037000405d8009044a0102009c0010176004c01b800700be0422003c001017604f400981030112041400d806f263a011c00e80070125007600980010176006c037931d008e4c14045931f047606cc05f401b8882000405d813d0026040c2578089020a00a400d809301924c7c0d380be803707e40674013800202ec002813d001202cc10290eb095e03d408c81208003002400080130036007402e8090803b004c077800127fa00b400d841b06420a94018946308764ddc0868c730bd211cc07f8023015210ac030401b8002004c066803b001203e420d8321276603bc01b946326ee02ac0458c7303fd004e047801b00760004240800908364ecc01880730156004c059807b0a16169458d842b164d004e00d80090002120403981230026007404a402380ea03ac01282610a29007605c802300c9004e9d9803b0836120403980ab0642114c018829f00a60854009807917ce167c28386cf01ae02c4080811901b9006e04880490003031406a80df00020024048801d049e015c0328059088203bc016848109b248cc1d087890226049c06587631e1a027489d8f87025a45540ae815b078e458455f9147031a006c25d8f44803b0304063806300d9000606280d501be093c00082d30181000606a848100020074004400181aa037c1278481010a144c0aa809500020e14048408581aa037c1278093013e02142208090810b02140939047015d0216042870d0f0a490c04840df81aa042422080df208d03560478009018a035404b83212766106c077807926ee016480a81f30996096c8aa85b50f9615f43cf854b0a6e025206ac08d018a00ec20d8321012e03bc54084bb00f229fc9bb833b08e503168fe809100b2037c070808f09964cc438880c52706035403240c5a6621c443b180c500120c8421d84db08464ebc04340e1a7660022064c11302460322009c1b70025037e12782410209032687580ba818b096c7d44017821e005c2fd40bd8a7e40e494f852a814f107c25a85cd085d02962b1808c80af015c04b8051896e01441858311028203bc869818703be149c0b4405780ae03141ff80510a4e029c0ef81e708820b4c11d90d3014a03241644057818a0ffc0288527017a077c86981df00f64fac02b40c5818a02f406cc0cb216d02f6185830706260c4405e841f09fd031606280a70197047406c40a7805a0144185830706260c4405380ef231a086407e91c700d10316028830b060e0c4c1888edb216e1354053806901de0862038c07106420242038c1e503d201440168a6300e1029606393c70181015e028841f215a02ec063912f0181011620f830b060e0c4c0624043845a172c049801f017202545ef802103e201b2006c00d012100f625084090b1100ae0af80fc8043198c8b381d4802b006400680ba801715940524009821600cc0498021017602e400480150016019401e8097024600aa01ec01f0b7a011c08785710902037a015c01f0cc643c43c7400b8016016200ac00b0066008405d8065012a01649c181570121002605c8033004202ec1808021017600cc05c82090016008401980090176)) (q (ReplayFast.packedGroup 4 0x29c02d80a48013001c004800b8006146c00a80008013001402780070006000400c80bb00b20024540800a8013001402780070006107c01680010b860024277821b0c8e15748d881d1002200fa004c001003202ec18e8064800f000c02a8000800b0004001822d0a36006405d800d01260004001822d001202e4048804f00b2000400c80bb0006170c0268fb5011a01942d784ef062e0f2c0234003800e002400080190176003c001800701b20b4c00283ff0a26091c032400f800e000c00080190176002e8fe8096800f013c002c0950016001421784b5001e02e4046850b0b5600e45934005884e000c0058005001e001a002c0050001003e005800307fe000400c80bb001e1084026850e801f002c000842f096a0f52005c42b001e002c00085c7085212942509335015a4ddc239400f801e00042e385cb0d020fe49ab90390a920232007c00b005a00042e385cb028203bc88387730d02012c264832d0259002e05c80030126000400c80bb17da1e3c331809480070004001800b0122446c83c844f232213940ac842d0941002e00180910002006405d909d001612dc25a804318e6004c04683f90aae003a009cc410001003e04683f90a55002e83c8001007a000433c8c73000f02f404640038006025404880070016106c217400b8002) (ReplayFast.packedGroup 0 0x80190176001c0018005083e170c005800909021ac402c80b9012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28024 : (runProg 6 (evenMask 217) (s28024,get4 s28024 0) p28024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h47 h72 h74 h85 h102 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s28024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5370,Z1008,Z1008⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6162 u71 71) u119 119),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u57 Z2948 57),(R Z7083 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4809 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z5505,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2329,Z6548,Z2329,Z2329⟩,⟨Z3204,Z7359,Z3204,Z3204⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4888 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1381 91),Z5748,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2590,(R Z6777 u119 119),Z2590,Z2590⟩,⟨Z3352,(R Z7555 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z819,Z5136,Z819,Z819⟩,⟨Z1530,Z5872,Z1530,Z1530⟩,⟨(R Z2779 u38 38),Z6932,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,(R (R Z7847 u47 47) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4746 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,Z5398,Z1034,Z1034⟩,⟨(R (R Z1868 u99 99) u108 108),Z6312,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7123 u47 47) u71 71) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4826 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,(R Z5542 u36 36),Z1202,Z1202⟩,⟨(R (R Z2376 u102 102) u109 109),Z6664,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3264,Z7405,Z3264,Z3264⟩⟩,⟨⟨Z685,Z4952,Z685,Z685⟩,⟨(R u27 Z1399 27),(R Z5774 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2651,Z6805,Z2651,Z2651⟩,⟨Z3401,Z7674,Z3401,Z3401⟩⟩,⟨⟨Z883,Z5175,Z883,Z883⟩,⟨(R u27 Z1558 27),Z6018,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2831 u39 39),Z6972,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4766 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1098 21),Z5426,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2128 44),Z6389,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z3102 u108 108),(R (R (R Z7164 u47 47) u71 71) u111 111),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4847 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1242,Z5596,Z1242,Z1242⟩,⟨(R u57 Z2497 57),Z6706,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3280,Z7447,Z3280,Z3280⟩⟩,⟨⟨(R u74 Z710 74),Z5076,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1447,Z5807,Z1447,Z1447⟩,⟨Z2681,Z6845,Z2681,Z2681⟩,⟨Z3495,(R (R Z7724 u47 47) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z922,Z5199,Z922,Z922⟩,⟨(R u91 Z1597 91),Z6080,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2896,(R (R Z7022 u47 47) u111 111),Z2896,Z2896⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4792 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1114,(R Z5465 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2224 44),Z6478,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3173,Z7314,Z3173,Z3173⟩⟩,⟨⟨Z570,(R (R (R Z4865 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5693,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2570,(R Z6734 u71 71),Z2570,Z2570⟩,⟨Z3308,(R (R Z7507 u47 47) u111 111),Z3308,Z3308⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5097,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1505,Z5849,Z1505,Z1505⟩,⟨Z2698,(R Z6886 u71 71),Z2698,Z2698⟩,⟨Z3568,Z7765,Z3568,Z3568⟩⟩,⟨⟨(R u91 Z967 91),(R Z5330 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,(R Z6126 u71 71),Z1642,Z1642⟩,⟨(R u121 Z2932 121),(R Z7057 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,(R Z5375 u36 36),Z1016,Z1016⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨(R u57 Z2952 57),(R (R (R Z7090 u47 47) u71 71) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4813 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1152 21),Z5510,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2342,(R (R Z6552 u47 47) u111 111),Z2342,Z2342⟩,⟨Z3208,Z7385,Z3208,Z3208⟩⟩,⟨⟨Z647,(R (R Z4892 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1385 91),Z5752,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,Z6783,Z2594,Z2594⟩,⟨Z3372,(R (R Z7560 u47 47) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z827 u72 72),(R Z5150 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1537,(R Z5957 u71 71),Z1537,Z1537⟩,⟨(R (R Z2800 u102 102) u117 117),Z6940,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4751 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5405,Z1038,Z1038⟩,⟨(R u104 (R u103 Z2043 103) 104),Z6336,(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7131 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4834 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1212,(R Z5547 u36 36),Z1212,Z1212⟩,⟨(R Z2381 u102 102),(R (R (R Z6684 u47 47) u111 111) u119 119),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3268,(R Z7409 u119 119),Z3268,Z3268⟩⟩,⟨⟨(R Z694 u10 10),(R Z5017 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1403 27),(R Z5780 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2658,Z6825,Z2658,Z2658⟩,⟨Z3446,(R (R Z7679 u47 47) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z898,Z5180,Z898,Z898⟩,⟨(R u27 Z1565 27),(R Z6030 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2863,Z6979,Z2863,Z2863⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1102 21),Z5441,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u74 Z2150 74),(R Z6394 u119 119),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z3112 57),(R (R Z7168 u71 71) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4852 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1250 u72 72),Z5660,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6716,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3284,(R (R Z7474 u47 47) u111 111),Z3284,Z3284⟩⟩,⟨⟨(R u74 Z715 74),Z5083,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1476,Z5812,Z1476,Z1476⟩,⟨Z2685,Z6871,Z2685,Z2685⟩,⟨Z3517,(R Z7728 u119 119),Z3517,Z3517⟩⟩,⟨⟨Z929,Z5281,Z929,Z929⟩,⟨Z1620,Z6088,Z1620,Z1620⟩,⟨Z2900,Z7026,Z2900,Z2900⟩,Z3811⟩⟩,⟨⟨⟨Z181,(R (R Z4796 u8 8) u72 72),Z181,Z181⟩,⟨Z1134,(R Z5470 u36 36),Z1134,Z1134⟩,⟨(R u44 Z2230 44),(R Z6488 u119 119),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3178,Z7337,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4870 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1331 u10 10),Z5705,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2577,(R Z6742 u71 71),Z2577,Z2577⟩,⟨Z3314,(R (R Z7517 u47 47) u111 111),Z3314,Z3314⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5101,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1509,Z5855,Z1509,Z1509⟩,⟨(R u37 Z2712 37),(R (R (R Z6896 u47 47) u71 71) u111 111),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3579,(R (R Z7834 u47 47) u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u91 Z977 91),Z5335,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,(R Z6146 u71 71),Z1648,Z1648⟩,⟨(R u121 Z2936 121),(R Z7064 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5379 u36 36),Z1025,Z1025⟩,⟨(R Z1762 u97 97),Z6280,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 Z2973 121),(R Z7094 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4817 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1164 21),Z5524,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2351 u38 38),Z6560,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3233,(R (R Z7389 u47 47) u111 111),Z3233,Z3233⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4896 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1390 91),(R Z5759 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2641 u99 99) u119 119),Z6790,(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3378,(R Z7566 u119 119),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z833 1),(R Z5154 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1547,Z5984,Z1547,Z1547⟩,⟨(R Z2805 u102 102),(R Z6944 u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1044 21),Z5411,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),Z6358,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7135 u71 71) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4838 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1225 u8 8),Z5574,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2451,(R Z6694 u119 119),Z2451,Z2451⟩,⟨Z3272,Z7430,Z3272,Z3272⟩⟩,⟨⟨(R u74 Z702 74),Z5026,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1423 91),(R Z5785 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2668 u36 36),Z6833,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R (R Z7692 u47 47) u111 111),Z3458,Z3458⟩⟩,⟨⟨Z908,Z5184,Z908,Z908⟩,⟨(R u91 Z1580 91),Z6044,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2870,Z6988,Z2870,Z2870⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4782 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,Z5452,Z1106,Z1106⟩,⟨(R u74 Z2162 74),Z6450,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3132 121),(R (R Z7172 u71 71) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4856 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,(R Z5664 u36 36),Z1254,Z1254⟩,⟨Z2553,Z6721,Z2553,Z2553⟩,⟨Z3294,(R (R Z7479 u47 47) u111 111),Z3294,Z3294⟩⟩,⟨⟨Z724,Z5087,Z724,Z724⟩,⟨(R Z1495 u85 85),Z5816,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2689,(R (R Z6875 u47 47) u111 111),Z2689,Z2689⟩,⟨Z3524,Z7756,Z3524,Z3524⟩⟩,⟨⟨Z933,Z5308,Z933,Z933⟩,⟨Z1628,Z6098,Z1628,Z1628⟩,⟨(R u104 Z2904 104),(R (R Z7030 u47 47) u111 111),(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3817⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4800 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1138,Z5478,Z1138,Z1138⟩,⟨(R u44 Z2239 44),Z6512,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3187,Z7347,Z3187,Z3187⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4875 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1353 74),(R Z5716 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2581,(R (R Z6746 u71 71) u119 119),Z2581,Z2581⟩,⟨Z3319,Z7525,Z3319,Z3319⟩⟩,⟨⟨Z789,Z5112,Z789,Z789⟩,⟨Z1515,Z5861,Z1515,Z1515⟩,⟨Z2753,Z6921,Z2753,Z2753⟩,⟨Z3602,(R Z7838 u119 119),Z3602,Z3602⟩⟩,⟨⟨Z985,Z5340,Z985,Z985⟩,⟨Z1652,(R (R (R Z6150 u47 47) u71 71) u111 111),Z1652,Z1652⟩,⟨(R u121 Z2940 121),(R Z7070 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,Z5386,Z1029,Z1029⟩,⟨(R u104 Z1856 104),Z6305,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2977 121),(R Z7115 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4822 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z5532 u36 36),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨Z2367,(R (R Z6654 u47 47) u111 111),Z2367,Z2367⟩,⟨(R Z3259 u119 119),Z7396,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z675,(R (R Z4900 u8 8) u72 72),Z675,Z675⟩,⟨Z1394,(R Z5765 u36 36),Z1394,Z1394⟩,⟨(R (R Z2646 u99 99) u119 119),Z6800,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3385,(R (R Z7647 u47 47) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z859 65),Z5162,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,(R (R Z6010 u47 47) u111 111),Z1551,Z1551⟩,⟨Z2819,(R (R Z6954 u47 47) u111 111),Z2819,Z2819⟩,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4762 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5417,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6378,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3074,(R Z7160 u71 71),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4843 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1231,Z5580,Z1231,Z1231⟩,⟨Z2477,Z6699,Z2477,Z2477⟩,⟨Z3276,(R (R Z7439 u47 47) u111 111),Z3276,Z3276⟩⟩,⟨⟨Z706,Z5061,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5793,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2675,(R Z6837 u119 119),Z2675,Z2675⟩,⟨Z3471,Z7719,Z3471,Z3471⟩⟩,⟨⟨Z914,Z5189,Z914,Z914⟩,⟨(R u91 Z1590 91),Z6058,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2880 u40 40),Z6997,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4786 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1110,Z5460,Z1110,Z1110⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6471,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨Z3158,(R (R Z7302 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5675,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2560,Z6728,Z2560,Z2560⟩,⟨Z3302,(R Z7484 u119 119),Z3302,Z3302⟩⟩,⟨⟨(R Z747 u47 47),(R Z5092 u36 36),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1500,Z5840,Z1500,Z1500⟩,⟨Z2694,Z6880,Z2694,Z2694⟩,⟨Z3550,(R (R (R Z7761 u47 47) u111 111) u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u27 Z941 27),Z5321,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z6114 u71 71),Z1635,Z1635⟩,⟨(R u57 Z2916 57),(R Z7034 u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4805 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1142 u85 85),Z5494,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2284 37),Z6520,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3198,(R Z7351 u119 119),Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R Z4884 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1377 27),Z5737,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2586,Z6773,Z2586,Z2586⟩,⟨Z3331,Z7530,Z3331,Z3331⟩⟩,⟨⟨(R Z803 u8 8),Z5131,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1522,Z5866,Z1522,Z1522⟩,⟨(R Z2774 u38 38),Z6928,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,(R (R Z7843 u47 47) u111 111),Z3615,Z3615⟩⟩,⟨⟨Z1001,(R Z5353 u36 36),Z1001,Z1001⟩,⟨Z1656,(R Z6154 u71 71),Z1656,Z1656⟩,⟨(R u121 Z2944 121),(R (R (R Z7077 u47 47) u71 71) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1011,Z5371,Z1011,Z1011⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6165 u71 71),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u57 Z2949 57),(R Z7084 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4810 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1147,Z5506,Z1147,Z1147⟩,⟨Z2332,(R (R Z6549 u47 47) u111 111),Z2332,Z2332⟩,⟨Z3205,(R Z7360 u119 119),Z3205,Z3205⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4889 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1382 91),Z5749,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2591,Z6779,Z2591,Z2591⟩,⟨Z3353,(R (R Z7557 u47 47) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z822,Z5137,Z822,Z822⟩,⟨Z1531,(R Z5882 u71 71),Z1531,Z1531⟩,⟨Z2790,Z6934,Z2790,Z2790⟩,⟨Z3633,(R (R (R Z7848 u47 47) u111 111) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4747 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,Z5401,Z1035,Z1035⟩,⟨(R u37 Z1885 37),Z6328,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2982 121),(R Z7124 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4827 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1205,(R Z5544 u36 36),Z1205,Z1205⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z6676 u47 47) u111 111),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3265,(R (R Z7406 u47 47) u111 111),Z3265,Z3265⟩⟩,⟨⟨Z686,(R Z5013 u36 36),Z686,Z686⟩,⟨(R u27 Z1400 27),(R Z5775 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2652,Z6819,Z2652,Z2652⟩,⟨Z3403,Z7675,Z3403,Z3403⟩⟩,⟨⟨Z887,Z5176,Z887,Z887⟩,⟨(R u27 Z1559 27),Z6020,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2859,Z6976,Z2859,Z2859⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4767 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1099 21),Z5429,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2129 44),Z6390,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z3103 u108 108),(R (R (R (R Z7165 u47 47) u71 71) u111 111) u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4848 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1245,Z5605,Z1245,Z1245⟩,⟨(R u121 Z2516 121),(R Z6710 u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,(R (R Z7448 u47 47) u111 111),Z3281,Z3281⟩⟩,⟨⟨Z711,(R Z5078 u36 36),Z711,Z711⟩,⟨(R u21 Z1455 21),Z5808,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2682,(R Z6846 u119 119),Z2682,Z2682⟩,⟨Z3508,(R (R (R Z7725 u47 47) u111 111) u119 119),Z3508,Z3508⟩⟩,⟨⟨Z924,(R Z5225 u36 36),Z924,Z924⟩,⟨(R u91 Z1598 91),(R (R Z6082 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 Z2897 104),Z7023,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3795⟩⟩,⟨⟨⟨Z175,(R (R Z4793 u8 8) u72 72),Z175,Z175⟩,⟨Z1115,(R Z5467 u36 36),Z1115,Z1115⟩,⟨(R u44 Z2226 44),Z6482,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3174,(R (R Z7315 u47 47) u111 111),Z3174,Z3174⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1307,Z5696,Z1307,Z1307⟩,⟨Z2571,(R Z6736 u71 71),Z2571,Z2571⟩,⟨Z3309,Z7509,Z3309,Z3309⟩⟩,⟨⟨(R Z773 u111 111),Z5098,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1506,Z5851,Z1506,Z1506⟩,⟨Z2699,(R Z6889 u71 71),Z2699,Z2699⟩,⟨Z3572,(R Z7766 u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u91 Z970 91),Z5331,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,(R Z6128 u71 71),Z1643,Z1643⟩,⟨(R u121 Z2933 121),(R Z7058 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R Z5376 u36 36),Z1018,Z1018⟩,⟨(R (R Z1759 u97 97) u102 102),Z6272,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u57 Z2953 57),(R Z7091 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4814 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1155,Z5518,Z1155,Z1155⟩,⟨Z2345,Z6554,Z2345,Z2345⟩,⟨Z3209,(R Z7386 u119 119),Z3209,Z3209⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4893 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5754 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u35 Z2600 35),Z6787,(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨(R Z828 u72 72),(R Z5151 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1538,(R Z5958 u71 71),Z1538,Z1538⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z6941 u47 47) u111 111),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4752 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z5408,Z1039,Z1039⟩,⟨(R u104 (R u103 Z2045 103) 104),Z6354,(R u104 (R u103 Z2045 103) 104),(R u104 (R u103 Z2045 103) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7132 u47 47) u71 71) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4835 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1214,(R Z5548 u36 36),Z1214,Z1214⟩,⟨Z2435,(R (R Z6686 u47 47) u111 111),Z2435,Z2435⟩,⟨Z3269,Z7424,Z3269,Z3269⟩⟩,⟨⟨(R u74 Z698 74),(R Z5018 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1404 27),(R Z5781 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2660,Z6826,Z2660,Z2660⟩,⟨Z3447,(R (R (R Z7680 u47 47) u111 111) u119 119),Z3447,Z3447⟩⟩,⟨⟨Z901,Z5181,Z901,Z901⟩,⟨(R u27 Z1566 27),(R Z6032 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2864,(R Z6980 u119 119),Z2864,Z2864⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4777 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),Z5443,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u74 Z2152 74),Z6397,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z3117 57),(R Z7169 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4853 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1251 u72 72),Z5661,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2541,Z6717,Z2541,Z2541⟩,⟨Z3290,Z7475,Z3290,Z3290⟩⟩,⟨⟨(R u74 Z716 74),Z5084,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1477,Z5813,Z1477,Z1477⟩,⟨Z2686,(R Z6872 u119 119),Z2686,Z2686⟩,⟨Z3519,(R Z7730 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z930,Z5282,Z930,Z930⟩,⟨Z1621,Z6090,Z1621,Z1621⟩,⟨(R u104 Z2901 104),(R (R Z7027 u47 47) u111 111),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3813⟩⟩,⟨⟨⟨Z182,(R (R Z4797 u8 8) u72 72),Z182,Z182⟩,⟨Z1135,(R Z5472 u36 36),Z1135,Z1135⟩,⟨(R u44 Z2233 44),Z6496,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3180,(R (R Z7338 u47 47) u111 111),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4871 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1345 74),Z5707,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2578,(R (R (R Z6743 u47 47) u71 71) u111 111),Z2578,Z2578⟩,⟨Z3315,Z7518,Z3315,Z3315⟩⟩,⟨⟨Z777,Z5103,Z777,Z777⟩,⟨Z1510,Z5856,Z1510,Z1510⟩,⟨(R u37 Z2714 37),(R Z6897 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3589,(R (R (R Z7835 u47 47) u111 111) u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u91 Z979 91),Z5337,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,(R Z6147 u71 71),Z1649,Z1649⟩,⟨(R u121 Z2937 121),(R Z7065 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1026,(R Z5380 u36 36),Z1026,Z1026⟩,⟨(R (R Z1763 u97 97) u102 102),Z6294,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u121 Z2974 121),(R Z7108 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4819 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1167,Z5525,Z1167,Z1167⟩,⟨(R Z2353 u38 38),(R Z6562 u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3234 u47 47),(R (R (R Z7390 u47 47) u111 111) u119 119),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z671,(R (R Z4897 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1391 91),(R Z5761 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2642 u119 119),Z6794,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3380,(R (R Z7638 u47 47) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5155 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z5986,Z1548,Z1548⟩,⟨Z2811,Z6947,Z2811,Z2811⟩,Z3649⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4759 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5412,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2074 57),Z6359,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7136 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1227 u8 8),Z5576,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2454 44),(R Z6696 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3273,Z7431,Z3273,Z3273⟩⟩,⟨⟨(R u74 Z703 74),Z5029,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1424 91),(R Z5786 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2670 u36 36),(R (R Z6834 u47 47) u111 111),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,Z7693,Z3463,Z3463⟩⟩,⟨⟨Z910,Z5185,Z910,Z910⟩,⟨(R u91 Z1584 91),Z6046,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2872,(R Z6990 u119 119),Z2872,Z2872⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z4783 u8 8) u72 72),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1107,(R Z5454 u36 36),Z1107,Z1107⟩,⟨(R u74 Z2163 74),Z6454,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z3138 121),Z7293,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4857 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5667 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2554,Z6725,Z2554,Z2554⟩,⟨Z3297,(R (R Z7480 u47 47) u111 111),Z3297,Z3297⟩⟩,⟨⟨Z726,Z5088,Z726,Z726⟩,⟨Z1496,Z5820,Z1496,Z1496⟩,⟨Z2690,(R (R (R Z6876 u47 47) u111 111) u119 119),Z2690,Z2690⟩,⟨Z3525,(R Z7757 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z934,Z5312,Z934,Z934⟩,⟨Z1629,(R Z6105 u71 71),Z1629,Z1629⟩,⟨(R u104 Z2905 104),Z7031,(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3818⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4801 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1139,Z5479,Z1139,Z1139⟩,⟨(R u44 Z2242 44),(R (R Z6513 u47 47) u111 111),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3192,(R (R Z7348 u47 47) u111 111),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4878 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1355,Z5732,Z1355,Z1355⟩,⟨Z2582,Z6767,Z2582,Z2582⟩,⟨Z3321,(R (R Z7526 u47 47) u111 111),Z3321,Z3321⟩⟩,⟨⟨(R Z798 u8 8),Z5113,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,Z5862,Z1518,Z1518⟩,⟨Z2764,Z6922,Z2764,Z2764⟩,⟨Z3603,Z7839,Z3603,Z3603⟩⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨Z1653,(R (R (R Z6151 u47 47) u71 71) u111 111),Z1653,Z1653⟩,⟨(R u121 Z2941 121),(R Z7071 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4737 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1031,Z5387,Z1031,Z1031⟩,⟨(R u104 Z1857 104),Z6306,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2978 121),(R (R Z7116 u71 71) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4823 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5536,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2368,(R (R Z6656 u47 47) u111 111),Z2368,Z2368⟩,⟨(R Z3260 u111 111),Z7399,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z679,(R (R Z4901 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1395 27),(R Z5769 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2647,(R (R Z6801 u47 47) u111 111),Z2647,Z2647⟩,⟨Z3386,Z7649,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z866 65),Z5163,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,(R (R Z6012 u47 47) u111 111),Z1552,Z1552⟩,⟨Z2824,Z6955,Z2824,Z2824⟩,Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4763 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1095,(R Z5421 u36 36),Z1095,Z1095⟩,⟨Z2117,(R (R Z6384 u47 47) u111 111),Z2117,Z2117⟩,⟨(R Z3099 u108 108),(R (R Z7161 u71 71) u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4844 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1236,Z5584,Z1236,Z1236⟩,⟨(R u104 Z2481 104),Z6700,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3277,Z7440,Z3277,Z3277⟩⟩,⟨⟨Z707,Z5067,Z707,Z707⟩,⟨(R u91 Z1428 91),Z5796,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2677,Z6842,Z2677,Z2677⟩,⟨Z3472,Z7720,Z3472,Z3472⟩⟩,⟨⟨Z918,Z5190,Z918,Z918⟩,⟨(R u91 Z1591 91),Z6060,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2881,Z6998,Z2881,Z2881⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4787 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1111,Z5461,Z1111,Z1111⟩,⟨(R (R Z2219 u108 108) u111 111),Z6472,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3166,Z7303,Z3166,Z3166⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2563,(R Z6729 u119 119),Z2563,Z2563⟩,⟨Z3303,Z7501,Z3303,Z3303⟩⟩,⟨⟨Z751,Z5093,Z751,Z751⟩,⟨Z1501,Z5841,Z1501,Z1501⟩,⟨Z2695,(R Z6881 u119 119),Z2695,Z2695⟩,⟨Z3551,(R (R Z7762 u47 47) u111 111),Z3551,Z3551⟩⟩,⟨⟨(R u27 Z945 27),Z5322,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,(R Z6121 u71 71),Z1636,Z1636⟩,⟨(R u57 Z2929 57),(R Z7036 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3824⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4806 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1143 u85 85),Z5496,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2285 37),Z6522,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3199,Z7356,Z3199,Z3199⟩⟩,⟨⟨Z619,(R (R Z4885 u8 8) u72 72),Z619,Z619⟩,⟨(R u91 Z1378 91),Z5741,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2587,(R (R Z6774 u47 47) u111 111),Z2587,Z2587⟩,⟨Z3339,(R (R Z7552 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z809,Z5132,Z809,Z809⟩,⟨Z1524,Z5869,Z1524,Z1524⟩,⟨(R Z2776 u38 38),Z6929,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,(R (R (R Z7844 u47 47) u111 111) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z1002,Z5354,Z1002,Z1002⟩,⟨Z1657,(R Z6156 u71 71),Z1657,Z1657⟩,⟨(R u121 Z2945 121),(R Z7078 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1013,Z5372,Z1013,Z1013⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6166 u71 71),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u57 Z2950 57),(R Z7085 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4811 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1148,Z5508,Z1148,Z1148⟩,⟨Z2336,(R (R Z6550 u47 47) u111 111),Z2336,Z2336⟩,⟨Z3206,(R (R Z7383 u47 47) u111 111),Z3206,Z3206⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4890 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1383 91),Z5750,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2592,Z6781,Z2592,Z2592⟩,⟨Z3355,(R (R Z7558 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z824 u72 72),(R Z5148 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1533,Z5954,Z1533,Z1533⟩,⟨Z2792,Z6935,Z2792,Z2792⟩,⟨Z3635,(R Z7851 u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4749 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1036,Z5403,Z1036,Z1036⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R Z6330 u47 47) u111 111),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7125 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4832 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1206,(R Z5545 u36 36),Z1206,Z1206⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R (R Z6681 u47 47) u111 111) u119 119),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3266,Z7407,Z3266,Z3266⟩⟩,⟨⟨Z687,(R Z5014 u36 36),Z687,Z687⟩,⟨(R u27 Z1401 27),(R Z5776 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2654,Z6823,Z2654,Z2654⟩,⟨Z3441,(R Z7676 u119 119),Z3441,Z3441⟩⟩,⟨⟨Z890,Z5177,Z890,Z890⟩,⟨(R u27 Z1560 27),(R Z6022 u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2860,(R (R Z6977 u47 47) u111 111),Z2860,Z2860⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4768 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1100 21),Z5431,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2131 44),Z6391,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z3105,(R (R (R Z7166 u47 47) u71 71) u111 111),Z3105,Z3105⟩⟩,⟨⟨Z512,(R (R (R Z4849 u8 8) u36 36) u72 72),Z512,Z512⟩,⟨(R Z1248 u72 72),Z5606,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2523 121),(R Z6713 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3282,Z7449,Z3282,Z3282⟩⟩,⟨⟨Z713,Z5079,Z713,Z713⟩,⟨(R u21 Z1467 21),Z5809,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2683,(R (R Z6869 u47 47) u111 111),Z2683,Z2683⟩,⟨Z3512,(R (R Z7726 u47 47) u111 111),Z3512,Z3512⟩⟩,⟨⟨Z926,Z5233,Z926,Z926⟩,⟨Z1606,(R (R Z6084 u47 47) u111 111),Z1606,Z1606⟩,⟨Z2898,Z7024,Z2898,Z2898⟩,Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4794 u8 8) u72 72),Z176,Z176⟩,⟨Z1132,(R Z5468 u36 36),Z1132,Z1132⟩,⟨(R u44 Z2227 44),Z6484,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3175,Z7317,Z3175,Z3175⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1329,Z5700,Z1329,Z1329⟩,⟨Z2573,(R Z6737 u71 71),Z2573,Z2573⟩,⟨Z3310,(R Z7510 u119 119),Z3310,Z3310⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5099,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1507,Z5853,Z1507,Z1507⟩,⟨(R u37 Z2703 37),(R Z6891 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3574,(R Z7768 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u91 Z971 91),Z5333,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R Z6130 u71 71),Z1646,Z1646⟩,⟨(R u121 Z2934 121),(R Z7062 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3880,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1021,(R Z5377 u36 36),Z1021,Z1021⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6274 u47 47) u111 111),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u57 Z2954 57),(R Z7092 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4815 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1157,Z5519,Z1157,Z1157⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨Z3210,Z7387,Z3210,Z3210⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4894 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),(R Z5757 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u35 Z2606 35),(R (R Z6788 u47 47) u111 111),(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3375,(R Z7562 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R Z829 u72 72),(R Z5152 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1539,Z5974,Z1539,Z1539⟩,⟨(R (R Z2803 u102 102) u117 117),Z6942,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4753 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1040,Z5409,Z1040,Z1040⟩,⟨(R u104 Z2054 104),Z6355,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7133 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4836 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1219,Z5556,Z1219,Z1219⟩,⟨(R u44 Z2447 44),(R (R Z6688 u47 47) u111 111),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3270,Z7428,Z3270,Z3270⟩⟩,⟨⟨Z700,Z5021,Z700,Z700⟩,⟨(R u91 Z1421 91),(R Z5783 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2662,(R Z6827 u119 119),Z2662,Z2662⟩,⟨Z3449,(R (R Z7681 u47 47) u111 111),Z3449,Z3449⟩⟩,⟨⟨Z904,Z5182,Z904,Z904⟩,⟨(R u27 Z1570 27),Z6038,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2866,Z6986,Z2866,Z2866⟩,Z3746⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4780 u8 8) u72 72),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 Z1104 21),Z5445,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2160,Z6398,Z2160,Z2160⟩,⟨(R u57 Z3118 57),(R (R Z7170 u71 71) u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4854 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1252 u72 72),Z5662,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2547,Z6719,Z2547,Z2547⟩,⟨Z3291,Z7476,Z3291,Z3291⟩⟩,⟨⟨Z717,Z5085,Z717,Z717⟩,⟨Z1483,Z5814,Z1483,Z1483⟩,⟨Z2687,Z6873,Z2687,Z2687⟩,⟨Z3521,(R (R Z7754 u47 47) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z931,Z5283,Z931,Z931⟩,⟨Z1622,Z6092,Z1622,Z1622⟩,⟨(R u104 Z2902 104),(R (R Z7028 u47 47) u111 111),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3814⟩⟩,⟨⟨⟨Z183,(R (R Z4798 u8 8) u72 72),Z183,Z183⟩,⟨Z1136,Z5474,Z1136,Z1136⟩,⟨(R u44 Z2235 44),Z6509,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3181,Z7340,Z3181,Z3181⟩⟩,⟨⟨Z596,(R (R Z4872 u8 8) u72 72),Z596,Z596⟩,⟨(R u74 Z1347 74),(R Z5713 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2579,(R Z6744 u71 71),Z2579,Z2579⟩,⟨Z3316,Z7519,Z3316,Z3316⟩⟩,⟨⟨Z780,Z5104,Z780,Z780⟩,⟨Z1511,Z5857,Z1511,Z1511⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6917,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3591,(R (R Z7836 u47 47) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u91 Z980 91),Z5338,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,(R Z6148 u71 71),Z1650,Z1650⟩,⟨(R u121 Z2938 121),(R (R Z7066 u71 71) u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R Z5381 u36 36),Z1027,Z1027⟩,⟨(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),Z6295,(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39)⟩,⟨(R u121 Z2975 121),(R Z7112 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4820 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5529,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2354 u38 38),(R Z6564 u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3241,(R Z7393 u119 119),Z3241,Z3241⟩⟩,⟨⟨Z673,(R (R Z4898 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1392 91),(R Z5763 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2644 u99 99),Z6795,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3382,Z7640,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z840 1),Z5159,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1549,Z5990,Z1549,Z1549⟩,⟨Z2813,Z6949,Z2813,Z2813⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4760 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5413,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z6362,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,(R (R (R Z7158 u47 47) u71 71) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z4840 u8 8) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1228,Z5578,Z1228,Z1228⟩,⟨(R u104 Z2475 104),Z6697,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3274,Z7434,Z3274,Z3274⟩⟩,⟨⟨(R u74 Z704 74),Z5033,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1425 91),(R Z5787 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2672 u36 36),Z6835,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3469,(R Z7695 u119 119),Z3469,Z3469⟩⟩,⟨⟨Z911,Z5187,Z911,Z911⟩,⟨(R u91 Z1585 91),Z6048,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2874,Z6995,Z2874,Z2874⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4784 u8 8) u72 72),Z141,Z141⟩,⟨Z1108,Z5456,Z1108,Z1108⟩,⟨(R Z2164 u108 108),Z6456,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3144 121),Z7296,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4858 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5670 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2557,(R (R Z6726 u47 47) u111 111),Z2557,Z2557⟩,⟨Z3299,(R (R (R Z7481 u47 47) u111 111) u119 119),Z3299,Z3299⟩⟩,⟨⟨Z729,Z5089,Z729,Z729⟩,⟨(R Z1498 u85 85),Z5829,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2692,(R (R Z6877 u47 47) u111 111),Z2692,Z2692⟩,⟨Z3545,(R (R Z7759 u47 47) u111 111),Z3545,Z3545⟩⟩,⟨⟨Z935,(R Z5317 u36 36),Z935,Z935⟩,⟨Z1631,(R Z6109 u71 71),Z1631,Z1631⟩,⟨(R Z2907 u119 119),(R Z7032 u119 119),(R Z2907 u119 119),(R Z2907 u119 119)⟩,Z3820⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1140,Z5480,Z1140,Z1140⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6515 u47 47) u111 111),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3193,Z7349,Z3193,Z3193⟩⟩,⟨⟨Z608,(R (R Z4881 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1364 27),Z5734,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2583,Z6768,Z2583,Z2583⟩,⟨Z3322,Z7528,Z3322,Z3322⟩⟩,⟨⟨(R Z799 u8 8),(R Z5128 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,Z5863,Z1520,Z1520⟩,⟨Z2768,Z6926,Z2768,Z2768⟩,⟨Z3613,(R Z7840 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z992,Z5350,Z992,Z992⟩,⟨Z1654,(R (R (R Z6152 u47 47) u71 71) u111 111),Z1654,Z1654⟩,⟨(R u121 Z2942 121),(R Z7072 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4741 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨Z1032,Z5388,Z1032,Z1032⟩,⟨Z1860,Z6307,Z1860,Z1860⟩,⟨(R u121 Z2979 121),(R Z7118 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4824 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5537,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨Z2371,Z6660,Z2371,Z2371⟩,⟨(R (R Z3262 u111 111) u119 119),Z7400,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z680,(R (R Z4902 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z5771 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2648,Z6802,Z2648,Z2648⟩,⟨Z3388,(R Z7650 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z872 65),Z5172,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R Z2829 u39 39),Z6956,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4764 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1096 21),Z5422,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2118 44),Z6386,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z3100,(R Z7162 u71 71),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4845 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1238,Z5586,Z1238,Z1238⟩,⟨(R (R Z2484 u108 108) u111 111),(R Z6702 u119 119),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3278,Z7441,Z3278,Z3278⟩⟩,⟨⟨(R u74 Z708 74),Z5073,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1429 91),Z5799,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2678,(R (R Z6843 u47 47) u111 111),Z2678,Z2678⟩,⟨Z3489,(R Z7721 u119 119),Z3489,Z3489⟩⟩,⟨⟨Z920,Z5191,Z920,Z920⟩,⟨(R u91 Z1592 91),Z6062,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2882 u40 40),(R Z6999 u119 119),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3786⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4788 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1112,Z5462,Z1112,Z1112⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6474 u47 47) u111 111),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3167,Z7304,Z3167,Z3167⟩⟩,⟨⟨Z560,(R (R (R Z4863 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5677,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2565,(R Z6732 u71 71),Z2565,Z2565⟩,⟨Z3305,Z7502,Z3305,Z3305⟩⟩,⟨⟨Z753,Z5095,Z753,Z753⟩,⟨Z1502,Z5844,Z1502,Z1502⟩,⟨Z2696,Z6882,Z2696,Z2696⟩,⟨Z3564,Z7763,Z3564,Z3564⟩⟩,⟨⟨(R u27 Z954 27),Z5327,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,(R Z6122 u71 71),Z1640,Z1640⟩,⟨(R u121 Z2930 121),(R Z7054 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3825⟩⟩,⟨⟨⟨Z247,(R (R Z4807 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1144 u85 85),Z5498,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z2296 37),Z6524,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3200,(R (R Z7357 u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨Z621,(R (R Z4886 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1379 91),Z5746,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2588,Z6775,Z2588,Z2588⟩,⟨Z3341,Z7553,Z3341,Z3341⟩⟩,⟨⟨Z813,Z5134,Z813,Z813⟩,⟨Z1525,Z5870,Z1525,Z1525⟩,⟨(R Z2777 u38 38),(R Z6930 u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,(R (R Z7845 u47 47) u111 111),Z3619,Z3619⟩⟩,⟨⟨Z1003,Z5361,Z1003,Z1003⟩,⟨Z1658,(R Z6158 u71 71),Z1658,Z1658⟩,⟨Z2946,(R Z7079 u71 71),Z2946,Z2946⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1014,(R Z5373 u36 36),Z1014,Z1014⟩,⟨(R (R Z1737 u33 33) u38 38),Z6248,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u57 Z2951 57),(R Z7089 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4812 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1151 21),Z5509,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2341,(R (R Z6551 u47 47) u111 111),Z2341,Z2341⟩,⟨Z3207,Z7384,Z3207,Z3207⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4891 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1384 91),Z5751,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2593,Z6782,Z2593,Z2593⟩,⟨Z3359,(R (R (R Z7559 u47 47) u111 111) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R Z825 u72 72),(R Z5149 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1535,Z5956,Z1535,Z1535⟩,⟨Z2797,Z6936,Z2797,Z2797⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4750 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,Z5404,Z1037,Z1037⟩,⟨(R u104 (R u103 Z2042 103) 104),Z6334,(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7126 u71 71) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4833 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1208,(R Z5546 u36 36),Z1208,Z1208⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R Z6682 u47 47) u111 111) u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3267,Z7408,Z3267,Z3267⟩⟩,⟨⟨Z691,(R Z5016 u36 36),Z691,Z691⟩,⟨(R u27 Z1402 27),(R Z5779 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2656,(R (R Z6824 u47 47) u111 111),Z2656,Z2656⟩,⟨Z3443,(R (R Z7678 u47 47) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z896,Z5178,Z896,Z896⟩,⟨(R u27 Z1564 27),Z6026,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2861,Z6978,Z2861,Z2861⟩,Z3742⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z4770 u8 8) u72 72),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 Z1101 21),Z5432,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2148,Z6392,Z2148,Z2148⟩,⟨(R u57 Z3106 57),(R Z7167 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4850 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1249,Z5607,Z1249,Z1249⟩,⟨(R u121 Z2529 121),Z6715,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,Z7450,Z3283,Z3283⟩⟩,⟨⟨(R u74 Z714 74),Z5082,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1470,Z5811,Z1470,Z1470⟩,⟨Z2684,Z6870,Z2684,Z2684⟩,⟨Z3515,Z7727,Z3515,Z3515⟩⟩,⟨⟨Z927,Z5279,Z927,Z927⟩,⟨Z1618,Z6086,Z1618,Z1618⟩,⟨(R u104 Z2899 104),(R Z7025 u119 119),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3810⟩⟩,⟨⟨⟨Z177,(R (R Z4795 u8 8) u72 72),Z177,Z177⟩,⟨Z1133,(R Z5469 u36 36),Z1133,Z1133⟩,⟨(R u44 Z2229 44),(R Z6486 u119 119),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3176,Z7333,Z3176,Z3176⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4869 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1330 u10 10),Z5703,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2574,(R Z6738 u71 71),Z2574,Z2574⟩,⟨Z3311,Z7512,Z3311,Z3311⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5100,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6895 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3575,(R (R Z7833 u47 47) u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u91 Z973 91),Z5334,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,(R Z6145 u71 71),Z1647,Z1647⟩,⟨(R u121 Z2935 121),(R (R (R Z7063 u47 47) u71 71) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,(R Z5378 u36 36),Z1022,Z1022⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6276 u47 47) u111 111),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u57 Z2955 57),(R (R Z7093 u71 71) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1158,Z5521,Z1158,Z1158⟩,⟨(R Z2350 u38 38),Z6558,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3211,(R (R Z7388 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4895 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1389 91),(R Z5758 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2616,Z6789,Z2616,Z2616⟩,⟨Z3376,Z7563,Z3376,Z3376⟩⟩,⟨⟨Z830,(R Z5153 u36 36),Z830,Z830⟩,⟨Z1541,Z5982,Z1541,Z1541⟩,⟨(R (R Z2804 u102 102) u117 117),Z6943,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4754 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z5410,Z1041,Z1041⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6357,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7134 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4837 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1224 u8 8),Z5572,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2448 44),Z6690,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3271,(R (R Z7429 u47 47) u111 111),Z3271,Z3271⟩⟩,⟨⟨Z701,Z5022,Z701,Z701⟩,⟨(R u91 Z1422 91),(R Z5784 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2665,Z6829,Z2665,Z2665⟩,⟨Z3451,Z7691,Z3451,Z3451⟩⟩,⟨⟨Z906,Z5183,Z906,Z906⟩,⟨(R u27 Z1571 27),Z6040,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2868,(R (R Z6987 u47 47) u111 111),Z2868,Z2868⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4781 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),Z5451,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u74 Z2161 74),Z6399,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z3124 57),(R Z7171 u71 71),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4855 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),(R Z5663 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2548,Z6720,Z2548,Z2548⟩,⟨Z3293,(R Z7477 u119 119),Z3293,Z3293⟩⟩,⟨⟨Z721,Z5086,Z721,Z721⟩,⟨(R Z1494 u85 85),Z5815,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2688,(R (R Z6874 u47 47) u111 111),Z2688,Z2688⟩,⟨Z3522,Z7755,Z3522,Z3522⟩⟩,⟨⟨Z932,Z5305,Z932,Z932⟩,⟨Z1626,(R Z6094 u119 119),Z1626,Z1626⟩,⟨Z2903,(R (R (R Z7029 u47 47) u111 111) u119 119),Z2903,Z2903⟩,Z3816⟩⟩,⟨⟨⟨Z187,(R (R Z4799 u8 8) u72 72),Z187,Z187⟩,⟨Z1137,Z5476,Z1137,Z1137⟩,⟨(R u44 Z2236 44),Z6511,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3186,Z7343,Z3186,Z3186⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4874 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1350 74),(R Z5714 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2580,(R Z6745 u71 71),Z2580,Z2580⟩,⟨Z3317,(R Z7520 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z783,Z5111,Z783,Z783⟩,⟨Z1513,Z5860,Z1513,Z1513⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6918,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3596,Z7837,Z3596,Z3596⟩⟩,⟨⟨(R u91 Z982 91),Z5339,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,(R (R (R Z6149 u47 47) u71 71) u111 111),Z1651,Z1651⟩,⟨(R u121 Z2939 121),(R Z7068 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,Z5385,Z1028,Z1028⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z6304,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39)⟩,⟨(R u121 Z2976 121),(R (R (R Z7113 u47 47) u71 71) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4821 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5530,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R Z2355 u38 38),Z6566,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7395 u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z674,(R (R Z4899 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1393 91),(R Z5764 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2645 u99 99) u119 119),Z6796,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3384,Z7646,Z3384,Z3384⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5160,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,Z6006,Z1550,Z1550⟩,⟨Z2815,Z6953,Z2815,Z2815⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4761 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5415,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2106 121),Z6364,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u44 Z3069 44),(R Z7159 u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4842 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,Z5579,Z1229,Z1229⟩,⟨(R u104 Z2476 104),Z6698,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3275,Z7438,Z3275,Z3275⟩⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨(R u91 Z1426 91),Z5789,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2673 u36 36),Z6836,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3470,(R (R Z7718 u47 47) u111 111),Z3470,Z3470⟩⟩,⟨⟨Z913,Z5188,Z913,Z913⟩,⟨(R u91 Z1586 91),Z6054,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2877,(R (R Z6996 u47 47) u111 111),Z2877,Z2877⟩,Z3776⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4785 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1109,Z5458,Z1109,Z1109⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6469,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7301,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5674,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2559,Z6727,Z2559,Z2559⟩,⟨Z3300,Z7483,Z3300,Z3300⟩⟩,⟨⟨Z732,Z5090,Z732,Z732⟩,⟨(R Z1499 u85 85),Z5837,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2693,Z6878,Z2693,Z2693⟩,⟨Z3546,(R (R Z7760 u47 47) u111 111),Z3546,Z3546⟩⟩,⟨⟨Z936,Z5318,Z936,Z936⟩,⟨Z1634,(R Z6113 u71 71),Z1634,Z1634⟩,⟨(R u57 Z2915 57),Z7033,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3821⟩⟩,⟨⟨⟨Z191,(R (R Z4804 u8 8) u72 72),Z191,Z191⟩,⟨Z1141,Z5492,Z1141,Z1141⟩,⟨(R u37 Z2281 37),Z6518,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3194,Z7350,Z3194,Z3194⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4883 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1371 27),Z5735,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2584,Z6769,Z2584,Z2584⟩,⟨Z3326,(R Z7529 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z801 u8 8),Z5129,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,Z5864,Z1521,Z1521⟩,⟨Z2771,(R (R Z6927 u47 47) u111 111),Z2771,Z2771⟩,⟨Z3614,(R Z7842 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z995,Z5352,Z995,Z995⟩,⟨Z1655,(R Z6153 u71 71),Z1655,Z1655⟩,⟨(R u121 Z2943 121),(R Z7076 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4744 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1033,Z5389,Z1033,Z1033⟩,⟨(R u104 Z1863 104),Z6308,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2980 121),(R Z7122 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4825 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1201,Z5540,Z1201,Z1201⟩,⟨Z2374,Z6662,Z2374,Z2374⟩,⟨(R (R Z3263 u111 111) u119 119),Z7401,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z681,(R (R Z4903 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1398 27),(R Z5772 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2649,Z6803,Z2649,Z2649⟩,⟨Z3390,(R (R Z7673 u47 47) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R Z878 u85 85),Z5174,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1554 27),Z6016,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2830 u39 39),(R Z6957 u119 119),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3668⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1097 21),Z5425,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 Z2119 44),Z6387,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z3101 u108 108),(R (R (R Z7163 u47 47) u71 71) u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4846 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1240,Z5587,Z1240,Z1240⟩,⟨(R u57 Z2490 57),(R Z6704 u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3279,(R Z7442 u119 119),Z3279,Z3279⟩⟩,⟨⟨(R u74 Z709 74),Z5074,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1430 91),Z5805,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2680,Z6844,Z2680,Z2680⟩,⟨Z3491,(R (R Z7723 u47 47) u111 111),Z3491,Z3491⟩⟩,⟨⟨Z921,Z5192,Z921,Z921⟩,⟨(R u91 Z1596 91),Z6064,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2884 u40 40),Z7000,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1113,(R Z5464 u36 36),Z1113,Z1113⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z6476 u47 47) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨Z3172,Z7310,Z3172,Z3172⟩⟩,⟨⟨Z565,(R (R (R Z4864 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5678,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2568,(R Z6733 u71 71),Z2568,Z2568⟩,⟨Z3306,Z7506,Z3306,Z3306⟩⟩,⟨⟨(R Z771 u71 71),Z5096,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1504,Z5847,Z1504,Z1504⟩,⟨Z2697,(R Z6883 u119 119),Z2697,Z2697⟩,⟨Z3566,(R Z7764 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z964 91),Z5329,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,(R Z6125 u71 71),Z1641,Z1641⟩,⟨(R u121 Z2931 121),(R Z7056 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4808 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z5504,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2299 u47 47),(R Z6526 u119 119),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3202,Z7358,Z3202,Z3202⟩⟩,⟨⟨Z622,(R (R Z4887 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1380 91),Z5747,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2589,Z6776,Z2589,Z2589⟩,⟨Z3351,Z7554,Z3351,Z3351⟩⟩,⟨⟨Z815,Z5135,Z815,Z815⟩,⟨Z1527,Z5871,Z1527,Z1527⟩,⟨(R Z2778 u38 38),Z6931,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,(R (R (R Z7846 u47 47) u111 111) u119 119),Z3620,Z3620⟩⟩,⟨⟨Z1005,Z5366,Z1005,Z1005⟩,⟨Z1712,(R Z6160 u71 71),Z1712,Z1712⟩,⟨(R u57 Z2947 57),(R (R Z7080 u71 71) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28024 ok28024)
