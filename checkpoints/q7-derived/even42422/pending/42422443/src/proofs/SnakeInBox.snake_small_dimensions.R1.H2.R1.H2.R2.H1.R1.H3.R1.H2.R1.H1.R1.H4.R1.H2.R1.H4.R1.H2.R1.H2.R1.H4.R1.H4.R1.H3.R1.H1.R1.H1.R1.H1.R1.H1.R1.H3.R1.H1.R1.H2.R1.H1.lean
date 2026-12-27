import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1008911880453062808) (lf 126454441230366) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848834) (lf 8781650052977196253192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846282987) (lf 8191291205416773091360) (lf 16846282987) (lf 16846282987))) (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 139653010145376) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 8781532961585907662860) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 130856782774366) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 864777999202385950) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9298275998224501112872) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 8191147080333092323342) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9335178535360133824700) (lf 140750642741316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 1144021520621748288) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228243487) (lf 8707502788712033533960) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 8117414150532183326740) (lf 141302345474257) (lf 141302345474257)) (lf 3293453))) (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 95669054717996) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528713) (lf 7231790286609372577804) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 9445804910420125663264) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879528) (lf 8412471988117571960860) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879316) (lf 122055186694156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17181909236) (lf 8191291214212866113584) (lf 17181909236) (lf 17181909236))) (node (node (lf 18143619751945) (lf 1008913530189774888) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 8486511174787770613804) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8781541969884674048014) (lf 1826911) (lf 1826911)) (node (lf 1153061708313116862) (lf 9445669823322025230406) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228128799) (lf 1026938375871692886) (lf 4228128799) (lf 4228128799)) (node (lf 70922862567473) (lf 103363220307976) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 9445669795834234535956) (lf 15504007331) (lf 15504007331)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 1342104577880981538) (lf 138550143057966) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 647235) (lf 8781370831999322030092) (lf 647235) (lf 647235)) (node (lf 17114718383) (lf 140750105870396) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206178758790) (lf 15033172035) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286613) (lf 9150620974244193681436) (lf 33538930286613) (lf 33538930286613)) (node (lf 1540282755446358038) (lf 7305577264003856629774) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 17114816731) (lf 8117459208518689669180) (lf 17114816731) (lf 17114816731))) (node (node (lf 828750302635262088) (lf 1144021519279570988) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810925) (lf 9298122889031309770816) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 9445795893325266255886) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304359002337) (lf 122059750096976) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581619609742) (lf 1135033563021803622) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 141300197695649) (lf 103363220307976) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024071) (lf 120957017227296) (lf 6913024071) (lf 6913024071)) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 130304812916909) (lf 139650862661696) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 96766418878476) (lf 5436465167) (lf 5436465167)) (node (lf 140753461969072) (lf 1704016) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 86321931657363) (lf 878307490654584856) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 9445453619753585475598) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 8781713131959281877052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878285) (lf 963877535123947578) (lf 4093878285) (lf 4093878285)) (node (lf 103915996946589) (lf 9150621013826612281444) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 114359142055956) (lf 70925010329681) (lf 70925010329681)) (node (lf 3227907) (lf 130856648556636) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516209176) (lf 98966515908636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940565910847266882) (lf 8707754990291166740488) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121000009) (lf 7305793446681575456800) (lf 8121000009) (lf 8121000009)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 98967321215016) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 9445804897225986129928) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441399517284) (lf 120957017227296) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 136354877866086) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 8117459182130410602508) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 7305793455477668479024) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1008893187278503966) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 7084360466799689891884) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 103363622961166) (lf 139103053766869) (lf 139103053766869)) (node (lf 14093889002893577404478) (lf 9445723865418042146884) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 121506572181645) (lf 1026930679290298440) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 8707745989688981749780) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 109962706092076) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416009) (lf 8117234002149041668108) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 114361021104176) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126730) (lf 12080734260) (lf 94568470126730) (lf 94568470126730)) (node (lf 97318524526761) (lf 8264916049926136627228) (lf 97318524526761) (lf 97318524526761)) (node (lf 117112149942421) (lf 8191345237617185357836) (lf 117112149942421) (lf 117112149942421)) (node (lf 17181909176) (lf 129754184122416) (lf 17181909176) (lf 17181909176))) (node (node (lf 88520954929301) (lf 1135014319756378152) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311931) (lf 9371972904725949218860) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 8191291195521168441358) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 130855172161606) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6375596047) (lf 1026943873429831776) (lf 6375596047) (lf 6375596047)) (node (lf 96718788228421268288241712) (lf 1114120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778806341) (lf 130851816718356) (lf 6778806341) (lf 6778806341)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 107761535320076) (lf 876611) (lf 876611)) (node (lf 16040960209) (lf 120959433146436) (lf 16040960209) (lf 16040960209))) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060220809366) (lf 8781316789903305113614) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372081034554964132026) (lf 9445624781828193304636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1270064574955225106) (lf 1135014320159031342) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 95509714830349899919622172) (lf 9298194946625347829824) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 122610245099679) (lf 7231844334202947633172) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067233) (lf 8191345275000580702288) (lf 17249067233) (lf 17249067233))) (node (node (lf 35736342749213) (lf 1144050657881211000) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 9445579717244617195528) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 140748226822176) (lf 131407143297191) (lf 131407143297191)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 129754989985965) (lf 125357748158536) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449862223) (lf 7231970430594467725324) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 130855843250256) (lf 2056437) (lf 2056437))) (node (node (lf 86321931657349) (lf 1008889888743620632) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 8265042157312772997160) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051474) (lf 108861181181966) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 141304224719037) (lf 8117459212916736180292) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537319477269) (lf 1144021520219095098) (lf 33537319477269) (lf 33537319477269)) (node (lf 7084401006900703232156) (lf 7305541231908302716936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 129752305074196) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 140752387571806) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910169) (lf 116558702215196) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 8117504215927661133832) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621351947657871400) (lf 8191237162221244547104) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 116559507521576) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 7305550241306580729868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441399468076) (lf 140748226822176) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 900812294652502148) (lf 10201686040) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410574) (lf 139654620758136) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 9445624755439914237964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 8707746005082144538672) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 1134993976845107230) (lf 14429659287) (lf 14429659287)) (node (lf 4228358203) (lf 9297996777246626889772) (lf 4228358203) (lf 4228358203)) (node (lf 123709890928797) (lf 107761669537806) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985951) (lf 8781713136357328388164) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 990879889489035404) (lf 1144024269602144328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325179) (lf 87970057289736) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564843680) (lf 8117459186528457113620) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 101166412513416) (lf 126455380754476) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912455614601) (lf 6493974566855176880140) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503516619794991923246) (lf 129754184122416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430647814) (lf 12886040640) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879702697) (lf 9298023790048298139676) (lf 11879702697) (lf 11879702697)) (node (lf 134704470204565) (lf 8781650055176219508748) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 7305793462074738245692) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 878304193461829676) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064438813) (lf 9298194936729743179822) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364353055) (lf 120955809267726) (lf 69825364353055) (lf 69825364353055)) (node (lf 70927023611969) (lf 8781641079862801956934) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014166282383) (lf 1135030264486920288) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 130851011411976) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260036) (lf 9445732846229017837588) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 138550948364346) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (node (lf 16040730801) (lf 140750642741316) (lf 16040730801) (lf 16040730801))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 134153036562613) (lf 8412490009113151242280) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 7231844330904412749838) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 129754989428796) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 8486529204579442917448) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008928926708973726) (lf 8117288049742616723476) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224751809) (lf 8707863116264642429008) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 35736342732825) (lf 94568200896536) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 8117450172732132589576) (lf 581699) (lf 581699)) (node (lf 130857387475110) (lf 7231970441589584003104) (lf 130857387475110) (lf 130857387475110)) (lf 3260721))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 123159530176596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 53331750412361) (lf 8707709956493916209164) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 1933420) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 1144021517937393688) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543145) (lf 8412670153098246389800) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 122055320911886) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 114362363281476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384602653) (lf 1008911878976176192) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298010295745849426076) (lf 8190984947447971807240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12987084341976450596896) (lf 7674638249566820237332) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 8781650099156684619868) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938201) (lf 138548935098396) (lf 123705863938201) (lf 123705863938201)) (node (lf 954873085387358340) (lf 120955406614536) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449976939) (lf 108862389141536) (lf 7449976939) (lf 7449976939)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 126455112319016) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 8781289767206029213708) (lf 4899528773) (lf 4899528773)) (node (lf 139104127639781) (lf 8707863089876363362336) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 147336437276676) (lf 10604339230) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189365801) (lf 7084306412609045069848) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 8707800028486463782924) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 8191246178216592326704) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 137451705696443) (lf 9298023798844391161900) (lf 137451705696443) (lf 137451705696443)) (node (lf 1008927827197329564) (lf 7674737325460087685134) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140203773386943) (lf 8117504250012521594950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615890572) (lf 1117009268907638868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 87970057289736) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 9445624759837960749076) (lf 15504023779) (lf 15504023779)) (lf 3326229))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 7181033517) (lf 105564793733166) (lf 7181033517) (lf 7181033517)) (node (lf 936859236700815496) (lf 87970325725196) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718443) (lf 1540156) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 14228217940) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460909) (lf 9150593952646429409308) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 5903624714399380570126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599019) (lf 8781532987974186729532) (lf 16980599019) (lf 16980599019))) (node (node (lf 720660063086346376) (lf 1026927928967725100) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311925) (lf 8265006138411358617658) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 140747018862606) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926620958785) (lf 8781713137456840015942) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557105825) (lf 8117360100739585015816) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 103364830920736) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277089))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 123158187999296) (lf 59927477755949) (lf 59927477755949)) (node (lf 128657491771530) (lf 140746884644876) (lf 128657491771530) (lf 128657491771530)) (node (lf 17248690353) (lf 122059079008326) (lf 17248690353) (lf 17248690353))) (node (node (lf 46732801122309) (lf 878297595049787416) (lf 46732801122309) (lf 46732801122309)) (node (lf 1396149973103722518) (lf 7379481348182792060968) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 778331) (lf 8117288046444081840142) (lf 778331) (lf 778331)) (node (lf 141304224768237) (lf 8707854098070271393852) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241394717) (lf 1116999922052169780) (lf 6241394717) (lf 6241394717)) (node (lf 139101174472885) (lf 9298185950421209350228) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 9445795929609149972560) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 8191201133424225517600) (lf 6913040425) (lf 6913040425)) (lf 3391797))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 125359358771296) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 7674728317161321299980) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 129757136912476) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957885309074) (lf 1116999920441557020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 9150611973642008690728) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 7231916388498450808846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 120959433146436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1116998270033264704) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592303) (lf 7231763262812585050120) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 8781442893991406600212) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 9445804944504986124382) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821505688) (lf 95668115193886) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 140746616209416) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8781541979780278698016) (lf 16040960235) (lf 16040960235)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 15167963299) (lf 136350046027806) (lf 15167963299) (lf 15167963299)) (node (lf 98530627489893313900199942) (lf 9445732839631948070920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764565946594) (lf 8707800039481580060704) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015240155279) (lf 126459138850916) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 9445615748240659480588) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 130857722298476) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 9372062974519473537064) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 8707655914397899292686) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872510601273245884) (lf 8191345268403510935620) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682637) (lf 954873085252239432) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341871) (lf 8781289765007005958152) (lf 8523341871) (lf 8523341871)) (node (lf 123709890896033) (lf 8191201126827155750932) (lf 123709890896033) (lf 123709890896033)) (lf 3326221))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 98967589650476) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436416069) (lf 7305577262904345001996) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 103365904662576) (lf 16980484269) (lf 16980484269))) (node (node (lf 774704907278172292) (lf 11678081070) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430828) (lf 8486258964412544385052) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308434414017740820) (lf 129751768203276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754200461496) (lf 8707800048277673082928) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330428900450345598996) (lf 1026927928699289640) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 9298167914032467279916) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701915) (lf 9445624756539425865742) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555359906676926) (lf 120959567364166) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375612447) (lf 1035945575126450262) (lf 6375612447) (lf 6375612447)) (node (lf 70922862567457) (lf 107761266884616) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 120956211920916) (lf 15772442787) (lf 15772442787)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966160048162) (lf 139649654702126) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 9445453618654073847820) (lf 745551) (lf 745551)) (node (lf 131407411994799) (lf 108864805060676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 1387172460931514421) (lf 9371981903129110954012) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976631495) (lf 7674512145478718750734) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816699) (lf 8191246184813662093372) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676957) (lf 878307492130979886) (lf 3959676957) (lf 3959676957)) (node (lf 68723570810909) (lf 9150593972437638709312) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 9445804900524521013262) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304359002305) (lf 129756331606096) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 999903581552427150) (lf 1144040762276560998) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197630113) (lf 8117414143935113560072) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927751) (lf 122056528871456) (lf 7449927751) (lf 7449927751)) (lf 3260715))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8117360102938608271372) (lf 6375989319) (lf 6375989319)) (node (lf 140753327751344) (lf 120960238452816) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 99516339626131) (lf 900827138058944536) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 9150449844055423057960) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 96766553096206) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 9445795918614033694780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6241361933) (lf 1008913531397734458) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971885) (lf 5903588682303826657288) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689952801) (lf 1212436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 140752253354076) (lf 3252619) (lf 3252619))) (node (node (lf 88521357631641) (lf 102265050841116) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953868501719538221060) (lf 8781541966586139164680) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8120999977) (lf 7674728328156437577760) (lf 8120999977) (lf 8120999977)) (lf 3178813)))) (node (node (node (node (lf 286727) (lf 3375433) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 102265856147496) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 5460875833932270125068) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1639370194860933164) (lf 122056528871456) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 138553901154406) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698602707) (lf 8191246158425383026700) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 7674728336952530599984) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1026927928028200990) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 9297969755648862617644) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 8117414147233648443406) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889002893577273406) (lf 8707863109667572662340) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 121508719730837) (lf 1035937878545055816) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 81372987424776) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 8781532965983954173972) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260687))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 101716705222793) (lf 117659287601196) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101424440460528091144) (lf 8191020978444014092300) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438324271) (lf 1441840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 9297933718055750565916) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 8781641047976964751372) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 130853695766576) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 1144021519011135528) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504365) (lf 9298276000423524368428) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 8707800029585975410702) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841345) (lf 140750776959046) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86441664369572614550765582) (lf 1035951072684589152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268288241696) (lf 120955406614536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 140747421515796) (lf 7315693637) (lf 7315693637)) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 4094042157) (lf 105565599039546) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 108861046964236) (lf 876635) (lf 876635)) (node (lf 16040960177) (lf 122058944790596) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 6641602578033813061672) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211594469526) (lf 9445399576558056931342) (lf 118211594469526) (lf 118211594469526)) (node (lf 2072701) (lf 114361826410556) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834289692) (lf 878304193998700596) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 95509714816837451367415836) (lf 9371981922920320254016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612319) (lf 7305631310497920057364) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067201) (lf 8707854109065387671632) (lf 17249067201) (lf 17249067201))) (node (node (lf 35736342749209) (lf 1144052856904466556) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933327044768) (lf 7305793433487435923464) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130857387704518) (lf 96767761055776) (lf 130857387704518) (lf 130857387704518)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3506547) (lf 10134610055) (lf 10134610055)) (node (lf 129754184654988) (lf 136352864600136) (lf 129754184654988) (lf 129754184654988)) (node (lf 6375989263) (lf 7305757406889440149516) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 140751448047696) (lf 2007267) (lf 2007267))) (node (node (lf 99516339658901) (lf 1008913529116033048) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 8412616109902717845544) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 114358739402766) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 8191246189211708604484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521685) (lf 900827140743299136) (lf 51129505521685) (lf 51129505521685)) (node (lf 9298023808194401697964) (lf 7674476113383164837896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 130851816718356) (lf 70925010313249) (lf 70925010313249)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 123155772080156) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 8191291192222633558024) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843396739112) (lf 8781532972581023940640) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 117659019165736) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 7674485122781442850828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726117) (lf 8707854082677108604960) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155211) (lf 13087473688) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 114358605185036) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 8781532981377116962864) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 1144021518340046878) (lf 10671546515) (lf 10671546515)) (node (lf 499771) (lf 8412580083304722071596) (lf 499771) (lf 499771)) (node (lf 139103322218653) (lf 8117450176030667472910) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358887647) (lf 9445795923012080205892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990895282853224596) (lf 963886881576763476) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819226783) (lf 7231844327605877866504) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430625952) (lf 8191246162823429537812) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802173576) (lf 136350985551916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455598217) (lf 6936696424625011425292) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538449985582) (lf 130853695766576) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1216014783430770703) (lf 13087801408) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953460911) (lf 9371810766343270563868) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 9445732841830971326476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523833435) (lf 107764756545596) (lf 8523833435) (lf 8523833435))) (node (node (lf 101715094446217) (lf 878307491996762156) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860077) (lf 7084387492795500675124) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 122055320911886) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 8707863110767084290118) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326799) (lf 1144037459983581280) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557171377) (lf 140746616209416) (lf 106115557171377) (lf 106115557171377)) (node (lf 134156258156770) (lf 9445795896623801139220) (lf 134156258156770) (lf 134156258156770)) (lf 3178785))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 109964048269376) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 122055186694156) (lf 1925339) (lf 1925339)) (node (lf 17248919761) (lf 114362497499206) (lf 17248919761) (lf 17248919761))) (node (node (lf 46731190542357) (lf 17046790270) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520925844) (lf 8486276985408123666472) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6376104027) (lf 7305631307199385174030) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 130854501072956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830101) (lf 963877534721294388) (lf 2214830101) (lf 2214830101)) (node (lf 139100906021021) (lf 9150611991234194735176) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144037465621479582) (lf 8191075026037589147668) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17249050849) (lf 8781650092559614853200) (lf 17249050849) (lf 17249050849))) (node (node (lf 53328528777241) (lf 105563317338136) (lf 53328528777241) (lf 53328528777241)) (node (lf 811075) (lf 8191237149027105013768) (lf 811075) (lf 811075)) (node (lf 1071983720075411622) (lf 7305757417884556427296) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 8781496932788888633356) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 1949806) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 711654512359882780) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 9298167911833444024360) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 129751902421006) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 8707800059272789360708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808193998979228) (lf 5460875831733246869512) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976316379168) (lf 96766955749396) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3227913) (lf 9445732885811436437596) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 139648446742556) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026930679425286276) (lf 122054918258696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 8117459193125526880288) (lf 893035) (lf 893035)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 136350717116456) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 9445372553860781031436) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900350637) (lf 8781650066171335786528) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 147337511018500) (lf 13087522846) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 8264898033328603856920) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045589) (lf 8781587004781436207116) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443416757) (lf 8707755012281399296048) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 900827139132686376) (lf 14429642887) (lf 14429642887)) (node (lf 137451705696443) (lf 9371810775139363586092) (lf 137451705696443) (lf 137451705696443)) (node (lf 1135030266232520860) (lf 108861181181966) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153061709118554334) (lf 8191291226307494019142) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1302559) (lf 1135023667417153620) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 8117288043145546956808) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772459235) (lf 114359142055956) (lf 15772459235) (lf 15772459235)) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 3959791651) (lf 116559910174766) (lf 3959791651) (lf 3959791651)) (node (lf 110514207752328) (lf 8117288045344570212364) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 120958896275516) (lf 16040943791) (lf 16040943791))) (node (node (lf 86871016292486) (lf 14228676692) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953460905) (lf 9371954881531346681884) (lf 12953460905) (lf 12953460905)) (node (lf 9003002017000365523092) (lf 81373390077966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599003) (lf 9445615774628938547260) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278484) (lf 1035935128222482476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738221912093) (lf 9298023806540972556346) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 8707854072781503954958) (lf 123710025195735) (lf 123710025195735)) (node (lf 14167680482238421270592) (lf 9445795924111591833670) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 855771900802154638) (lf 1135032463510175844) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197728433) (lf 8191147077034557440008) (lf 141300197728433) (lf 141300197728433)) (node (lf 134156258156740) (lf 107762877497376) (lf 134156258156740) (lf 134156258156740)) (lf 3293473))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 126456722931776) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 6936768482219049484300) (lf 5436465223) (lf 5436465223)) (node (lf 140753462198448) (lf 129755660517446) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 83417800140907063963435012) (lf 878300893584719896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564857) (lf 7084387486198430908456) (lf 1564857) (lf 1564857)) (node (lf 745555) (lf 8191075022739054264334) (lf 745555) (lf 745555)) (node (lf 141304224768221) (lf 9445723861019995635772) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1946329101) (lf 1144021519816441908) (lf 1946329101) (lf 1946329101)) (node (lf 106115557073053) (lf 9298276029010826690656) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 103364025614356) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249018049) (lf 9445804936808404729936) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625756950164884652056) (lf 138548666662936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1859779) (lf 108860778528776) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 8707709967489032486944) (lf 8121016393) (lf 8121016393)) (lf 3506485))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 126458870415456) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580936) (lf 107761535320076) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131093) (lf 130856648556636) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230218758660702340) (lf 1135014318951071772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 9371972902526925963304) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 7674638246268285353998) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 122058944790596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 1116999922857476160) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592287) (lf 7305550239107557474312) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 7231970434992514236436) (lf 141302345490641) (lf 141302345490641)) (lf 3195149)) (node (node (lf 8265006124671624773784) (lf 105563719991326) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 47834058006599) (lf 8707854069482969071624) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726115) (lf 9445624766435030515744) (lf 15906726115) (lf 15906726115)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 94569274638376) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 8781713103371979554824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8781587015776552484896) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 138553766936676) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 7674737324360576057356) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 140753461313646) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838675991) (lf 954870333990141982) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 9372080988917983051816) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 7231970431693979353102) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089087) (lf 8707854102468317904964) (lf 2089087) (lf 2089087))) (node (node (lf 121508719763613) (lf 963880284506996808) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 81372987424776) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 107762072190996) (lf 141302345474209) (lf 141302345474209)) (lf 3162383))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 102266124582956) (lf 3288670217) (lf 3288670217)) (node (lf 44535120437257) (lf 7674512144379207122956) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 107763951239216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85771370446980) (lf 11677491246) (lf 85771370446980) (lf 85771370446980)) (node (lf 1369129474381430824) (lf 9150341751067296202780) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785989) (lf 130851279847436) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200461496) (lf 120958090969136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330428896601853558792) (lf 1035935127954047016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 8486529189186280128556) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 114358739402766) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 122059079008326) (lf 2105473) (lf 2105473))) (node (node (lf 52229017165839) (lf 1117010368419266646) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862469153) (lf 108860778528776) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 122055723565076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965370924) (lf 102266661453876) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 96766418878476) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 114362363281476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 172051) (lf 15301959780) (lf 172051) (lf 172051)) (node (lf 11363716799950966136852) (lf 9372062967922403770396) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122609976533143) (lf 81373390077966) (lf 122609976533143) (lf 122609976533143)) (node (lf 16846250171) (lf 8707755018878469062716) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389981) (lf 1008913530592428078) (lf 6107389981) (lf 6107389981)) (node (lf 68723570745373) (lf 9298167925027583557696) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 87970862596116) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249067257) (lf 130855843250256) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8191201120230085984264) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 129753110380576) (lf 131407143526599) (lf 131407143526599)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 117661166649416) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731143) (lf 8191147079233580695564) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 122059750096976) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 954870333587488792) (lf 117108525670547) (lf 117108525670547)) (node (lf 1368215) (lf 9371810772940340330536) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 103363622961166) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719085) (lf 7674737355146901635140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241624093) (lf 1116999922454822970) (lf 6241624093) (lf 6241624093)) (node (lf 139100905971869) (lf 76974940848136) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329633) (lf 120956211920916) (lf 70925010329633) (lf 70925010329633)) (node (lf 3318163) (lf 129757271130206) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 105563585773596) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940559313576148996) (lf 9445624753240890982408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778593321) (lf 107762877497376) (lf 6778593321) (lf 6778593321)) (lf 3195197)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 105564391079976) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 5903597691702104670220) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1639378441399517228) (lf 129753110380576) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379454317793297612932) (lf 3211649) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 139653412798566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 8707754992490189996044) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 107763951239216) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1116979578335592478) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 7084387488397454164012) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 8781496933888400261134) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889002892771967038) (lf 8781650085962545086532) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 121508719730829) (lf 1117002671837872200) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 8191020976244990836744) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 7674737328758622568468) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 101166882300070) (lf 123156845821996) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912455614661) (lf 8781316788803793485836) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 120958090969136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 43433863667727) (lf 12483387450) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 7896071240443822080028) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 9445723834631716569100) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523849851) (lf 140749300564016) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929289) (lf 878300894926897196) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504349) (lf 9372062976718496792620) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 8781587005880947834894) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 8191345269503022563398) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357582479) (lf 1117015862219309152) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421857) (lf 122054918258696) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681093) (lf 9445723839029763080212) (lf 130307497681093) (lf 130307497681093)) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 109963645616186) (lf 3288702989) (lf 3288702989)) (node (lf 1486246157188972610) (lf 114358605185036) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17248936145) (lf 129755526299716) (lf 17248936145) (lf 17248936145))) (node (node (lf 115458788458643) (lf 16644595832) (lf 115458788458643) (lf 115458788458643)) (node (lf 134702859460757) (lf 7822194198753371848744) (lf 134702859460757) (lf 134702859460757)) (node (lf 122060220711062) (lf 87970459942926) (lf 122060220711062) (lf 122060220711062)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1270064576834273298) (lf 878307492533633076) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 95509714830349899516968988) (lf 8412670170690432434248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 7674566191972782178324) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050873) (lf 8781641085360360095824) (lf 17249050873) (lf 17249050873))) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 7674728314962298044424) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130857387704486) (lf 8707655924293503942688) (lf 130857387704486) (lf 130857387704486)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025420) (lf 138551887888456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731087) (lf 8117414146134136815628) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 1802332) (lf 2007251) (lf 2007251))) (node (node (lf 117108525703317) (lf 1026927927625547800) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 8486403086197690269736) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 1163278) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 8781541999571487998020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537319477261) (lf 954870336271843392) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401697948) (lf 76974940848136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 140747421515796) (lf 70925010214945) (lf 70925010214945)) (node (lf 3383707) (lf 140753327095916) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454623) (lf 125354795368476) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 8707800026287440527368) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843262521384) (lf 9445615759235775758368) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 123156577386536) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 8781641058972081029152) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171595) (lf 10470121500) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 6346382606463792283672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 8117504218126684389388) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 878296496611885096) (lf 14429642899) (lf 14429642899)) (node (lf 8254890043) (lf 8486367059599694495788) (lf 8254890043) (lf 8254890043)) (node (lf 139103053717661) (lf 8707745986390446866446) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 9445804930211334963268) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990895282853224588) (lf 1026937276360065108) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 7305631303900850290696) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 8707754996888236507156) (lf 6913040483) (lf 6913040483)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (node (lf 101166882300040) (lf 138550008840236) (lf 101166882300040) (lf 101166882300040)) (node (lf 114362699792580) (lf 7305631306099873546252) (lf 114362699792580) (lf 114362699792580)) (node (lf 13503584176538181550126) (lf 107764756545596) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593105864873598982) (lf 13422911560) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751766697) (lf 8412616103305648078876) (lf 106114751766697) (lf 106114751766697)) (node (lf 990909030104334484) (lf 8781713105571002810380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523833403) (lf 8117450201319434911804) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715631349897) (lf 900827139401121836) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977645) (lf 9297996781644673400884) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 129751902421006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 8781650087062056714310) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122608365609119) (lf 1144037463741677664) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557171361) (lf 7231916385199915925512) (lf 106115557171361) (lf 106115557171361)) (node (lf 129757741859012) (lf 9445804903823055896596) (lf 129757741859012) (lf 129757741859012)) (lf 3211553))) (node (node (node (lf 1543577607) (lf 3260781) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 116561118134336) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 129751768203276) (lf 1794187) (lf 1794187)) (node (lf 17248919729) (lf 1622086) (lf 17248919729) (lf 17248919729))) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152768102548) (lf 9150359772062875484200) (lf 134152768102548) (lf 134152768102548)) (node (lf 761947) (lf 7674566188674247294990) (lf 761947) (lf 761947)) (node (lf 114852675792889672658288700) (lf 140750105870396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830093) (lf 1008913530995081268) (lf 2214830093) (lf 2214830093)) (node (lf 106115557138605) (lf 9150620998433449492552) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144037465621446814) (lf 8707583860102396117012) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249050817) (lf 9445732879214366670928) (lf 17249050817) (lf 17249050817))) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1614019) (lf 8707745983091911983112) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 103364830920736) (lf 8121016421) (lf 8121016421)) (lf 3326257))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719375) (lf 139652204838996) (lf 3288719375) (lf 3288719375)) (node (lf 1513262256791076936) (lf 9445579719443640451084) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 137455329886418) (lf 2097280) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 6641530511650192507012) (lf 878307490923020316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 9371954888128416448552) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 130851414065166) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 8781587035567761784900) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 1026927930309902400) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 78074452492296) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 8117360107336654782484) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260681) (lf 8781713150650979549278) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454617) (lf 92369580261406) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 129751499767816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255299691) (lf 8191246169420499304480) (lf 8255299691) (lf 8255299691)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 5903624713299868942348) (lf 5436416071) (lf 5436416071)) (node (lf 139104127639725) (lf 9445732852826087604256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 147337511141389) (lf 13087604776) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416605737) (lf 6346391615862070296604) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 9445669791436188024844) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 114361021104176) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 954870334661230632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16778756283) (lf 8412679162496524402732) (lf 16778756283) (lf 16778756283)) (node (lf 1135028616763703452) (lf 8117459183229922230286) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153061709118554302) (lf 8707800060372300988486) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2214846487) (lf 1144030866671910996) (lf 2214846487) (lf 2214846487)) (node (lf 35738222010417) (lf 9445453616455050592264) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369789603) (lf 8191291198819703324692) (lf 15369789603) (lf 15369789603)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 7181017123) (lf 126455514972206) (lf 7181017123) (lf 7181017123)) (node (lf 114362699792520) (lf 8191075021639542636556) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114718439) (lf 129754989428796) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667109314694) (lf 14362894422) (lf 95667109314694) (lf 95667109314694)) (node (lf 864788446912544936) (lf 8486529180390187106332) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653250196) (lf 6493920524759159963662) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980598971) (lf 7674737350748855124028) (lf 16980598971) (lf 16980598971))) (node (node (lf 828746454143238280) (lf 1116999921515298860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311917) (lf 9371810782835944980538) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 9445723835731228196878) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304359002361) (lf 9445804931310846591046) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999887088878010510) (lf 1144039662764933220) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197728417) (lf 8707655911099364409352) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892455) (lf 114359947362336) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 136352327729216) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 7231916387398939181068) (lf 6376005711) (lf 6376005711)) (node (lf 130857723101360) (lf 130855172161606) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 83418980732527781374738436) (lf 878304192119652376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515687) (lf 7379535391378320605224) (lf 1515687) (lf 1515687)) (node (lf 1007707) (lf 8707583856803861233678) (lf 1007707) (lf 1007707)) (node (lf 141304224768189) (lf 8707863105269526151228) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4093878293) (lf 878307492936286266) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472877) (lf 9372063005305799114848) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 107762072190996) (lf 70925010329693) (lf 70925010329693)) (node (lf 17248821441) (lf 122060555403356) (lf 17248821441) (lf 17248821441))) (node (node (lf 10625756967207516225564) (lf 92369446043676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 8117459179931387346952) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 8781496943784004911136) (lf 8121016361) (lf 8121016361)) (lf 3522869))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468943) (lf 136354475212896) (lf 7449468943) (lf 7449468943)) (node (lf 15101206729) (lf 8117450174931155845132) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 140752253354076) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957683957892) (lf 1144021518205829148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 9150620980841263448104) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 96766553096206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 129755526299716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 1135014321366990912) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523358271) (lf 78074452492296) (lf 8523358271) (lf 8523358271)) (node (lf 123710025113761) (lf 7305757411287486660628) (lf 123710025113761) (lf 123710025113761)) (lf 3244301)) (node (node (lf 1008911880453079196) (lf 109961766567966) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687899719) (lf 8781641045777941495816) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 114359947362336) (lf 16846266603) (lf 16846266603)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 3154436131) (lf 95668786282536) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821735768159698950) (lf 9445795890026731372552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478821) (lf 9445669802431304302624) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 756688309476966532) (lf 3383707) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 139653278580836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 108861046964236) (lf 14698586323) (lf 14698586323)) (node (lf 7852433461) (lf 103365904662576) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563219) (lf 963877533244899358) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 6862999537914772619308) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 7305757407988951777294) (lf 123709890977949) (lf 123709890977949)) (node (lf 70927023726687) (lf 8781641078763290329156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914386137229) (lf 1008916280780783688) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 6493920521460625080328) (lf 12953575599) (lf 12953575599)) (node (lf 141302345375905) (lf 8117450179329202356244) (lf 141302345375905) (lf 141302345375905)) (lf 3211535))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 105564659515436) (lf 3825541129) (lf 3825541129)) (node (lf 4899512329) (lf 81373255860236) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930598572) (lf 108863462883376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567463469188) (lf 13087653934) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369129474381414440) (lf 7084324429206577840156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785941) (lf 140746884644876) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712106168) (lf 122057602613296) (lf 16712106168) (lf 16712106168))) (node (node (lf 10330428900450345598984) (lf 1116999921246863400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 9150611975841031946284) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 8117504219226196017166) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 129755660517446) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4228112399) (lf 1144031966183538774) (lf 4228112399) (lf 4228112399)) (node (lf 96716463925156082222497824) (lf 114358336749576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 105565196386356) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 103363488743436) (lf 745539) (lf 745539)) (node (lf 17248936173) (lf 1605700) (lf 17248936173) (lf 17248936173))) (node (node (lf 188435) (lf 15302418532) (lf 188435) (lf 188435)) (node (lf 1387172460663054356) (lf 9372080982320913285148) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 122060220809414) (lf 8117234003248553295886) (lf 122060220809414) (lf 122060220809414)) (node (lf 16846119099) (lf 8781541995173441486908) (lf 16846119099) (lf 16846119099))) (node (node (lf 1270046982769180690) (lf 1116999921649516590) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 95507501207548606221221916) (lf 9371954901322555981888) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612375) (lf 6936696429023057936404) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358969537) (lf 140751448047696) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 18144022470681) (lf 1144050654123114616) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545776) (lf 8781496930589865377800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 130852622024736) (lf 127008828350631) (lf 127008828350631)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 103365905588364) (lf 123158724870216) (lf 103365905588364) (lf 103365905588364)) (node (lf 5302181903) (lf 8707655913298387664908) (lf 5302181903) (lf 5302181903)) (node (lf 1666398940121808978) (lf 129756331606096) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 117110136283283) (lf 963877532842246168) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465954029718) (lf 7822320299542938452008) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846151899) (lf 107761669537806) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 108864805060676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 1135014320964337722) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905906333) (lf 6936606350433440595976) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 122055723565076) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326211) (lf 130856782774366) (lf 3326211) (lf 3326211))) (node (node (lf 123705863954589) (lf 109961632350236) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 114358336749576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8120770601) (lf 8117450185926272122912) (lf 8120770601) (lf 8120770601)) (lf 3277117)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 109962437656616) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 6936615359831718608908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429788191944845590572) (lf 130852622024736) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 900812294652502150) (lf 3309953) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953480082833550) (lf 138555109113976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 8781541968785162420236) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 8191237171017337569328) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 1116999920575774750) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405299277976) (lf 8412553061706957799468) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 7305793436785970806798) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093884496544365527102) (lf 9445732872617296904260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 846764701413179532) (lf 1135017070347386952) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325087) (lf 8781316786604770230280) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 108861583835156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 96768366002312) (lf 125355869110316) (lf 96768366002312) (lf 96768366002312)) (node (lf 110514274869385) (lf 87970325725196) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538450182222) (lf 122057602613296) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1216014782356905990) (lf 13087752250) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 8486367050803601473564) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 8707863078881247084556) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615707) (lf 8781641067768174051376) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 837764098019508268) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860085) (lf 9372080991117006307372) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 9445669792535699652622) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 8707854103567829532742) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606352326807) (lf 1117015865977405536) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691323553) (lf 129751499767816) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081079493) (lf 8781650059574266019860) (lf 134706081079493) (lf 134706081079493)) (lf 3359007))) (node (node (node (lf 882786900221427845) (lf 3178861) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315267629) (lf 125356808634426) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 1146892) (lf 1794243) (lf 1794243)) (node (lf 17248936113) (lf 130855037943876) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 16912572540) (lf 1220629) (lf 1220629)) (node (lf 103366442524820) (lf 8264916056523206393896) (lf 103366442524820) (lf 103366442524820)) (node (lf 999917328870719638) (lf 6936696425724523053070) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1270064576834289682) (lf 900827139937992756) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 106115557187741) (lf 9150593976835685220424) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144037465621479638) (lf 87970862596116) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224751841) (lf 9445723872015111913552) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53330676293663) (lf 92369177608216) (lf 53330676293663) (lf 53330676293663)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (node (lf 127008761233574) (lf 8781442900588476366880) (lf 127008761233574) (lf 127008761233574)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961356) (lf 139651399532616) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 8191201122429109239820) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 1818718) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 1116999920173121560) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 9150485872852442087464) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294557) (lf 120955809267726) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 9445624786226239815748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 963877535526600768) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401632412) (lf 8117197971152999383048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450695200) (lf 7231916391796985692180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 140753461313646) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893785) (lf 136349911810076) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276696404162) (lf 9445669789237164769288) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 7674737335355692335136) (lf 1925227) (lf 1925227)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 125355600674856) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 8117206980551277395980) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 9445723845626832846880) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 6346436649659320827928) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 8191291194421656813580) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 8117459201921619902512) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 878300894658461736) (lf 10671546503) (lf 10671546503)) (node (lf 12752224443) (lf 9150449846254446313516) (lf 12752224443) (lf 12752224443)) (node (lf 1135030266232520916) (lf 8781532962685419290638) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140204578824415) (lf 114362497499206) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990895282651824268) (lf 1035944475614822484) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325151) (lf 7674566185375712411656) (lf 17114325151) (lf 17114325151)) (node (lf 106993846205060452603936802) (lf 8781541973183208931348) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (node (lf 3959808045) (lf 139649520484396) (lf 3959808045) (lf 3959808045)) (node (lf 936859236700815496) (lf 7674566187574735667212) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943847) (lf 108864268189756) (lf 16040943847) (lf 16040943847))) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686313) (lf 9150485866255372320796) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364884) (lf 9445804899425009385484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114833147) (lf 8191237177614407335996) (lf 17114833147) (lf 17114833147))) (node (node (lf 6789122479188201341064) (lf 1008913530458210348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 130851414065166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 9445732873716808532038) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218043535) (lf 1035953271707844708) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 96766150443016) (lf 141300197728441) (lf 141300197728441)) (node (lf 134155788370116) (lf 96767761055776) (lf 134155788370116) (lf 134155788370116)) (lf 3244321))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 117660629778496) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925259) (lf 130851279847436) (lf 1925259) (lf 1925259)) (node (lf 15906513073) (lf 120959567364166) (lf 15906513073) (lf 15906513073))) (node (node (lf 46732801187861) (lf 711652313336627224) (lf 46732801187861) (lf 46732801187861)) (node (lf 134153036538004) (lf 9297933724652820332584) (lf 134153036538004) (lf 134153036538004)) (node (lf 8255168603) (lf 87970459942926) (lf 8255168603) (lf 8255168603)) (node (lf 114852565098911132447113276) (lf 8191345264005464424508) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4093911069) (lf 1026927929504596020) (lf 4093911069) (lf 4093911069)) (node (lf 106115557138589) (lf 9372062992111659581512) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144036915530088606) (lf 8781370836397368541204) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224555201) (lf 8781713142954398154832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 8781532959386884407304) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 8117414157129253093408) (lf 6913040457) (lf 6913040457)) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (node (lf 184723389923400) (lf 7305793435686459179020) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007157) (lf 122060555403356) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 1008913529384468508) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 8486529186987256873000) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 140747018862606) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 9445669822222513602628) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 1035935129564659776) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592315) (lf 6493893499862860808200) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 8707655917696434176020) (lf 141302345490653) (lf 141302345490653)) (node (lf 3326217) (lf 9445795937305731367006) (lf 3326217) (lf 3326217))) (node (node (lf 864779649745649816) (lf 94568603549726) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026937276495052932) (lf 130851011411976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909419) (lf 8707755003485306273824) (lf 909419) (lf 909419)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 6936642381429482881036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484325) (lf 9445795903220870905888) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206988891270258692) (lf 11543863340) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11215908654132681343016) (lf 7379454319987958022172) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879364) (lf 120955675049996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693423836756607032) (lf 8117504237917893689392) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 16778772667) (lf 8412724198492798189612) (lf 16778772667) (lf 16778772667)) (node (lf 1135030266232471708) (lf 8707754993589701623822) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153061709118423230) (lf 8781587036667273412678) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 2214846479) (lf 1008923977362178134) (lf 2214846479) (lf 2214846479)) (node (lf 35738221944865) (lf 96766150443016) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772475619) (lf 8707800032884510294036) (lf 15772475619) (lf 15772475619)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 7181131821) (lf 136351119769646) (lf 7181131821) (lf 7181131821)) (node (lf 114362699776136) (lf 8707583855704349605900) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040911023) (lf 130854501072956) (lf 16040911023) (lf 16040911023))) (node (node (lf 95668115988618) (lf 15033524320) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7231790287708884205582) (lf 1761367) (lf 1761367)) (node (lf 17114816747) (lf 108864268189756) (lf 17114816747) (lf 17114816747))) (node (node (lf 828750302635278472) (lf 1135014320024813612) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 8265042170506912530496) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195679) (lf 8781650056275731136526) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249067261) (lf 120960238452816) (lf 17249067261) (lf 17249067261))) (node (node (lf 999903581619609750) (lf 1117019164512288870) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115288670369) (lf 7305757404690416893960) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927779) (lf 1310752) (lf 7449927779) (lf 7449927779)) (lf 3162411))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511117) (lf 138551351017536) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 7305703363693911605260) (lf 7449747535) (lf 7449747535)) (node (lf 1153052362329948336) (lf 140750776959046) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 83418980840616371454885892) (lf 864774700667502616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 7379562412976084877352) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 8781370833098833657870) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 8781650081564498575420) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361941) (lf 954870335869190202) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472861) (lf 9372081019704308629600) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 108861583835156) (lf 53332690051105) (lf 53332690051105)) (node (lf 9482770506747171569856) (lf 129757136912476) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10625756967207516225560) (lf 94568469331996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 55531042054213) (lf 8191246156226359771144) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912811049) (lf 9445579730438756728864) (lf 6912811049) (lf 6912811049)) (lf 3359031))) (node (node (node (lf 9740205152083657170950) (lf 3375485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 138553498501216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15034097864) (lf 8191237151226128269324) (lf 15034097864) (lf 15034097864)) (node (lf 8389566565) (lf 129757271130206) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957885309060) (lf 878300893987373086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 9371981909726180720680) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 8117360104038119899150) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 130855037943876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 1144019867797536832) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341883) (lf 8190993954647226564616) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 103364025614356) (lf 141302345490593) (lf 141302345490593)) (lf 3260685)) (node (node (lf 1008911880453079192) (lf 125354929586206) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687948871) (lf 8707863076682223829000) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943843) (lf 8117504229121800667168) (lf 16040943843) (lf 16040943843)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p35489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2540e781d507461ce47538ea51d0e0064486813b03160704479490d861a42444864971a0da25c2484c30d1f61240648490951201242604a810d0fd606ec1cb897e91d3425444c48df8aa60a2a46bc095071204640dd48a3914625c448488e89147228c46b88de9147075c82643a9a0da22c21a7c38b0e960f2a11bc3a9117e41ac7f8834f046e22421a7c28b1fe241ac1d481c521364262145c1c5012a06f48494237812a07140e6889921220e241e281bb06b60d3c172889f115a0a2c11b88a2a1370c1400c80ed02753fc61d486cb18c7115444a851b18c50066016802b003200840888ff0a1330ea445f86cb08aa145c45c84f11d4941ae1d481c5117e22c439b906d20d6075c0ea909111222254086909902750ea61d49095812a067c67e43a987522262631c09318c50ea61d490950eba22c284ac1c507521fac4585091812a41fe16f82db03751fae04a907e875307141d48ead0e561fac82b88d28fd7425444c43a98e4a425484881c50126025444c9057037a148446986ad21360df43858891110a07441798887112a1fac0ca83210751426e0e28095012604340dd82db0276426444a8c6382aa05646315099812a04340dd8375037a148446990830d5a1c2c3f59097910e221284ad09107320714049819b06f64254392906920ba06540c88321019e03ac07688a911720bac34382c520660ea284acead0e6a066c84b9068a123424484a85771d5a41a439a90979fde232a84ad09121272264680c0950346067c6805091838a025482b81bd0aee3ab439588d2a11f0c2c351508d89b206a40a4508b85c60f2a844c1f30791421e0628148a10b02640018148a107025408680eb037622a41c78389115a3dec45847f790fa1fda840cfff07c941fe1c483cb05be06ea83ec14920f73e4c3bc5079a0e6026283bc11920eb1214265507387c641c63c187e90ffd41be402886d0f1141b60e2802d00560064010809520d606f42a6839703763fc445f81d7112141ae44c81cf117d41a644c81cb1121419e06a82c491af073c46b49098396075c48450658a26417644a905d1131418e45888cb0e5e234a830c2110b9d412e1c3904a90cf219c162504b841a0abc145504387120f2a14ac3950c82083414a49c786163ec24d9c691208525e6181838b05760f1a3eec7dd12f120ae82c882a8f630b644e387b08fbb412c4d9476b8ed61f7282fc6b70e3541760e488b0a0b70d6417d869505a54166443886ea0af02542a281bca0ab1b0c18f505385f60f1a828c6230dfd26ce4bf873913651fbe3f7904f90ea21ca826c1cd1201412e396872f12e1412635b86faa08f0bec16950458c4609b2821c61f0df541060498db904a230ba81fc7d910e107061cb81ba837b06f417181c0a07b058c6c0503b8d2a1bf23f8c76b0fe140e61c2831691031a3c18086a290cf40dc091479d91021e723b6c76d10ce199a81bc7d90f3940d62cc85cea0671fb43ecc8810fb140c6361871e8fbf1db43ef82d89f4b048c16c8fa50f3520b64168f8aa05f086431f85d0a05b1a6416a479f82c605546a847698ed21e7a815c6c30ce93e1e3618f86a0530954813c5f30c194096443882a85231adc38e428f851e0b84148502382fe0802810c3e3203b407406e501f822204f280ec7fb203721843cb4703890a12e237fc7030cd21bfa80cc6bd0639405e0889015890a13227f9c68b1fe5404e33785b28b771a4c38045b5842a16842e643cd8cd219c425b41418b6a19ac2dd413982820b7c09c43c9879a0b6c1e44ae395ca2b843968ae2a0230c2c807c68d0d4d40360bf84ad0a31402e0c1804b0149402609f813d200f05ec802c09300920292801c13f036a0b9a426c7fd0bd21d963b2884ca0033f4c7ea8fff90a63ff643687f89ff70b841e34ff9809206240524ff7860e1aa23e4c04b07e509fe13f82d90f92271e43a87e0881f0f5c20740a78126012c05349ad86161aa24bcc9c7135a1cc44bc45478c72116424585470d8212f626482e30e3d12d625a866d09793fd63348671096508d610885d0845f08bc16e82349fe70c2c3534ff1821a042c2a8845500653fbe18686a89fdb0c343534feb812a02f27f4c57d0aa93f9e10c8fe58b3217327f1c68b0d413f8604d8fdf85423f763bd887d0f993f6e04a80bb017a022c044811907260c247c44fb588423ed27ecc093014d3f5e43d87be9fab0f3c2d5803b07c93f4e2d5860a9fa304846d54fcf82f21b4c7e6c09d09fa3f2e3bf8fc990c220ca7e3c19f1f8b017c23380ae9f871d943e24fc18bf211627dfc83d0ff93ef61f287638ec61fe27ddc6f10ce91f0643e87c09f73017c7dbc27b01613e3e7c787c08c1f1b4c3074fb580b201ea7d9c5f704ee090a7d8c6890d493ebe04580891f5b0c241164869898220b6333882d110221a23b1c7630efa026a400c87b10013eae2f9860a9f530b0c7d3c2d90fae3e9644387de9f4704840ed4fa18f7e21ec3bc4f9f80be02c27cec03f013503a61cb86b701d13e6e22282429f331de47cbc87b0f093e5609682e69f2721ec3d14f918f4a3e3e43e87869f1b215c41e8780908b211c4224f8b89021302074c5450e821c7a070c0e101d200ca7c4c21105cd3e1e1c8831e9f0b0e44361831a9f070c2408884cb027a01a4042840e9f0308642e94f7f842217327bec11109913dee17583230751) (ReplayFast.packedGroup 6 0xa8c889c7bf10f61f2a887c4432127424c427510ba1c642e45ca884f00c621ec3df90ef1fd543460b0906aa17f43448858157073e438c222910f0c1a3cbc87b90bf0f9a444643e8830a21f0e7c886c85510c21f9c3f0510b9f9a066c22190b91be6213c0b29092a1a33f3486890e3033643d422284432216183485c839f02ae43dc3e687d110fa21843d287e50f7205241a681d90186031415f811f1b2a062402480f4a2171c4c26f85770a9e213c42a887b10c21f9c8829109873e441e0ab87e186260d2216cc7e105b144163d184df036e066c2218313029e052c06281511a961464881c4a70995434687190d0a1eb117c7944fcd88c23f3468d50d7843e021a862c5a707ed42fe22190f49f9b117c87190d708ba111404a8fcd1d863b247628ec7217e183487288551d82218441990c51ba615fc88150c5888615a40ac84fc9f9b025422f90e321ae117486290d31f9a2f7c5f18be50afe1c4c881c5530aaa139405d90fb80d6132a7e6c09521c6117487d8fcd216e4406428887d0f9a02fc1398225054143ee23782970cc543e643a88889f9b117c22e90e321ae431487c80950afe3f3405d80bf00da01ac13990fb0e26154c87fc55509ca132a87dc44508863ce41e0860d03fe07f4427885110a6047c0a8817b10f621f44368d970f461f343ca80c50072036c151832302993f3604a845f219a439c43e87130ee2154c227845321f6323479780371f9a026c2388781107a1f1487780c100a243f6112807aa1f7025422284430c1a433c427885310aa322443d886d10c205943df87f9106613fc27e849308e243bc0608645002e01b481a8fd507ee31da87cd0c721ce43cc8728f33219e322a879cf3b219e3242873cf39219e323a863c095217a005c05d50c588c2117c87190d708ba111422190c5012e432c86390e117c243a430690f317b9431e8188df121ce1114871839f218e43e430650c79e5e15a486350f9873e214443e87cd21ef089415350f58ad24362863d0e3218e3cba879c56902e243c642a8fc909f9439e22f90e321ae3cac87387131cb943be222827321db0c4c12250eb89be154a862c0951bea0e7c866887d0f9a4312874cbdf17c62f94872c4df0e2643926fac45d08be11146fd8df51bf242743898df321cf137c872c5770aa5438e125824f1d8943866698c3521962e5286bc46121ae346a86ec57921b9437e2308d1aa1bb060c26f85530a32146c38b90db8d261bea865c093219543660b884fca1af435c04984451e4e1834428887d0f9a02fc13982a307423afa86bc4451e4e183442b883d0f02118486b8c1121aa341a86bc4451e4e183442b883d0f0243448698b69177e43560b0809ca1a7025486550d19e4e321c867c0372151433604a90b32197018c05d50c982da0272863cec502ca118468f8095088613f441a883d0fa643161518273017d3f3622181791f99430e3068f26a183144c52f50bf9d921c4c76350b7888a3ccc85b8ec2a17b025485dc183014942e62228df71ba642de12c860ca16b18e432f50b38ef62144222860d17c23234858c037013542be23d90ad854e42ae6318820a153111483450a78ab2146a852c3131bb9213642683e4a14702643bc877b10f621f43d187710292002403d50a1830a080284fc03700f542766fb90651869426e0aa8901018a41f23d8c8610f51041e0a5814d020e1ec40d55099813a42563bc909390f61e8c848c313029542162b48de4a1071c4c2a950798dba1ba433a506d80d210bc207506b909e215c43d883d0f461e048425069a0b2026a832c6d304ba05e4831c60d1f1a027282ec8cf10690f061d883c105cd41667c6860ca0af3d74826c5691c1540c622e8f249fe3117c7b34fe1806e08947f04d018d961832631c83d0fa525fe0d9855092e3208c41b8475088613ea488c03f20f1243602684ad07e1240601e8167013123ce0458089061204ea474c1ad03620b9a46fc04707e5235e2b4847a91a700f404f8f8d0c15233e41e88569197114c2a8453d8d821d2429e871a8c7318e422c48b9822a1322458c391206122b607582d385fe0b4a3c2c78510f61dba454c2df05b6070a44cc5790a35205e40b844c912b1fdc40d4891807e222e04d84750fe31e0c3f488228fd70e3c18b47dd87160f1a3b9c77d051701ec11bc86d0ee5006611b88cf0fba00640e2835f05160f223eed0950032071444587eb05171fc400c81c50e861f74145488b98c61fc611b88cf212a00640e287570fd71fac44c47dd88aa154c46b854e803308dc00c88ce8753416444243758f0e075643e8850803300640e283a9212222a43ee81c5012a11540de854f023206ec1c783750a42424445f88b111a622b40ea81d70d6a2254448870b0276222c3f890828fbb1c947d887dc915308dc46783a9038a424400c88a90ea63ab2454c7251f62418a1d4c019075222c4756823711a61cbc83488cb1212233a1d4c01908aa237c45883a920d11d0612a8ea887531c9411b81c501260a2c44c905d119e15dc1bd8191032a0d4c3a780cf01da03ac19088ad119622e445482f50cf63dec0e0d033058900664748237038a0ea482b8019119e1d040e04019838a0ea482b823700321d042bd8d01122123a61d481c520ae41a44584019838a006482b88e883830714832859280331c140e2897112023ab42b58565038a)) (q (ReplayFast.packedGroup 6 0x43243c0877b107a21f43e987b5054609cc05f819b03ba156423890a70a2e063c24984ad2171440e26f8c91191e15dc87287130a36145c0db854f2206063a85cc9111dcd37d622f84df1bea30d46fd8df921aa15dc38987790a9e21ec88250a98792420e1368a269bdf40c478b4b95904a3c7c2348f1a904b117c22e8f348f3b1e74412431186223afa446c4df21ca41242a94311a2360c42298c58308fd0c466f7888d062214c468d8b9508da3ca432686ff146a0a5c1344b9581260a5c5bdc18321250c461888f16815b02b4151489f8afe420a446cdef0a620c4485c888d16f611b42358b952152227a510c7190aa5227e14b826d1442227c4508a35144e1c9437f8583145a3fdc519872d146e1adc31c838b09be1c7a854c3110a6242e44468b7b08d60e845104dd39e6641947964b95991e2e5479c8583215211fc01f84331dd9288614b826d113e228451a8dd30c9a3cdc37f827509be2884859c63b08b1374e14b828f04ea28825bdc4451a3e30448549065007e00f468e8d0f224a3302446c531216621f43e6911d062214c485c8b7b08da22341d0864d1ba5447688e82a297bb11145b48be120ca2f7288ec27516f7347c60890cf16f542e66428161223937be12590b902ae37ba896c6bd063144ae1ed8674a23f010c05250b9849637bc29890b904ea346a85cc39f21c137be29883111bde334c85c846d10a237e443e87cd0c9a37ec1d0911ea253047c03b511f84ea0a8a887c2751a3d442e3d18ec4a1e73b147c9884ea1db35f45ef860c8fcb21f43f250e7860a0f12870c3131afa0d243df887b0fc543362ae84fca18712b407b50b786060f1a761c443109e215c43d883d0f461e040a48003013d35f622290ec97bf3f5c42745318a623afa5dfc7ad0c1a1fa442c4531977e025414b90e106222efc88d8531088a35f40cd81b31d86401c5ef90b70c1a11a46ca8f391d8a1e8c43d87cb1d9244a25efc531177e0c4488d8d7d033606cc7619007012a214443e87cd1d922f7c03180431fd6029413981e321ae0a82764c0950e4a0e841518273017a005c85e80a50dfe079452f4bdf909e21ec3d18bdf08d23af4762c443210d3af66cb864d1b312f7e428887d0ee2213c43d87a308862f7c79b8ebd0292161c0018009223d3b0e2228443062a3c726becbbf223614c404a84450886432c05d80bf002e09cc052817b1afa18346ca80c521de1f14189883d0f56053275ec22517bd35f6428887d0f9a0a841128bda977f14c41888ec31d8a31ac75e825b219e42a45df8035007e00f40318eb11afa10cc763c12f01113b0e2988311218605447618ec71d9211a486690df012a11140b08c8d0c1a213c428887b10fa19343df87cd192243bc1d080bd054e018c1128b68a19b05846474ec982c2322a763c16119093b0e86f809503664334869887d0f9a3b0c2be80bf03fa09cc1cc82a29d873c7464290cf17b1374e8798be4972b111479c8c8f20ca3cc2446d0e717c520c609882e68a6302541888297088a442c5ca88311d863b146e98ebd21c61834428887d0f6a223487084691d8e193476483a50aca1cec29881dc90632e5404a8297106243860a8909384d202a2418cb950622442c84990e103363c5c1cf911b012a1114221910f216e18342348f39225607743da887d0f4a20c40a484fd018a3cbc7fc8d94a2571594894c64d1e75449e88a80be972b11145ca8ec518d6096c86790a90c1a2efc002884f00c621ec7f587bf04e6090a5cac31121be430c5ca816d190d2e562228def1bee30d484e8173219e42a46f98d4b172a00fc6f0912587aa10cc486512380c63faa88ec4451e3a418c642510ba21644740a891231ba640140a98d7ca24744740a8910b200a055c0ae8d4aa23b447471b51218292003c7d9511da1c206e4849839f052e447288fc07b082a11fa88ec3170626292c52887550791440624984fea12743840cd8443212642e2870d11b21c20e7c880511b84b2396a880c095017e09cc15187cd10fa1f943f050e1a216025c05580951bee42e487082592201442e88591171ba60554635511782c2055c61a510b888a430c7628c6b04b6418a861d0c3190d43e687c8b68a187437c222809d0f0220f442b90c2a1f3018c05e50df84b2095c64647838fd21e0a188c31121bd434601d83e29f9b047c03c43119f9a066c22e8443062206cc76190b7109e21ec3d190f921a2322a87cc09508860c4c0a5816502ba3cb47fc8d92862302547e6819b21c6117422283111d863b146e981b70c1a213c428885510f621f443087a30f6a20cc87c8bbf20d631ac021910b02a20292835c44302aa41aa87cc4450c1a2154430883310a221f440d87cd0f6a213c43d87a308be3b1c22e8ec3219e31ac885815902a63b046be90bf1d9215b41d290f8a217117c763845d1d86110c0a480c51afa442c76090bf1d9215b41d281dca17f1c4c85f510b888615a427e50bf89be06242bb85192206153a188d0311f9a066c871910b217e37c40ab8310a1f3077c153807508f51c3e43087b8862311142218311062b424c3064311873e117422f84431e7615b40ee87b50f7621f441e87a50fa6223c0a5814905460a9c39d8311062a031c10282230e1e43e416c510ba1c63f340cd910b02ae445a88cc7cd0545445e1cf8095088a443c3068be100c602f488ac27321de) (q (ReplayFast.packedGroup 6 0x21b43df87f9048600141f248998ee21e4e43e879281030204000807e8623047c0ff40ad9e4e0c44056889898233f4c2d59080815b02b4793477587aa1dd428b4b69895612943db4471807e110428d851702a2124c839809e815b0c4423880ad0d9e2da45f2c64d1e552da65b48f2897c33e3404f4b6988d23c923bac4ab094a37ba056c47106221dd40568f270aea1b2c26f851b0312060c28b849302a21b3c5b4839f1822348c6cc819f1e3a2f9423f841508662f82608c6cb0aea137c28b8d2121712da626f85751bf6334c2368d211bf102b63ba83110d9611c42ba84df0a2e124c28d815121be2da468f8c8d013a1e0441e87d3015a37dc1cf910f054502b6646815121be02743bc887b0f461e0441e87d302fe365401e80c51d8a43f40564b698d9615d426f85170a361b3c5b481c5031e137c2ba844501e2129c25684af01ca03b46088d2319223bbc0cf906b1fa5304614b8c1121721c4c75ec54f186b04642654c11838a15442a984cb0e221c5416f811b0cea0f141ed88a308b2168c0194b698d9e1b2c2ba84df0a2e146c0a88443186a3efc60890f9033614c420a8433217218a43268ebd19222f945b48d0f844a428a5b4c03d00722da2608c5750d96137c28d85170d9e3efc61a849302a2110488d819b0a6210545f0864d209e445c2368d0f1821446e2ba84df0d96146c28b90f91f7d445e2228c8f1dda16ac46950fd86520ce487e80df10da1e5287ec4430f4e43ee062814ca1f31b3c79584df113e42e668d846d1e51413e660846d1b2d40c682788429f7f063c61ac15102fe12b461a4be188823bbc6cc80411d8a0f8c3e8c7a310f61fd23dccfd30b56215c7df83e08eeb11c42ba84df06221b2c28b903120ee066c88d851b031242740a887751bee36541cf8f1d17c24454891477588e215d426f83110d96145c818847f20ee06dc0dc819b2236146c0c4909d02a20a5c36787750c5242e41cf87b9094a10cc09c865b17b6363c09089d309961d2c2a747b9852e10ec0318043224609cc15187d110c21ee40ec811f010e43a6106828ca1c701cc21d50b9a13a37c283bc09520ed40c623883110d9615d426f85172062427604a84df0aea06cc83bc55120ee02ea818d0311e4d41de24290faa06311c42ba83110d96137c28d81510a2e124c86f90310336063c2568c35073e4274079809520ee42e404e90f8a1730c443bc887b0f46437c14b826d0886052c1978a22a13b321c220809d0f021dec41e887d0fa61ed415381d900ea42e283bc44504e60a8c3e6887d10a21dec04e8fd318ed30d661a8f211bc140c618886cf08e215d436584df0a2e15442a98e5f052e439479ec715090a025426582e500d60a340604f21813a1e0441e8857088a3f4a238c4711e2d2dee0498b7a9e3b048476281d91be71e8c43d87b29a4343945eec71320ed11c618884711e4e22663698f2288e32f74049829716f611c23dec4df113111c623890308f2f1fa43de447188be118418886cb09be11c468f8d210d9e445a238c45f21c62f7418886cb088611c40cd81b70eea1b3c6fb856d02ae37d43da887d0f4a42423bac4df01260a5c3cb8dd3079237ec1cf81570eea36640c4851d11ea12bc2538def8f6e11623bacec50f4621ec3e587b3054e076410f811f02421dd45f24dd389be15dc389851717c741d42a747b78c0217fc33a479789be3cf46fc8577073e055c28d81891b2e3b143d1887b0f961ecc15381d9043e047c0908be30eeb018c021808688e30c443658bdd21c611c43678f2688e311c48728dfb073e024c893447188be117486590e909be024c79e8df90aee0e7c28d851702a206242498d970242031401c80dd0f2a1e5c43688610f9e1edc3ba82a303c209cc23880c100a201e25eec31121be37bc7908f1d08c211746f9909d1ba606cc8698bdd006e026c3c0877b107a21f43e28771012a43bc0608051085243f26e9c4451ba544c60d9889e9e3b3c743698f189be70c446f78f2121be110c2308df3073e05b486487810ef220f443d87d30f460a8c139909d221644760cd9090a217025405f509d9a3e1b4c68e4f21991a1b4c6444df3888a42746f94df5873e07726f7d0df062237bc6fa90311e3a321478d846b1e4234627e6cd7d06261f0c3d8814a9e431b3c79085850d96111488591311dca058486a87810ef21dec41e887b10fa215c3e987c50f461dc4305911d0b4e3f340cd8ec51b1a44e60bf9137895a147a7e6c44f012a161486980c117b2005c028806d00d600dc1fb83f30782142c20a8fcd03f5442e36584430a36145c0a8817f0926442a6fad0df0d96110c26f85790a36145c0a8817f092637d4642910ba26e36326fac4df21be118422f8df51a3e30446908cc10d9e02746918779113e21ec0cd910a9beb117c86f84431bea1b3c6468d95226f027401e80c50ef21df443d886d0f461e5489a4df58366434c26f8521088637d4874809d006e1de43be887b10da1e8c3ca913921ca44dc6cc51398886365c89bc0c5226b053419780dea267027c7d08d7ca26300fc222912f81361e0441e88571fa54476222827305460ca41224df59922227c6474def9bde3c5c793846108be137c18886cb0d9e37d469091179a4644162bb9103a1ca1c4c28b9077a0ee153a687c9111a1d37d688b845f09be437c18886cb088202546fa9103073e) (ReplayFast.packedGroup 6 0x1834428885310aa21f443688610ee2212c3fc8833219e325427f8493193a15fc3899131089e139c2f687010d2208942108fd51f6a31e401a83f68bdb1d7c34e822508423f547da85ed18f200d48624aa788b62aa43698aa719312aa622d8c95154f00dc04e877b10fa1dc442147a98742118c22d87a917d643945f747a987360e741d0839908c6116c5538c971ea23d5486780370b0a027419487790ef621ec43e87a30ee2116c2318059038a119c2218107029a088406280770f523672553c05907360e741d081c508ce118c22d84430af2137c8728f59193a433c01b809d0d960ca43bc877b0eea21ec43e8ef70f461dc420d807b0442041a54ec45b08ca39a2442c4850ce91ea608f817f03f50afe05682bf0f5121ce878860c908708947da47a988b63b2a15fc0ad08c6116c15f8e648cbf0c4c1a5c4431af90afe05682bf08b63d0a15fc65f015a0afc0ab839f04b211141a5870da21a18321a5c6d308b63cfa15fc2590cbe02b422d8445088637fc369860d109e214442a887b10fa21843d187710fce20cc15f819b02ca424215fc0ad08b6197c6ff81650fc202b422d84651c0a0e84703871307360e7432f8dff0f52118c22184ff09fa124c2ac855309ce0afc2b88843108221d44438873110a1c34563874d0e022b1433b869e857f116c1cd839d08ce33548658b9700b2118c221819300920c4c1a58107029a0afc11080c3000644a407d4a959e92325c8328f508f53197c056846708b611143d48c131a4e419469547a9815a116c32f87a9073e4254056845b0cbe1ea454e839f088a110c12c8a950336065455386d30c1a213c428885510ae21ec43e8861107a1e8c3da87e710661e048808c24954f34b464a4a95815a116c32f87a904b22a741cf829704da2a5455383c90dfe2c6436786d31e9d2a9e0ca875d154d2a5614b845b08ca1ea4556910b04da0a2412c8a9d073e065454a4a9d82da05c464a4a95954e2a7455483c5039a0c1454a4aad888a3d348328c9a8f5311147018dff20ca30da32fc7a91a5e1644056845b1e8602b4233845b1a4a02b46cf8157015a1ea46618d2f052e0f246cf839f09be024c22d865f1b42150c5a088f5155a11641ff8637155d2d06049845b0a263d1c367897d168211641ff8637169136861cf84df052e0f240498da111ea116485a863b0c02155c060806b099619b424286fb0a3936861cf8da11e8d367e22d8dfc9a5f02b43d4846308b615dc7a04cc38ab2119c22d82971b3e15dc1e48cc3182634ac66a8d2f02da0e7c4f28da18d9e4302661c5591b3e15dc22d8fbf073e368464c825702da330c8644da188b615646cf85771f7e0e7c26f8297088a09646d0819b20d61b3c306885110fa1ed46f1c1571be936861e4910b012a197c13689332165367e233846308b6325c7a88d291c02096c0b6839f20e6330e3c0877b107a21f43e987b5054607743e1c2730336442a3d4c0ad08ce116c2228cc30f5234ac66a87c31a5d353628c869311191ea6231845b088a1ea47aa8f511c021f0e36783a104b242023d4d04f08b61ea4701839f0496116c2328f5709be110c3e1819b02ae353436583131afb0d240a58f930fc535360ab845b08ca3d5c049851b0a2e1dd40c484931de6367c76280c50f56408441e8bed0f8a43bc89147c38aa6190484e47a989be413c22282591a9a1ea4306885510c21f9c88447a98126119422d86cb0d9e146c28b8f5b02a2062424987751b423bdc062902117de432c891819b04e63b143d48d7d10c21f0a6a6c25909be116c2228e070d9e0e84306885110a6215443e886d10c21f343fc87e708b6110415182730fc2448c0a8815d172e14646a68493095a378c20d90d0a14703040138638a09f119c22d84452146413c6098d2b19aa34bc12d86cf20b24322851c46308b6111464b8f551ea2096c367905920e5413e22d84df1f7e0e7c82790959932095c8648781107a1f4c15182732216066c696504f873e116c2228259209e066c83586cf2103183442a88610fce441a835cd2d1939413e12c839f08ca116c222910b0aa609cc82786cf0c1a214443e9118a09f19047ad4fbf888a380c7038c3704b21b3c3068857107a1e0486a4cc3815a1194233846308b6330c7a88d2b1eae380c872839f033606dc0ab8d2d193242fc6698d9f0d963b143d1887b0fc6092c3f04d2d82ae110c12b90952191330e056846508ce118c22d844504b23efc306884f10f61e8c835904f1a5234b466a84df0e2643942a7819b023242fc66181691d89413e827844504b2183442a88610fce213c43d87a32212420284ec093017d4206232845b1c0a43940cd81b7217e35340ae8ec4a0d7111412c8fbf0c1a215c41e8781015a41ac839c46308b6325c8648e00a0d702b412c84451f7e183442b883d0f0241ac427887b0f46116c22190e5033641cc0ab9090984b110c86481571d8a05241a681d9184a030c15f811f01f141ce61b81611d8541ae232845b1c0a432464d502180821104090841b20413efe36580ad08ca119c231845b1f7e34a469684df22053efe05686cb08ca116c7df904f88c6116c7a04fbf99a63d127dec03f0b563ef26fdc58309be427428b4df9821a23ca6fbc47d14a5374e27d8d23a222206a68fc85110fa206a669d0e5036e374a056c0ad1d7d323622284411fa616ac427885310f6)))) (q (q (ReplayFast.packedGroup 6 0x19341e48d41162a092c2ba84df01262d042a78119033606ec1c7831306962ce43948b3c962b0e7c2ba84df16292d26386839f020e15d426f80f101260a7c05682970c9a0f2458a8b410a9e04640cd8259073e2d225b1c66f0c02173c3224b4986260d2c36590750a2d2d062a686390c7a25bc1ff8976962b024c2a988b30c711c36563810701e20a7c0568467088a337412c8b1519c20e84367870c962b15d426f844521ca1c4c0cd854f023241d485f851719721b2c879860c9627298452c872d14b92b1e14f80f10126137c0838575136606dc14b8a9d017a005c553c2691fb126ce05f86410aa5228e2b584fc81e3228c078829f020e2a9c1cf89b3020d2aa604a80bb017e009c8594aa7987e095c70982970c9a0f2437f8e1f07421b4418a48a384960a5c083829f114619341e4839f052e420a451c8a30336041c2ba80f1053e02b4233829719ba30fc0db82570c9a0f2470f83a10ff21b2c32f48a3820e15d426f80f1053e02b42338553155233ca078c29f020e03c44518aa6956315ac5a24aaf94be2ab636786d31a792a9e1cf89b3852e19341e4819513c9228e078839f04b20a7c08380ad08ce1114451819b13662a9c38686cf1a5a306a553c57509be096422287130a9e046426584850a2e1b2c55349b39146041c2ba84df01e20e7c12c829f052e02540db864d07921fe4136893308b2180431b86fb13662c543448b130baa2c5a3fcc4df0a36145c0c784a70ff2132c2a747f9812a1fe2451c1070aea137c0788259053e02b42338297088a43942a8855307921c5c55488a3154f183442b883d0f02027460a48a38d96146c0c785170a3603b44518aa69553025432090a2954f12142f6c4af0cea1edc1ed845881e3096414f8107015a119c14b844501e22a9c2f6819b032a19341e486ff04422ac430683a11d86310a553c445181a419466c45eda1a6193422285ed173641945b145ed84b20a5c1e486ff0442433c62183a1062b09b458c42218d9e1b4c70b40f184b20a7c08380ad08ce111411080f1181a418c367864d19c103c60cd857509be09642228095036e0c54078860d0bda018c05e8a9d8c8218ec2a7885388b21f561ec84ca8bdb3b0c5b140f18aea137c36586cf19a6146c28b8b9d0bda063c07880ed00c61054044431584b211142218315012a137c3658cd30fa908862ba84df04b2119c22290e50aa6214c606822119c1214e12c844521a6214c5b182211739214e04a8297079209643ea90cf18860e843fcc26d126618e23eac6cb0d9e310c3ba87f91bd917b636586cf0a36145c621818f095a11c46f6429f815a11942f6829f1ed611943ea8853073e0964222870c8fab09640cd844508863854369860d109e21ec3d190a502951ee636984419d86183214fc0ad08ca119c69b80ad08ca3dac05685ed0faa024c7fc81b70372066c2328297088a096454e839f154e1104306884f10a221ec43e87a30f9a1ee40318043224609cc14f821f010e04ec16e828c8f733b145c74441815a119408385ed03361f540498ff9153a2a9c2ba84df0d96145c249825908fe10545fb84331dfe111422087b8954f0e7c78e8da8953b119470747d5833611947078d2d194917b6056846508ce17b43ea8d370126119405d80bf002e09cc7b58fd90492214c222860d10a221f43e68e0f152b0e7c15147d5815a11947b585ed015a119454a82590fa92a5623288538da639ea2f6c107015a119423385ed1a6e024c26f85750aa602fc83b83950a2e212e39f82908bdb02b4232846719ea02b423285ed1d051fe620d84708bdb02b423282590bda1f5662b844520c517b6083857509be154436585170d9e154c05684651d0a0a5c79e4107815a116c0838eca8737132c38b854e820f02b4233845b020e349215fd0e521b9041e15f80ad08c6116c14b81070bda0e6c0d98b7b02ca3d222f6c2bf020e02b4231845b052e1114221839b033606cc7a88b7b04963d24369831487370afc0838095015a118c22d90c7017e09cc12585ed088a3d441cd8f488bdb02b422d82bf020e11942f687d5012a02fc12591148fab025415f80bf051202b422d824b07421fe418b8273052e11143ea90ec8ff3025405d806b1eb215fc38990ff22611f561948269144917b604a80bf04e6431c2228f571e9a09641cdc6d321d9041e15f80ad08c6116c083819b0366092c64b816108864262083c0ad153a118c22d90d3020e17b41cd816116d517b60b0816519290e6e1cd8161192d0e6e3ea90e5073617b23eac16119310e6e12586cf07351f163f487d48f5307f40fc8305078d17b60b08c9c820f434c056845b153a092c2318445020e2dac5f58bed0bda41945f445eda1a611148728bef04431b3c8314107815a116c73380ad020e088422d824b0736116c125844508861b4c64a809d0f021de441e887b06261f143d1839d829a003c123422188b6092c2318221192e02743c0883d0fa643da110c45b153a4394733845b049608841cdd0cf1899088622d86cf1cd5041e15f90d3015a116c54e824b012a11143d4810716d62fa48328bec820f02b415f8095153a116c12590d30f52118c2228a95015a0afc04a8a9d08b6092c86987a907360e741d08399038a119c2318443154e17b464c8037013a1de43bd887b10fa0c4c3d18771020e08847da45ed857e02b422d84450886) (ReplayFast.packedGroup 6 0x213c43d87a31d8a302c0bf86ff06291e5612c8445088209642be8aad09be05fc3ca47a98afa0a5c3dd87a905c61c6452b8a208f77119c60a82590afa11143dd8aad0c1a433c42b883d0f02027c01f8b7d08fe10cc6884aaf815a119c232810707fe193469b439b8d261bec338839a955715f426f8d4d0f791eee12c857d088a110c26f817f0f2a306c60586cf018a1834427887b0f460c4c0a64795888a110c04e87810ef21df441e887b10da215c3d187950c1a1b2c36785171996124c062803d22690ffe0788107015a1194231829707fe05443dc87bb15561c5c5578ac702c232ba563c7bf0a6210540a88095088a096456380bd0046005c031806d02c22dc4474815d200230ac63f813121852b1e12c827302c2111465986cf21d92abe0a88095017e0a243d485830f7d2aae0b08cb1200e05746d747bb8c9a1eea3dfc16102ca32a23ddc58702a202542228f7504b20584658847f014a1054021804b1802400478647b9812a15f40d990d3017e02ec0fc81fd070e01b403583050f521d2c7f48831203d0ffe08380f1015a1eec563846308ca3d9c557844504b21ee432683ff0c1a213c428887b10fa1e8c3df87cd0c9a401c04a90ef017e066c7648aaa96031b0438f4aab9d8a36c23dcc25908c611947b38aaf012a0a5c591806321a602f40cd81b104da193437f86410f721b3c58081e715551ee62228f730f7232ca59ec6d30c192c8e23184651ece2abc3268bf308c6328412c8445219e41943678f72955f025414b8b7b0a6219345578caf1eee095c1d08ab117fe018c21980bd1e1609cc01f9132956300dc112809b1fba0a9a557c64d0a620a5c5bd809504b22ac40318433017a09cc5578cb31e423c3a558c2590b0619342988415052e2dec2228ab103362c8c5b88c030d9e1102591c2591646197e1d086cf0cbd2c8e2218cb3006e343a558c259052e2dec04a80bf155209cc144864104da1ea42868b011562300a580c259052e0e843678b19165e2c8c1e3872d060e2caa558cfe119651eee08380f1012a15f40d980bf017601ac3dd89b30c82295e27284cb1fd1212e5808af30e5a2c123ddc0f10f7602540d980bb00d601b405f90d3052e196c08380f10afa0a5c1e081ff20120b6c14647bb820e03c414b87bb0fa715f404a81b3017e0a2432687a9044202ec035806d002e008c3208fe9032e41d441881ff20a603ea3ddc0f1012a06cc05f827321a602b423287bb196a301412b8fe08f77041c0788221012a06cc05f827321a602b423282590f76329422290648f7732ac7f08bfc844302540d980bf0afa137c6fd855313660e5442540f181e202b42318f65020e02b4231846501e2088470582970f760f2437f839f16920e7c5b58f728f7719347b343ff8d9e1b4c7b943fb80c601140434221815a118c07883fb02a20a5c38b822102da3282110c0ad01e208821fdc0f1020e02b4233846307fe34cc2318465052e16041e48f6714ae1c5c0c485130a0e3d942ac846315620e7c23e8aa903360fec89187d3107a1eec6fa43fb812a0a2431d81bf08b204644b583fb12dd2ac612c80951c3a2e5c1d086cf033625f485980be94af118c7b284630b02111412c8f690d9e183442b883d0f02027465043ff81e202b423384631a6602b42318465020e03c47b3829715621c5c0c4864d07922cf47b2819b0c9a0254231829704b22e5c1cf83ff224602f452b806d00d606fc16d8233044a28321ffc4630c9a066c12c8b97073e0a2431f81bf02320ffa52bc7d3107a1eac7628b8c87ff296c1ff8a56972f11146a98e1d1d8a1b3c5df4b3d852e19341e4809508c602fc05d8273051218ec31f8017004e0c5c22c8fd909c209245cb8b3d1c312e5e2318b97073e27ec52c8a5b039a0ffc4e98f7d14ad2e5e70e8aaf87421b3c870431b871e0c6a3e9c259073e111442b87d30c1a1b3c5574ab1815a03c45588ac788c63d92558c0ad020e03c423184651ece08841cf829704b219348544aafa1ee300a110c4631c1503c608380ad08ca119c14b80f102a208842ba870d0e2f024c849422182a20a5c1108717155e2ac40b48171200a331a558caaf02a233640bb900519712abe557816d02e2305a557ccd902f2303238bc151012a424c386c15702ca058461d422182a2137c28d85190d2608844468bdd0df619c438b8ebc853f1c5c5f1422182ae337c04a816118823fe40ae8d5681e302b4233870d01e2088469a855908ce09645f48d30844303c43868107053e02b4233829704420e7c32683c90dfe2abc6a08d3b0da22ac2557c6ff052e0f241cf8aae844303c4056846719ad03c6386810701e20a7c14b864d07922b1c5ce81b9172e08825f4c44508861b4c43942218c9a1bfc14b83c90442387c70983a10da2297a110c64d04b208825cec64d052e0f2404980bf01760a2400b8fd904922e5c1104b158da23d7a110ce0d0ab2111422182210c1a2154430883309fa3822563c297020e0a7c0788b15158e19341e481b9172f0c5c59e4b6b8d9e297a5a4c6d314bd2cf61cf8b398626292a58ac09316292b1e083829f01e21c3432686ff158e38341d082970c9a0f241108a5e962b02fc4d980bb0c82139403584cb0aa92b1e3268093088a110c70b8e1f0da60964306884f10f61e8c3df911d21de02fa386c10701e20a7c0568467052e2b1c386839f1692)) (q (ReplayFast.packedGroup 6 0x2405748878be209ec319487d8af243aa43dc00b016921d6114822b05cd21b603780ba90d702c40058242909b0f3c426485b821a400a424c0631fb5211e2428f82907b00f44d947a588b61e92048c45b012120961e78fbc8f3f056c3cf43e3879e0f8a1f3c3cf07cd0f861e783e087cb0f3c1f2440787a2101a200c3d1080110161e8840488070f4420147f386ee3dea1cdc39b0fd3116c41247a18fe61e8216cc87505b100563f480148f8f1fa43e347ad8fd21eb23ccc7e90f311e3e3f4878e901f21f44074827908e209a3d7c8870f5d20e641e888e8ec321b43b0480590da20122cbc87b0b2d1d9e43d8766902b21ec42d481390f620e2333c86b0ccd165e4248596889b204c226481190221132407c80f0899203640a844c8ecf203422640158ece00523b0c76100291fe61e784270b5600ec3fc4aaf88ce3e7a556c04707e52aae3ad8ff69173123445c49798e9625e2554c4271fa9104e1eb841288170f5c20540c1812a0302248c3d9092102a604980a88147024c051441187ae1042206c3d7081916961ed85a487df0f541f743f787aa0fda1fac3d507e90fce1ea83f28177025405d40a581260292486c3d51219271e3a689c6953b024c7fc47c987aa1f2252bc4930a3126ce0ad80c520fa027a1f8c4e307e102e609783fb045608a447480b903ed25fe14082e690c720f443148df87aa10f41f948738be6095446948618e0e18ca42bc4df0af225fa05cc8e9012a0ebc15782e700d602e2429c7710f0e01e4057811f033607e2428c06500ce0b9a419c09321751fe61f287e79ffe182a3f0c0930306447a3e9c417007e1ee423b47778fd21dda3ddc09320151ee640d87a981e202623d2c41d08ed024620f8476811f023c00b80908ef7016484f428788863f3205ec09500da0a1c05e471785fa03d2220c48709d10fc6270867487372e5423184651ea50a7e7e187aa815b21f43d2407f87aa0fc203ec07d015a119c684807d020e02b42328463052e01fc0a8829f1dba3b7c38b8c6f049e0e6c22081631dad11060a8864d0882056c6c144418a6210542c1829708822f14869812f0362080485b83fa8883111486790010d9644dc75b439b88c605546ec429f80fe054403e8107015a119414b87b90e2e05441cd80bf09be15d428c864d0a361a4c55486fb036e0a7a1cdcc7302aa377205fc0bf1866056463640bf82aa058c6eb407f80fa02b403f80be857f089404042218ee203c643e877a817f118c767407f812a01f408380ad01e201fc2be81b3017e02ec4d9864100d6295a03fc107057e02b403e822100fe3b44127847d0ab203c414b864d07921bfc1cd844100c6432c0219123011602240dc81b7050e0c24173444188820c5476a444197863b6c21083a51bed01fe08380ad00fa0afc11080f1052e19341e486ff0e2e064c0248fd9049201fc6ed8ed91dc60e942b58a5880ff11fc20a84450886375403f9123086609cc22087a90c1a2154430883309fa15ac76a407f852e0f2403f8bc917860e942b586cd168901fe20a82970792111402c8ecd0f76183453f8a5f10a2075c43e8771044a01fa3ddc6cd1da91ea664683fe8883323475a439b888a110c1cd4315874a1b3452f4221820e0afc04a807d09be15d41108ff9062a1934554819b036e11042a787a91c822e846ad8db9074a3c723d4c095224618ec42947a387b21162220c0950c72190401380bc862b01f407880ac857f025403e8107015a0a5c15f81b321a602fc13987d308ca3b846398bc704b63f8215fc2bf00fa041c056829701e211046198c6d18e2093c32683c90dfe31d41d286cd0629110603e8ed1015a041c03e82bf01e21934220847d0f450e6e6eb839b10e51e8e12d8445013a1e043bd883d10fa215c3b8860d0c161e8c2d3879507aa237c5d0444188fe096c222809d0f021dec41e887d10ae1dc430687a30f2a10cc22047a39e420ffa3cac037108511c61d28ed488832f243668bc287ff3ad43668eba8737377c3668dd6857f01f405680f107360afc768439b89be02540838575136606dc14b82210c9a0f2403e80ad186631d41d28a9d168202f42a7806d20ea2d8c28b86fb0d122c4a15fc4df012a041c2ba80ad00fa088407889b3036e11fc20a864d088a096c15f86cb20c50afe14b83c909be0e6c23882bf0ff10e6e26f85170a3612b40c742bf9ba20e9475d40f188ca3b4a03ec0ad07fe01f423184671a6501f614b807d02a21c5c03e815107fe03c408380ad08ca119c15f839b02ca058460b439b8afa137c55587bd0a3219340d7839a869b25cc4c0872d12f50afe0b08c1880fb0ffc056846700fa34d206cc83310c21fea03ec107015a119c23280f107fe34dc220857d08fe1934803844504b203640cd81af057e1834427887b0f460d3403e8ec5198d0d3604984df0306029428c801f20ea18e42a742bf955a060c3dd40d984b219342338445057e2ab4306885510c21f9c69c83a10fc101f6222825908ce2ab4306885510c21f9c4198d3907420d34428887d0ee2105422184ff01b210cc5be807d198903666888499198901f606a80d900b2089403e465f89be1462220c3ff015a119c69a8aaf015a119c232810701e20ffc69b82590f52066c3ca84410cbe306a220c259088a11043ddc6cb0f7a2ab23cac19b04b20a5c22281e50f2a306c1d086cf0c1a) (q (ReplayFast.packedGroup 6 0x2d5639f83950c820a425a9c37d075512f6334866d0a8212f25a8c63d0e412bbe31c871c915b0d944564aed81aa048a575cb5115de2bb42ea8aea96a32d4c2f185dd16a12d4e5aa85d916a51fbe39a82f50d3e1fbc1d5517988c211dc8a580b0a19b134c866517789be11628bac45f08ed20461e88810a2e7156c23951718b8645b28b7c05922d62f0a8b6c5e90eca201a8b5d13d012145a61cb8722a2cf3e6485948cb9196153c1cb871ca2cb114c28c50918be6134c84851638aee330a8b0c0490312028a790c0391e4130062588c00a2bf45743f89144a2bb00dc8adc16f013145668a18474a2af060c77b5155993a1dba0a2c7c101e217cc12a880f013a026c0a28005048d454e0d980baa2a319cc301514f8bfa17ec25584a50ce945367cc8d4ca2971e3c411514989aa1d9c40c5147833e02ba8a2c56908e920465e185f11021450e3bb8822a2334464202514180b237ee01b8dfaa27f1bac28b513d900a207289dc5f30c16347c3d251378c1644d64679133904211da898c60b22533e3404d51278fe2026a88fc4d5101d44760d98b62a23700f404d51198bb23ed288bcf970f9544562cc840ea21f15dc28d510d88d6069405951098016430a883c3d71bdd30461e78c10a2073e5c7e246998d320b425f1cbe3101934be697814c9f7b09cc7de5101887a1f2287ec6cb0c4d40061279000a1f7119470f50f98eee01ea87bc97f21e706dc05d50b9a1720522878c4e709ca420a877c5f3049e182c467880ca1db1674870c2130405437e2f987669023201440850dd8be6203a86ac43d121943468658393224543260dc90caa18b09ec05950c38be6093c12150c184ea42fe2f98242a17701a42078849081942e600782429f6f11b47db50b78932367c06c8d2aa16b1b342b58500a16709f455750a985ca0a32852c7fb0ffe406c3bb909da13a0372851c51b0a321a4c35c8674a13b002403c5099818a3e526cfc0411b3d42561318fd8a127121425b5091889a3f2469550838b5a16bc33a508180b200e42108bc319aa3c8283ecd2b1eaa1e3c41b507390c61e32762c0531d8941ae01c80531e421dc43b780ad1f2e3b1241dc0ad107537e66fc8088a0c7067c5b545a1900a1e9a10ac2150b42080a827c06312fe21d4827505385ce413e09983faa0430464266501f8be2182a805c0f11201400e34885b2a00317cc7e94ff989b23fa6234876692ff02ec4bf8fea9fb73b5c04f4fd5894e3b224bfc39312fd34ae2af8d2a9f9b09cc7f54fbf89be145a7dec19b0181124606584c309213eee3e082469f3f0b6c0df4f95834613640a44dfb82ce37ec7904f8380d601b41734bc388ca2f0a333c8270ccd3dee76484589eef37cc0ed4f7389aa067c64d81489eb70f5c7e04f59833602ba3c5c70f0f153d562358f549d8b067c76280ae9eaf031406e4f55834a02ba79ec4191e793d4e02f8467033e05547a7c0af1f3202627a6c25510493d2602980789e7b00fc2d58ed701313c8609080789e3b101483780ae9e1f010c0524ef784c602a2779d07117d93b8e181822c9dc311ac0d480b29dbf03d434d80f686371af418d42298c9608a276ec1b321a53b6e05e88e921a53b662c2851a880311942e184009daf41c41f24ec98bfa17ec33a4ec381ea03dc75dc69b05a13ade34c82d69d0b03140ad908c9d07116428d85fd1f7539061f886750bfa116270fc5f7101d38761ea84589c33189c37586609c2f173470ac6730991377e2358dde81ff032c24840f981fe006c07c4e13a162088484f4e078b5a16bc1f483f10a3a381630c84588f471bc436f83f10f4619d2701c38d225937d66fa87949bff056c8434dfb844202626fac2212161377e0d480ae9bb71de46eccf971aa520ee41d85349997011c6654db18c62217442f87c1100a3ecc6d7c00b0809368603181e3036206b4435c875010d10463c087791f863e5c435422980d20f5c023842f19962ab403f808b025e16b411485cd0821367e24c83e29b3b354c3c380f10139360e13180a69afb1de404f439187221b0c3914d5384ea2aba6a6c46d04fa2d226a0c0bb00d60b9a69ec6cb09fd30662368c189a5f1ec42264d2d84760532695c4d309f5343e09a8f9499bb1ffc3c18098908f20043fa4411908e104266cc5af0c4e1a4c1fb47a98f52200a66ac8010edd326664c8cb8985701046154cd389120332665c42f198f01a40444cc38e26153a65cc0c502be052265ac113022e00ca64ecf97015d326e3d8878b015d181e30384fe99331f445f64c8d8046022263cc7f509aa1d9a63ac07f18e31a5c2d94c6f8d9a1832188c3990621310e13a8c410f0e02c2620c7c10be609d44078013048530de00a8816984b30941214c2b8c163ffc5f64c258f8e205a60dc04b014930660298fb6982f19142aa85bd097e101a609c4d3102d303603782730181302e26a814a980312a433a4bfd82ea00f404f4bf3809a0fda5f7c60d089613f25f6c49907cd2fae096887497c7218c3184bdd808e01a4217808a978f3e4c26a8bc702912f267c984d5029a2f1e0088766978b135487d4bc38b8610125dfc4050c622e764318806972f00dc04c4b95809a12b41fb4b71850a3faa41ec4d910792dae02980ae9063096c8584129825220c25b1c28522152d2602980b0968301bc0604b2384ea0912563c27b155d26ce0d4908d111f) (ReplayFast.packedGroup 6 0x30da96dd2db19ae068c69952db8352067c705522384aa027a8f6c2ff23d936761268d9c917f0f5c1ec92228fbb230c45f80328e8f0c1c3a387dca5b30e4c044808b022e37e4099820d05cd3f761538fdd01393fb63468feca5af1c540da8552a5ab41bc5e152d385c61322968ca6b259f3fbc4d6808e816b06a48468f9101694b3626a831325160a7c8bf52cb935a3fbc04352c986b60f22963c16f01390bc615082f105454b1612b817901394a462308053044a10a494852c3a2f610ea37ac6f50ce94b0626f92c0818f031c0818148a58315d42a95117983209ec88b51ff9f2e47fa90ac46b24294afe13a92bda506445e88b82a0a57715a423c47c389aa0c4c945800f0f854ae62288644a56f0c0c1e54fa382d63e8a1a4c3a1069145fe2fb917ea527016420f9292a56b15f423f5293a5260242959c75504014ac60d990c6a55f0bfc167463580de208431a8863089618ba956c05f17852f2618985f717914aae0628793015a1f9406d814703960d1a954cd2309f94a9e2288032a54b0a148bd5155a2aa01e2951c053006e11dc40d8819103a03c47cb8237172e02bc03c81510336047c0fd52a19dbe12cc07b529f804a16d420748658f8e219294ec431253701a420752998b32172a94bc11f0ab207fa94ac46100a611dc949d14300f54a4623b9143213d4a3e00b8fd89f6b010c7ec4cd580b210847da8cd5178542867ef809c86931b441a447ab8f0e03c48c6444987724282223c4470022112494583130f563f0c123528d8302097c051528b862605940a6528982fa0ef41b95287819204ac07d528582c60522941c275016148de2fb9236a503465c8c646359042206443188130a6e14cc0cd84bf0182104c13985bd0c6949fe0f3886ca4fb156c93dc45d08f149e61de83b90cc149de22f845d1e190fd602383f4a4eb1b4c2f89058a23300ec40d8819103a1fdc400823722320f92939c45f08f146ae23391aaa4e317cc3fc526f849a026a444c8890e15477e21191df23e949b62f982530626113440687b11f860534007918ea4d709940545269873e0a9a933c0631bf2434a932c4d502b205223e1cf931fae052c3e18240a4c7093c2f9847924c3347c305525f807610941f1525d80c637e4865525b807e0f8a8e3c42d07dd46ae4008f9700be46ac05784bf238d496622986150a39495e02c8404a4ab093413a8fe0a4a71b2c30452518aea11fa927c25b0135295e0a88a56a49b2aa42d5924b8ffa233c304524982321322923c42d00fd4916044840d022223ca8e0d1c1013d490e34984b6a48306cc436523f84923f6289fc4df0aee44fa91ed1c101392bb61768aec9f1704247c5523b85de1a7a91cc9b30ef148de383862ea46b014c6fd523382c226ca918c04b07ed48be029846122b3456403c44a189021282916c70f103e11d2915c3d708b148a60aa8ec4a44f450c040522580de1032911c111099548862128474a07f40fc163521f864a291a90ec04707ed486e23391aaa43327344f080d513d1485e2308474a42b06a45b5521382e60262908c1830151483e33d869ea41b143c34986f8a40315141cb8720a3df339c2d58cf298cf06340514c5b881e132a623c0c5007a47bc0a64b0b96162c469008c4696172c2c12a825318b52c2e71e8c66961306141b74b07960e2c64585832316212c1e5838b0d065e2c22583c32906722c1a905d20b1e2e1094773520b8836107c77851ed81de47b2085c10f021600ca904c17f095a013407e5207884a00ec03c51e388c202c25e6c63f081d2f2e5e591e3179948160c286ef0a3d480e0a8851ea403096c71e51ff903211da8fec81908f126ce7c98f9708d626ca8fdc7b1103d47e607891f7903611da8fac5ab08460f928f9c115006547c62e28412a3df1ec43bf809ea3db1a6c16a4e2384ba388a71ece3104ae38f2623cc4718a947ae0898032a3d31b9c34b851ea3cf0fb40a051e588c202ca05ac05f08ce02d28f1c42708423b925e5c423083a10a45e551e188c211da8efc89508ed477602083e2a3b711dc0209188a3b308945d74c4784b6096462351d788b611da8eac05300f544ce151810718c644ca8e9d1d323aa10845f351d59e2e474e20e842917b547461519117155d473e77091cd9f2242328e5c423083a3b9a8e4c5f108be1d9a64ec053193a1de229cc19b097e14e28e3c19b0aa147164478148a38705d48c691c19f9613ea8dfd195082e206c8dec7f71b3d46ee269845d101d46e63f88ec4a36f017c20251b587260a32835c15320d546460788f972322026208bc117021a02228d9c03f22b546c60219094a35f06348d6c25f0151416682c809ea357017c20151a9808e10bc85d40df978a037c19784fea34f1b4c27f4cb989aa32e28d2c0d909fd468e218847ea3431eb441b519f82620efc100519d87c6466e06c84fa90a304bc02283af07720efc7618851019221aa8ccc2811a1d465e3f88478a32b105c8a25193859203d28c8c001015d463e2f98246a31b00f40ba8098a31701642015189912a0f8a8c3c1631d8b00fc04c46078c0e0f9a3c8c12102a6031406e87911f2e3e4c7624125858e40dc0925185882e106c5f351838c7e1c2610c85cc8d7700cc10982e68d731ae435d845887070e0c3844289851246060d8910aa2ff09dc122517d830614627f9cff320220fd28bdc06f1fd5))))) (q (q (q (ReplayFast.packedGroup 6 0x501610f85e8a80713548e450a985c642a2a00c8cf0c214ffe427800527fb3f5c86153fb89b234ba9fcc7c1217d4fde6cf8e6ca7eb01048ef53f388be116c79c53f180863c3c7ec93ef831a09a29f6c5c317b14fae2fb8630a7d311dc85582a0905b061c051412b808a04ac06480f680c3018441653e785c206fa9f2c24b24d14f8e2f9938ea7c304341734a9584b22a529efc8011785047609580c902394f760d18de2a7b7062c28c53d99092448c7388e2b27af09cc5efc5ab0be6093c5ef80050fcd4f564318bd8a7a717c43f353d189aa059493653b989aa4ee29e7c8cf27892f7e8008bdf21854f362b19056a797347c800438d871a0a329dbc24b276d2f662fb8bd8981b066c60653c9872a0e1c3af53c7917200ca9e2c24f1f55421e0a99086a77f13549df53c384e645ea9e0c2770c654efe0ac84fa978f2f1c40c53bd8496055c189917f053e4e229ddc1d50f994ee60ab926ca76f0e7c0ab831305464bbc3e553b5a14611628dac86d236a45ea5ecc2770c6121264248bd8a7670e241e24bd9882a108c64293b30832109c5ec4c85883232129d9c0630086432c96c912290931054211938d00de103c206884918994ec6211938ca75f15ac1d181dca75b018c037843a9f973f2c04f50f380d643ca9d5c3d7087222da9d4c3b906e54e9e172806d12fd4966141910a9baf01bc43681ad12fd354692c86269a8f35440bc81751a8d35466eb81731aa1466e24c919b1b3d4e9604f907107c54e8e1288e3ea7430a0c0d880c08107020c047539f9b3e1f4465c4f7188be11747b8539d825e0fea9cdc03f2733449c23b4e219c42158470d51eb810645ec7c4c28326ca413a041d17b050621b4031822b23d6020c207840d02323e228f5c22b22f60a0c140886d07ae4c1c03190bb26d2104c2da91eaa72f018c0229395886a022a695c16f1a554e4e22f8472a72311749c7c4d90ecd4e362138be69fd3134c2fb8fe8a71701649aa50f780c643da9c4c4d90346052a9c3c45f1b514e162118476a707105c8eb538184e6448a9bfc0631d8d49ee2b1927aa6fb0f8c44ac89508f54dee01f926ea6f3114c3135377a32e02629bac43f081d4dce0d9910aa6e319a433785b6a6df01bc4369369082535064748d40a6db4da4209843aa6d717ec2e6536982320b9a9b3c6f7030a1ef2430c46910c147ae031809510ea020c8f5536582560fea9b1c5c3246d4d4e01f841726a6475a96bc55908f54b361f2889522e54a2e086813a87571ca41d54bc982ca2f2293ac25d24e9049617681249ee705647b948498086212264cc041193131061278c40a0ef21b483b528784964b32942c163250948de2349236a32b116c8ca4c4782b6311a8b7c42922dd49c626a928a888f15fc96b40138026111a909c0412425388e12792708f2300e43c8459784b6388a1e9c3d30b2d2fb60208beca36f011494346b588ce46da1bfc37f0d6948162c29204978b057c5e247e78fce0f92823c1b9072a03021abc357208d1d3e3a78908a6c3012c03f48ad8d2a22b2088c11120e9423e345908ea6bf0f949aec89523c14d6e5488a610e6a2a4a9acc42326af4d4c23b535588322f0a9a9c89507c94d4612485a70c4d4d3e1d282a2a69b108c1f2889522e94d2e2119174a69313b4304534789a614d29a2c4310a614d0e2cc8f7ea683137c99fc5790a313bce01f8ef323194cf62b3847894af496c52b8ec492230f3c488533b8096028a99cc12101b54cde2178aaca66b10cc556533389c6420a92bc45b083e495a998c89508e542de0b590b697d74cc40448beb01154cc603380651a1e21d4047532f84ca3f628e1c4d323853b1e0228ec69f73017c23392d51f714cb686991b522454cae18686a4909b170c4265329a62e47ec84c51cf84f6473a993c269014d4916021806908624912884c8191f2e206c3e0827522124a0a429c05310a514162828458a2e711748b9531788ba4c5a992c0531ea91b563b6887f0da9209612d8824a257116487ec3d922551ffe21382250ffe2aa284cc153213125c627e85ef21f91e662b4842500761264090816b12e21ddc3cc909c9eaf054c7ab5323a4c20242990c68d0d4137be1ea84a50a0637ba3cac0370f2a0884927531f87a2134c2318766a63b151438f531b8842204246fc04d11bd4c66023842f00fd4c5e2b18474a62b11848a2531388d602ba87cc04901453e6e13a8f9b25051ffe87c87fea6231214263530f80c6434c023843308fe4c360f58088a61710745e1530988422f0a983c06316e102d606280b49a5f0c4c2fb8d2e8d631ac436a40bf8e1a02fa982c5271f150b4e34d80ef05a54c0e17c920ea60304140914fa19f4242fa97fc68305894bf618b831d05b64bee33486a6a5f31a54168523b8ea20c1c7d8467d8cfa48ea97bc6890d414bd634a86faa5e70e5439052f186da32761c6831e910709547b641af835e06d4435455f993a2e5a1d5c6ad06fa1f5c3ec876b212e1fb4441870b0756157c36a52ef9fae3e4c12282410896003c0a652ed84aa39c23f7c6790fdd4a1626a928520f60272975c6ef0a351ad635a870aa5d309341288e86a5cf108c74652e58d1e4b92970d2e102910b6602d805d05b14b9618086a6a5c70c0434782d0a5c3110c05750478d3603cc82352df82aa058c70452dd82aa056c6a74c379a3e183211dc23b047e) (ReplayFast.packedGroup 6 0x169c2498d50a427484c71c42178d76085c17354c584a235faa61c2511d9553061288ed0a97f01a42188ec6a8fb067ca3e54bda45610eaa5dc261295952e62b68f2aa96f15b47b451ab8aea46aa1c0cd4d1ecd0bde17b8053169202bc1028380a67f137c0bf933e894305f41dc8200824712840828122a96b1b44866547988be34fa3cec5f728f10e0608183811f49048e3ce81228cbf15d432f54b3833e4992a41c12f008a023ca418086912b22541f250a78dee52c4a5684530926429c9be54b18dee189a5cdc163173552be7a68e70a95b1bdc6a854aba60e39caa3cc03f28f14e5e8f59396a3674c543f8c7f12365463e189918f001e051a0e3c4611036206440e80f11f2e08dc5cb8b6b038e3d22a54c10d026d529e3828b130e5e1cc453e54a5a94252262119488a71f4e3c3bc54a389d21162a50c083026a375aa4cc25528d9522ea0a920b90c620848ba5185a30a0f749058bdaa0e30ab48bd4607a9321944a4586071ede09542d594a097fb2ff48388bec8c0f52643288606a92310647915129884e10645ed4611a2521842303d49d04aa3d34a518415294a52442f884191e5201a476385ab0c0e36a2a48c6cd292152963668bf72252503aa51cf4d2932527c73654a18be244a4305549f882a14c2a4ec4271e99526e2358766a93339842118f4ca80350043c04c7998f2367aa4bc6cb292b160c28d54938be218228aac05322a946ae26f91aaa92300fc834548f8f82090aa46c4231cc1522e7a684230cb23982a44c4191e2d521e2309398a7a716ac9e95485807e11848ef548380d210d2894c03f22515206100810d03f951fe2f887f8a8fb0c4c605547b8be63042a3cc46d28ef09f4208c411013550be04d87810ef23f0c7cb942ea313462423b542fa85e02c2811c12f204549d60bc92749afb0c4c0b092ef1af951d607887f714ad51ce12a809a8c0f00fc0ba849918562ff4225877f1f921df47fe860691471b3445153a5807e145c28d849302a24e92a38c04525b3018c89192d921a53efe2ba8fbea8df056c04c41d983b238aaa36c45f273146de08e84c70cda121409591b702fa0b42a35c15b1ff235f20ecc1d91cc151a6631940aa8cf0c4c9775465849a4e62a31c5bd08be2f62a30d3c3282907660ec803f1ce2493c3be8ffd23e9517e2f88fd2909b16ac01f84191099469e24c84d3234d51760bf851ea8b705d43669058a8b3106c3bd545788c64e3aa2ad26f1f1b3e3480053d5a7aa1e02a29c3a503c1077e2b283a503bd17d620c8f1e89af17d426b8766a8a308642e8544f8d2216e27efcfdf249d505622f9414a24f449c8eb544d86520a8aa25c1850a3d5126091879d0941511e8fc911aa88b15b423d54438fe24e126aac15502b6355264cc4d519315106037840f287f45ec10c91b4a8733fe43fa41d983b23982a17c00b217d28862bc84df144145fe189917e83b3108c0ec542d80862ea28d0d435234232e2a0ac5f10c61417682e861083b30764627942f1ce2505400b9153079e39bc22e847728722062a13d17528062062a0ace71079e509ca0a845d28595056a0a8e6f24823952a13ce71284e50fc85e8e76a87f42f492094151e4550f60bd80a2a84f117423b881b079e509aa1dcd9f01b250d28a4c5f7229150e62f99390a86f02ec01180f505f607daa1ac4d50932057c27d542f83b250bc62754338996155aa17d4331c622edca1a87e1285e38b2a1acedd1c5d50ce73893d7a7ae2ea2a18cd1f08e550be22e83cf285b134ca0d9172a7af4f5c891542b84b21b4c3085429903645caa13c4d921b950963a18290a6634cc46cf5423891212e2a10c20d0459507e1c383c6a1870e1c14641d983b239826f9c157218637cc9ee54098be211943b353d98be21194407475d8eba0f22424c38b0e4107669ec884903b25022a0ec03b23bd506e86e881a83b3076471547c382ca1f0aa0cc459282f1b1418e45378346136429b53898b92104a901c15721870c4c9c441d983b236fa852c4991c1107665d481d91ce2429446b8e6ca14b206c3fb8aa8869749c476841d9975239c40ec8091262e11dc23d85590ada430c8528e6f0696124c92f87fd119e137ca0986cb1ac6062428d50a59cde048426f834b0926497c85287fd02a2233ca0c851a8697137c28c818d049e0d2c71c50c39cb201f472f818d21850766738881b03aa1f043fb881d046e208c3cb920303b22ea440d87f724be124c0ea83cf28261b2ca0d8d63282e39ba0eccba924be124ca0986cb03b1480e5d48e7110361fdc92f849303aa0f3ca0986cb240650546af941d09be5032a0ecd5f282e3962a0dc4df281a358a901c81b0fee497c24988230f2e207411b87c103aa048479080810016014490150c38dde443a606c25924d107660908f210102002c8618273053607645a0434b89be0e7c28b831302ae4edc3658c0d0695429601d90a524bd505e22e9416a8331b2ca09541783aa17cca09880f0d961344a06541588b60164a0354138be6093c30652038be6093c861860d04e60a6c36580c103b3066c0ef81d90ab2480aa05c39f28150a9613b93b6847308e4152541182ae0782887c4df221d199e24086670941503e2f8860c97df0964369817117dd50360c4851ca81709dc12582a2a813318465193d91c462d92a03d119012149b626c926ca16f3d046cd90b71e7d)) (q (ReplayFast.packedGroup 6 0x43ea7c4c08316d937560c7851e9b5f4aec5f84da1834620f2626c863246d2f260418be692ff020c5d448a389aa0564451487580b2119498d48479552211c9c5486b8d9a524a42fc6d30a0120ee21d847e85971a5416b42a98be21194318885d10be1f044028daf217d08d62d38b9484574c3c7e6412b89b220ec6ff4083810652aa05ccbc91031020e04182a9010602e409591eb1ca904ce078881b24f502e6099804523d6018c9d0939d017221d41158da1236d04ae04181330256328404181330256382c11a841d22ea206c40c80f110022f0c0008155013108d68cc8fcd0256020c0998e64825704ac61c91991f9a04ac6498563083a17dc4354133a1e643dc16d904e825746647e68235025637f420e82ca825708d48cc846507a2020c02284ad121a2e54099822b010a04ac34c80f901f6054406193fb1ba908d68cc85c31f9a020c4bf8563083a4e4c11a8821172a04cc3b285a7280925fe8cc8fcd1f1208d6290808323d64c1c2c5897f046a31324bfc08323d6018c983936512fe14842c581bf189a0b842e84f89a3323f3423283d101060114256890d172a04cc115808502563b2c34c816d01f6030c9fd497f9f120302095c063095a062c095897e85970f4470482cb22e531362e18e610ac629ea435c3d12726515c40c4083989a21ac041930f1c8d4fae292862e90d721ac04194cd1c8d21ae730808300c6391c0238feb083a170c2328063189a4e8413982811a1e21ac04381ad055e07fc2ac939324bb208443193ea989b31348d8808324ba393405382ad224549768cc91a91caa31348cc80a7049217c402184650b86448c92e8273082a18c442e885f0f822014a2354718b6a080c70a84129ca7166c30186690b6531360418c4d1f9a391a626cc4f189a020ca388e5308be530ca66d1a91ca9530e0418dbb1aba393448080f10caa528640d8e51291b15b423c4e539c8a46a472954719cc236fc3d2881b01e224046b1546b810e0b749454c4da3323f346268255189d3f36023843325b131368cc91a900c631347e68c4ea88f090c0058bc29f9b46a40318fcd1fd54fde20e845f273200048ebd1d7227a2f0a7e6c2731f9a4e3e20e8e549f9b117c7e694471abd3f362e1948a989b31346de8d611ca600f40b3809f0f02218c2f884650b863f34318536f84aa31229b5c6710df54da612e8e34a4ff094471a51998106391a85bcc49007a357268fcd1f203d20b612f882ca0a705ec78744ed89da0f82154d1231f6a0a0414182a920a504ce1fd813326ca5332041d12301060ab47da503d84a6463a14fc29f028d34be0628d2e990b064c2ba81be97c710646434b2788463212592c4d117c5020e0418c4e95a346c4627452388be117465843b3964a2b442ee8b26810751c432b947123320f749b48e610106358a165cfe91031020e1d983dd233210d498380631dba375c1df903d0caa4e848bd82811a1e09cc041803f216e0b2c224820102a2148c06e8e7a8a47117c1e785f727ee1ff43fa8ffd10c61d9c40e863308e6148c73750b784a238e281ece6107660f748cc8435260e018c76e886d1bae0efc9d0917b0502343c0cd803f079e40f432a90b7270e0b2c10081511b52369404f85f7271d0b2e1308dd7077e0f5c04a927f0b121bdc58493a9063e0b2c338866f1c8142de85b883d1ecd42de01f83cf0bee51ac737503da2f609cc01f8d7d1c713fc60b0903c87670ecca384d51807e03c43fb809907ca0f8c0a88d50876746641ee936907661e7c7308083007e4c1c04c877d01e23ff440d934b27ee35aa1d9d19907ba4da485b806301763fc41248dbf22460a0c140919901060f74983809507664e8ca619195298942de8cc83dd26d236fc041936b216e4dac2c58dbf22460a0c0419307279a1954390948d150235ac6b687071acd4dae9b78ff10492448c8cc83dd05060a04983936b08694dbe7f88dbf2332020c1ee93072746530c8ca94c526d347ac21a519588be47e44804ff19fe236fc891919907ba10d48f5936f04c246549b4536f812e05540c782ad13bd3fc66df8083007e4c1c730809b01e2206c98b8ff127314da604b879f0322277a829d36520a50ece37b84df086a0f5c22c85fb0bfa173418f84130a86130c28b84b90d364da41d9836aa6d721b40df82df26de3f9c2e6859f2961465603180bb22460a048cc808307ba4c1c04a84df0dee4e942a1843507ae104c9b58458a2571bc489550a5a14a353a3f8c7f123294e5e431862ea5a304340df5199a5a246641158063017606b4a665199a5a2023c891806323314b4689182b101063d3401f83dd260e4e5c6df8e711cc2283ca468d6b269a178c32a92d0a91b2404078881b22ea39caa38d4af01071054a509471082a523432b94a122460a048699307083253440419225253a04342e686730992150c23f54d19e4e37c479494cf1b1e16ac2f8816711a552de2b68e748deb158ca5b46e38dc61bd2a67c2551cb5352e0aa815b1a955336031897ea98319ac30154a584aa530230cc6190a2d528620a94a1294946669d09198a943105430386572942106472d54cb894e032c07b4b9b82aa2e6a0a5c1470296003c2258246a52f12647af4a57a35615d43bc87f514ad223e0cf888f24c903766cf87fb1f92406c24c939f018a50d40cd929701b9532603484310819531e1f283e31aa3) (q (ReplayFast.packedGroup 6 0x3dde0d18f76968b1cbc5a2530988324c2291bc429246d45f61e89456944307149e6488788da221a248c57922f90b1e34382c6836b1394248411d836a2882032c06502394aae08c9524a26711bc8994e0787aa381a31ac4690c6944660b492aaa13b00e484e50a3884e4462408c4651021313622990a29887093c6214807a09e170c6268806aa731afc22c52bba5761e1aa9bc49320f954d634b84b6aa673e5c7e3517d89be45f2761c01b1d85535e05e82891a813dde84c856302a604847bb540987a250227cdc001000a3e6a893c03f082e449a8acd4d729b5223e40d888f1031450e139824905413d2623b91431e91107e22d841f22b116ce33985b2aa6318843e4552f8ce619ac25b552d9fc64c845f9552b885a14c2a94c4ad2a4f013492350c588da431215fc427057d51de12a9476aa4b150c80a44ed8b5617c41e781d50fee203c27694929cb711848ef800122f1037602080dc991b096c72d401b80363232986d0d300c64c32956c88101e92e769568b9d2a47170c2f884650c614f3e9e787809c7b19041ca871c8b2f165c71e55218932358aa8fd313051954762d58e70aa3731ec12a8efc968b1c9c3968b44aa333a3475284991ae5545e1578303283d337601f8cdd07cd54566248c558b563152a10c2b12841544e03d82f71e91402e80587869c2b4894037840f10da3fac08c8e152305190e3218219105941f6695816f20fa20dc000946f8f06456a83dd337085e01a488a94fc9bff00f46ff907b28dd3b663758ed8aa23169c91851a782ee469aa87c25d02e6234aa86c047155a01fc34b950b8b3616caa17c25b04ea50baa84c26518cd223e0568f97111d541e034840f2686022a9edc57527b5541621992b4a67f12b499f5503802e01c47f283f2aa0310cc92854ff830e401295dc0f124ad2da65b4945297df15a495d881b222207545f7534f849e09d463793bb269d53f699b8c71263153ee436847f0a8648923eac57509be43cc04a91230c8218ec2a787d522ed53e62ba84df0dee062c28d54f7a1e23872a7ac163172d506618e86c7283153ce01b809ea1271a3484942c785da035416354f18d421aa433582dd0b9953be71282571c6953b62ae8c9e821f043408780baa9cf31b40af8c1e9e8f539c7b1855b1e8d53ae3938a5ea9d3529c54054e78aba158479f54e59ed23d042b38f5c99a717ec2d240e58226039466953f9a7f21e1aa03c05908b61094a0354e38ace11eaa70d083266d537e20c8fb89a43137c690545387aa45da989cfeb072602ea92bc163013112362b59452822b123408a80cc8f8f014c98946a58d1a1a921cec7ad0f8e0e728b5d16b24ad05160789473000e0512a6ec19b113d536e037840ea9b302b40a454d78b7a2f62a6ad17510364e643e094d3800a3eca5a4c4611691534637b944aa99b10948ba914b1831530e126879ca957060493554998bf245daa30c22d010d511e04181d8a8531794a435405885211da889cfb304ee444c15050aba15611eaa01c053250546fe22d91bea7ef010c99753df831a306a9e3c121139d100620f8400a7730f4422d90dca72f00e49c6c22525254e2e20f8f20948f291c525832f14bd4d9620a87c8a6a700dc2149398a323206c8c88818a667118495d531b88c2067c5b58f9710324aea987c2510f39440e8818778826705540998b96a4a7012484a51bb93c6278419189e4a1f709940514daf818a3dca5cdc0f705fe03f25b7cc4f1cc22dbc04191bb24a643ec6d7881b103203c45cd8099000e500c5d550fb88be10a487d525388be24345ca84150b4e11dc40d81d504aa407a8ddd1c9010648dc8ba881b02aa03c48dd523788462f3a8e4c037085252628cac06f07ae02548ca51bb84aa027287dd0fb08ed4656912929f278d454600691c89b5f117c6d750fb903603c40aa8b96a14f10947a6485f82e2217a7e6d38d1c892dbe0308b6f1ca93e265e48e1c96df358c7308b6f189d2f26264867122a12dbe037845f12021e040788863103611dc20a840f0b7a5182416c59f0b991f4e214919480c336fc0308083246e1f4c54e8049105a2dbc23283d117e24ee45e04b6f8092425498347f181062eaa3e9d2370fa610745e447d38fa648dc030808324a61fc48dd9175103620640788801178600045cd80988fe3020c87d8b6f0ad23f323e9d23701062e8c91b87d31792020c7c487f117551f4e91b808324a62e8c20e846516da4fdc7a6803f04922ebc9a987d30b4e05440b690a717414c269e9945f00024f7c4274f89a46e3e22983c083175d494e91b8bc8817302e48a25237a2de39828f5d397100d46ee1fc90d4a1f70fe404190d4a1ef0f540c5890d1c0e2e520a3c0491059018673090f7028e45bc03042a9a37650a2030c083170a47ac030934a828f398487b916f246e020c5c28ba321f6170c20e8c1b014e46bc0a8824917420aa4062831304e63fac885805103362f0c2d08146a46f211c4bf51eb9746360c5d751b78ad250ea87dc083174616a660d80a70a57097c0c9440180b23c8411b881d012101862fb85c30082105c23283d11036208440c87f721f6218c40083e307ca120c3179355080212742d486b30a5601828ccc6f71aa114063658500a1ef398404190f7175145062d39252a1ef313c20f8dbf2282358a85fc4e12665413e02c93089f9b4e4c40d83d109aa) (ReplayFast.packedGroup 6 0x21947d9488780a647543c28fb68f8b09ec4278859119e454440a87c51042221c151873124e5042e085813a967b17cc1298b3cab63144428585150ee937be2558deea9fb4cd42cc94fca9a70934a69926ea89301341fb81b51ef54f8621f9224a657150c2094e15a9f638527d3cfa705854a2e08285910b120714275944895ef07a4945482b8cf62bdc415869e8d470c1c351439387264f82161c68306720b0a251c48101aa128a81bc68d26550b1e163903715d940ee1b2903a824f041409343598e860d641e351f38d1e0c0416a411b823647ca896c3590ea20f1a381c68d0e050d4e1a9912cab5f10a48ba533d88be4cf2a88c4932a214fbe05393ef183549ae0c6926aab5b143c25955ab8bee119440b55a98be211b440b55a78be616f422f8630ab4b3e643e355a383da02eaacec03b084e35343c387890fee08dcace83e4a6eb01bc9ba50eb8af206cc875516da09e170c210916cab43109ca57530b80be4c2a571c28d2215212e571884b0e561cd439b8b5cab3f213c40a9522a8b300dca2c809aab3b17648ea52bd84f611b495e545984425162acdc4252529454622f884f102a21643e28f9704f6221c7db80b305460bc41be91510a5a0b64359888886eb4f141ba9282ab3310b43e455978e5e23329ddc275278a4eec1505595943628642ea8a16ab27060460d5571885a55c2884c461221211daac8cc1b14a2029aac7c037273129460c08268949329241918a509ef716bc7bd558d884a3d22ac5ca7d14fe1c9c540558980ce022a62ec24f04aa31723b1c03f0ec60f9aac3ccaf049e3192a85c6132a155616170822c94ef29b454583fd14ed355612a8d54ab071c9c50f5581870e0acc1e5557d98a209347164abf957e31f23cfc79f2afa30a40a98c3aaaff31f40af8c20a69f17cc9a7518582b2057c6a44bcba30a2f2aabec15902be3072abdc043014555e612a8dc4aaef0e241c39476a54f106c7a646b1945628d45128a2d254e1ac451b887f0a4a0dfa7a4c4611e9155d60ec8e90a54f1ccc3948b2c8d6328d45128a330cf21ac222bc457254d115622a844f00654e6e9768c4ea06313840664abf82aa379a55ecc2702be327a552c4510c4d2a8e212939a8adf40c42b74aa195422a9455f4aa1957a2a842ea8aa2957b17742f18abca8ef018c0604f8ba8ee3e2c55c54e79d0e093c76854e593e227cc39389ee86ff425c1bf54778e661ca45624a9f93ba2a7c2f385e5157d2ad61d4837e953f2a7c55a5389944238226e8cdd102ca055c6f34dd19d6a05646e847bf8f7e3b3a957ced51d9e15847654d7d84a235f27f8c08308753d1e7a394e49f171c9c55d4b6180e24e22075c0eb255d2ade55b815b1fe12ade55b94e695fb11b42f8947695f33bf49b48c4895ef14bc7c543ff95ee0ffc7684af78da21b3c7824ab7956e05740b28c28956f05cc7f84a9f953e178c55b4aeb95d62b0656085d70bca178457e4ac19582176c2ef8af895832bdc2f38b60954b2b042ec8aa49d8701b405d421d89e63b32107c21d0b924e52105c20f04151c5e38484128037023c00d87171d85071e01b81c6aae710b4923851108fd55c65e69440a8df19041464837a8de20da866c6cd2199347e68f91748c33453c30c9230979b01bc5e6917aaadf1c1c76a476180be10743b0930aaadb3e647aa556b8ca63b425aac57509be06cc9b992c120ee2d547df4a5789be295a76bc03b1dae42c2ab4c461221211e2999c461033e02bc7cb88192665559e0d290c4aacb11843fa8ffd1f2e200440e8fc52436149c23a420b841600caab1c6bf0e3555860c594ac9223137c375913f0a36124c0a88910aabf0f3c7f44293841a0a4aa2fc42d17b52f8601f8be128bd3f0604a8fc081bb057c06e47158e2a0e4c2a944cd90da02ec03584ccaabb38b41128baaa31f02b43e0918e950b556c542955d0da62a74736555d809242547384b9d84fa2e72aadc1471c7155661eb83d50875555e26a8874aaab0c4c71a50138cd2404a2cec59d0405554e2a19020aaa319cc33784e8aa9f0c4c76854a38ad615947ae45a38062080c339866f0b46528aaa6c6730cd612caaa3c10d29e315140df54199b8a16ac6dd4a85950a2a740a38049212a196437f4409917200cc204811b099904fe039813e950b2a1454788d1028e024caa3941914a12a160248fd9212a2a1415b8a1c950b553454285d91516196432894f0aa9b050432c952caa971964354554780923f6415c8a5f0cb2051caa3847d14fe1ce4aa4c3131da9551e0248fd9056e28742f38a6ca1f3061c87c47ff80761ffa98ac39d10b13dee1ea90f11ef544ae230888f2629186e878861b1c39155636f861522550bde17b80788aa315f40d990f3221615442aa84ca8f5300dc3d486b4aa8b17e470e5543809a0f54219933500fe1a5c87884a91ef55506026908307e554f60aa953caa7f00048ef553d93661de49144f9182fe3a167038b948ec344f48f0444d9d0a3e4490a423d8ec208f4226441f80b2107a434c10510d143e613290f88aab19c42728e3d0aa515462a8855509ce38f297cc2fd25f12d4e17e82e683830bac0e08b52962b2c5476886cd1d992c563678b1496670d041998b32966b0c9419e8335166954ee16e82e5027d549698b914b1ea949ee7aa914b24f5515e023842f00d202329e6c225174136060b781671b01)))) (q (q (ReplayFast.packedGroup 6 0x39d446483db07ae172c1ed83d720c218f449389290e4e24aaaf4c3db07ae57a42e782dd0d5157be494872b125557a614e88c88a83150426355df8d6e43f2a8bc97b0baa25d2552d51712f24ae249ac93d0baa24e214ec935053a231c2ea88cc92cf11446a383032b02191214ec9ad053917764c185d713290a7649a83d507ae0a7431189670bb217742ef89b913124c8421a85d9132a177c4c489bb089e0f5423e89a90a2e13c47244967803e009c49185d70baa246c4b38926853b24d45e583d5154a577c14e89230baa249c4408fb12b8a245c1838919066a38d214ec3d50bb217744dc8fb1060e25d414e8e24abbf24e42ec8914926b24d449888beabb71c9c466493587aa0f5c49a8e42a9df3f64847d4ef189124d649a86492be610741ea83d72bb525264c6898f0e4e264249ad08f0c3e18842de8bcb1cea198449a95e92bde57d4aef824d2bed250e4a48942abdf092caf4c3d507ae3a4c2e18e88926b57bc49f893d126a1ccc23e89369797192caf48bcaabdb57b449448bf917e2272afbc3d507ae31dc2e18c80abeb0f541eb8eb10b863ae25e5cbcb0c3e195c1eb83db0c96172cafa8e75211e0aecaf555f587aa0f5c4928931137e179cafa493187b60f544984bcb87ae0f6c32585cb2bee26dc5e5865707aa0f5c15b89250bca57d621a898a9797007c5e583d707b6192c2e595f7212a24ec1ea95f4abef192caf455f5a4fe3122af9c3d51c892f2e1308e7508a20f6c1ea83d70c9657142e586270b6e1a2c5e582bb2bd657a61ea83d72bd2170c72155ebabd62702af7c93d0bb624ea5e5c3d507ae195c00f80272bde10540458bcaabdf098422895c50c4e0f541ed85b70d160f5c32585cb0cae10d4af755f1927a24ec2ee8914abdf246c4c685dd131557b648c8735124d57ae4df873512ed57a61ea8e4e92ab2554398895a9f973f2c27e5459844a0934a2c50a380b2428a6edc24d1bb5579e2338840abcb0c4c0a555e3898e22f26edcddb1f3922fe2ee88cc8aaf113c45f8556a0331354a0449679fde021caac49318d1616da47ac01f1fb10d0e47a8343203225f21a0c69b05ad0cbe19789310682259a197c32b065e24fa075c0eb1155578600f8fd906b60292aefc01f265d11e62b48478abbb1a6c25c55db886a22daaecc21f023e021a8edc49923b5575e1eb83d5086957561ea83d727572f2c9d555d38b862322ae8cc1904b63e6485855cf8062007c013802f0fb957360c080a481bf057406f553587b60f64371536b87aa007c80388330969037e02080dea597007c01392caa5430f5400f83d9005e04bc9504c29801e002c7c98f971851422e16f908aa5c3011c2728aad2a6a01fa244c489096d30ee336936a9853067c9704c1f82b6058c6c341699876307c0b6817102d230a291bccc1209e33223d4c5c30f5146968d28bec9f9b48dc7e6556d9d2609d468b5307aa8a0fca95ec46b09a6310a7efc25b257a09ec0008fdea60355b4480519d80721264213919ca3f3188c3a686fe977f11945df439386120e4a39ec6b70d121cf437d4d81871207941e24d4786060aec1a74c3b9a8e307c60e8177187525264a48735128d2c1639a872f1609307e8fc8d81183e31b28fccd471865439e75493071a6931c61c483872215219e1bd87de855f0e1c15783ca8d070bb406886830686219a576c10515d90b0e17582c290f354bc63847a18a261d4c82845bb8a2a16ea1a9c38f06a5006e022801a83df07bc87342b586060ad41e2479b89be146a332d1f90139130617c872d020a4c043cd87a1204a21e426086650d3d50be0298461257d2bbea9c8aee957b2af4595c15b16553e0e7c180c091b7035c06988daa66739b46df8e61266633b296ed2dd18f54ece17d8355078d41fe23e84349fbb41fc9d94c1f82d605c460f488f84be3ed223cc461111e11e22f6c4a70bd93e3e1cf816d1fb9210612d8275285e17cc002800104863e3c941437f86fe2102996d123041a4cb2ae5c2491f6a4e6a58dc04700fd2c5e58b8b1a872708341c955c9807e493a9dac4e30d721472975c58525d5445698c84a509564cdc034842f09c6445433a51979fc64c841fb45d1a32e493a10dc5d1205e086c7f551eb8e0e11a485fc5c323d6413a5afc3f127692d7685f9378968f1bdc377865a965f493c7cc8fb6965b2d745af8735168d2cae0b18da296330dac5838e86962f2cac58c8727162d2cae397872b16552c6e5978b1b0e6a2cb2aa2d0f12a89441626f9104aa0f10c4a834c1188323042ae3c69309651b9636c86e521f9571637086f321f91fee3fd8fc90ffa233c0bb86d309fe570e2258608a0370634a5640df818a135424c8d9f0fea1fec7c9901b1f92037a86dc6b921b530462f9824f182149262a492488fdf0de43f755c1863e0db2adfc6cd13b556f641992112b77005c1568feaa0bb1b3482e90cc9c2b10b470a55b984b6407c42788591f2e1e0c7db8001249d56766a6878d10c617dc13e846d2b3a18c2940c55b2501475e20e91d6ab6f011ca8355b5824235faad9cfc522961e92abcd579185d5366112842925292b1690a81a909b20314a6c87869577139422c4ab995762b143988ab895771cbc39c8aba922315dc4885117844a445a9ead313037d1ffe02987fe8b9309d45ef407180e217242074dd39ba611ca8a8c42310493ece9ea926e90cb) (q (ReplayFast.packedGroup 6 0x3f4074899912b2035c19b88292a6a35ea24fce7503ea3e1c1a6834f02a2083c1ea801f005e25ec4c0872712fa1af41a8920d129a03f4289896c869b127c1a6491f82862572166c3db07b23e14166902a923b251c39a872f139523eeaee851c858f054416340d383ea39d434a95df13021cb44b9834f07aa0f641eb8e8925ba23ec28785830af223844b684c705f219ec069928b12dd245e107834f02a207d473a83d5003e247437f8363122e028ca8d872f1265247645986952bbe00bc0a8801f0e5e127c28780f705fe0b4448bc6952bbe0f5400f83630146546c4a04905869e054400f802f01fa23fe349835587aa0f6425943439cea07d41a7815107aa0d544c0872d12e6143c4b680d72a6a35ec196834312b90d5635b83db07aa0f6437190fd0d2625b406b8d7b065a3e144ae40e99cea0f541ec872f06aa03a447bc4f3069d03a61a781511cea113c1ea85192a6a03a46bd83a3066e0c9c6a4895b129615e445840e991ee03a47c288ff0286252c06b895e91ff23fc06b890491ef267406b895a890339d41a781f512f612042878999041e0f6c1ea83d906a2259419388f711f623bc06986e31af523ee34a82ff05a923de0a8801f005e23dc07b43518d2a1af41a886fa91ef0bfc34a815105a21cf61ea801f06c6028c39e48f582a2007c01780fd09e520a64cc820f069e05441ea801f005e1be434a895901fa144e06b8d5c89e70f540a8801f014a3a22240c151089e0f5400f802f093e26bc35b90fd0d261a5428c80fd1332256427980d71b0d0d3e1a788970902144c971818b23e5144e24088f5069e225c1078e75119a1cd44688e750a260d9434a9049093d1cf6a8d893c890323d41a78897041e39d41ea84810e7a0a7477e8829138a251c36788fb1c6a0f541eb81850316063485b8e431b7631247a98ce6905324e439ece7511ea120444b834f0a2623dc1ed83d90dc61cf439c8959093e0f5471a83231f0a259239ec9af0e7a178c490473d87b60f5c83085d51355127e24f89b50e5e26ba24fc7390e622722240c481112e0d3c28988f5041e39d434483db07aa0f6437190fd0e7a1af44aa8e350646258c3988968890323dc2d38481093e26b4494449f869e113c990898d0a2d12061a7844f0902127c3b5d3210a2d127e4c688b70bca23da240c8f70cfe23d473a8737069e13ac44b89ad122e2484af785110a82247448f8481093e20a43b582c291ef23d41a78897041e39d449f83db07aa144c47b944f13521ce44dc48f787b60f6434589a90e6223dc4de493f927e231a4c6c3d507ae41fa49fc20f0d16233449cce7511ea24de39a88d091eb07d4459434f91ea0d3a492c9251ce915061ec83d70a8123d673a820f07aa3bf43668e48869f225c468820f0dfe0d9c1ea834f041e1bfc1b388f491f7009c05d8feb0c82480247cc68d09651a2e1ed83d50d1616e247bc6e30e79173e73a844f07aa007c1ec802f11f6147439a88f9206e22043468bca86ab1a4c25c434f92723fea163c01f0149040e08182c683eb083c73a844f07aa007c01785cf2bc23fdc77e834f0772198c49b893f06aa0d74a4a88f703ea03d44c648f7889e52541ea847f11ee3a24950955891ef23ec47c873311ed24fe10785cf069e0ee41ea8efd2bc226c249bc3b907aa0d6c1af81f318ba24f449f8733126d0d3e10785cf069e0d6c1ea8efd2bc224e69b788a0869f083c1ea8efd1fee173caf0834f05720aec745936f122b24f448a85e312710d3e10783d51dfa3fdc2e795e11cea0d3c4d8cc5d11410d3eaf0835506ba0f5400f802f119a234444b872725ba235407a8305069d263674488968b9f0f542e7801f05723f641078af911411d1e1ed83d71319173e107865b0e8e1904a0f830713622a941ed83d712ee173c1ea826d15f257c24d8c3c91cea007c052883321121bfc4d8474787b60f5c4bb85cf041e196c55284510c8a1d1c9d5c8bf11914e5655b8896954b0f6c1eb9061154a0aec32d49299252263c2f289ba9ff70f547264e8b87aa0502744cc1f2afd2f2e07a84b893874e549d549b193862f2c4da872713612f2e39687331395270e4e289c90e5226ba4e0c0272b4526fe4df89cb0e6226c24dfc7370e5626d214ec29d138a1ce44d849498d2656b24a3c9c90e562712495ce75053a1cd439592011391249eab6827d04ee33e2492c73511990a7639a8737135d0a66477873511c1083e5e583db07ae0a74af4820f0c460a644a489250bc617844c5906112350a661ed83d507ae26fc49e85cb20c218fc493894705323892492c20f0c460a745e583db07ae25242f189252b8a24ac4c6c63d0b9524ae1ea801f29de24ea492ce7512561cbc3968919131a24944d589c108fa4ae433049c1860650824c6c3db07ae173cae2897785ba3fea495c3db07ae270c830892a92330f6c1eb897720c224624a4c61f1cea0f6c1eb89b70b96173c31e95c505ba0b844de83c70e5e25d2107d5e9053a39d41ed83d507ae57cc10f89c10b96173c31f863d0c922634744894908720f54018801f004e083a744c5e50bce26e24c6c3d707b62f2c14e95e92be627042e586490c7e0f5431095f5128e24f414c8e891d161074aeb898cabeb0f5c1ed829d2bd257cc4e085cb0c9218f473a83d50bce10d44a449c19cea0f541eb89bf1382179c399898b20fe26aaaf9d5e9053a) (ReplayFast.packedGroup 6 0x179a075c5f511aa0f541eb8435052a02343a2801f004e575404488cd1166229c3f78321067e0ce407588968beb144c0138feb041a12f446a45e791661f740eb88928bbf1d2c46a45dda73622822e7c3d907ae30d22a2c0852ab1144e28988d1011a15061ea801f07ae195432c82b711423f64a8d81412912231ca5795148a270f5400f802707ae23440468659138513de34e83db07ae193c2e593aa89e7114c465433d867a4b6226bc33d24cd12f61ca946e893f0554614448181064cb21efc24b22fd0e9e0c292ea8717099480d437987b22aea1acc38b06b10c06180912c85db0bb4833437787a256aa1a8c06908190d3e0418bc0868710cca2f433da61a11fa19bc33d16650b3626f93da855f0d9c3d0429d860a2bda14dc43316350a66245924884f30e2ca12408d8d960232107c42923fd08260f38c84840b04c4a1b41f588d24fea0f9cf930f85072e01e945a839354c405341ab8aee34820a1c039267104ee22f948c822307145b7410988d2135a082c4230be903f61e893d881d305c49d740d191a2023673a80fd011a00c400f8027005e233439987dc811b263404680e901a2113c1ec802707ae041418182bb1a8e0abc84583cb0712244c060943325b5041607e889d116e179c466410392622634080c8c7116e0f7c45d40fd95560232077c8270fb503a60468aab01d1023604688b281d302344598e75119a1ccc0688031003e009c01787dd1cea1ccc07781ed113623540a180e9115d03beae781f3112d03a61c5905481af150c0df40d181a22344aed8e7481a33fdc382808d01a639d419b80d112da24c44c6897507be25aa046c0d31cea0e6404687050e560cdc48e898d01a224c44c7899b07be26ea046c08d11a103461ea801f07b200bc81b868d0d4a035c1808bca811b034449280d3011a03f407489ad01de2634498810081df034c900898d1262040c48d89890c7a03ba081c63d02060f7c49185df136d040e2ee8996820326444de83df133903f673a8737135a39d407e89be811b249473a8737011a26fc4d680fd81fa24c44d440fd92421d1c2ec89aa811b24944d6808c81d30f541ec868d01ae173c259408d924a24c44c680d3003e009c1eb8fef11024c8404680e92252264448d874701df17644c540e9932a242c47689570396040a06bc3d507b2144447c40d19cea1cd41cc801f005e054419f80d1019e041414e891d01d203d407b82cd12ca050c48783970a8a2d4406b40e99cea041414e891d0732033c19f873507ae03a448781c901fa0dec077811112b204044d282eb25fe259408487d70fb21b0c45887df0f5e1fb471e852103560e9c13c894281fb054400f802f01fa0b340a18964820b054400f802f020a40dc44080fc820b054400f802f2559035eaf580d71cea0a7448e8399019e1cd41ed83d9095e40ac4b28377020203bc47782f303a2050c487892b255619044d28943020a08247d2410182a2007c01780f50286243c074c39703d6551a06bce75123a0a741cc873507aa0f642598ff50d3612f471e8959134a250c17592ff06f208243eb87df0212243c1cb931c81a3034409d81f51cea1cd4074810101ae2562080ce75053a24741cc833f0e6a0f6c1ea83d907ae0bac97f87d7041e0a6408889a5097219a471e894306f20814af69061061257ac08082090fbd083e73a8735053a24741ea83d903a212e425e89a5020a1a0a0fac1511cea1cd4227851d133213dc6b2413b82760344440815103ea03a406983d70536083c20c842718463c3c5c4429ba5965562107c33f1cea1cdc4c3894f130626447f782eb25fe150447187db130a07443b48aec827703440b1815103ea368a068c0d11102249206bc151089e0f541ec88fa81a30cfc0a88e750e6a0e6422783db07aa0f641eb80d70a3614740fa891d12b20bac06882990222269425c86691c7a250c1bc82052bda418418495eb04123e9c080c101021204ec0f5890e840b0de4175820505360b0c3eb87d90fbe1fb40808109074e243c0e2839729e1035e73a80d701d23fbc10740d78e6a0f544ac80d7096a2662107c8db12a2034447240e987aa12d2069c0d3041e0d3c0a880e903ea13ca19bc9bf130225f43948972841f083c074834f02a20f6c1ea801f07b2029437182c7858e056c0ae8c68858f35ec0b08c20841f23dc074c0e901a60d3c0a8801f005e03f481b80f483eb113c1ea83d90a3a1a3425c40e99102034e46681f501a6083c16380e90d2a577a107c1f5126e39d20fac0d3069e0cdc0fa820f1cea0f6c1ea897b068625f43a387332bd625cc48f8903072e151438f86690b62545a1a1c1f512f6034caef869112ea178c2ea8918858f034c1a78151003e00bc48b80fd0d26577a069c34f03ea39d41ea835112f62604393897d058e034c1a189051d110d0e0fa835101a625344bd8e7513021c9c4be834d069e054400f802f0a1e03f41a140d39cea07d41a882c712f62604393897d122e034a163c2c7069d0d4673a834f066e0f5448e83510e5e25a419384812a6a3aca240c481120a03a2240c34f07aa0b1c48b8e8886a339d448e81f5069a0d3c0a88337041e259419383512a6a1cf41ea83d92b8e23d21a8c34f02a2083c1ea801f005e1bfc240850f12b203f44cc80d71af50cde1a7815103ea083c73a83d5003e00bc7c3834d093e247435e8351241a))) (q (ReplayFast.packedGroup 6 0x33c392867702090b4e01688b2838700b404295df069902360468031005e007c01387dd03860a4c73a808505770f6c1ec9078852700b445980850e620876aef88d4838700b445980850dd21a2473a81bb8e722332046c08d005a0214018801f004e00bc0fe831b115e22cc44b87dd064e23fc10e88ba811b02fc44b402d857602340428031003e009c01788bb077607141e1802d05a6416c17d83591126033c46a81c306020f1c46687570fba034426081bb1179070e15d8085005a0bec1ac88d50786023445d82d307760d5c44b801f014a113c1ec83d705c60e24a1981f91136133c28781c3117900b61e18085011a22ec3498357112e0aec00f80a508a20f6c018802d004e00bc45583550a1e1f7414983fd070a1e8c457826d065a539c4504293806200bc00f8027010a023445d869307760d5428787dd09d622ac0e287250e862354068856f05250ff61e18085011a22ec34982bb1cea0f1c18395df119a1cb446a43c3810a023445d8693003e0d5c052835d11420d5437b939a8777021404688bb0d260d5c44b82bb003e02941ed83d507b20eec33a86e31fe90eee1ed83d907fa0f2215dc01f06ae0294046808507b60f6415d83c3077622ec44b869307fb19d436d80be857702141fe86932bbe235415d8447118512ce04283d507b22522223c08507aa0f644a483fc876323fc04240ed81da0ec21fec08d11750ec6349827886af021404683d507b222ec349851509650a4e0428e750cfa1d44466427987aa0f6428a84ba811b0234042829306ae09e21d4c68911990d5e04286b7043e0f6c1ec863d0cea232434488be8527235404283db07aa0a4c34882f98c3e16e2149c49305260aec4618103119a02342f188c68207040c06942bb9cea0214396923b11990a4e3aa808481a30be4149408d89262274046808504f2235415d8755138e034473a80d3119a040439688c308fa1982046c89d010a0f6c1eb90610eaa271c4b38e75119a0d5c04695de86af235495c872d209627044614333a746315a068c61f0cb502360428691138e0f6c1eb906112f257841ae95c5273624d449d40858666021400f8027011a022c06883d507ae10d4326832e867f3a542e18eaa8667021400f8027011a022c06888c907b60f541eb85cb0c9a10d2197ce730b863952046c3db07ae234404695d50ca619342e588c9010a22742ec88bf0d16231a17cc5210a4a0ea445e42f3807e3f6a177ce251c5a50ec6ac42938a52226a119c2fd0d31070e29787be81d709dc13e8cfa810b23441ed83d720c20234075808508fa1d6446688c90bb622da0e0c33925fd06ee22783d907ae131c093c4cb0232154a042c127011a03ac3298513038206ec046812703860a5404280eb0ca6144c119826b011a194cae588a084670c0caf095850789070e04280eb011a1934329821f07aa007c1eb8e0f1be23794706884d261248fc61c41bb811a1c941ed83d720c22324459889306061d6c3a5823305e6233446a820d05f21a7c35681bb114d0706093808501d6023432683db07ae41841cc829507ae383cae98df0824f03ac2a2847e820b0bbc81f867c810b03ac23f83d707aa0414042843a820b0714075808d0c9a194c23783db07ae4184289844f004e0414181875b0e960ec41de82f3097a02ec2a98293088e049c76781c1134e267c2948906824f144c07581050606113c046874b097a154c223864d0762009c05d829303f20ff4329875b05e60ef40e2846f07b60f5c83083d5024e070c0a0833e83870bcc04683bd0606071423781c103860d5c197936b04d90cbe197892c824f007c124859706663f64ac388dd024e258225ec513020a0c0c04683bd07fa1d2c228844f0d920f6c00f83d9005e3604052851b0cea3b7c9ca43a987b20f5c08c84ce83770ea40dd444787b20f5c26343fd811a04141d883bd062d0cfe4d189a50baa2682179c3db07aa19dc33c867f0b6226e20e1c44f0a2e3d743698f648383049c478852511d5049e0e0808d0e4a049c4378877212e21140e189ab136a251435681ba8387023439285250a4e15cc48984f51b0223f20e0c9c90a4a26ba093c2f90d3d04160e2808d01d6193423783db0a260f6401381ff020a1d7c1cb81270a42454c38882930cea19dc18f808d0e4a070c17988cd0d3e21dc42285711185049e28980eb011a19340e281050ebe07fc2e788bd08fe194c1ed83d5072245a433485b10382070c17981270cf219fc4dc42f385f20bcc4bd4127838a070c0468725024e1a7c4664127838a0f541eb88770ed2438c09341c391c223bc46e88d906521fba0e0c20d097904160e2808d0e4a144c228844f07b60f641eb830b20221d1428b81050d9219d433b868f03860b8c22384cb038222ec018801f004e00bc46a833f0fb9070e0e181fe8707099c45041c1934e239c4b7899312a6035419c81c0867f14942788f5c8387113c1ec802707ae08b4a1082e51fd6132c2a781c2820b07fc1c7831f06164bea075c3d707aa10d407583db07ae4184382845107aa007c01383d7119222dcaea8089067e0e4c32288a70c5a0414776841d1de90cfe464870507aa0f641eb889b0aae3df445e83fd0a5e3bac2118f1a837718b41c140eb811a177c2fa808d01d623543a4829511660714018801f004e00bc3ee81cf11360e5c08681ba852b00c400f8027005e) (q (ReplayFast.packedGroup 6 0x44448518569200a054487c80cf17422e7c1cf84d50d224efc063849704960c4c092467d845e19f23accb7703b22ed23abc4e708b10dde0b283768e93016401c81210e924e2a3a8cbd51b123ddc78541db90461e5c4108c6303b51d2e01d92948c03020c698434789ce180422c4125824a0d1a3a4c8991ead1a5634a951110bd1a5636995c30d291d1e0908c268e8b02542e747438ada158c65946d78eda21fc36b43d981260f6239fc97f19d91ab63568bd48e7b4fc45ea471f815a1f040a5471187ba11bc2d58435028229a2385c4df012616c430081890bda4592380cd6f1eee3a3a376c5a507e11ba6302829727dd1b9e9f88ba28dcb34dc7698eab02163d9c238c5631be50e8e2388ead07463a1a085c0430126432454e806322460a3487482dd0426042c04342a599fa34dc1528d088d87024c2d842b5aaee0ad235ec81b0fee1ae235dc56d0ac63de235cc6f704ca54240c68035298d1ade727806119cd076e02180632246432c139819b054257640ed46ad9a2a020c74846ab99e6511c726469f87ba16ac0a0843914d11a5636990d88d230e7ca08468f97020184602468d89264efa345d0f91ac51a0e0208d6488e30e7c238441f8242107a33ed55d141d19eea058ce48cf300fc21193988a53017c29442cb93e20b2c4f04639833609cc60b401f803e3812319c01f276918b600f8b5e8beb007c57745e7803e436a282c01f0a09177e00f8cb4842f007c10b411b803e046a085c01f0215082e00f820a8bbb007c7e04409803e10222e7c01f293116ee00f8e408b73007c35c45b1803e45da2cbc01f0d7515ce00f8e828adf007c31c4547803e151a22cc01f08b1038600f80e08067007c019455783aa025486e93c5282613442d386cb07ee37bc3ba4553903249f22a2c3970a83152c175452984fa17dc5df4515849609dc2fb8db08a2747346ef414f84ea053a16cc41d05b1133e1ce8e3885b344d459e414f862613640d48ee10f0e02b43e084cf029d069e12585f704f60f7c7e18fd70f821e3440687cb10ba43147db8ee109ba0a8c1788633034e0b641d088888a1f105ca1d450182ee13ee24c84fa89f326cc40c44f78da2159c954921680274a1c26a8013001e309227ac2751aa61e1c05687c124e2133e00782408983326c60544bd803e3f0427084e32106440225dc01f21a2018c02190cb017a024ca4c81bf05be043ca3044b38d8e0c72228c4d30ab613f21cec01327a10dde2fb84d506260e741bb444f8d9e30dc04840af80b2137c87285771986066c25f80af20de462a223c25f18cd102e0ae8ac4880b336c2b08ce087eb0fd466743fd887a4d821fac5f304a6182a1f3c4df22c50f6e1d082a687b324340c48e8487af48c4249933b0c4e054428043d58da618345f494308787066c65c43bba9c60e8485643b1842240d21d4cc7515590e260d4846b02c63d3a1c1cea5150a327a1bec5fb1c3a55321acc69711090d5ea64929d266a0a6c9a1901728ad0d5626a909a86a700ec1f3434d89260fd2196c42329c50c6e69184f886031cac3978a8e85f3017c2338f7300063d4a17ac7b902750bae00f8b012a721c7a169c42908f5034e22d80d30f490b168ec85ab17450aeeacf901e852b4cd443c829a852701bc8bd82732b4e104a13cc42d081a540c205421d8852235a0e0c2eb0381070e5908b1f0bb22b3a0ddc0370ee653ca082ce250207096471a41018be21f1430540ed8ad23be2069d13d0809034601d958c811b20649c14085a2e6557c40c4031a52e369a017ce0d0242369a016c4d51885009e74381651ae9007e00f80270062040c018802f004e00b406940318966007a017c3d507ae41fc00f402d82020b4c0138e752b2e0214348821c804f007c3a98084803f00b44598031003e009c01787dd011a021414987390751023673a8085011a1b6c37390fc811b021400f808d1fb202941b3844f00620f64013802f07ae1f7431191f903322334392873f01da22ac068867d0d7a0d4c43785bb1136154c81288bb260a578a076c08d010a007c0528fd903321cfc46a802d11660d9c8fc88cd0e4a188c018802f004e1f7434a88ad04f21c0444988bb0d560a54981408d810a0234076868903861d3473a40ed806200bc00f80270fba00b445988cd0e7239d42a084f6811b06ec73a8105011a02143a6873f05a60aec162802d010a113c1ec80d106a607fc2a980ed1efa233446a889b11760bd445e40d18062007c013802f0fba233446a88af01a222ac55a867c858b02141b292f885770b140dd82bb010a1a5473a874d05f21b949cd8914857702340dd83b10602021415d819685eb0bd441542bb857639d2180c10507aa007c01783d701f604bc41d95d485f30f6c1ea82f8858b02140468367208909e60798278852b0df4437909701a21c2a0ddc02d052a22cc0dd88c2852b021434481c283330d9c8284105820a06640e1c2931185066673a8199010a1d344664199820a02140e18e75057604140e18e75033202141c1829518623a1c372825d1b990a561268c330dca096470641c38d3a070a0ccc085011a00b414a80ed115a230c4598725010a0bd40e788bb1156483c44d867b10e20d4c3ec88af06460b14067819906ce1bb42ee4105810a1a2408288cd118639d40168739116504160468105010a1a544554105810a1ba40cc8689119a) (ReplayFast.packedGroup 6 0x8f401381c509d6031c16281f302463572162c45b047a009c0c187e1018e0f4423b881b0fee075440c85f30eda504c9c884d10d9614743de8b8d092647745e9423d804e1eec01387e1047a3bf4a038bae847b11bc01387e107f210e414b822f047a0b14013818308de1f841fc84392956279c0ae8ba0858b0a5c01387e1045e11bc1fc8439018e2e1411ec225141d07ce01c80590be6116c1e880910eda093c40d8819103a45ac99184d909ba136c0ea8801046e1654a09918b00f219fc43440279cda031c0f980270b52009c0f98773047a029c124804b251a116c267423d80964a3422d83d10476031411e423b818e369a013c77303e6009c11d8dbf052e44ac26a845b228a206c06383d10ed2107c86e86ac8477009c0f987730476010c94682c484772e8c1e8845b0f4601643d7803902be031426a823d030208ec4ef423d869647da11dc23b178a1e9c3d8823c8f5f116c124825f099e39323b9c1f304c6029c0f9802708de46c41fc843904c6425451480350f46031426a845b07a22e8c02c877304762f123d1c0c71ab90d2e26a80ad21ba0d2a0f9c1f31c55107e01c8569083d1dce22d87b1103e11da0f9c1f309aa116c1e8876d1ce107ce0f980270f461e9440d80ad018a32e40cd87731b7e44ac8658cec8ee7010c3d087728f471e8c02593970f4a206c05691110126116c1e880c5223e17bc3d78dbf0ad24efc84c8493175a53dc91847af8f4249c45d047a3a72e2e8a3d0c18121f51dce9388e388edb506c23b4769a1ba362227cc4f922e5144e0638d72804f144c063845b1aca01048ef8513004e031ca038bab1cf2113e021844e8d5f067cad94513804e36fc063845b08de45148df90a3170a44ac0218cbb288e113e99781930149009e7368027089e116ca0e444f88b6476c22783d1018e116c5c2804327a24a346ad450fa1be1fd2227c0c7089e13d6302846f03b232ea227c4d5018e116c02f8c431ab1009e73680270076116c3b681f2804f031c1fc8027089e2fc48d88f5e889f0f7425a846f089e010c8d8928d1da2037c6d3444f87ba10dc53184991715034e02f8512804f034c22780c7008613d476e80271c5913d67528d730a1e156c75340d381a61da476e84f50d5e34c227ac45b23b613d23b6c499231113d676e80c7198a031c6d38043018e52ac7ec824909ea35fa3b4ce6d08de07cc28780df01ba156c7a383bd1d9d07ce0638d6281a7034c0f98b7c804f009c28780df01ba159c74383bd1d59009e26a80c71aee32f4a558fd91d0e009c124837709ee35e43238eac889f031c5de8bb92956113a0f9cbab08de0764a5580c703e51d766cf8dd90fe91abe22d8d531f2e20649c244f5862613d2069cbab01a6031e54e80c6811b48547cb808c8d23055c0cf8fc706261a0638f87868447067c18981570295048e01d805908b60244949918926ae206440e82230d0a200411b918b0246481a33ec05f2a4a475c71785cf1c65199e67883df0b9e33d2304c5cf1d4d180606f8e3e889f2e1c16cc0df1d0d07ce5c280df174104966cf8cc481a7354c3c391bd1709031e20e80c70c12034c0928601018e18240698125009211bc1fc81f311be169c0539095049244ec73c41f3818e1824069812500922f4484a81471e0a3ad42f9825322de113c783864f1e11049616c90071b7e100c09280a7049238e422d914503e62062092c40324a6116c8038dbf228a206c0ea911119e6049471c440384be061c99d42d9a4a6051c162ce3908b60b62069c0d31cd904962b4869481a7031c0698125058a53fc1f0c2691f690b1622d846f07f2237c2d382c5200e36fc2b49145103644440ea83e104924cec0c38e870d2a38c21f0c81b03aa3eac71842c58f4a206c0ea93c51ce104960928e2508b6414c6df8f0f030e39345f78e34824b389423783f9087208bc0a08a69141e089416240d38c12031c22d90f901a60f848038dbf228a2064092845b018e182406983e1200e36fc201914487c343e4049845b08de0fe446f90071b7e451440d80ad200a05441f08e87173e45bc7199545240638ba1f0c45b228a208c3cb882118c6206c056856907a20f84112916f271a000c9f28e3f2a8a3e5476743e197424f7488f8bad0bde53da069d0f908b640140bd8dbf0ad2451440c866707c233e40698e8687c315a41f08ce68ccf11bc1fc822f087238946df8e3517460e7c1128adf0eba2ba2304d5b3200e067c6df44978c42029a16cc2d91c99031e23780c7092e199ca2386091a761e9440d81d5200217cc67f8fd3028e094c6854667892e031c30490531b7e43e48d88e2d1c7633bc9c093b68c13031c8298dbf0b83116c9c295331031125e06384970b8211bca2383dd07f205048f7843514d117060639053225636fa24bc0c720a646c46df845b228a206489590f9092e04960928e86892f414c6df845b228a44ac201c56919da0f867878fb502a209240ed4125a362338c069cfb5049207ca063c0cf08b60f4409280c70f4a16ac8ef881b103200040ea87f71002034c1f084030b8217cc86e86090d5e1a0433340c7824a031ca038bfa824b401c6df80c708b60f448a2881b0fee125c2d583e103aa049224bcdbf08b645148518bae824b17cc9a490dc818f0124063909507f211bc1ee84390cf9031e0249095200e36fc22d91451036208c3cb87e5015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad626a816323811abe97c80f88983119c02f84c08d57136435546ad88722b72355c313188d07761d2856b03b91a4642881f68d1f060477b44c1833e130233fc01716e114562fc8cd90c4e191c28a467d804e3982333c22f140916de9b885b6891f13a42d1848f006516deaa884e90cda16da31cc4db16c91826aa884588b8308bc506403180623bf22abd3cd1d0d14562dc86fc8a27168c019848f0199137626e8ba689eb01247ec44dd844a38a226dc225188908fea979230829b02b4078816309aa447c92b809d047e000c0a644bb8b1627aa091c4530245116e12d8664883f05e4743441d849a5352200d51f1fd50ff62578fd4869f137c2bb86ef0ee90d362fe8756867f17dc9e042c58916131a11cc239054d009e01382c5006e4e348b78e73069a192c71542c5858a0cfc1a687610c9639ca1a6c45b1ce21e940a2881a8697192c738433f8e7e0b1671582c5083a116c12681630cc90b167158e6d0f4a20647cb8d530f4a206c3e080f108b60f44676809529a609349378e732236449c04e80351ac6391c0a8890d172a155c7038e7085832d7428e42a589c6116213fc7f119dd081e0418cec83e70c4c71c40d3818a034a0d0c03f28c9067607887c129a5054e41e8d84824b05e4a5a412380be3e5c40080b10c723f12063c5a70699009e0138c4e815f44246224027883a009a048c4d30ab64aa493e408d824a339a030c7bb1b7d009e01381f3011a018404880c708b61e948b7941d103620642008f971aba35ac7e3804b1976111c0538b631c7209240cd8157231d0186013819d235e067409181f3011a02bc06387a510361f04030804301063f641248cbb0be638e41898153048e002c8eb4061838a1e94063846f170a2dd41a7806102a506760918027054a06347878b9e82a70c4c12985f302a6206c40c87c1231e4bbc12381a1033a081c002827f05824462152c12303e618141348fb5173d02be357808d811a024401383f91b7e46bc3dd818308de1f8471c815d054902460918e2a811b36fc046802703e6031c65d92b11ace136406387e1170a4ee440d8090811b009c6df81830fc207cc30280c708b60d2c8d788330f7602a401a8249170a02346b3857909221ef4057885309261b2c0ea87f7281e497c6c540af8306024c057408d80be181422d83d1011a13646ef87690f0d02be24880af0477179c3de41f38246009c0f982c5067e08ec0398043088e3f6476882490d22439a11dc23b067e0b140f981c5004e11bc1fc841f07fa1a3c7bb940721023dd478886c31ca644021fec02703e60cfc11d80c708b611bc1fc8baf00b24e2c3a494070ede08dc2498801103a462ca2284bf07fa3c4c1f38750883f054c0628fc720d6034c3c48f9717fe201440c930b2436511460284bf07ce301a11dc23b067f0b146c1833f058a46c40f981c5004e024c237841f0c9612ec0308bb1280e1ada25dc0932362107c25d94072102345a25dc09323622df420fc153018a3f1c83580d30f123e5c40288192616511420f85c117ad107e2e7864718050cfe16291b103e60714063846f067e192c20f80611ad5107e5b9916f19910cfe16291b103e6031c7e387891f2e201440c930b0c9602445c742c582463aa4162804b03e6071409180270126542474381570696107c19f8cfd0976042c9948ea6867f03141fc8fc701a61e2440286b50c120cfa20fc34b02460b1401381f307f2107c67184db173e420471944db88de12f220fc12320d62e7a162c1f3024611bc20f8e910b820b1220fc123083e38940918043004e542474381f3012619f426d8fb5049238cc189934b23ae17dc40d800b1f75136e0e284bb19c5107e0f98123083e3a44a038bbc883f031c0918d59004e024c5cf940721021c042e78e9283e7009c6df87bb03e50d2e091851283e7009c1fc8dbf03061f84237843903e6136c20f834a89b7009c3f0812308de136c74384dd09ea501ca558e9089eb52ac3ac44dd8246136c74381231c4a048c71880270fc2048c9b386b91ffa559440e80911775136e0f9846f004e1f841fc84390306107e0ae89e6869746bc8ab8ed0858b55d468142a5886e279a0f9c0c7004e048c6b991571ad1048e0f981230dd2009a11ec18d1e1d048e0918dbf018e08f420094071ab908f60f98027047a116c9fa8605052e1b9a11ec12308b607cc23b88191f2e36fc14b80c71f8e13d46ae41f383e6031c11e93971ad108f623783f9047a07cc0398497220108f60f9807308de0fe421c8225052e01cc1178a0e83e707cc0918dbf052e009c35793ef0246009c063823d054a36fc994804b2a120a5c16284bb02163b3c9db82771d010b161fc846f220216bc5d6950b0d850a960918dbf018e009c11e932900965424049829719e2173c152423d9b7e012ca848cc5052e2e1425d810b1b5235fc9de8da483e7048c01381f3047a36fc14b846f058a0d2c0ec873c8697116c1a5950900862e8c35e938486970a5c22d834b174612ec7278e350b8614521a5cdbf052e024c22d93851036208405687c110c642641a584bb27da0a5c372434b97422eb41ef85cf17610b1622d846f16ea010c35580932a12339c9c2881b19ca1f042388666847b07cc0918027018e2e1465d8f0f031a3ed46df8297018e116c13484bb1aba4e144108d6b28d2356a0f9c1230d5e36fa091c0270f76) (ReplayFast.packedGroup 6 0xe84189824b1676188c5864177823a191c3a480931eb612cc92080710c9608bc272834702ee1404289c0930096420c28a4501823a1d240498f5b00e21f0a120c5670ad237220bbc3c902ee09041128e3b1b820c4c1cf8ada848309242148177044a09046dc83bb1b9109062b483a30fb905de1e48e871b6e0e8c59c411d80e204740bb8b7517562eb42ad8ba10e92024c7ad84d10c962e7c93e881b2222090427a80a7170a14045d14241a4fa20647cb882118c6206c3e0845d049209d494182a3001609041938329012105de038811d174201c43a4864b173e2eb42a9804b0a2605da2a9c07117561d243258b9f24fa206c3fb8ba30846367c5c2900702ef11c45c8411d823a1d240538749023a012c21480710492098c0bb8e3b1c5a557473b845d0aa637042898cef00a64afa2a9c39f0ac642ba0bbc74904c605dc1248e2b07b649f473743db844a208463182a104ea191c2a942d384ea33c20bbc749023a012c28982d304c638ac112817685a7156c826417784921db4169411d80e2192c08e8e491c7638b4aae8e7708ba4e144108c630496191c1ed8e7c823b04743a4864b0852024c7ad84d102ee13d43a84177823a01c43a4864b045e024c7ad84d10cf205dc11287d91c6a092c50247d9885200ec3ec855b1cdd1f669be84991ab6191c12583bb1ad905de7128e2f0ab605da33cc06f0e92024c7ad85f9009219e208ec0710c96092408e8e491c5a557473b803b29b21174677876d270904763ec87490c9610a40498f5b09a204743a8c4f900761d442ad917302ee206ca6c87f701191d4671794d919e113e66ae8e2519ce00e4a6c41779d0e05dc6ac411d8fb21d24124864b0852047480384f88aa7338c67287ed19ed13e68028ccd1b86054427c411d8ad21d442a9811c82ef05dc8ce47518852389471a82250ea11fb611283da8fcb1d24025932e8fc7048491347df8626282a3eec429215d1f6e691845089ef3ab40b284f68a2701bc0498f5b200e535c05e82df0a251f663a480931eb601c421f9225053221b23ebc3c9141628745068a150e6e0ca476a47b58f6a2b823e2d0570ab64e223e1d3750c7e2d042a493e08e931d2473047b9944628941918a268f6b2bcc3958af48f6710fc507474588ba11845d6874516e91ec61128e2a8f5f485467147a588ba39ba3b9c3a10ac242ba3b6c82118c64f0c1504761837e04649f0474980e22ea4627867d0e9239523abc16326ed1d26325874919da4a4471547498e9245ec1398fe11c551d261268e2a8e03014c21280371dae50a47094533897e14ca038c6e700e2025403190d30e023faa39ed3d501751c067ad829923e2460c209407180e2398208ec42319c633c4672845d0ac60472038c07119d9068e2b48d30823b068c08e45358f6a1ecc0568f97238904769168de280e31dcc08e853500e2024c2e781bd008654248d8864707460f2437a819f0b222b2229ac7730a6a39b42a9c423225514d637380710a6a1c0468845358dce17e40388093245604742a991151b7617e4049922b222a173c26891b100d21cf420a840d097e3a34725819f0a6a20fc3c787608e7b17e4049922b222a173c39e819f0e921db440c474988f6158c77d473d8bf2024c915911523623a3233cc5b70c4e16e433c4553823a1b9c03885530e0211e477c453588c206942b185348e03024c02187570e79154e04980430f4a010c2a990fb02a2191c3808de90e9237b22a9c0930086154c3d2cde50eaf10bc98345538e7a379c6e88de91366154a39ec5f9012648ac8d88069263210bc243873d081901c608e875700e21e9466684232452191c078881b288a33da3d2cc150eaf1e9408e8071189e1ebc2e78461084624443ab87b1033e05548c894451ce91d5e2fc87568f63108c01f846120824e623d7cc4f00e21ebc2118461033e05548c886470dea485a3d7cc4f00e21e9408e85f90f5e1d5e37b87568f5f370c6dc816124723b123d3c0091e9d1e9667680710ee639b46278423236501c60388e468f47085420945a38056168a038c6e7085e01c43258ccb1f5a2f723b9c11d1b7d1c060349319085e103403884850c961c023b6cf970ec309d48f247598ada158c79b4751a15649a237ece27049638da08bcc4b04a238da032c045022e019208ec11d00863c3c0a887a10fc2024c2fc86e724561bf426886471cc2391c2118e6d1c7233b427b8e748cf3123c274848b16c113ee5f680d909f508a624c91a4823b39846768679045217e408e86f70ea2391c3abc03f08c2108c3ab935126ad1d4663d84230c964d9c230847710323e5c6228c5304ea3b8208ec6790c9608a408e8761189d04768478c490ea2173c08e831704ce555449747519df6191c71a87591ca119e66768c4f0ea2192c3b684612afa19e23b6c4612886461a3b4ce4b250235723b0c4611c5638e412b86788eb305843a44757807e108ca4347518452391a3a4c4610ac226cc8fe42298e921b9c2178069263241b488a840d00e21294114870126ce538436f85f90c7a1b243f5831710fa4b4a3a4c6fd0dcd1cf60388701a02e515c11682df09911bf699b9319085e01a420685ad06b23b1c1e646e98cfa3c5a373c67d1ca91b962178ccb17ba01c47d6434984ea0c4c1a446bd8aba134c8cd4349849605941a494670fc51ae616b869b0b5e487235bc20b0459)) (q (ReplayFast.packedGroup 6 0x55dc0f743b1a06a0ec4ac447af9082349a3d0c06301111e162ac91c28ee712643fd8d9e8edb002ca47462d9a6611844208ca0895f118442044a7895e129c3164359879a0d623a8d0a91f051d2e13d94148e93009c79246318be209ec23695b91fbe1764318473b9f86318c12d85f30e7609d4a268b228e8b00fc12d9401249d1cee12d85f3282609d49ff906889e313c43b14739a66e13e498c471b9d86350217ac16d05e91c3612895e48de711b483146e980761ba217ac03f05e91ba621293568c6b027caaf87788a73558c38d86c108b114ce037870708ba158440c85330c6a204c13985bd168214e4209414b82c209441898d7d013e09cc3c0877928ee3f0c7c9819b02951ab60ce885c8a6701bc2b084690e0e208440c863510c6204c2de88610826112c2994345804e390a19dc34506761cea343c425112119f60ce881a8cf35694858464b804a39ca238c05304fa478a195c9e113c60cac4ef445588aa40e436443d787ae11c40ad8d90898305642604647844a2ec230cc465217d17a626f92e08b1f1aec71042ed8d0e0bb22a2c0930ade19343208545221515b612793ba8aa7095c7c74551812a56c22a3c4530c3114562118e5a8a270f3c63c4501804a38621ffc72507fd128e34384a289f30fa4adb44f7a9fa4a7227ac5ab1c8d13969208550897b1c340ca91ba88e3058c1eb441f969e2cfc3978a6e81c7038c0cb43db98be107c74b43d79912057c61143c7a396522477243bba14a37921c2cb13294e53a439c8a90865b0cb47654325864a0e1419d833114950e165128327144d0c964f189df064a27920fbc3c703ed0d260bb87b8822b04540194301a6b60c04a758a5c866f2874ac18a1a866b0e5c175432d88463aca120c14f04810bee7c589f085df2cb45a28b5b0e562d0a120ced50473529c9ad417782ee0cac90f4177948a0cd4525414f948e292419483391489047676a816102ca32b2038c071160e0cdc59b832b167501c61cc8b35160d009601286e90e9201c40498f5b09c617e408e90f904ca063437b94b1029e0c7c0a782db070a40b41b9414f86e20dbc17d902c80e301c40128be7023a00943a486471cd643e46b08e6301263d6c26894ab1b7a05ac2b5919d0fca391208ec0250c9601c426e822f0e92024c7ad8ecb09661f7a046c05308d647543c280b0804b00943a48093011a173c038867d0bf22e9472c842908ba04741328c67031a52c499d80350b4e4d5c721411d804a19f43a48093011a173c72c845d00e22e9408e8ce9041e485208ec67d004a01c45d28749011a10a43258e27044a08bc71b85dd097a12cc18986ac804b1d2404685f90126173c038802521f209943238c67296200d402585a7029e52ac08e414f8e8a4d645d1411d8852047422e93571b764ca46ae411d9c96370c37a8894804b01c43a4808d0126192c08e85cf004a2eb45cf8ba116ea092c0a740258e92024c04680710c96047411785cf085205dc1128025047211741208ce723fe4852120c429044a08e422e93850a2a092c1ed42399c961d2c67841779c5e117410787ae823b1d24046864b01263d6c2e78071096604745d68b9f17420c4c2388b91200e060c0bb8b84823b10a43a480931eb60234259806f00e2192c11784e109c6173c120822505de047411c87bb0096420c1fb86470b2212ac284932107920fc48f882990a8e2d0442582731daa4edc6e44239aaaa282a08ec45d0126173c3258f5b096610a4120806f09a20f3c9c2881b1042318c323880f023a3fac8a19210823b08e4125811d0ee6372211cced51b720e9411c42ef8fbe3b3a120ce871c5e0c4c120811d1b6d090680381831ab205de0ae89e2823b4c5c8fd9202804b1d240498f5b0bf2023432584b309c2138c2e7804b21060fdc32384ab2b6237bc28483f10fae1714669802523e23df414c84c90a8e07ec16f941f0c8902363a480710cfa04740468e57174a191c72f856721f2357c13280930bf210a4a71881b222202b43fb8d9f1c86012c1eb87a12a8a36fc84c8e58811b1d2408e90f900e205dc0468bab16ea2e14230932f00962e8c21191da811b05dc3a4811d0c8e43e4038864b265e00d4025808d2aba33bcacd8e48811b10a404684f91ffa2074196847708c233da046c4f9085202346cf94d91ab105de0388ba90e920474a55864b0c8e43e4038842902ee55746b28e7d1b8215b43f1847a82ef1d24325811d295610a432380931eb6099487c80710bf2090423d817710420d1c3f284e50eca4dd417785bd0b8a08942f486750b4e1bcc31341778e92047432394ab0b1e192c038822f21f205dc1128647048228520bbce2f1ab23ddc6db411d8cfa047472b8071174a10a471b864b1c4e1bf411283bb0c8e397a08ec64b00e205dc08e8bab17422dd45cf864706922eca08ec1770e92024c7ad811d09ca192c1a3807109ee38b4aae8cef08c2014c28084f50a26359472480392b35140612492be89ef10a40bb874901263d6c08e864b09a2154c27b822501263d6c268864b085213dc27283470c8e144c28a824b0a0113de32384f68aa710a40498f5b09a2092432384f7044a154c1dd8e748aa750bc6724501885214541dd8cf70a02394228acce51c6a140601d94d889ef3a1c27b8ce282ef1d2408e864b01263d6c03892410966191c1e4817717662eac5d08b9f0da2) (q (ReplayFast.packedGroup 6 0x41ea014c00f085e2ab498c84f9001e4c6425284ab222a01a4023866320da161431b85c50c7a441c33a802900561b6c364845525fa1d7a083cf7f20d9031e00786e50fe2003c063865d0cc63b2c08387e10dd6161489c8d9b1a4a324c12b803d02b6027c3c08fc302460f7c78f412382b63672083cd251d96003c063865d020e324c80380a70d7218843119231079a0c740918d8d1e3e03149438f188247092c734814f04f60e648e841079e7e3b2c0bc8411113d031e0638123082e003c0128107018e048c01387e3014e3c9c75f8249004e0e747914123818e20a40128f431d96096445340c7804a041c331800f049a048c01380c705a2203475f8027081a05cc2578cc0881b009c023809d0cca1de420a8d1b00fe06ac41d8f24818f009c0638d07095e3b42063c0271e4e009c063840c8247198c09180251e863b2c012824d020e21bc04e8781119e1cec68c83d128261b2c882926d1a510b462c2812f267e2e54256817f23d2517407c875503fa22a41684123804a025c3d78ecb0cc6148c6928f170246175c7a04523804a3d0a278c6311099003e0078e2a882f1f843f1439188ba3d9a0d3c45d1125003e00787e1072231241c886e7001e1f8420b886d034e1fac133927f2aaa289220bc39119ce0e4420b8895004a3bf42578ce6882f39141c8c6e7001e1f8420b8391189d105e0348edd03b245ec43680252152198ca1f85850dd6104c2648299090a145a1c8c417072200fc126926f01e2206c211934b290e33d220bc391007e003c3f0802527364544211948719e50e463738069001e09341c881d910da0094331943f0b0a1bac413841305324e921c8c611007e0094a2a8e66834f198c37783bd240a06142c28edd040204d47f691ed1db60e443af41a1a3da138cae040dd84b61d8a007c00f1c8d004e45c84c9006619cc101400f8342004c0218e6103b2009499790071e1e3f640a88249114207d476e87e9001e2262009c1a1008639842788025265e414c7ec8249034e03746898d171a0a117c00940dd9cc20684278802500864cbc8298fd90492069c6988e61034213c40128043265e414c7ec8249034e198c21180dc834f0a3c20b8927114a118475981a71dfd105e25a8e6d082e126413a8a3a89e3068402188b28343068472481a109e23b74730852322f621b42e8802524ee22ec3b48c7a8ba3018c04a865d0c7e18ec20982992455148e7308345034313c476e8e6103b200942918f71104e068464f452389e207640128edd1cc217442918897104e1d5c45dc063262645ec874939c912f13c476e81d9004a39842e88523164e10d49bf8757912e32822e8c4f11dba398401f85d089e313c463d84f11a221d5c27888948eaf13c468884f1004a39842578efc89e339b46278e6109e20094126875689e3398427891511a6913c6230803f1ce2096c27848b7a69634da3abcf9d01e2206c9a58e728ba31d5c73744f189e21742450c8a122f5227644e8eca8ea71d4c95948b39e1e29447ec46638cc6009433046318c621e02413c1d9004a209a308cf45298634922ebc4d308ce017c12d81791f9e027443e87810ef2149c4678801080e50ac2eb921a89e316ac278861088971eac56343d587aa2fa422592a908e522c69258bec845316ac11448af873a342206eccc501be03741de8d08915b009401387a71e5122ae2118efe8f4f117c20e44ff804e3b7468d43ad876a0eb4173440d895e3472001c163250a000c3d340c78da64b140bc90650f021dfc222844b119e3f2422d84ff285610540634115881a4a7c08a48a79e2e349423387d6913f367478f486f82c23b2a39dc25b013a1cec3c0412384b63c5c692816102451d162d587448e2704bc43741238e2615fc233887d013a066c3bc8123113d1ebe7a58e9f1e32349c23387ae914301a4147886d236a078c1068086882f4e1c6d48d7f002717dc13b801286ef009c75f41f5804e3c8a007c00f1d9e356c75f84171c8d003e1bb8ee709aa0f3c2fb8277184a396400781f4882f156c2698417233522767a28f3f1b360314943489b804e323a44cc0271cb90d462179319266e16bc1a884b68b974a642e5952f07ed225e64f8c270ab64cc244ac4111dfd224e23094788eaf11742ad8756904f1054a209488882309ec23685f7049a06742088787104d222640d934a910b46e49a5487f82c6058475a415d818a05748e7436d85aa0db243ed103013921e675180271d3521de4298e9c90e309f428a401b82f604bc00d46dd877a4e74031817d017a09ac1168feb05924a241b486dd193921be0be820090d3372c5db81211ae5214e0138e94903f117440f47d18082057406291f50fa242321edc42510a502460138e871d2e0f6c369809090bf04846c2476d8eda206a318c8630c612146ab48d10909b096c88d48458076566a41fc1d919d920ee9198ebe905709ac7c3836e86eb0dd4427800b27f920a63f08c92904f00047db481faa7e49ea06cd1a701b2367a406c0271e4d1fee2148bf48fe3009c72a47efaad2346a3f6c7c92462124c20a8dd28fcb009c2ad8f228fc7009c64347dfa04213323edc7db22e50d4624283508fbb033410547d989a617cc95e800d29350e461c8836c8faf0e7479f47c3808e4d84a9783a88b6719b42d947af8f5e32523dcc3d108c6134c87746e5a6324cdc37284f883df) (ReplayFast.packedGroup 6 0x375c16f84eb0c5245ec05f84c90ce619c44368299012a004c302860308b102fe0378095017d004e27586292482375c8bd801310da066c16f845f097e132433980e3029a3d946d3855b0255065e1018032829b13ac920917b08de1c24a6d84150caa3d1c2c484751182053440d40e3a48218a40378dd705be1324339866d10da0a6445c84eb22f60b7404a846f19463874384947129b6115c1f686551e8e16243508a7b14fa175453c401385ba0b7c0378095002602fe20987090c861822009c04d0025015e05f846f022221b40cd805700de18a4275846f2482375c9d083bf062e089c76787bf01c6065c1614227a4fa208440c886310260a4c25f822681c7490476787bf01c5015e71c8057187105a62e6882d2aa2387205fc2a9017e21b4ad7819b09d605a422f85f7178d06561728119082617344168608817f13ac15480bf032a013403780950c520b44436819b0fd60c9c01980c305563b443fd8329187e0944942432988be02e2155c09500de013401984eb017e0654a2480e71c7245ec25e82ab06550c9e3f5806f012a13ac2da841305320c8caa789e2864b03dc5cd953b10b50c8e1a6944906fa3002168c4eb017e065423787c5097503ee0268bf30b3a1a64a9d80fa85970b7c16e9470855301bc9d083171bae0efc27582a9156e065c71c82c393ca278c191832905950aa631482a902ca38e2154cdd709d611bc71c80e3826201bc9d08317077e0b7416f9241009a21b403780950552038ca38803281c7038c0728349029e09bc3128bf28553278c192820113ca09bc2c4832913e2187436c848f08b10156154814b05860c84ac9840319ae015466242c38552052c22f80a71b0609244578cf2856b11bc99941b5895206d2154c2a902963052154c45f280a206c07894f484db0aa465040db9ce6036c95287f084af04846c74233a54a009c2378256844f11742ad934681b7391c67680db1ce5082e0e68ed281b711bc01280db1ce10786a67888a81b705cc62780db1b0639c4053824900964a346768461099d036e06d82330ad2089c230912b20c610543c3936122221a3206dc0db263636fa06dc0db19ae082c66284031a11036e66b81210ad203140af803909aa087440d882322221e4c0568797114613f406d8bc503c20b0c81987f284af009479342339c1e11bc0128e0c844f34dc23780251a69082e2b4821d103644440ea869483df098c84a80a90092064a0b5c4d508be17dc2388787015a203c008927080ab05ac02a41cd84a60e720a1d04f227a4e4a02bc5f120c9015609085692b5e10a440d881d10461e4c11b8797213a3c840408fa303c2126c004805700aa089c1bd8fa9028505e612a935282e709542309352829735348a595ae825b1b1c22c4123818a010426a815909f62fb464c81cd2039041e2d5814113fd01f603182b503de021a014c063012a43248918f0f089e0a3487483fb04260382001c00f0052564c3318e61000601f409187e280fb01f40018e61001e00a4ac987e306a2003c01495931cc2000c83d87e280fb003c03e907b004a041a03ece61001e00a4ac987e3000739840148663001e01f4001812310a5000e007812d00fa000c32e8e6106a2214a096c07d001e000c32e8e61020e214a03ec6630052003c730802700fa048c72a407d8006197400781731cc2000c32e938f1159000e00780292b26198c012807d20f6000c43b407d877a01f2001ce61004e00946468663001e00a4ac980470006018c36e826b1fd6434c1eb89df04e6078c86b90a0800739840138025191a00a433183bd001e564c096857f1e4e3c8c00184ff07ae118404e845b0ef210547c98d8f0bd2537465c4003804e3234097817d03f6066c0138ce908c2000a096c0272b263c9c31687e5004e1fba091d115074d01f60c286ef0b0a44e403e40c7a1be02463bc922280fb20ac135875f23e60dca014c00f00fa00a43318091018e3a1c3f08c611ae600f40a540c79cc2003c01491a906ee398403e8663001e031c01491a91dba0e6c04887e1235204b420a80270246321a096c063012a011c3d0808b00fe3ebc09684a50fb9031e007802900fa198c0488063012a011c7f590d30c7606b470e90310066434c0d680bd051216142ce921d1a1e0f042a8820081231614097817f0ea644e203ece2b001e00a48d48edd00fa19741cd80911836401c7da81510c4222740fa87490ab6134c3f64091801e00a48d48edd00fa19741cd8e610122031c20a8377189e095c9cc8665004e00f40bc8d9081233984007802923523b7403e839b06ee46a49bf84150246082c76e937f082a32849ce812f008e099c04894770fd605948b9881b2222134c2ad8dd308a2124c36583f7046603e40f280708417009c644412384ae058433240c780c6025402387a101162ab403f8fad0b5e12241054091a1d20b6ca10407d80523b7400791a9004a4c9c03e887901223a7203ec025001e4c9c1368b1100fa2adc0cb89de80fb00a4012800f264e2c448d4807d00c63fac139937f273a031c20a821f27d23b2a063c029004a003c8d4807d00c63fac1398289062e401c9bf826d162210540638c4f0cca28941939132818f00943eb8f428053031c014800f018e048c32e817386a2041e99b85ad025e041ca2b4123801e00ac063c0c710a6031c74e4091804e024474c402b804a)))) (q (q (ReplayFast.packedGroup 6 0x39ec8bd828104e6024c1ee83cf08de117c9ba85f70b7a20b45928458856b05ac00982b5084a4a9423786050d3d0f9e6b587991b8d0f5e037886d0e7a04643d185de856b004c15a8e6c86f7009c6df91b71b2d0ad62128e73079e509a102d153002e4dcc14181b302f6081438d416b99da05ac1bd8e6d01c60ad40098461084a358c2f98512856b401c02982b482d705ac676434f879e48841a7881a86fb46dc662434fa22213544b8911e865746dc6d4416b8026038c736816b029610948958e0e82d705ac2129007069d05ae1958e710d1e05ac71c434fa6ba367c6d4432b88c25072071c46f0026038c6278425004a52ba071c32b0026313c736834f01c6109401d925701e2206c1b9c8d71b8d0d561ee846f05550d3e071842508be457c6df40e38fe20f7423780e2822310fc643924102210cae739845f002600ec21283cf189e4d2c40d918901e23b1419584ef1c3d0cae0a58d308653024c2d885ff030612442bc87bd189a179c26183e6864b130c62642c1a0620b7c17181130ea10a4e7c8890c8027004c7154285830a4d020f0d375087e16d4149922481c7490415540139752004c3f840c38cfe20ca009c0c301c6004c0f08e4683eb4fe405841e19cda4a9467687bb00a61184214847710323e5c8a38dbe81c71fc4061835501c6391a0bcc1211ac505ce01c8d5c82930124a1e40db807235aa061c0c3004e3b9c06d92a502e5030e06d8173189e009c237802500260b040bc8f27050a030c6df802702663c92061c1e108860254013846f03ea0ca406190d51a95030e0cd8027172e1e043bc8fc31f262da46ff903d0292363c75f80c3009a062c1924329812a11bc060801716d210f403f41e183ea10a404a8dbf006e07840cd8155004e2e5c3c0877901e23f0c7c9881b0e1a523475f834f1e550786013846f004a4394a5c81e082f3036c1bd80db02e6004c62782c106521e940bc4329850a2d0404a846f004a39b426f945316d217bc2ff832b082a0ca401b825528e6433c07886cb10364b5c3ba4329a6a611dc40d80f103aa2e5c0a883291aa90cae1b99224858311bc952843d16e2005c05e92a503ea01fc1f984ab094a40d43db82c0858717cc12a913082e7036c0098c4f08de009416181731a6a10a401b8cd728e603c440d94450c9e34e20b9c46f058600940b987fb06563832161c2c306f711bc1bbc0251ce10b0e161837702e609549a9845d1a650dde2bc842908de0094676803708c2521c95183b929490b0e23780251ebe10a401b8255290e34c2160c28916c60a1404a8e1d0c8a193c2a0429380de025426f84c308b217ec3218b410a860a4c2b980e507fa013c22b42ab887e04466eb94db244a0b7c16e8e1681b7036c72340fb80a6117c01b91751e92206408f8f971eb207e206dc7f106aa004c736811106ee313c73882c101b60aac1c880fb0caa163a155c45f055603ee2378095058602541be94db07de03ec199cfe505a32d0417293e6858712ac252914f0b7638742d685030a161424168865506360b5c259853926420ae412042c1806e01bc04a8dd722f621b416f837b0596066c1ce82c101f6105416183332732110c6ff8da88587117c161837c81f7536c7f383ee81b701bc04a804d095a2e5487b85af0b5a16ec065803301b603ea160c2610dee0614160439d80de025425280cd099200cc1f5922486f701342568b9502fe04c4a65863321050dde1bb836906f50df620a8037111611d4124881b01e22e5c0a8815b1c0e52b4a62437b9ed60dec1be87d31b4d0df604a84df1c3a394c5ca437ba48237121bbc36919450a4e26f829286d3025426f8e1d229e17ec26f806f012a45ec436864308260a4e26185430b761bc428b4111989e0ddc149811104aa371c85880f1103610a498b8e808527181404a8dd710da0b7c1b4829304aa3a0422e93528527489420a920b05250dde9208e7302231814237845f022255e49a9437389be130c2a18c4d0a2e1b8c8018b95031d0da614c8f8886ab33b41a4c14b1ce50cae0e391e0865312b45ca91410a390b4637b82610caa164417f42ab8caa0aaa161c65508de4abc16882c2864f0cec71c431b9d92189a17fcb5d0a350b46078881b28090b0e0b08b9685571bd46e485611b8508fe299813a8407080c2ce823e8553029ca7f826882d350fc209414d829a0aa40b48e1d05c20aacaa88716829b01bc04a814d16810aae45c85a3006505a6854806f012a0a3416e821902d10aa602685fb0c86104c45c90e10065089e037809522f621b498981ad236a50fc16e8169882622e410b4013802638aa096c84f2051004e0098ba881b701bc1654055833e0d52009ce4701b61fc402a801301c741c4053405790da01bc04a80e28027391c06d80550fe2004c02b412b8d8a04b2009c46f0fe201540098169025601543f882a90ad211bc3f880550256004c09c84eb044d0aa6009886d2b5e206c07880ad29ea0f0c60e42278f3e06444f589cd0b261954017412b88de1fc402a801302d21fc402a80130256159c2b48e0d0caa3842095c7f100aa04ac04a8e7109d609841a694490646124c25484d121e24de4aa086cb082a0c6c8ba419584920da20b4c111239230e20a6c195037e0b842d18033117205a4209412b8fe2015400984eb00de0254314886d01c7065439e40bf86d20bfc1004013a482) (ReplayFast.packedGroup 6 0x4ee66b837d1a61038e02b80e308de0a5c41f40fb882a4562071cba901c6052c09d40e381f6052c02b80e3004e0a5c01d842508be45d437491891042169c2498c6310c60e2c37e814682d7024c26f84590bf60d340c185791db20c94279414b8222038c2758057052e00ec212846f004a18141e7845f22ea1ba48c4881b10421a14431816b02960c8437b828f04ee17dc19f8bd9101e29042ca84830d661b5a0a5c16b00ae53340a5824b19c905ae02b845f0dd2169c071842500764624249816b07161bdc0378095052e11bc01283dd02960924a56956126f20614027851710da50fc99583d682d7015c0d3816a81c711bc01281ab1ec206ac0b6846f004a038c87c94ab07cd038e07181ab82da015c2129175103a08dc0d580fb21f252ac6b28dc102420afa0e3c2972af906ae0b680fb21f2109401d845f2a42462207dc0fb189d05b602b816d034f092c71c40e381f6038a0b6c16b0221038e23780e282d7015c0a5c42508be45d4374882118c6218c0a3c27717b217641504143a81636fa09dc02708de00947944117849a51b207dc0fb022311bc32540fb80ae10943d340b98626067c38f8787228e002c004829f048d0216854873c80af38ac237801300ae021405c80fb153a10941ee811100ae0214ade80b8822336fc01384370272095c4ea40fb80de4c4c43692a507ba11bc07d82ab0ec103ee8bd86c30c864dd205cc08500ae004c23780b9004a03ec0888027022e0e6c32a87592442206c40c80f1102648a4013875908de00941cd8c8b191e32443838536822f044407d846f004a045c32a813b0d760e441029220827710940a1823f05ea04ec767881b04c246620a1c03b084a222407887f71d8a0f8c1f2815102da124c2d394bb1da9045e08881c501f611bc21283dd0caa1d0c0f7411181f611bc01283dd022e044401384391e52109423780250736195423b8aa3103609240788d511d8a1bdc36f905f063a29bc52683312ade3b3a088c46f004a045c44d846f004a03ec6df8655084a0f742378ca7194215840a1811082670a0c8c0411781f611bc012803b084a045c32a83550266163c70d845d27321ba48c4937704a2169c249815129763772099c46f004a03ec08b865506aa109423783dd0b2210fc912917510da206c14c9474822f03ec23783dd1872009415540fb81f610940a389110266009c23780252972052c9108687103609248cc81168297009c87a4147804e321c099c46f004a0f740f040fb89be11bc01280fb1b7e215c875857926e643cc83a8517050644fc14840fba48236fa05cc013017239c2042cced010a03ec02b801302662a74212906b00a61094a928d668267021407d80570266097c6df90071ac638e42058e6e826748446df408599da004c02b80fb010a04cc131814681a341ac6b140858026015c07d80850296097c0998e7301a2024c1a384df007610940c4870b0ab215dc91785ed023e503497a80f88297004c02b80fb0266015c0098147a2c203466df817901a102160428e708267455c8d78183092215e405487bd09260924365925f0ffa1fdc4678133028e33d4a078cf2828f060c3de84910126179c19481aa826700ec23083da81f7015c009842508de051c62794af004a069c07d814b02d604cc66f93170ac6206c44880f104923b146a8816d0dee3432099c425295e05ac2378025034e4d2c40d8821154603c441c82491d8a19546a886f7038e04cc6708ccf0e0e0cea0f7c43f0b22299a0e3c563080905ae2378025034e109466d8d3f2696206c55180f104923b146a8816d0dee3b3a0a5c425041e195490a846f004a052c70d8f79038e511207dc46f084a52bc01281a701f62a8c23b8249103620840788d5110723b1467894af08de009469b94af0caa1bdc69c85610e0e0c9a07dc42502d611bca578025034e083c5b58b4907ba10fc7398701049211bc012803b084a0f3c9a6934b01f6206c40c88450b0a35442f1905f25ee2d5c296862b293505ae212816b295d03ee3808249084a4d2c40d8d5128ea143407d416b88de00941ee843f1ece1c04124803b084a4d349a5881b108a19546a885e325ee29aa0a3c057002610942378c4f295e0094488814702d607bc66f8d43288a081640d80f1245107be212846f09be0f7422f934b1546206c12494751aa210fc45a86150a0905ae237802509be15e4a3a881b116d051e21294af08de00941a440e3804a329205cd0a7189d021622f941c80af05ac15a8233056a009c071816b0026109423780b9028e07bc02b8dbf073646dc8a28819010a4254024837b2abe364a042c027010a3ce20f7c46f0026038c0b582b5028e02e40f7839b0502009c237839b1e723cd41318ef702a20812140c027084a02141318ef702a23964102c03b084a156c96685a7069d021601380851e6507be071816b08de004c15a80b907ba0aaa0a3c0271cae051c02bc0b900ad051e05c8f71004e0f3c0a38f2f1e623cb48038ef70d1e13646c881511a5e3b020a3c3550173009c21283dd08de0a04102832b1b7e051c0f78ed11e724fcc05c41479b7e46dc1e7814706f64e1c8a49144865721b40cd846f07ba1094140820507da051c1fd832b273e355a1fdc46f07ba10948bd827308be4dd42de925d22e90fb60f78e70840b49048a98205086e12d400b8a63212a00c2140c0271cae)) (q (ReplayFast.packedGroup 6 0x105401383c700d2022c20782111f5d028e051846f000e000c0bd814d034e041400381872af6092408a847b2ad200ac0038ce702b2076a082c02b020a11bc0038003029a05c475940a388de001c001817b029a010c01580a3082a4b9c8e590bb10a1028e0d3846f000e000c0a680430056051c05181512256045423d8ce7049e076a0a3c46f000e000c0a6802b0492051c08a847b19ce11bc0038003029a00ac8c281da828f00ac2308147022905c6369817107a9069e015846f000e000c6dd41238932048a00dc111015e006c7368101800e01cc2118dbf22561cfa00dc111000e313c021928d034e38e40d5800700864a34015846f0036040421a41ab884616ac3b98d62834f313c08880af034e001c02181011fb209240d5410180d2010c08041ab884616ac2f986830fcd069e08884230e2105ee0158ef8829b00ac84241118056391a080c12f02f606bc34840af820202bc003823d0221051e27a801282230f84003410380563442057c10108de05b40ec8c15084602ba080c101029a00ac00381030126010c22383470b623f6418e85ef049204446df814708c2193c0a085ab149e5524930948c8223001c0218093088e0d1c18e8dbf0c9e001c0218447010600ac0a081111a0a47bc1898a4e8223001c0218fd90492111c0158eb308c200aca5080ad0f82088a081c14d02da31546178423000e020c60a846126ae11dc00081b7103104060a68111189e11bc080810303b2024c26f8e3308b217bc69b8461049e00ac2d588ab226d040e0158efe8203040411e800682030404715810308de20fa081c27b0a29040600381a7022a042c015810302023444015800708de09ec0d58415065a4a6c54a85bd0f9620543a541ab88be347c9f485d92915040601594190202334208ac02b1c4904460038111189e010c2234111800e020c0a684df005606ac03481e10126010c54e8fd91e1e11640a08115049205442f79417082a06d408885ab03e6293a088c02b1bd6345c0888eb8836b001c041802b1a3e06d48f741e1994a05b40038083084607bc2d581e083df21c460741e184a6347a0dbcf97228d06d613e85f122ea1db48bc41ab800e1f8c0218fd90492069c44c85ab0846347a0d3c02b068905b60158c7a829b001c3f08c4e829721046e54057800636fa015c7f1000e015c237802a828f081c003411188c202e2030c063017606e47f590e928d60a3202bc0271caa1ce4003401384ea0dd49e240079752018402b8013000e181403d406180c210a402b8013044a0a5c237822f0f6501860888061028d044602b8013028e10a411280070296044471c87cd0f9e318c12c81d5046e208404084770242111430582351ac5052e9ef814780ae004c14b80070c0a56446df8e6d000e087440d81d52222015c0098429044a051c0908569278a358c2d3868d17e5051e91388d68223015c0098007181a38e207dc3cd096e180c2438458800f001c3f840e38c861162003c0071751036e35680fa818308940a340079ce2001c02b801308de00941128297051e08bc503827519d9001e0038e7080f70a5c9cd826b044a199a003c0e301b6001c02b8013052e11bc012807b00de0254088814b082622e40a6914f094a38742648299215203020a6c04b00de0254019923102da0b442ce414b87b201ec025806f012a0854019814b2462453c1608e1c82973f9c19941119cda015c0098297045e0894237802509d601ec2c587c50222052c09c81a71535052e237802500960a5c03d9195082a01bc04a91751042218ca318413117200cc10182cb05ca0b8410981bf1f05044603d804b00de02540a6407b8096089a003c0db01c6001c02b8013052e11bc012806f00f602ec8bd9313215206fa03dc46f004a01bc04a805700260a5c03d811108520a5c7b8957d2b1e32aa03dc46f004a01bc04a805700260a5c03d81118296453c2528e1d0a06142428582ff04ce49e408884131efa0a640fd4111812a453c70e84ab07e20a4c10a81110b8e0e745a082df11d1052e02b8013052e01bc04a814b08263fac237802521521324270819d0b0a19820cec5550a2d05b61fb90ed0065052e04a829308de015c009829722f6044601286430e123f9c10c866b0a020a341c6826705b60e1c37b818506d901ee22f82972afa10a4ac78c50800f044406d80570026117c214807b0bee1074003826c80f7117c11291751032207411b807b001a10747f48c5281b7052c07180570026036c2378025052e39b436185470aee198206dc0e30296015c0098297045e0894920804b08de0094275816d08520dcc40d8821103a02b46318765046e020408f819d054e0a841cc82731682066c0d580db00f6002493283c31aad06ae0db81b9012a0d340378323289230042a484130b7a08542e385eb00660b9c34e80e7061d0676112846f004a10a49208373103a08dc040881b2222092499d8151033a069e0bc8dc6833b13ac04a8323289206d425884d121e2124c69e831a82db038c02b8013029645ec112809504e6029c22f82490c364d949f4414b81c604441b48e6d00ae004c8bd814b10360674627414b89d602541a6846f004a01bc14b933d22ea49cc20a855929b6489410c84c3051a3decaa09047070e0fbc84992430ebe39d207dc45f01f610720a3c039110d038e7238057975200ec02b94d901c5) (q (ReplayFast.packedGroup 6 0x28e23f864d0b1901a67878049012610c403480a28237012c0499599085a491c13c929f0952046c7bd84c883eb11b413e8afd04aa001400081f4841f09f457e8255000a3e849634207a9620ff4ab04105885a491c08283f2840b3adc16b869b2461080e88f8787228d07ee0c091ac83f349d476741f380be204205fc3b5017d00a68d8802883df01cc43441e182c21c320edc38300f9072623293ec82e700ec0b941b785ba4e9a0dac6490049069e3af824082bb105492841038b721be205cc4a103fa047c0cd803722a9009e023843317d5001e0138007189d00d61478321038a067c4fc8fdd1471001e67680b9006a001c5d48e471c5603ae112803b084e221a068cba91c8e1ffc71540358172001c04986290086042c0d38e471c56537c72a40078c52034400380351c562ea472a84211f71001e1178629000e0a3c0758a0681a3034406d810a81a341ec0858f0f224a54040c680d11c56055c73840d19c4e38dc72c815d1abd02e667680b902162a140818ba91c8e109c068410382162a140818ba91caa108406840b98086111c7ec82491c7211b42fb80b882af09ec56390732a4502e60ab80b8835f1b2c0d5c5750f35069ea64929d08624a7c9288408834737c420d8de4830f4d842888c1a82f72db463d841b190d05c60c286f72929001e00384dc81d7001c075416d800e3b2a0b5c0070ae105960038f50829b001c7a14149800e10aa0a3c0071e95050e0038c96822f001c7004115800e3c62085c0071cc104060038e4481db001c73240e1800e39a206cc0071a51028e044929f01c1009e73680271b7d00e65cc84271bc900d60499599009609e421692470d2e4a7c252811b0992542c2d840278072313ca4f81830fc2009c11792111066005c3dd90070126160c31480a301da0364298803502d649ac32986230a72525428f84e1096612e4990866b0d3609044bb85cd08263df414c81f8806b00d412493d323ce476450b91ef110e2eba076c7e1242209243dd8ba3222e3442051c10101b1009e3dd82970202009a046c5ab022900e60038f3f000e37f401c9007003500e600d800719d6001c3f080ed030600e49d8813b1de23a74051933a8073001c3f080ed09ba042c08b8143011a221c01c8d60811b001c3148d7102d600e475080eb0119050e00387e1174d04ee0038ba6821710f48e98007045e137400386290215045e314865c81db0a5c0764115879e17c455487fd0fea233c3b3949309a2525a088d50506ad042e14780eb15b1041eacc82790096491c082d52f06b1040e0259573183504069a28e2b0b06060c9088093235e455c32c82b9040207f4a409009115208ec24840ed800e03b48ab8e2881db001c9088249106600d43f087bb1de23d0c9d893d281b710cc0e440d98f76009a051c249222d01f60038f3e80af001c74e402b800e37f2013c7e1087614c200dc0071925003e21987c2800f03640138007007e041c2118116800f028c083805708de001c14b800300360094015800f012a313c02180291f6a3c3c2c58a21265e01f452c839f065a299c1eb8434801f028c0838057004e117c007801b0346108c08184731042318c06d90f90cf5036e013800f0846028c083846f000e0a5c001813a814711bc0038107052e000c00d80250056028c04a8063189e010c0858a9d07ae10d47d782e511e5028e0838057004e003c00d8007084645d44108c630206010ca84867a80af041c2378007052e015a013c107014619f408081070146009c015846f22ea036c1e340a381da041c14b8105014611bc003800300360094015816d008604040148fb51e1e162c997807d14b20e7c71a40ed820e0a5c082802708de001c001801b004a00ac0b6809300865424080810b07ae09dc07641079c56001c00782068207003c60a4101801e040a076d3b71d61028e01580ec801f0364051800f08f239b2051c0a30202104471541018222003c9a5882118c6001c00d80a3038a313c02195091c56050c71c40d988de192c00d40a38222028c01f800f08c20364a5b815526ed036632a801a81470364003400f9b7e11bc00d80251ce6028c0078111110a058c736400f8222118401f802b08de001c007801b08464d349a59189110a521c2d3881b0926054412480f11aa252ec08092131ac50406003812f0d5e0452051c0a31b7d0366568801a8147001c00d802b08de2b44007401b9ce2001c2378111288e33b400d94850221006e00d8111189e036422e85ab0146001c2379447020a158c40f926319c50366051846f000e511c678851505a638ba051c0d9000e11bca2381010146041caad8d45103e32ea083c423008247d47fe881d262e45cc70480070086111c71c40a38202108c06c800708de511c0a38107029205940514149800e01cc6e0881f04fd041e06c800708de511c0158a9d037a32ec0d48106828f108c02091f51ffa207498b87fd119e0c842d587d107e9040606c81471ace2a740808e76828f16ac211800708de511c020935f19e103660a48147000e010c94687e11ac638e421180d91cd9051e2d58423000e010c9468ecf0fc2051c0a4c115056e05220a3cd670ee639da08ac02b000e11bca4140afa19a3b52051c6d30fb5006e00d80a3015e108c73681050ad238ac9e5847a820b11bc02b80068147006c057816d000e010c237802b0146) (ReplayFast.packedGroup 6 0x5243288f6a8293003c77f93350b4e05160ad887280b70b6420a82d3007a14c402d805d001e3d847558eff249e54143bc87d91ecd01762988f5f1dfa541414d847f1eca124c3c2405b85a6105416c853100b63d7c77e8ea9053e112c793405b85a600f402d8ea51d1a0c740ba829f09a6051474a405b84f6493c12d8b2f0f021de402e805b00be318c7cb814905e20a8c862886710150c7674695051d4d0b6620a853105b10be655c8ab285b3037416c8bf509e22eda06ecbf10cb20b645fa85f101ba2fe216ccbf5001e2fda169c2d305b2530c71542d98c0e042c32b8e7085a70f740168e7285a325dc861428baad605b2002c22505160014889428b84ee089415091130f9e002c14542a980de49048bd886d2aa20a6438b4261801e39c212cc00f069508fe1c48e6e8297052c6e5400f801e025c3028325273609ac11f822f140a092e1118e2a847f003c19286050216028c27b8e552bce38aa0c4cdbf1eaa39ba074c4d301d1052e752907d1d4d003e30280a3001e042c62786512b210086a828020801f042c62780a3009618140c48651001e36fc736814b1c55003e154800e8313028c302865127dd052e051934f05a2052c1f985a704c1052e20a823e828b0f4423380c6825b05542af40a39c8e00b60da802c80833834a9e8f64805b39c4016803f0be60954897402d805a010409680a30216401ca5f8144814704b408580a30312052a111c2251751062614b8041153a06240edc259173106263ff82d317e1052e051812d028b1ffc5b640a3821600b40518c4e825b042c7158041150a313a051c189014503a686f86cd025900b6016831d1dce03a408595e70ca23a32016ce55005a03a46ed81b5064a3aa2016ce5501d2376c074802d0c0e38aa074c02d0082401c627402d821600b40ed80e904960b5c02f84670082088c77e819f05f2451c77c878729f202b43e081e11d6503a6016810b028a3b9c6f892290f021de47e1849f04aa4304074414588ce05140a54223807e3d4a0a2c19f0289076e11181db05af06d470641db844600b40ed80ab25b63f143c380f124520c72125c1b51e4d088e016810b044637947058df100be19446e5937b1f32377a111c0ab25b600b40a281db85ae3b9a0a2c4671f8a05143c3414b8ca2052a074c6511d2900b66df82d900822a7401680e900820c9c0ed8f231d7e067c0ac824a83b706d47af82231da103a60858041150a3aa474a81db21f213540ac80e91c710b6601681b5194500b6020810b189e2a7454282d91be2372c704846700be00b216cc041189e2a74191804102162a7416c8f23269e2f9216cc041153a119c1e8819f1cda135416c4323821601045428e8d1d2a076c1e7846700be0c8a193d0f91ce10bfe3c782fe864b194408543238be6080a18ec1b51df90c6e233805f1e390a1e04b8163157d05ae1bf816a81d3067c233864d0a6a03a4756424b84ea092c18982870d0202ca17fc3cf18250b662f9824f04ea3104612878710f501060da804085af54f479240419c8e010473841df9d5238347b281df1ed909663ff8dca84531b34114404180821ffc12c41df82420694992878b03bd0966085823d8ca238aa020cba90082391a0dec5f301bb09540e5404181ba010408581bd0ca2363c6ed8d72837b042c02080dd0ca206f411e8f271d2a37c412d88250b5610545fe85311e4508f632882590479034e0ad80d284b3056c79e41bd81ba3954020810b0ca206f411ecddb1d5106f60b38f3c8083037408586510082369c6b98d8f08321722020c10b01ba19440de80411ebe3aa479384190eb9010608580dd047a19440de804104b20b643268f0f02a20b5c79586cd09aa08a216cc0431d2a372c20c95cd05b101060208fb504923c3c0a88259093212d4326819905fe29cc3668c111e550bfe75686cd216a20d4467902684b33a94a4885c8847b19446308ca317c617220dec651047a06f461387e11a9d06f605581c5037a309c11ec041047a0bfc3f08e0d1b9630446f8423d8156071417f81bd9e1e3ed40c68259037a4b6c0e2864d259208f217fcca3190e318416bc041182108f61d189fa81bb2ea47238e7105fe042c328823d268a03746b98da30e8a1b343268daa81bb16ac7158e6d0932037211ecd630b560bfc085865102820c6c11e82d71b9508f62d58167118a4a74218847f13da141c11e431b9cda3bcc6b142ff82162ea462782f583e2491216bcf8d2b910b4e9a782d18c9a2fe205cc3b902fa02e2120d3211fc648c20fbc299091613247be82df05c607da11fc225047d07c60218f0f048207c48d142cba82e12cc22c423f849e08fa160c19b03c10086023843305560a54a8683a91d8e008430442b580064d1414f42ab886614c2153d3211fc6471a14fc047297e0414a6442938be609543669068847f09d411f429182fa464a141cc012a4d0a061268df484db00dc418822504424752130c2250ad908fe15087cd0f961f3c3e08f97046e3e6c8ea40a3847e10c405142598aea024c2e784df1e1e49140c6864d0ade08cc2a78c3b090a3efa0c4cf0f03124912123c3c9029d09062188cc681f754bc07d423f8126468c94e94c90a7608f631b922a847710ec9284235aa6e0a6a119c57509be3af4960422790aa3f2445142238626130210eca850b510856052852b1fb108462d886372539))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6ab3878701e2042c013824d258e358c72391251cd9015601b8053004e1dc43c3951280832ea402a80411c8d015602a810b1cde00dc029846d0c52009c0588415085a0cbc72a904f19aa0c6c40481a50eee1e3c17b40b1807a243401b8053047e39b2020ce6f00820154736846d0bee0bfc6a6404187ba015423680ab0082104475380b10222382c96d812c8163010402a84111d4e195c076404180aa10440d4803d00aa18a406987870cf202c471c80b90cf2092431480d30f0e010437b84271aa101060fa804081731fdc124846d019e160c0848741084e02e2084c58329a2124c10385a706a5033e1ee80570c0e053437b8fcd1aa102c698780559ce606d4130403d9ac6009e01e8ba9004e391c029815d084e37ea013c0271cde11340844027821602c4216925102ba042409080cf007a009c09c8055020b1ec411789ce80ab02c402a80cf021610b40ae8167004e025c32c8279054e041426184c5002e316c32b8e750292471ca978f7f0313064454f4149a02616647f2900305c21c740c894e4821300f45d44055804e042c01e80b1014610b40848dbf00aa39b2084c00f0c9a494412c81b503be2fd201ec0b1021600f405181b509ed00f601e810b016210c4928826d02ba065448087791f2e1e0443188cf079e042c058929d007a13ac0b385bd004e547466e849d092a39cc2368e6f1ce206245f081090be2524c005825d0c5e052438386d484db39cc085865702ba24043bc8f971cde559c71541958162042c1ab8e46807b39cc236810b01624a742de81951cda3bcca8e8657007a3ecc7154195819e042c058826d032a3be2136c35109ed065602a815c82eb07d470640b1816205760138dbe8163042c01380cf02ea0574058819500a2017c1a18f2517b6069499a80470762022c6fc8ff313fa28042ed8a02832b4c04737815d84da042c0ae8194853f42047934195a46a042c0ba826d032a540414f810b0cae0a560fa8bf484db042c0ba8195019e09b40588657052a2fc2058c29f08da014c16a900b01610b5613e829e84db0a7c136810b053e06540fa86571e4d09b601e826c85a717c412e860e853f065408581cb8ca239ca0bac1cb02ea3b9a136d16722b506567158e5502ce36720bac175032a3a540e5c03d1ea506560ca89010ef220041ee802d0216072c02f930126aa106452b8f668397065448087791f2e0f74016810b1e5209b40e58f2484db195c0ae94ae832b0654a5794912a3a3bca0cac19512021de47cb90b302ea042c32b8e94839709f4886419582ea0f74016810b0cae3aaa0bac27512021de47cb8aaf07ba00b4a618f28829316fc1e940c183ea053205ac0e1001e0dda013c027021502be0578ece804f009c0fa802700bb003c7394027818239b402e8027231a1de47cb80b51eca06d41c040b5804e46343bc8f97029211ac05a94031d5102d623581b51a9a02d20a4c027231a1de47cb86510cae35347b541119eca03763038efa81a72dac3e3846d1ecd017602e92b4818300f40ad8099004e113402e87790efa3e5c4008ffd0182034c00792b50329034e013805d089a1de47cb88010efa3ff406092b51eca06d40ca40c180a6413c7db80c1256a3a9c32b8f6481832aa495a8efb2a563c9202ec0dd00ba1054013811104da030406980a31e21034e0138111082a00f411291d50ee203c48c6876f04da01742168f5f1e4e46ac0698f64828b17c48f5411181ba0174013814502923aa4007803d1d4a3aac0ba811082930374723865102b6017420a842d0cb205247b08f6b037a3dba0a4c149004d05160ad805d028a072c754800f1d55072e06e86511dfe194420a8027007a10b479480990ef246ac0cac44d1ecd051602e8415004e051421681498f5207d4793414581ba01740fa8efc822302643bc8801209e3a342168e9481bb017420a94ae80bb017406e80a31ce5037602e8415085a195c0138e5508ce1ec43bd876f1f2e06d405ad4031d55017602e842d004e35343c48805209e395202ec415004e195cace80c11d19009e169810b1752009c2198e46804f042c5d480270ca64ad402e864905a6195c96780911d1a3bec780827b0e0e02d406e8a6f1522178454340dd90924bcc82f8a3914821cd451f40b58ca64b3c32b92b50c92187c05a8a41148628fc39a8849147102d632480ab051d024632992cf0cae4ad43248739266a0a6c94c861f2622024418e8e951d5a1c1c2e18a77151a2a2439a884914b5024699a929904f639d41978a3d15122a2c97987271519017608580270c9239ca013c0270215016e8b4875e804f0174007802700b60b4c5fb8eff0866541414d811102923d9c24993111e5214c47558f6104b605d42698a65247a149c43e405d85a62fd477e843300b9009e1698629004e2fd477e8433022202d47938ea90a622b1c3d58f5e804f016c1698027179e13c45db8091173a0d0a048c53101b9009e2f88629007a009c0a28531032a4cd408885a72b720c747528e95263e05d4048419589e23a320a2c43108663b9c0ab8e8c804f17c432c80271e0209540e58ef9268a2e74773405b85a60b6402d8149016a009c27a81450169009e2f880cf052a0a6c99a86970b4e160c01383af05b6033c16a829f030a07f40ad838f032a234a14fd50f1c7102d60a48efd0c52044479395051eca09f40ad80b48293) (ReplayFast.packedGroup 6 0xc63108629052e448c0319313051a086494e82dd0902194c72b85c314322a0c2f186a91511003e0008d3080132fc41248fb5038d001e004845880073c8c9848ef88003000c0078000800739c40da8001800600040558e6d000e39ca010c5f10c310026279802d0a9d000e001800f1ce206d4001ce7300060714010810b09d600d454280091e1e223c0c940098006002402084eb0042000c0e2803502162a142d48da700621e445fa4041806a00f632b810a806b000c0ac846d0042002401e80351d522edc02986f31b5e1e1c6b980ad21f251f471c4035800601041cf827b0c5202ac01a40418042000c26a819f218a1e1c056908700821a2c71c404180060024738403d8006067c71590c50f0e1f040108fb5049213540ac80ad224100e633884e7005a049c2a7402d89ce1afc22c40278ce6180c1bc40139b4e3dac14f8bf48007042c01084eb005a1814009846700be009c03280031bca08740ab8dca804f017c2338021021600e4020803d082a108495a8055179e3bec78781510302009c75940558042119c01c8041007a105402580a707e609242d3901f2032213a020c021001e019cac9820a807b00f4010805f1786200c0ea80410da638e40fd959301a101062f894930c1a092405384f4807b008402f84671e1e060401e84d5102100f6007820a80730084803805f08ce0fe400786050832000c08880391e1e060430040398c0a00848038111093213ac1ee84b50b5610ec0a08b4c800710640019354802700b40078021002600e4803803d1e52363c77385f10b5622c461586d30492010475f403d8042042c0f8803d01a101060c080a8807b042c01090070c0a13ac0fd8e390cb21bfc02a84eb096a18140a084f50da62d647238605001a12640884039802600b43028021021601946f88de508da17c401e8d4f248a00e4289403d805a003c010810b150a01a40ed4013805a003c3028021021613ac01e80651be211b4acc81070b4e004c020403d8042012c007810b09d6401cae681071e523afc23681cc805b00b40848e70805b00b4738803d0b8614a420c8e46807b170c1fc8dbf021600846c1804b0c5213ac05590072b9a172c053828f049238ac13d91170ca61884311933516622f043688bf8805b18a4010810b09d600b401e805d200e041c72a405d9be2046c083403d8c520084085803d1c8e03ac02e8df1173201a417a405d81d600840858055975207c472a4041a00e2a146e5403d8216195c715402d8c52008408584eb1e4e38340f8900717ea041c25a80311dfa03ac75481fb0cb20504a8e86ff1eda2c545ac40278b86134c2f886d3281203f4417880310ba13f49f58406801b00347ff8aa88043000462740118be22182006c5ab29250026004800d08da0044004c4d50be211b410195a900121eb4a59401180223dca001c4ed10050006085802d0cae000c01b8001004235343c380f124ae0174752400380062ea2000c02d000601040108027007a2e2ca7c827d0bee2f040b082510626519c12287791f861e3432b802108da000c5db809f00024a0a01ec055007a1e1c3e080f1000601040168021012253e4974879d29e6054432f84ad1d660f7c74640918042009c6b9805d849a445a02ac657005900f66a68020805b000c0168bf5007a568477e403d805a000c5fa8053007a01040a680271b4e0084486933f2a5210547068f2725aa1bca01ec0210182008402e803d0122000c02081c5004211b404e803724ae03c402a841525690276010800300822fd43038bcf09aa4ad420a81f30685024600180a301622fd45db809104b6058c04e40b18146008401b802d1d524aec60c40a38042000c5f88f5f2ba23a92048c021000618c45db403d8006008414a8021007a01760fa8f5e807b00840ba8021229a4572016c1f5004302d47398651000639cc0078021036a2fd2010ce73001e042492a8ea880330a4c7b04003800600640e580b48033042c314803d008a09f400c93350b4e541c0108e5525da0aec73840198032391a010c65700050066001810b0cae4bb43ce400380060f74016801901c2530c02b40199c56008400c8003007e0f74016824d24de376c13a87810ef23ca47e18f97297e383c24f8243088a067c0594021a986000a00cc00307ba00b40138da9298635ca001c0210006019c05a80192a0a3d9c00781b51ec90066013802100060064084805d00c9019e0518efe80cb38340078e0e80bb0174013824d1ed602e40b792c70c9a1dfc7b6819f0e1e077200ccea700ae3a346b98dcb1d56006400795431d51000e01080270006104475380571d1a35cc6e5912500323a94aa1820f1d51000e010802700060c7403280911fbe56e410f85a7266a3614a5f812f00ce023a048cefd2a0a3d92033c4331dfa055c7734065804e033c77d8d85256a52fc20a8fb91dcd00860138521021600847468d7308664cd414d91250b4e124c752814b09a60ad47638e952622019403380b11d56034c0488ea881a702c475580271ae65024427886b05a63ab471c858707821c4a058c00f0c923aa2010c10b0162034c208802101d904466d4800f1b4d00860108109836a39ca076ce0f001e0b5a069c0a31129033e21980908163042c05880d3001e06d406740d3804e3bfc6d4829b224a124c83e8f60819f009c77e82350173369c77e91251ebd)) (q (ReplayFast.packedGroup 6 0x15c00d8edd017204ec012915300de035c0a387950229035e76e813b006e454c037805124ae1df411b822523a6427a033c067018f19342724079806e42c43c0877d18c608dc151831100f102e642b8579012a173c26f915300d601bc0d984cb20ea19b4142888d0a2d019e88e802500cd02d67e88e1081673b1411082be815b01bc43692252626046406b40ab812a0672051c3b502fa04a405185870401028e1da817d02520b2410080f900823fd47f5920d25e1027631d917b0475024612785f3044e31ba03ec2e500d61002034c1b924b1003ea7f8049150a2a9a005c00f00162efa014c71d037200a2033c1d90201019603481650c0e076202fcdb31b5a017618980b880b713840c28583075a1b8c02f820080ab06142c1865b168e0e9c88783bd09c6015402d81fc800300041354055830a2aac1008fef1fda481201ac15b018d0006000858308fe2d5404a80830cb2194415682b90a723fac885917b0046005c0d88035232e015471c81850892017c1b1920900ba39fc0328bf51eda201c7b540659b2a3ce479d815b0e0e0be202fc1850b0652540d0944a80bb092436583632052482442c87832236358a02ac38518b100d6156917b1fe100c65b38ed118e631ac4238c6880030924056803104de00d42f9860700aa027403985f30b0606141dc81fd29021124328952b00ca213c42c88010f06446c000900d09a2017ca04805c80cb182c2d38b95027a18340d788a880ab181c1dc865101660174032884f00ce182c2d3933500a9019e04880b5203d01962c180a310b21e0c88d806500fa408c0554065855601948be933f00cd02cea95934500f9028e06d8091016645f4a8080a281b70614a0484d11a025252069c0730271024e16e84008013042c24b9231014e012c05280030642024c00486170ca638742858487079a03ac0c9400980060c8404982cb092e48c402580a501e6401c0538d8300060c843118653048d000e001804b265e000c0b680db0012194c76a4009801206d476940d1872a0baa004c0b102da000c6c18557045e1c940048ecf09ca0f2439280b10482024c1a680a70c2e188c3108e1d0f9211f44258e3d0a96442a004c0b10006360c314816d0aae08bc3929571014e024c29087070a72188410d923115f62bfc99085d51605000e05886050126000c334866f0bfa03441a680d31d9e16e422c86c101ea189c131828b036a3b54004822f0aae38fc3838afb01fa0b444bb86a322f6174c58185d515fd03f65728b050d422c0a07ad3710005034e2fe82650dc24dc431340d1800619bc3348671012616ea001c10b0cae02c40018a9d01a2010c03181b50fc2018404240d1800602c493586531daa034c06890bd218e48442c18183002e06d411791690c463fac20085570a3e0b4416e86a5109503460da80b1000649ac2ab822f0ca60f240698ecf1daa024c06880f508b2021400b80a50a1a141c3da85651b7102160428fea81eb155c1178ed5079203d423e94411b720e8c71a912915bd03d622986150ed6212a069c0b124d62a7404985cf0d864ac42ba84df0ca618541178517000e3b541e485570e0641dc2a6884a8007000c71c40d1a2d21c8c014c3952215000e058810b005217e4a55932f002e3fac001873d0cae42a2001c0290162042c997801701763fac98993f7295617ec2fc80030e12104c2a1854d0cae46d487486130ca60b7482186a901a20e1475640d184465652001c0290162042c997801701763fac64e931327ee43e4a5582650bf617e422980931f02000c32b840121d2184c16e94a90ca618542fa958106d647cc56080d301a2191c07a83a501fa212a07acdb5278e3022069ceaf01a6373a001c10b01624cbc00b8feb0052327432b80b1265e005c7f585fb0bf23e0405d931327ee43e4a55826508a6024c20090e905ba52a430986530c2a17d4ac0836b23e6000c56080d101a60c0407a40fd88fa2b7a07acbb3044a5652069cead0ad62bac23e82ee8007000caae8dc1278e0cdc6d640298216024c014837901a638e2076c06f02d10366200806b037e2b8a069c0b129564cbc00b873d05ca195c0da84008053024c22c81b50052034c7664029836a0364004c0b12362018c89180090052021206cc09308b206d40698657045e155c06c86531daa03ac1e48db9074615ac57040eb8162139427440d9812611640da80d30cae03642be84e881b3024c05884590ca63b5429e8557045e163429f80bb22163b0c00b828d014a3f6416d82af0d520cda069c0b127ee4cbc00b84e9017614fc2a4847f0cae034c21d40d1833637040688d491bc237ac5c983c30b42413a069c169016103469cf8d44819f4c8497b8fbe818320dc6954005849a001205cc5f3167a135498a4001800248da05ac00123dd02ce0008b828163000467640ad80023052055c001197d028e0008d3e813b000468840918002345a03ec00116f101a600080d880cf00045bf406580022dca02fc00119e901760008ce880ab00045be40539afa3ef40f040418046005c07a4035800234d2018c00119f9000e0018ea5000209fa007c24d10ca0722004d0d300c63c3c02181e30902021a001cbf1001e00240008cef00fa018c14b862922464c4c146821904564a74001400f97e2002473c810b001e018c14b862922464c4c1468219253a00c451885c31cad) (q (ReplayFast.packedGroup 6 0x19442f982730cb2006c0418ba9017e0f3c55487fd0fea218c0ae8c8b2a4632c2018c0b10216028432c86510036020c5d48feb22f6005c02e8031056e3f64088405d8162028409981b7077e3502018c0b102163fac035910b22f6028400d81330ca219640418ba9057a09240188a852b7a07ec08b8173033208240a8847f082a0174a3d80b10c0a020c5d483ff1c9629fc2ae813680bb02c40418ba9150a05cc3028ed500be02d402e8f08816b4f4c06f8e7a806302c40af810b22f6028432c86050ca2020c5d4816d040205440a78449006202d405880831752042c05086590ca2006c05f83cf0d9e059c0b285f1281e0574427414f8162020c5d4810b014219648bd8651003602fc0a781690d9a059c2d5905c82db02c40418ba90216028432c8651003602fc2c1814f02d21b340b3947f02c905a608580a10cb2194400d80e882bf02c4085910b22f63fac050801b0266194432c8721036e020c5d481eb03c607a408b8d41061a4eb40bd853114de053c20f94ed0e52059a099c1330161024605886510036020c9d6843b1fd60aa40af809101d5033604a86710cde03340cb416798fe003465840a18142313a0b2c0b1079e020c5d48c8f09b22aa4231850e82bb45f47fc8c8e829f02c408586510cb2020c5d48cb7195a555c648412b8162042c328865901062ea47b48cb1195213543668875001a322c70a8c7e8223314c62b806118b1028605880950c0a042c0db8083150a1964328811701b6044423f80ad0436053c009821d02ba064c0958159002e02841188feb26262bac159810902c9053e058865108fe02b410d80db036e020c2ba818702b20504118954b15d5044604a80db022e194432c8a850c0a059c12f82b91c720b2c0c9811102d2053a0b3c0b1012a036c08b86510cb22a147ec80171fd64c4c159810902ce38e40c9811100e205a616783411f7e0562088c095016216e428686fb022203aa0b3c0b11fb2005c9898feb014e2a140db8083235e004c0af815926d905968f98fb106d5057e05887090b3e5544075415d950a08520acc2df1f3d055e04a87230d7e0a920a6c0b1056645ea060c0370181052e0588083254e2ea2074c0b101062ea40748137293a32ac4238c88817f31fc05f8c82826f3ba478181451e0d02d605a8c82824702c40418ba91d6a527463640e98162020c5d48f09293a32b206dc0b10176442c00b82ad1fb102fe63b814519010276058808317523da4269809d293a02d66488847196d027677788751e29024e0498f6b100e3c9a049c09307a2118c0a28f6101d23292049cf23190e06f46c74091816201bc5e4841280c305146434043806e3f2a009c0130c9a024c736801b0086027460d80a70b522ea409c80610325010e00d8dbf002619340498e6d008602d411e80911ce902d66d3951d0245010e009864d012639b477e8f01012208f2009c0430cb2006c10e80931cda004c6a78e0d1c22379426a815f0451004e058801b00860874049808302722ea432c81b71cda004ca7d80bf1cea15ac0bc89d6802705045d4843b002613d453489d92252217a021c0b1012639b400d814b0326010c5d48137027202d47ec80172626100416e80da816b006c0218139175201861b3835b016a39d40a680611b7d05364ed89d3074a1b3470640b5827221a475695bf1d51018605a8315005d010e058801b0086018209bc02b0af601cc117801b026e029c09c835b029a089450a89cf03ae28320a6c073027221a4082413780e605043d880b10af611fc11790f3003628540a681372585053605881b918e227d40e78a0c826f0a3416e8219026e273c0eb8a0d0eb656520a5c0b1014a005c7f5931321d23c3c5d48c1b012639b400d814b1bca00946e5414b9c56056411289dc81b7006c73a83cb1b7e38ac1d2817913a5024e04a80b10036194c00180db0642064c32b83c9059602940a780170125045e08b80b0828702c415882b7251e3faa08bc0a52b7602a2049c1b501260b3a06dc01b00060c840c986230151030e084836a813b02c4219804709ad016e87984ca8057006c6df401d8296007405880950056016c2d883dd013900ae00d802a80b702c404a82110fa900967118e0c803b0074012805b1c1502f6058825101b5016e058805b1fd609cc2988415036a1944715806597be39fa02dc0b10a620f749d64025822e0094032401d816206d400e81d9022e030c0a1401d8ca202c40da801d187a32bc63285310be6093c20a87f927ad007605880bd07ba370c863883305122dec0a081ad002e00747f5863f0c76169402d80ea82973d7400d8e08812b0254058414988622ea209ec4150279051e04b807300f504f62ac847e827709346d0412da0621462095c1410c2616dc22c41278d121a9a08dc6730cd612e208cd3130b2e3faa08ad4d7051202f405141118cd25302084c12b063d041e8948f4c81fb19642ba8651004d002e2fb82770b86002a07ac24d0c6903ae04a845881b700fc04f8d7d0f021de41398fc31f260b0488540d7a6420bea05fc09500de385443685430a7e104c41694bc8037006c058402789be001c01c8027099608cc171871c80cf061405f401b821613940d9857f248243cc9b9801b0e2a0e5487f401b83663b0c9b9801b051a1964085401ba23a019c00d80c78012564205cc30316a601c200dc0c7223a) (ReplayFast.packedGroup 6 0x11f454f403d800215d400d9335175248c45f981910f3e00f201ac00100364cd45d4803524622fcc117813900860254000801b0cbe3efc2e7818f06ce0d949cd8d630f622a5c56580d5159900d604a864d16d202c404a8001006a0fac00d933526420174258805f0012029405394ff020603cc96485450596069a02fc09500024cd401a842d00ba12c49908ba900ce06d408180792736017c13580010c72020a03cc1b5006a10b499a8ba900f2220c02f4079800209ac04a933500ba12c408180672642124c5d4939b00f20894041cacf15ae1ccc56a4079800200dc752801b00d215ac35a40698002372a033c001266a08ba030c0b1205e3faa02fc0011e563ab46fa8ca680bb006c0098043957a06440008ba9007b08bc3d889dc806b000404a801b266a1f241f983ef0c9a08bc026932116d22af40c44031800209aa00cc0b1008e0cf200ac39f00e6089400085c0802302c412d883d0336434c05d910b175201441398078800300f4000400d8162025491294db22f621b414c80e28003042c0588e710032000400881b7026600343038d41026236140588e710032000401a84d9001a056c00a917b10da09cc0cd85f300b900560588e7100320004328800d0c0e00d40ad8083175200dc91180150ef200c477640159ce20064000800d0c0e00d402184690be200547734043816217c4006815b09b245ec034886c80230004738800d0032181c00d80111df500d600d80dd001900c61e8846327c500460588011003239c400686070002020c5d48037012e00d42c18531089210ec163917b15f209cc018403580221964738800d0032181c0008c1f1df23c0405884d3001a020c5d4855d0d9a09540214011816200640db81331ce2006c328800d0c0e00046a08083175200dc04b805f00c2028c9b4887f013e19643bf80111f9200d407481250139017e05880191bae018405880190266375c8bd82731ce200343038001012e4dbc0db8083175200dc051887f0063027c0188778806b003404b80af024500c6a338e38802302c40418ba9001a00dc00881f91e05000605880190266006c01881b7025235041df86592a5a000432880350046032c7f5805f17e6039c158830e80bf02c48098e5309d203aa01ac0950162006400d8001036e00c409981290b4604246a083bf05be1964a96804d0ca214e4738800d012e0a4401986ff04aa09bc58b811d1daa02e403889df057a03cc05b807f08fa07fa018c0b10002006432c806b003639c40418ba9006200d4033805f028a3d8a033c0b11ce2006400d806b000200d400680970cb219440418ba901263caa02fc0b109a6020c43a8ba8806b02c40418ba91e4a555c7ae40318162000400c865900d6194400d800d012e020c5d48f6701263dba000c0b1003201ac3288133003606dc73880831752003401b858300023ca47b383d109b23504231805f006a36a2000c095016239c42f880190b0619640358133052e06dc0068097021200c400080b1003600340418ba9006e097403390590d961b3c89c8f690d563662033c161001900066a08e390002019a018c0b10032160c00d8e7101062ea443a84d1201a02c40418ba9209e200c078887509b202c40418ba9001a00dc6d2815b2445006605880951ce2020c5d4803100d600640468df110ea135426c8e0901fa382a046c0190ca2383a00cc0310ca201ac0468f29016202540068e7101062ea4328806b006e055404c87790be645f47b3865901fa00647b7408d806201ac72a80b101062ea4006803702aa02643bc8801209d00c632c803080d309cc0cd805c80630034738803100d20a1c77c8f01016200340418ba9006e488c3bf8fc911463792034c0b1001a020ca4e8ba8806302c4738800d010600c47a6841508fe02b40834031816200340418ba9006e3794780815501321de440980691df600c43288efe80d302c404a808309be01a49288575019e17d421d814d070901ae70a80b0800f02542ba84df000d01862c1805f82fe467a02ec0b101062ea4006803704aa488c3c087791f863e4c85c401581620314006815b09b2020c5d4805907a200dc8be88170ef21eb400a8d2d223500c623487070aca14da008c00d1e1a052c79a400d8216195c73880b10216020c5d480a1003619440068e15002219640188ca100c23292018c10b014200346538011950a07ec32c8c1b014e090410282ad016204cc0db910b03ca078c0a1830f1a810036058810b0142181400695bd022e036c0f381ad012211fa006c0b10216028432c86510036020c5d485f3001a320c65b8cb3079e50e4554400d816200c4139810b014219440418ba900be017400686cd0d9e01ac008885d0fee2aa4634818518f901ae639818519550036058805d02a2017c0508031021619442f9827301062ea4046806b001a06140be8c81195630b421386bc80bb02c402f8031021619442f9827301062ea402e808d001a4934640400d8162020c5d4800d26dd02363fc860d1902213c40a801080d7094c634800d18e5017605880a10216017443681ad1bae01bc01882ad056619440db808317521b2c36686cf00d631b46348c7308d20232035c0b101064ea41b782c9193a013c066405f81620254050805d1bae042c0998031055a194400d80831752059c09586cf0b063b3c084806680bb02c4018810b0142)))) (q (q (ReplayFast.packedGroup 6 0x4a2058c15500b309340dd80590aa63afa00fc077005e54a405680cd0b36007c25685b320063efc26340ad89be0b1200fc4ad2a5200bc00f8fbf02bd01de73680191752008401b915b0efe1c3c0b780ad00ee02c40bc848d0183194c73a40b1805e16b401080191752549c141849302ca030473740ad804200645d480371caa210c3b880f122b639b203bce7100322ea401785a7279e20c2033c07700322ea412d879500ce363a03bc019175220c43be823704b6008401b812100ee01640338e54810b02b405840018002021405840ed800203b40584095812a0422014c029016105a60008401016101560008054822b0454058416780022dea0b2c095069902ae05580b0804f02540134039812a00e2016c0950059057e3ef80b080a7014c058415d80020b420a7c00103ed053604a82ca829702542d84145812a000435b414380023b8a09bc0950a7104ce000943f016104c604a84a68257535c05841298e7a02c2092c0010745048e00090e8803f025400f411d812a17d208cc0012765045e63880b08223025410b410f8bba02c2083c0950aa9041626680b08207025491540fd8002546207dc10f016103ce98980b081d743cc05840e9816200040ec40e7800246d405840e3a75a02c206fc0950b7503768bd80b081b7000496440d9812a16e206ac86d01610346000865a80af000402b40cf80023a32066c09508b1032e000828c818f00041e240c580020f22061c001079502fe00082668177000413440b9800209c205bc0010459018e03180b0816b00047184033812a00ca057d10b0161028e05d80b0813b3fac058409b835a02c2037c06f0161024e0008e2e8107274c5298075141900866df8083004101ee00087b0806b14940b54021816200046df801b00322ea401a802f0b4e0084298807b01262f346438ca1194631843dc8c9e8127000403d8dbf004211fc2c3865a80f702c40178019175200d42d38e15036a024c643916d194900860178019175200d4049842d082a169c01081b5190e01ec652402180322ea401a80211945024e00086388043000400c8ba9006a136c010407ba2e2413a010c42d00322ea401a8c870032017c0588dbf00322ea401a801b194210b43ef8a1308fa28542928021143e3294326809880b702c402d87de808702c423f802f0d2e542c0758503090e0024809804309d100662198018806b00d41408001006a00dc03d8eab0f62335203dc001005e169c0da82c31d51019e058842d244a00dc01785a701361e047f088cf04e6182c5a085ef053203aa01ac0b11c2a3952017c0b100024cd411780351c2a01ec017847d0f920fcc1f7804d00ce4c8457540679752161c329806680f7086c058402f806a00bc99a847f085a194c03d806d01620004329821b175208bc1128a15143e565497293211fde3fdc35486a125ee282450889cf141a0ba433b8a1d01aa070419c83aa80f702540588539007200a2036c0011c5500be058800108fe4cd411780350cb610b410d8ba9005e005c0259313273609ac0368aab0e9a01ec97280b480f70c5c03d406d80021ec41d98ad50baa2b4a017c001006a4cd4117865b07ee00bc13480a7161601b416d8317007a01ee0008b0b04d22ea49728aab0e9a01ec58c406da01e00f2017c0950162000401a83f7266a08bc01780bb1fd6100410982dd0066403c07280a5014500be0588001006a11fc216865b266a2ea4036809305b60edc057809d016e4e6c13580b50d3647b405c8055005e274205cc09501f502de058800127de564400980d8816b025406140af8162000404a806d006a4cd404982db0cb60edca7f82c904d602bc3a680c2815f0004135939b045e00f2049c00100fa08bc32d900f05ce024c04e94ff01474e6c135803c812702c46388092813b000404a8b470d2603ea049d3c90ebe0e5c885408d8162025408c407d8162000403e405d816201b41068fea806b000499a822f006900f65178a050bc628ca01ac1b5011a4e6c058803500ba00f470a864d011a4cd404a80b100021f7c14482eb1752024c3d88a151436287c509872d0a4a3da2049c0b1012a00040da828917524b947fb92f7021201ec1358b188123000416e82e107950176058808d007a00d499a864d1c2a01740488095013206d45f984b1020654b45d48093013a0286ac594a31b7d027600082251d59024e00080931d5a329c7b687951e55024e05880010472024c19b4099812a02c419a80d12215024e63892b6812302c499a8ba9011a06d470a8067805e04e40008105175101760588001007a38540da808d266a2ea45ca8139012209ac9cd8092805f00bc02e800103de1e54033409393a200bc00081ef00ce28b44ef879503a630e2048c095016200045ca84eb006a00f470a87df036a1934046818f064202441fb8017262602ec7f5826b27360bac08481590c761aa4075850d0d6102462a880b0811b02c49188c1b0aa200040588c1b007a19340538083259205449188493006a566499085450012066411c8f691eda3cac7b18e1107a2118c84840838002031a03cc0010495019e12b8df080bf0004117405d8e8e30e201ec0b1006a11f41f983ef002e01347f5863b01d6140c1e68440806b00d42ba803d0012010e0078012807b00d401e804d08fa0fca01ec0010af600f4990857500364cd455e8191045e) (q (ReplayFast.packedGroup 6 0x5402b85310042105401b804b1dd6002c786404b800e018c08580f3014e06d4091807100ae5144329801b02ae028c01080150012012c163804f1d65012e0038063021603cc05381b5024601c4329806100ae51442c180150012313c0b8818529a2138402584b902b61a5c550404f802a00dc7808ee700ce1c1c1d085c316960794561404b800e042c0108080805b022c022817f00d6050c1004007800e015c085400780c6042c32981b5000d00260da810b0ca60024031804b00ae001e0518001009e001a004d26b029a000c004806d00be0894043802d21c602541898adc805b49ac54e8003036a01bc06e80d501da04cc079800101620a640168165059e041c30b80c6810f042c9358653001206d490881830a62188ca4a808701da438a02dd2d102b25084047404faaa602b402d8485015500ce03780d501ba06d414c810701ce146c28b821301ca013c019400d88fa0032030c061014d025621380d68113194c0854081802a3572030c0b10d5101663a692f6806b045c061401d822e0162007c0350042003c0538027007e0714275801d00aa006c298814902be018c07980770b0600540a080312a3a2c7c58e852516510156a168832806b008401f8531001e0344392805500c60524030801b02be03cc05380770b06071400a804d004e025409180b9028254740e18b29161e00d458e4021801e018c07980a7036a048c0104071808a022c0354021807e14c40078063029201842c181b502d2029c10980890ca602c435480f3012a006c03b8021010208e45848ed500e20b3c75d817f016d008601f8531001e018c0a480610b0606d40b480a70426022432980b10d52012c079801b00ee188405f8cd3030a5344098849300422a8462c815b1ad9008620a801b0042027c629815b1acd027e627925b02b61ff46b58d5f10c64d8a044c6f10c2a187c37681068103018c0798095014e06d40588653014607940f4815d292a01ac1b89379008a40b2007c03f001e00be2988015005e438a03cc04d0102313a007c06d007e14c420a800f189e009c85887810efa318c11b807b0175012e03180a301e6029ca1680df014900fe01f804b002a12d400d8e6d1cde358ca90855d00f2018c071842700f6017c57340798146066c8d0404b80f20304738403f807e194c73a865300360264025807b00be287c0da8e6f0e0e39ca025c063014e011404580f300d606d4091403fa00e313c01f8079003600547b280b51ebe058c02580f51da202247b540798c0a0324036825b00f2066c05180630b56109c76b40799cda01b412d803f00f22cac04f87791f2632e46b140799cda058c036825b007e027c3be8ffd1552005403c841509ea0bca064c00f189d01e6022808b00f102de022808b00d603e402e82fd016d02ee150909f04e6014404e40778c82055a026c00f021500960918076801f003c012942d014a063405d4025801e2a740268e71002a01b40a080d3019200946f240c980be01b411289cf142e16ac42f400f809a0054007814100260324036822500be03bc078885f2a3a285a078c4b502820eeca0c8af081df034c4e740d788423b9a05dc02701763f64a1680d700d90326031942d014603cc06481be809b0134070c0151c8d013673885f3004e01343fc8056809b013400d8e6e809b39c42f9804d1caa118c736931f105e401c2f98d630a2604f4a1a40df8246078c035404d802a059c4198531009a438ca1640d7844a017c502402780da093c7384023829615d400a8039004e180c377802302363efa026c04d00a9033e1268c4e81970c3409f40c985be044c086814500d501960328efa809b013406e40c7818e0c6403840bd824e403c7df40b389be15d40a583fd015502c616e82db0195029e031809c80e7018c02280a3013a01dc1c9807880af0524006402f8036160c0da802f00ad013e039804e80bf01cc02f407980f22ea203bc077175101ae0358ba8811f023c5d44097826a2ea2045c12f1751011e0238ba8808b01145d4406380c62ea2044c1150215009e2ba8026810f006c0a74081828e01b203fc0b300d901f6558806c805300a409b4005800a01b2007c00f0215008e011810a80f3018c044407780c6022a035c063010d019e07080151dfd016618180c2805b01bc016404d8c760132017c02f01a9015e0da80ab01da01f480a404d81ba0354037863f005b104c14c8102805300b4014404b82c202f201bc037019d010e00a810a806f005402b402f853203b2011c18b0dde06aa010c18501ae512a00fc10f02d100660748100802b01b400c8015189d006600c8ba9044a017c01081c5005e0f7400480a7183601ac2d9801f07d2016c5088a1300460c84a7f8361027228244e782ed01de128a011c0a7001202ea00fc04b008601fa00ac015003201e200ac06d00ee00bc00f8067002a1a5c2528e710b5a037a00ac021003e01dc04b8023002a1bdc7df8d63027639ba00ac01900be00840e28139175200dc062804d002a56d201bc581006d01360e28125018a2a6201bc6eb1ba9008e00f80671ce1007e03b802100322ea44869529095a105400f865f059a054402c401f803e01dc486841500322ea401b802f0046047c040877101e2493c73884ad0b5a16bc1f880ff01bd008e03b804d095a006448684152a5200840e28ba90162062c07b80230192) (ReplayFast.packedGroup 5 0xbc07e83bb074a0e144f28a591212074c4e9402f8002042c00a84b514ea29543988a70804700043928023005b1634014c02914c2297c3948a58805300a45498737150100a6395873114fd008e000800b0f3e27cc4f2872b13e1006e0028725018a00d41ae83070032006c00087250b1a028200fc2650099006e00087250216001400c8035060e03141ae80db29ca006c009879e80370004392800501b603141ae8035060e0c1400c94e5022e046404894ff0082006cac592df000230bc2b58c508037028c29f801f00610036006803080231aa4186830b00d50016085801b146e0014513872b0e621cbc51a8a2d1466271c3a7847d0021001600d8a37000a042c3928035003a0c14183801114661cb423e8a2c80371c9400cc00f013100464e88a05145201d4047400f80521c6408e86410a9602ba006c1b500510016392801b000a026451b40058e0a0014000810b007e006c00a800d14661cbc51381ed020a27dc515852f1df50036085847d14521c944d68fe3140a1794517400b8002006c0c8400786be0312002ca2d146e1cb439887291466289c91d8a34800300040058009000e0544002807f189d00060368009001600140038151189e3b143be8ffd0ef23e4c3c08fc300760004006818b049a01ec2138aa903763b440288052801b00140bc802e800f001c0028001001e03ec09f8309001a009c011400d801e001400380d3153a0032007c00f003200444ef802d005f001c6df402d800a042c00381d103a6289c5168581003a008e03d8a0480332744008c001004d003e005800d800200c2005c0010099001e00080070013010c7234007801e03a2002c005003601540038047008a000400c800f2a36018c051819b189e054c77d40078002010c00c8005000e01ac02e800f006e14c420a8efd0b06015400d8c4f1df600440168d84800f0014031800100860064051809b01e6029c2c180970116078c0038009025a0232004c69328460442003c0050116018c00080430032028c14e8097000e029c00d80f300ee160c3af812b01a1001e00280630002010c00c80a30b0601640038fed03c6147a003c0a700d60c2ca104005821600142ba806301e6028c053847d00b50016053827300c603cc00a8001009a11fc02b8415000a057c03b8031004e28b45158a370a4a019404940058002009c026814b007218ec05881230046180c05e80b90b3600f2000c0010216001c0048c4f002a025400281b5000e00040048c4f00da3ca4a2c80668003042c006806f002a002c0038009036a03b400080b30065002e0058021801e042a005c043020200bc003c009189e06d4003801b0216))) (q (ReplayFast.packedGroup 4 0x4a00dc06d0e4a042c00c80030016006c007c01d001e089419b401b80021c9408580190006002c0164017800600143928027036a0064058803506010036126806c800f01a41268c2e8007000c00280cf00d9000e0008005004e036400682490e4a3f640548003002e001c81d8321013a380c0bb4011806e0934624400b8002002a007c30700690036000800c800b0004002800d8216002e01f80e0800b000400287250036002c00f90510002042c01180130e4a003c006804901d6004418080cb060201b4085872508fa26b401583a501050046085872500c6029c00880a300660092015c10b002a11f404281a30e4a26b40368a6d14de1cac1128ade801b007c392800c8047000400f87250b1a0264006c00d0051002e002800b017d003600090508017006c002800b004600340158c4f00da0e9403e400d8e4a003401781b5006100ce11c853f0c760332017c72502160044022802f004a08e2008c0450021009603180f3014e11f4012402f8e4a188c06840238016008c00087250b1a0e14014890911023ec41b382df008204a2011c7250131002e0118725005e002c04c402f80021e7c000810b002a12d44f289e901fa0e941dd40238002042c00a84b500460d9c1b1802f1ac61e7c90c89e513e61d3c39789ee805f000408580150e4a) (q (ReplayFast.packedGroup 2 0x1e2008c00f0c0a0132007ce7100070224001400b808613d2000c00125bd001e0008190800b010c0a040039cea1c940028027036a000c030810b0016000c00b80a680071c9408580190006002c036800f00da042c00280030016092400d8013000e0e9400a80110e4a006401484271bed004e0008fd90092) (ReplayFast.packedGroup 1 0x18005000e003c00580010011001e006801480030054009801100420004179841500e6001c4f640158022313a009c00f0c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35489 : (runProg 6 (evenMask 217) (s35489,get4 s35489 0) p35489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h77 h82 h85 h102 h103 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have u52 := (R (R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s35489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u72 72),(R (R Z4779 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1786,Z6876,Z1786,Z1786⟩,⟨(R u101 Z2740 101),Z7463,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,(R (R Z4888 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z6999,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),(R (R Z7559 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨(R u91 Z1424 91),Z5415,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),Z7113,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3209,(R (R Z7753 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z711,Z4552,Z711,Z711⟩,⟨(R u27 Z1570 27),Z6745,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2475,Z7242,Z2475,Z2475⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R (R Z4799 u8 8) u72 72),Z995,Z995⟩,⟨(R u52 Z1828 52),Z6907,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2792 120),Z7488,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z290,(R (R Z3992 u8 8) u72 72),Z290,Z290⟩,⟨(R (R Z1224 u8 8) u56 56),Z5082,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R (R Z7017 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u123 123),Z7662,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z576,Z4288,Z576,Z576⟩,⟨Z1500,Z5489,Z1500,Z1500⟩,⟨Z2382,Z7143,Z2382,Z2382⟩,⟨(R Z3262 u123 123),Z7775,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u13 Z727 13),Z4628,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1621,(R (R Z6795 u18 18) u82 82),Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z7271,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4824 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z6944,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2841 120),(R (R Z7521 u18 18) u82 82),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4023 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1319,Z5184,Z1319,Z1319⟩,⟨(R (R Z2193 u44 44) u59 59),Z7044,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z3143 121),Z7699,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4368,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1518,Z5730,Z1518,Z1518⟩,⟨Z2414,Z7171,Z2414,Z2414⟩,⟨Z3293,(R (R Z7798 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z774 u77 77),Z4704,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1651,(R (R Z6832 u44 44) u108 108),Z1651,Z1651⟩,⟨(R u52 Z2597 52),(R (R Z7405 u18 18) u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1136,(R (R Z4858 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1962 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z7081,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,Z7730,Z3193,Z3193⟩⟩,⟨⟨(R u13 Z679 13),Z4484,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1543,Z5854,Z1543,Z1543⟩,⟨Z2443,(R (R Z7207 u18 18) u82 82),Z2443,Z2443⟩,⟨Z3321,(R (R Z7821 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4755 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1733 u38 38),Z6853,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2661 52),Z7444,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4786 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z6883,Z1811,Z1811⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7468 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1194,(R (R Z4895 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z7003,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),Z7643,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4226,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z5432,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,(R (R Z7121 u44 44) u108 108),Z2361,Z2361⟩,⟨(R Z3233 u59 59),Z7758,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z715,Z4568,Z715,Z715⟩,⟨(R u91 Z1585 91),Z6755,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2482 u108 108),Z7254,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,(R (R Z4803 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u52 Z1837 52),Z6911,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2806,(R (R Z7504 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z3998 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1228,Z5095,Z1228,Z1228⟩,⟨Z2152,Z7022,Z2152,Z2152⟩,⟨(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R Z7670 u44 44) u108 108),(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z592,Z4308,Z592,Z592⟩,⟨Z1504,Z5498,Z1504,Z1504⟩,⟨Z2392,Z7147,Z2392,Z2392⟩,⟨Z3267,(R (R Z7780 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u13 Z739 13),Z4652,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1628,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1628,Z1628⟩,⟨(R u52 Z2544 52),(R (R Z7276 u44 44) u108 108),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z4836 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R (R Z6949 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2888 120),(R (R Z7525 u18 18) u82 82),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4032 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z5261,Z1345,Z1345⟩,⟨(R (R Z2219 u108 108) u123 123),Z7051,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z3155,Z7704,Z3155,Z3155⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4416,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1524,Z5745,Z1524,Z1524⟩,⟨Z2421,Z7192,Z2421,Z2421⟩,⟨(R u120 Z3298 120),Z7803,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z780,Z4728,Z780,Z780⟩,⟨Z1656,Z6838,Z1656,Z1656⟩,⟨Z2639,(R (R Z7410 u18 18) u82 82),Z2639,Z2639⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4862 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),Z6982,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R (R Z7544 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,⟨Z1394,Z5375,Z1394,Z1394⟩,⟨(R Z2325 u77 77),(R (R Z7086 u18 18) u82 82),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3197,Z7735,Z3197,Z3197⟩⟩,⟨⟨Z683,Z4512,Z683,Z683⟩,⟨Z1547,Z6722,Z1547,Z1547⟩,⟨Z2450,(R (R Z7212 u18 18) u82 82),Z2450,Z2450⟩,⟨Z3337,(R (R Z7826 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z809,(R (R Z4759 u8 8) u72 72),Z809,Z809⟩,⟨Z1752,Z6857,Z1752,Z1752⟩,⟨(R (R u52 Z2670 52) u56 56),Z7448,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),(R (R Z4790 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z6892,Z1815,Z1815⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7473 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3974 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,Z7008,Z2112,Z2112⟩,⟨(R u121 Z2977 121),Z7649,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4246,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u13 Z1450 13),Z5452,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2368,(R (R Z7130 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3240,Z7766,Z3240,Z3240⟩⟩,⟨⟨(R Z719 u77 77),Z4588,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1592 91),(R (R Z6779 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2486 u108 108),Z7259,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4808 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1851,Z6934,Z1851,Z1851⟩,⟨(R Z2829 u56 56),(R (R Z7509 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4006 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u120 Z1234 120),Z5146,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2163,Z7029,Z2163,Z2163⟩,⟨(R u57 Z3112 57),Z7688,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z603,Z4324,Z603,Z603⟩,⟨Z1508,Z5579,Z1508,Z1508⟩,⟨Z2402,(R (R Z7152 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3274,Z7785,Z3274,Z3274⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1642,(R (R Z6804 u18 18) u82 82),Z1642,Z1642⟩,⟨(R Z2588 u116 116),Z7286,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u21 Z1103 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1899 101),(R (R Z6953 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2895 120),(R (R Z7530 u18 18) u82 82),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z471,(R (R Z4044 u8 8) u72 72),Z471,Z471⟩,⟨(R (R Z1355 u82 82) u89 89),Z5321,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2276,Z7072,Z2276,Z2276⟩,⟨Z3174,(R (R Z7715 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z671,Z4436,Z671,Z671⟩,⟨Z1533,Z5774,Z1533,Z1533⟩,⟨(R Z2430 u103 103),Z7196,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3303,Z7809,Z3303,Z3303⟩⟩,⟨⟨Z789,(R (R Z4736 u8 8) u72 72),Z789,Z789⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6842,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7434,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u82 82),(R (R Z4869 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2016,Z6989,Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,⟨(R u27 Z1399 27),Z5384,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z7090 u18 18) u82 82),Z2341,Z2341⟩,⟨Z3201,(R (R Z7741 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z687,Z4526,Z687,Z687⟩,⟨Z1551,Z6726,Z1551,Z1551⟩,⟨(R Z2460 u44 44),Z7230,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨Z816,(R (R Z4766 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1760 u102 102),(R (R Z6863 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z7454 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),(R (R Z4794 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1821 52),Z6899,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2784,Z7480,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3982 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1202,Z4941,Z1202,Z1202⟩,⟨Z2135,Z7013,Z2135,Z2135⟩,⟨(R u121 Z2981 121),Z7655,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5462,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2377 u102 102),Z7137,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3257,Z7770,Z3257,Z3257⟩⟩,⟨⟨Z723,Z4612,Z723,Z723⟩,⟨Z1606,(R (R Z6786 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z7264,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1046 21),(R (R Z4815 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1867 u116 116),(R (R Z6939 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2834 120),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4014 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 Z1242 120),Z5175,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2167 u108 108),Z7038,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z3136 121),Z7695,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4348,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1513,Z5656,Z1513,Z1513⟩,⟨Z2407,(R (R Z7157 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3283,Z7794,Z3283,Z3283⟩⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨Z1646,Z6823,Z1646,Z1646⟩,⟨(R Z2592 u82 82),(R (R Z7400 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R (R Z4852 u8 8) u72 72),Z1110,Z1110⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6958 u18 18) u82 82),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u120 Z2905 120),(R (R Z7534 u18 18) u82 82),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z479,Z4068,Z479,Z479⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5330,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z7076,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨Z3186,Z7720,Z3186,Z3186⟩⟩,⟨⟨(R u13 Z675 13),Z4460,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨Z1539,Z5805,Z1539,Z1539⟩,⟨Z2435,(R (R Z7203 u18 18) u82 82),Z2435,Z2435⟩,⟨(R u120 Z3307 120),Z7816,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4745 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6848,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),Z7439,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3564⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3864,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,(R (R Z4883 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6993,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7554 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z508,Z4180,Z508,Z508⟩,⟨(R u27 Z1404 27),Z5405,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z7108,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3205,(R (R Z7748 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨(R u27 Z1558 27),Z6738,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,Z7236,Z2465,Z2465⟩,⟨Z3372,Z7848,Z3372,Z3372⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4770 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,(R (R Z6868 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z7459,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4781 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1787,Z6877,Z1787,Z1787⟩,⟨(R Z2748 u85 85),Z7465,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z183,Z3879,Z183,Z183⟩,⟨Z1182,(R (R Z4889 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u57 Z2070 57),Z7000,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2953 57),(R (R Z7564 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5416,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,Z7115,Z2356,Z2356⟩,⟨Z3210,Z7754,Z3210,Z3210⟩⟩,⟨⟨Z712,Z4556,Z712,Z712⟩,⟨(R u27 Z1571 27),Z6746,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2476,Z7243,Z2476,Z2476⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R (R Z4800 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u52 Z1830 52),Z6908,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u120 Z2794 120),(R (R Z7501 u18 18) u82 82),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3994 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5083,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),(R (R Z7019 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7664,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R Z588 u44 44),Z4292,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,Z5492,Z1501,Z1501⟩,⟨Z2385,Z7144,Z2385,Z2385⟩,⟨(R Z3263 u123 123),(R (R Z7776 u44 44) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u13 Z728 13),Z4632,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1622,(R (R Z6796 u18 18) u82 82),Z1622,Z1622⟩,⟨(R u121 Z2532 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4825 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z6945,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2845,(R (R Z7522 u18 18) u82 82),Z2845,Z2845⟩⟩,⟨⟨Z406,(R (R Z4024 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1329 u18 18) u25 25),Z5186,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2207,Z7045,Z2207,Z2207⟩,⟨(R u121 Z3144 121),Z7700,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4380,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1519,Z5735,Z1519,Z1519⟩,⟨Z2415,Z7172,Z2415,Z2415⟩,⟨Z3294,(R (R Z7800 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z776 u77 77),Z4708,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1652,Z6833,Z1652,Z1652⟩,⟨(R u52 Z2600 52),(R (R Z7406 u18 18) u82 82),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R (R Z4859 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1969 37),Z6976,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z7540 u18 18) u82 82),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,⟨(R u91 Z1388 91),Z5370,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z7083 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z7731,Z3194,Z3194⟩⟩,⟨⟨(R u13 Z680 13),Z4488,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1544,Z6716,Z1544,Z1544⟩,⟨Z2444,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z2444,Z2444⟩,⟨Z3322,(R (R Z7822 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z804,(R (R Z4756 u8 8) u72 72),Z804,Z804⟩,⟨(R Z1734 u38 38),Z6854,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2662 52),Z7445,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3652,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),(R (R Z4787 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),Z6884,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7469 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3886,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2102 121),Z7004,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),Z7644,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4232,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z5441,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z7122,Z2362,Z2362⟩,⟨(R Z3234 u59 59),Z7760,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z716,Z4572,Z716,Z716⟩,⟨(R u91 Z1586 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2483 u108 108),Z7255,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z4805 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1840 u44 44),Z6912,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2821,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z300,(R (R Z4000 u8 8) u72 72),Z300,Z300⟩,⟨Z1229,Z5100,Z1229,Z1229⟩,⟨Z2160,Z7025,Z2160,Z2160⟩,⟨Z3105,(R (R Z7671 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z593,Z4312,Z593,Z593⟩,⟨Z1505,Z5506,Z1505,Z1505⟩,⟨Z2394,Z7149,Z2394,Z2394⟩,⟨Z3268,(R (R Z7781 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z749,Z4656,Z749,Z749⟩,⟨Z1629,(R (R Z6800 u18 18) u82 82),Z1629,Z1629⟩,⟨(R u52 Z2553 52),(R (R Z7277 u44 44) u108 108),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1097 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1885 37),(R (R Z6950 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2889 120),(R (R Z7526 u18 18) u82 82),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4038 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z5314,Z1346,Z1346⟩,⟨(R (R Z2220 u108 108) u123 123),Z7052,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z3158,(R (R Z7705 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4424,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1525,Z5746,Z1525,Z1525⟩,⟨Z2424,Z7193,Z2424,Z2424⟩,⟨(R u120 Z3299 120),Z7805,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z783,Z4732,Z783,Z783⟩,⟨Z1657,Z6839,Z1657,Z1657⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7427 u44 44) u108 108),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3840,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4865 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),Z6983,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R (R Z7545 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,⟨(R u27 Z1395 27),Z5376,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z7087 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3198,Z7736,Z3198,Z3198⟩⟩,⟨⟨Z684,Z4516,Z684,Z684⟩,⟨Z1548,Z6723,Z1548,Z1548⟩,⟨Z2451,(R (R Z7213 u18 18) u82 82),Z2451,Z2451⟩,⟨Z3339,(R (R Z7830 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z810,(R (R Z4761 u8 8) u72 72),Z810,Z810⟩,⟨Z1753,Z6858,Z1753,Z1753⟩,⟨(R (R u52 Z2672 52) u56 56),Z7451,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R (R Z4791 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1817 u103 103),Z6893,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2780 120),Z7476,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3976 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,(R (R Z4903 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2117,(R (R Z7009 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2978 121),Z7650,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4252,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z5458,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2371,Z7131,Z2371,Z2371⟩,⟨Z3245,Z7767,Z3245,Z3245⟩⟩,⟨⟨(R Z720 u77 77),Z4592,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1596 91),Z6783,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2487 u108 108),Z7260,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u116 116),(R (R Z4810 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1857,Z6935,Z1857,Z1857⟩,⟨(R Z2830 u56 56),(R (R Z7510 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4008 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u120 Z1236 120),Z5147,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2164 u108 108),Z7030,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z3117 57),(R (R Z7690 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z605,Z4328,Z605,Z605⟩,⟨Z1509,Z5587,Z1509,Z1509⟩,⟨Z2403,(R (R Z7153 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3276,Z7788,Z3276,Z3276⟩⟩,⟨⟨Z759,Z4670,Z759,Z759⟩,⟨Z1643,(R (R Z6805 u18 18) u82 82),Z1643,Z1643⟩,⟨(R (R Z2589 u82 82) u116 116),Z7291,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R (R Z4849 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),(R (R Z6954 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2899 120),(R (R Z7531 u18 18) u82 82),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z472,(R (R Z4046 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1356 u89 89),Z5322,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2278 37),Z7073,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,(R (R Z7716 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u13 Z672 13),Z4440,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1536,Z5776,Z1536,Z1536⟩,⟨(R Z2432 u103 103),Z7197,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u120 Z3304 120),Z7810,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z790,(R (R Z4740 u8 8) u72 72),Z790,Z790⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6843,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2646 u123 123),Z7435,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1148,(R (R Z4874 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2032 u38 38) u56 56),Z6990,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,⟨(R u27 Z1400 27),Z5401,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R (R Z7092 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3202,Z7745,Z3202,Z3202⟩⟩,⟨⟨Z688,Z4528,Z688,Z688⟩,⟨Z1552,Z6731,Z1552,Z1552⟩,⟨(R Z2461 u44 44),(R (R Z7231 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3353,Z7836,Z3353,Z3353⟩⟩,⟨⟨Z819,(R (R Z4767 u8 8) u72 72),Z819,Z819⟩,⟨(R Z1761 u102 102),(R (R Z6864 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7455,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),(R (R Z4796 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,⟨Z2786,Z7481,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z4945,Z1206,Z1206⟩,⟨Z2136,Z7014,Z2136,Z2136⟩,⟨(R u121 Z2982 121),Z7657,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4276,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1496 u77 77) u89 89),Z5463,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R Z2379 u102 102),(R (R Z7138 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3258 u123 123),Z7771,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨Z1608,Z6787,Z1608,Z1608⟩,⟨(R u121 Z2519 121),(R (R Z7265 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1047 21),(R (R Z4817 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6940,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2836 120),(R (R Z7516 u18 18) u82 82),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4016 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 Z1245 120),Z5177,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2168,(R (R Z7039 u18 18) u82 82),Z2168,Z2168⟩,⟨(R u121 Z3137 121),Z7696,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4352,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1514,Z5661,Z1514,Z1514⟩,⟨Z2409,Z7160,Z2409,Z2409⟩,⟨(R Z3288 u56 56),Z7795,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z771 u77 77),Z4688,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1647,Z6824,Z1647,Z1647⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7401 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4854 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1959 37),Z6971,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7536 u18 18) u82 82),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,⟨(R u91 Z1379 91),Z5352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 (R u13 Z2294 13) 37),Z7077,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨Z3187,Z7722,Z3187,Z3187⟩⟩,⟨⟨(R u13 Z676 13),Z4468,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1540,Z5850,Z1540,Z1540⟩,⟨Z2437,(R (R Z7204 u18 18) u82 82),Z2437,Z2437⟩,⟨(R u120 Z3308 120),Z7817,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4749 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6849 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),Z7441,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1158,(R (R Z4884 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6994 u44 44) u108 108),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R Z7555 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z509,Z4184,Z509,Z509⟩,⟨(R u91 Z1421 91),Z5407,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z7110,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3206,(R (R Z7749 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z708,Z4544,Z708,Z708⟩,⟨(R u27 Z1559 27),Z6739,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2469,Z7238,Z2469,Z2469⟩,Z3373⟩,⟨⟨Z826,(R (R Z4773 u8 8) u72 72),Z826,Z826⟩,⟨Z1770,Z6871,Z1770,Z1770⟩,⟨(R u101 Z2732 101),Z7460,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R (R Z4784 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z6881,Z1788,Z1788⟩,⟨Z2753,Z7466,Z2753,Z2753⟩⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,⟨Z1184,(R (R Z4892 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z7001,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),(R (R Z7566 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4220,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5417,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,Z7118,Z2358,Z2358⟩,⟨Z3211,Z7756,Z3211,Z3211⟩⟩,⟨⟨Z713,Z4560,Z713,Z713⟩,⟨(R u91 Z1580 91),(R (R Z6750 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,(R (R Z7250 u44 44) u108 108),Z2477,Z2477⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1008 52),(R (R Z4801 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1831,Z6909,Z1831,Z1831⟩,⟨Z2797,(R (R Z7502 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3995 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5085,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2148,(R (R Z7020 u44 44) u108 108),Z2148,Z2148⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7667 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R Z589 u44 44),Z4296,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1502,Z5494,Z1502,Z1502⟩,⟨Z2388,(R (R Z7145 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3264,(R (R Z7777 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z733,Z4640,Z733,Z733⟩,⟨Z1626,(R (R Z6797 u18 18) u82 82),Z1626,Z1626⟩,⟨Z2537,(R (R Z7273 u44 44) u108 108),Z2537,Z2537⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4826 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R Z6947 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2858 u103 103),(R (R Z7523 u18 18) u82 82),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4026 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1330 u25 25),Z5191,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2214,(R (R Z7046 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z3149 121),Z7702,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u13 Z628 13),Z4396,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1520,Z5736,Z1520,Z1520⟩,⟨Z2418,(R (R Z7188 u18 18) u82 82),Z2418,Z2418⟩,⟨(R u120 Z3295 120),(R (R Z7801 u44 44) u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨Z1653,Z6834,Z1653,Z1653⟩,⟨Z2632,(R (R Z7408 u18 18) u82 82),Z2632,Z2632⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z4860 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1970 37),Z6977,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2917 57),(R (R Z7541 u18 18) u82 82),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z492,Z4088,Z492,Z492⟩,⟨(R u91 Z1390 91),Z5372,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R (R Z7084 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3195,Z7733,Z3195,Z3195⟩⟩,⟨⟨(R u13 Z681 13),Z4504,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1545,(R (R Z6717 u18 18) u82 82),Z1545,Z1545⟩,⟨Z2445,(R (R Z7209 u18 18) u82 82),Z2445,Z2445⟩,⟨Z3326,(R (R Z7824 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z806,(R (R Z4757 u8 8) u72 72),Z806,Z806⟩,⟨(R Z1735 u38 38),Z6855,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2663 52),(R (R Z7446 u44 44) u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),(R (R Z4788 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),Z6886,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7471 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z191,Z3888,Z191,Z191⟩,⟨(R Z1196 u85 85),(R (R Z4897 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z7006,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4242,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z5443,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,Z7126,Z2365,Z2365⟩,⟨(R Z3236 u59 59),Z7761,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z717,Z4580,Z717,Z717⟩,⟨(R u91 Z1590 91),Z6759,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),Z7257,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4806 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1845,Z6915,Z1845,Z1845⟩,⟨Z2824,(R (R Z7506 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨Z320,(R (R Z4002 u8 8) u72 72),Z320,Z320⟩,⟨(R u120 Z1231 120),Z5140,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2161,Z7026,Z2161,Z2161⟩,⟨(R u57 Z3106 57),(R (R Z7672 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z596,Z4320,Z596,Z596⟩,⟨Z1506,Z5507,Z1506,Z1506⟩,⟨Z2398,Z7150,Z2398,Z2398⟩,⟨Z3270,Z7782,Z3270,Z3270⟩⟩,⟨⟨Z755,Z4662,Z755,Z755⟩,⟨Z1635,(R (R Z6801 u18 18) u82 82),Z1635,Z1635⟩,⟨Z2573,Z7282,Z2573,Z2573⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1098 21),(R (R Z4839 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6951 u18 18) u82 82),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2893 120),(R (R Z7528 u18 18) u82 82),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4040 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1352,Z5318,Z1352,Z1352⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7068 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z3172,(R (R Z7712 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4428,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1526,Z5755,Z1526,Z1526⟩,⟨Z2427,Z7194,Z2427,Z2427⟩,⟨(R u120 Z3301 120),Z7806,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z784,(R (R Z4733 u8 8) u72 72),Z784,Z784⟩,⟨Z1658,Z6840,Z1658,Z1658⟩,⟨(R (R Z2642 u116 116) u123 123),Z7431,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u85 85),(R (R Z4866 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1974 37),Z6986,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,⟨(R u27 Z1397 27),Z5377,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z2335,Z2335⟩,⟨Z3199,Z7739,Z3199,Z3199⟩⟩,⟨⟨Z685,Z4520,Z685,Z685⟩,⟨Z1549,(R (R Z6724 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2455,(R (R Z7214 u18 18) u82 82),Z2455,Z2455⟩,⟨Z3341,(R (R Z7831 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z813,(R (R Z4762 u8 8) u72 72),Z813,Z813⟩,⟨Z1754,Z6860,Z1754,Z1754⟩,⟨(R (R u52 Z2673 52) u56 56),Z7452,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R (R Z4792 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,(R (R Z6894 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u120 Z2781 120),Z7477,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3978 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z4906,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2126,Z7010,Z2126,Z2126⟩,⟨(R u121 Z2979 121),(R (R Z7653 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4256,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u13 Z1457 13),Z5459,(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨Z2374,Z7134,Z2374,Z2374⟩,⟨Z3247,Z7768,Z3247,Z3247⟩⟩,⟨⟨(R Z721 u77 77),Z4600,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1597 91),Z6784,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z7262,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3747,Z35,Z35⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4811 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6937,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2831 u56 56),(R (R Z7512 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4010 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1238,Z5151,Z1238,Z1238⟩,⟨(R Z2165 u108 108),Z7034,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z3118 57),Z7691,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z608,Z4332,Z608,Z608⟩,⟨Z1511,Z5596,Z1511,Z1511⟩,⟨Z2404,(R (R Z7155 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3277,Z7789,Z3277,Z3277⟩⟩,⟨⟨Z760,Z4672,Z760,Z760⟩,⟨Z1644,Z6819,Z1644,Z1644⟩,⟨(R (R Z2590 u82 82) u116 116),Z7292,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),(R (R Z4850 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),(R (R Z6956 u18 18) u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2900 120),(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z475,(R (R Z4048 u8 8) u72 72),Z475,Z475⟩,⟨(R (R Z1357 u82 82) u89 89),Z5324,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u37 (R u13 Z2285 13) 37),Z7074,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨Z3181,(R (R Z7717 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z673 13),Z4444,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1537,Z5780,Z1537,Z1537⟩,⟨(R Z2433 u103 103),Z7199,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u120 Z3305 120),Z7811,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z793,(R (R Z4741 u8 8) u72 72),Z793,Z793⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6845,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),(R (R Z7437 u44 44) u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3551⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u21 Z1151 21),(R (R Z4875 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6991,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,⟨(R u27 Z1401 27),Z5402,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R (R Z7093 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3203,Z7746,Z3203,Z3203⟩⟩,⟨⟨Z689,Z4532,Z689,Z689⟩,⟨Z1553,(R (R Z6734 u18 18) u82 82),Z1553,Z1553⟩,⟨Z2463,Z7232,Z2463,Z2463⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨Z822,(R (R Z4768 u8 8) u72 72),Z822,Z822⟩,⟨Z1762,(R (R Z6866 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u37 Z2714 37),Z7456,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z4797 u8 8) u72 72),Z985,Z985⟩,⟨(R u52 Z1824 52),Z6902,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2788,Z7482,Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z3988 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1212,Z5058,Z1212,Z1212⟩,⟨Z2137,Z7015,Z2137,Z2137⟩,⟨Z3052,(R (R Z7660 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z560,Z4280,Z560,Z560⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z5482,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R Z2380 u102 102),Z7139,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3259 u123 123),Z7773,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u13 Z725 13),Z4620,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1617,Z6792,Z1617,Z1617⟩,⟨(R u121 Z2523 121),Z7267,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1049 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6941,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2837 120),(R (R Z7519 u18 18) u82 82),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4020 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),Z5178,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2169 u108 108),Z7041,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z3138 121),Z7697,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4360,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1515,Z5662,Z1515,Z1515⟩,⟨Z2411,Z7162,Z2411,Z2411⟩,⟨Z3291,Z7796,Z3291,Z3291⟩⟩,⟨⟨(R Z772 u77 77),Z4692,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1648,Z6826,Z1648,Z1648⟩,⟨Z2594,(R (R Z7403 u18 18) u82 82),Z2594,Z2594⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R (R Z4856 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1960 37),Z6972,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7537 u18 18) u82 82),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨Z481,Z4076,Z481,Z481⟩,⟨(R u91 Z1380 91),Z5353,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 (R u13 Z2296 13) 37),Z7079,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨Z3188,Z7724,Z3188,Z3188⟩⟩,⟨⟨(R u13 Z677 13),Z4472,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1541,Z5851,Z1541,Z1541⟩,⟨Z2438,(R (R Z7205 u18 18) u82 82),Z2438,Z2438⟩,⟨(R u120 Z3310 120),(R (R Z7818 u44 44) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4752 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1712,Z6850,Z1712,Z1712⟩,⟨(R u52 Z2656 52),Z7442,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3570⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R u21 Z1164 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u120 Z2054 120),Z6995,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u57 Z2950 57),(R (R Z7556 u18 18) u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z510,Z4188,Z510,Z510⟩,⟨(R u91 Z1422 91),Z5409,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R (R Z7111 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3207,(R (R Z7751 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z709,Z4548,Z709,Z709⟩,⟨(R u27 Z1560 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2470,Z7239,Z2470,Z2470⟩,Z3375⟩,⟨⟨(R Z827 u72 72),(R (R Z4774 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1773,Z6872,Z1773,Z1773⟩,⟨(R u101 Z2734 101),(R (R Z7461 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z947 27),(R (R Z4785 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1791,Z6882,Z1791,Z1791⟩,⟨Z2758,Z7467,Z2758,Z2758⟩⟩,⟨⟨(R Z188 u72 72),Z3881,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1193,(R (R Z4893 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2096 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2956 57),(R (R Z7636 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4224,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1427 91),Z5431,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,Z7119,Z2359,Z2359⟩,⟨Z3219,Z7757,Z3219,Z3219⟩⟩,⟨⟨Z714,Z4564,Z714,Z714⟩,⟨(R u91 Z1584 91),Z6752,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2481,Z7251,Z2481,Z2481⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1009 52),(R (R Z4802 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1834 52),(R (R Z6910 u44 44) u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2804 u102 102),(R (R Z7503 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3996 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5091,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2150,(R (R Z7021 u44 44) u108 108),Z2150,Z2150⟩,⟨(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R Z7668 u44 44) u108 108),(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z590 u44 44),Z4304,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨Z2389,Z7146,Z2389,Z2389⟩,⟨Z3265,(R (R Z7779 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u13 Z738 13),Z4648,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1627,(R (R Z6798 u18 18) u82 82),Z1627,Z1627⟩,⟨Z2541,(R (R Z7275 u44 44) u108 108),Z2541,Z2541⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4827 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),(R (R Z6948 u18 18) u82 82),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2887 120),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4028 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5192,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7047,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z3150 121),Z7703,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4412,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1521,Z5737,Z1521,Z1521⟩,⟨Z2420,Z7191,Z2420,Z2420⟩,⟨Z3297,(R (R Z7802 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z778,Z4726,Z778,Z778⟩,⟨Z1654,Z6837,Z1654,Z1654⟩,⟨Z2636,(R (R Z7409 u18 18) u82 82),Z2636,Z2636⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4861 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),Z6979,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7543 u18 18) u82 82),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z495,Z4092,Z495,Z495⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5373,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2316 101),(R (R Z7085 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,(R (R Z7734 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z682,Z4508,Z682,Z682⟩,⟨Z1546,Z6720,Z1546,Z1546⟩,⟨Z2449,(R (R Z7210 u18 18) u82 82),Z2449,Z2449⟩,⟨Z3327,(R (R Z7825 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z807,(R (R Z4758 u8 8) u72 72),Z807,Z807⟩,⟨(R Z1737 u38 38),(R (R Z6856 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2667 52),Z7447,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),(R (R Z4789 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),Z6890,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2778 u38 38),(R (R Z7472 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z192 u72 72),Z3891,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2109 121),Z7007,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),Z7647,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4244,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1446,Z5448,Z1446,Z1446⟩,⟨Z2367,Z7128,Z2367,Z2367⟩,⟨(R Z3237 u59 59),Z7762,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R Z718 u77 77),Z4584,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1591 91),Z6762,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2485,(R (R Z7258 u44 44) u108 108),Z2485,Z2485⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4807 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1848,(R (R Z6932 u18 18) u82 82),Z1848,Z1848⟩,⟨(R Z2827 u56 56),(R (R Z7507 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4004 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z5143,Z1232,Z1232⟩,⟨Z2162,Z7028,Z2162,Z2162⟩,⟨(R u57 Z3111 57),Z7676,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z602,Z4322,Z602,Z602⟩,⟨Z1507,Z5508,Z1507,Z1507⟩,⟨Z2401,Z7151,Z2401,Z2401⟩,⟨Z3271,Z7784,Z3271,Z3271⟩⟩,⟨⟨Z757,Z4664,Z757,Z757⟩,⟨Z1640,(R (R Z6803 u18 18) u82 82),Z1640,Z1640⟩,⟨Z2584,Z7285,Z2584,Z2584⟩,Z3460⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u21 Z1099 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2894 120),(R (R Z7529 u18 18) u82 82),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z459,(R (R Z4042 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1354 u82 82) u89 89),Z5320,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2222 u123 123),Z7071,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3173,(R (R Z7713 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4432,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1529,Z5771,Z1529,Z1529⟩,⟨(R Z2429 u103 103),(R (R Z7195 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3302,Z7807,Z3302,Z3302⟩⟩,⟨⟨Z787,(R (R Z4735 u8 8) u72 72),Z787,Z787⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6841 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7432,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4867 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2011,Z6987,Z2011,Z2011⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,⟨(R u27 Z1398 27),Z5379,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2336,(R (R Z7089 u18 18) u82 82),Z2336,Z2336⟩,⟨Z3200,Z7740,Z3200,Z3200⟩⟩,⟨⟨Z686,Z4524,Z686,Z686⟩,⟨Z1550,Z6725,Z1550,Z1550⟩,⟨(R Z2458 u44 44),Z7228,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3351,(R (R Z7832 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z815,(R (R Z4765 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1759 u102 102),Z6862,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,Z7453,Z2700,Z2700⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R (R Z4793 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨(R u120 Z2783 120),Z7478,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z247,(R (R Z3980 u8 8) u72 72),Z247,Z247⟩,⟨Z1201,Z4937,Z1201,Z1201⟩,⟨Z2134,Z7011,Z2134,Z2134⟩,⟨(R u121 Z2980 121),Z7654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4264,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z5461,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R Z2376 u102 102),Z7135,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3251,(R (R Z7769 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z722 u77 77),Z4604,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u91 Z1598 91),Z6785,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2511,Z7263,Z2511,Z2511⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1866 u108 108),Z6938,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2833 120),(R (R Z7513 u18 18) u82 82),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z343,(R (R Z4012 u8 8) u72 72),Z343,Z343⟩,⟨(R u120 Z1240 120),Z5154,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2166 u108 108),Z7036,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z3132 121),Z7692,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z612,Z4344,Z612,Z612⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨Z2406,(R (R Z7156 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3280,Z7790,Z3280,Z3280⟩⟩,⟨⟨Z768,Z4676,Z768,Z768⟩,⟨Z1645,(R (R Z6822 u44 44) u108 108),Z1645,Z1645⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7399 u18 18) u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1109,(R (R Z4851 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1903 101),(R (R Z6957 u18 18) u82 82),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2901 120),(R (R Z7533 u18 18) u82 82),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z478,Z4054,Z478,Z478⟩,⟨(R (R Z1358 u82 82) u89 89),Z5325,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u37 Z2290 37),(R (R Z7075 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3183,Z7718,Z3183,Z3183⟩⟩,⟨⟨(R u13 Z674 13),Z4448,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1538,Z5787,Z1538,Z1538⟩,⟨(R Z2434 u103 103),Z7200,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3306,Z7815,Z3306,Z3306⟩⟩,⟨⟨Z796,(R (R Z4744 u8 8) u72 72),Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6846,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),Z7438,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1152 21),(R (R Z4881 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6992,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2946,(R (R Z7552 u18 18) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z507,Z4164,Z507,Z507⟩,⟨(R u27 Z1402 27),Z5403,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R (R Z7094 u18 18) u82 82),Z2348,Z2348⟩,⟨Z3204,Z7747,Z3204,Z3204⟩⟩,⟨⟨Z690,Z4536,Z690,Z690⟩,⟨(R u27 Z1554 27),Z6736,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,Z7235,Z2464,Z2464⟩,⟨Z3359,Z7847,Z3359,Z3359⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4769 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1763 u102 102),(R (R Z6867 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7458,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z4798 u8 8) u72 72),Z989,Z989⟩,⟨Z1825,Z6906,Z1825,Z1825⟩,⟨(R u120 Z2790 120),Z7487,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z3990 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1223 u56 56),Z5078,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2138 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7661,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z5488,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R Z2381 u102 102),Z7142,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3260 u123 123),Z7774,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u13 Z726 13),Z4624,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1620,(R (R Z6794 u18 18) u82 82),Z1620,Z1620⟩,⟨(R u121 Z2525 121),Z7269,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1051 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6943,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2839 120),(R (R Z7520 u18 18) u82 82),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4022 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨Z2170,Z7043,Z2170,Z2170⟩,⟨(R u121 Z3142 121),(R (R Z7698 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4364,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,Z5710,Z1516,Z1516⟩,⟨Z2412,Z7165,Z2412,Z2412⟩,⟨(R u120 Z3292 120),(R (R Z7797 u44 44) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z773 u77 77),Z4700,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1649,Z6830,Z1649,Z1649⟩,⟨(R u52 Z2595 52),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,(R (R Z4857 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1961 37),Z6973,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2909 120),(R (R Z7538 u18 18) u82 82),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,⟨(R u91 Z1381 91),Z5363,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z7080,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z7725,Z3192,Z3192⟩⟩,⟨⟨(R u13 Z678 13),Z4480,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1542,Z5852,Z1542,Z1542⟩,⟨Z2439,(R (R Z7206 u18 18) u82 82),Z2439,Z2439⟩,⟨Z3313,(R (R Z7820 u44 44) u108 108),Z3313,Z3313⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4753 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1726,Z6851,Z1726,Z1726⟩,⟨(R u52 Z2657 52),Z7443,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3572⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3873,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,(R (R Z4887 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6996,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2951 57),(R (R Z7558 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z511,Z4204,Z511,Z511⟩,⟨(R u91 Z1423 91),Z5411,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),Z7112,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3208,(R (R Z7752 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z710,Z4550,Z710,Z710⟩,⟨(R u27 Z1566 27),Z6743,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,(R (R Z7241 u44 44) u108 108),Z2471,Z2471⟩,Z3376⟩,⟨⟨(R Z828 u72 72),(R (R Z4778 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1782,Z6875,Z1782,Z1782⟩,⟨(R u101 Z2738 101),Z7462,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35489 ok35489)
