import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36859 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522863) (lf 127556503011396) (lf 90119)) (node (lf 22542605918217) (lf 7084324429206577840156) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 127552476479496) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404901) (lf 1310752) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1171471) (lf 3359079) (lf 8781541995173441486908) (lf 1171471)) (node (lf 61026049777679) (lf 9150539916047970631720) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 5903651734897633214476) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 129755660517446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 33537319477275) (lf 92369446043676) (lf 9445804943405474496604) (lf 33537319477275)) (node (lf 8120705081) (lf 131954818678848) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 8781532961585907662860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 8560280126788628873242) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357631641) (lf 139650862661696) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 9298194964217533874272) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 103363622961166) (lf 7181492323) (lf 7181492323)) (node (lf 14167680482238421270592) (lf 114360215797796) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 140751448047696) (lf 11074117765)) (node (lf 97318121824421) (lf 900825489059872796) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 8560172030501967134728) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 114360215797796) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 115459056910483) (lf 3260783) (lf 8191345268403510935620) (lf 115459056910483)) (node (lf 8781505959783715618958) (lf 7084387488397454164012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852499029) (lf 8117288045344570212364) (lf 7852499029) (lf 7852499029)) (node (lf 9445818464107210014896) (lf 130856782774366) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 990879889489084556) (lf 117658348077086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1414164371881811994) (lf 9372081002112122585152) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 105785658228184424664121374) (lf 8781641047976964751372) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 114359947362336) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 16107880534) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 76974940848136) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280612) (lf 8781442890692871716878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506747171700960) (lf 8707709969688055742500) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8707709976285125509168) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 1080989265364287516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876623) (lf 8707908112678497615880) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 1949806) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1253401) (lf 3375485) (lf 8707800060372300988486) (lf 1253401)) (node (lf 106114751766697) (lf 8265096202707324796972) (lf 106114751766697) (lf 106114751766697)) (node (lf 122060220711062) (lf 8781388846397831544844) (lf 122060220711062) (lf 122060220711062)) (node (lf 8121131109) (lf 8191093043734633545754) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282395) (lf 13423181868) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 1035951073020133472) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 96766553096206) (lf 6510338129) (lf 6510338129)) (node (lf 69827243663455) (lf 8781496943784004911136) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125906229436579) (lf 16913399932) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 7305550239107557474312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003056068993060733092) (lf 8117504219226196017166) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 9445669804630327558180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261243017) (lf 3227993) (lf 8707854091473201627184) (lf 110512261243017)) (node (lf 11068532865974057410596) (lf 1080990365010149406) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6376005711) (lf 8781289767206029213708) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 127555966140476) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50029859676187) (lf 16643981379) (lf 9445804931310846591046) (lf 50029859676187)) (node (lf 134153036562613) (lf 9372080991117006307372) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869851) (lf 8117360102938608271372) (lf 6241869851) (lf 6241869851)) (node (lf 9298276040562678857908) (lf 7305757414586021543962) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843072142) (lf 123157382692916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 9371909876321398472788) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 7231844330904412749838) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153061709118423230) (lf 8191345248612301635616) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 6936696422425988169736) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 8781713106670514438158) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 114361021104176) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 114362497499206) (lf 548883)) (node (lf 26940786647049) (lf 1080958479038251036) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404100) (lf 7231916385199915925512) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789404873) (lf 114359947362336) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105864873598986) (lf 3211625) (lf 8781650081564498575420) (lf 9961593105864873598986)) (node (lf 11142328850567594819598) (lf 1080987067146305576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131956429430984) (lf 7231817308207136849932) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507191877809) (lf 122059750096976) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51131384569883) (lf 105563585773596) (lf 9445795942803289505896) (lf 51131384569883)) (node (lf 12953526453) (lf 8412724209487914467392) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 8560181039900245147660) (lf 16980386013) (lf 16980386013)) (node (lf 139654890217658) (lf 9445732849527552720922) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 123705863954585) (lf 15302459492) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 126459139874978) (lf 120955809267726) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304359002305) (lf 129753378816036) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 130856648556636) (lf 1006706695)) (node (lf 128104984289447) (lf 954873082634993692) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 8117459179931387346952) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 129753378816036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5838675991) (lf 3359091) (lf 9445723865418042146884) (lf 5838675991)) (node (lf 35737416622125) (lf 8412580083304722071596) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 8781370831999322030092) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445818463007429755056) (lf 140753058660456) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282853224588) (lf 139648580960286) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528627387) (lf 1035944475950366804) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862815) (lf 8781650055176219508748) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719037) (lf 129753110380576) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 55528088969251) (lf 126458870415456) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325179) (lf 7231754255613330292744) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 8560136005003482988558) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770504547611443392) (lf 7674737337554715590692) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 8560172052492199690288) (lf 13355901063)) (node (lf 8560118009301034107016) (lf 9298275991627431346204) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712325) (lf 78074720927756) (lf 1712325) (lf 1712325)) (node (lf 139104396091565) (lf 108863462883376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3825410057) (lf 3473789) (lf 8707854103567829532742) (lf 3825410057)) (node (lf 864788446912544936) (lf 8486511174787770613804) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967255) (lf 107761535320076) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 96767358402586) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282383) (lf 125355869110316) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 1035953272043389028) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 114358739402766) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093889002892771967038) (lf 8560172043696106668064) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 99517145063557) (lf 139654889193596) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691323553) (lf 90169080578056) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616163) (lf 9445669792535699652622) (lf 61029942616163) (lf 61029942616163)) (node (lf 3326221) (lf 8781641061171104284708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454317793297612932) (lf 3195229) (lf 8781650074967428808752) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 8264979106917989695528) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1146892) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 108864805060676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 131956428505155) (lf 8781650092559614853200) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 9297996781644673400884) (lf 1564857) (lf 1564857)) (node (lf 8255135771) (lf 8781442889593360089100) (lf 8255135771) (lf 8255135771)) (node (lf 141303956283625) (lf 7305793443383040573466) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 35736342749213) (lf 13423296570) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 9371954912317672259668) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025113761) (lf 90169483231246) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841401) (lf 9445723845626832846880) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11342766243) (lf 8265105198911463276568) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 7674584199774221926408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1044962122311188646) (lf 1261594) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3309861) (lf 129754184122416) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 129755660517446) (lf 1335429)) (node (lf 31339370061833) (lf 8264925057125391384604) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736546106338197510) (lf 8560081958509419560968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608430249) (lf 129753110380576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11678113926) (lf 3195245) (lf 9445804925813288452156) (lf 11678113926)) (node (lf 131404458762415) (lf 1080990365681238056) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 8559982881516640485388) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 140751448047696) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51131384569869) (lf 123155772080156) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 8117504218126684389388) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019261) (lf 7305649331493499338784) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 123708011454621) (lf 16913072252) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 1117024664285020260) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 130851414065166) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358904033) (lf 7231916400593078714404) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 130856782774366) (lf 1543626759)) (node (lf 128104984289445) (lf 1144024266984898588) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747652) (lf 8191345235418162102280) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255299691) (lf 1540156) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893319) (lf 3252619) (lf 9445732872617296904260) (lf 10268893319)) (node (lf 1369129474381430828) (lf 9371810775139363586092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 6936714439023520940044) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 87971265249306) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 125355600674856) (lf 52229017165851) (lf 52229017165851)) (node (lf 137451705696443) (lf 1144030867007455316) (lf 137451705696443) (lf 137451705696443)) (node (lf 139653010940062) (lf 9445777877827245113356) (lf 139653010940062) (lf 139653010940062)) (node (lf 139104664527037) (lf 7305703374689027883040) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 8559919828922833928200) (lf 1581121) (lf 1581121)) (node (lf 134705812644005) (lf 8560172033800502018062) (lf 134705812644005) (lf 134705812644005)) (node (lf 3318163) (lf 8707755005684329529380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 145138219294726) (lf 3178833) (lf 8191246178216592326704) (lf 145138219294726)) (node (lf 59926672416805) (lf 900814494077648926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810629) (lf 6493893502061884063756) (lf 1810629) (lf 1810629)) (node (lf 16980484269) (lf 127555160834096) (lf 16980484269) (lf 16980484269))) (node (node (lf 828750302635278472) (lf 3408255) (lf 8707863110767084290118) (lf 828750302635278472)) (node (lf 1080969475564880040) (lf 8486529189186280128556) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510256153) (lf 122055186694156) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 127553684439066) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076311) (lf 138550008840236) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 1117019164847833190) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 129751902421006) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887647) (lf 8117459193125526880288) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 108860778528776) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208364209916567371846) (lf 8781641049076476379150) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3293455) (lf 9445732855025110859812) (lf 3293455) (lf 3293455)))) (node (node (node (lf 122891) (lf 3342685) (lf 7305793462074738245692) (lf 122891)) (node (lf 1062946280693858444) (lf 954873083440300072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 108861046964236) (lf 7449731087) (lf 7449731087)) (node (lf 139654084812974) (lf 127556503011396) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 102815008776339) (lf 94568200896536) (lf 8707863122861712195676) (lf 102815008776339)) (node (lf 1564823) (lf 1144024268595511348) (lf 1564823) (lf 1564823)) (node (lf 51133398294557) (lf 8560136003903971360780) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 9445615755937240875034) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 35736342732825) (lf 136351925076026) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 1144046260975550548) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345375905) (lf 7305649321597894688782) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808577) (lf 9445732852826087604256) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419427) (lf 9150593950447406153752) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 9445471630853560107016) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 108861986488346) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 122058407919676) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 89070240841860) (lf 3522871) (lf 122059750096976) (lf 89070240841860)) (node (lf 89464347826477860678582308) (lf 7084360458003596869660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117661167575174) (lf 8560136001704948105224) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835899561) (lf 96768029491236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1234031379621265427) (lf 3342701) (lf 8707755023276515573828) (lf 1234031379621265427)) (node (lf 855780697969049742) (lf 9372080988917983051816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 6493974566855176880140) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 130856648556636) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 103914386186381) (lf 138548935098396) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622825) (lf 1135039060378615872) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451359) (lf 9445669791436188024844) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727329366109) (lf 96767761055776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8265006124671624773784) (lf 16107864148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228243487) (lf 1135043461646352504) (lf 4228243487) (lf 4228243487)) (node (lf 64328477483077) (lf 8117360104038119899150) (lf 64328477483077) (lf 64328477483077)) (node (lf 141304224751841) (lf 8707655926492527198244) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 140753058660456) (lf 4765048839)) (node (lf 101716705222793) (lf 1080987066340999196) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747592) (lf 9445723832432693313544) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639378441399517284) (lf 1802332) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671546503) (lf 3473785) (lf 8781713136357328388164) (lf 10671546503)) (node (lf 132503030849709) (lf 1026930677746794540) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 8117306059743079727116) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 90170288537626) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 95669054717996) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026805) (lf 131955758268502) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 84671925010446) (lf 6510338141) (lf 6510338141)) (node (lf 9335178535360133824700) (lf 7231970441589584003104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552483) (lf 138553766936676) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 78074452492296) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705543946405) (lf 8117459183229922230286) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 8191291207615796346916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3293521) (lf 8191291214212866113584) (lf 110511187370119)) (node (lf 33538124849165) (lf 131954818400286) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810573) (lf 8117206980551277395980) (lf 1810573) (lf 1810573)) (node (lf 61030076833839) (lf 108864268189756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635278472) (lf 3309953) (lf 8781695123058330501190) (lf 828750302635278472)) (node (lf 103916265447589) (lf 1135039059036438572) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 140746884644876) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 8117360110635189665818) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 16107552814) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 8265105231896812109908) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 7231817309306648477710) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824383) (lf 8781541979780278698016) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412490009117514285188) (lf 963880281621315608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728417) (lf 129751499767816) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777123) (lf 8781650056275731136526) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162395) (lf 9445795905419894161444) (lf 3162395) (lf 3162395)))) (node (node (node (lf 147337511018506) (lf 3342687) (lf 9445615774628938547260) (lf 147337511018506)) (node (lf 1433647) (lf 131954818482216) (lf 1433647) (lf 1433647)) (node (lf 22549241934) (lf 127552744914956) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 114362497499206) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102265051635858) (lf 123155503644696) (lf 8781695135152958406748) (lf 102265051635858)) (node (lf 4362543157) (lf 131954818629690) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8117450174931155845132) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 9445624763136495632410) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756950164884652056) (lf 125357211287616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 9371954913417183887446) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005126304) (lf 8560027918612425900046) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926889394241) (lf 96768029491236) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515783) (lf 8264898035527627112476) (lf 15503515783) (lf 15503515783)) (node (lf 1459221260487139394) (lf 108860778528776) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621361843598311524) (lf 129752707727386) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359023) (lf 108864805060676) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 129755526299716) (lf 155655)) (node (lf 26940786663433) (lf 900814493943431196) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495621) (lf 129751499767816) (lf 13490495621) (lf 13490495621)) (node (lf 128108608659657) (lf 103364830920736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961448981879698046982) (lf 3408231) (lf 8560280145480326545468) (lf 9961448981879698046982)) (node (lf 61027123585039) (lf 8265105207707556298792) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948553) (lf 84671790792716) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 130855172161606) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 51129505521691) (lf 94568469331996) (lf 8707908159957497610334) (lf 51129505521691)) (node (lf 3825541145) (lf 1117002671636545600) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 9445615748240659480588) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114833147) (lf 8781641055673546145818) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 14228717652) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 1117024664016584800) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 107761669537806) (lf 15504023779) (lf 15504023779)) (node (lf 14167680481138641207360) (lf 120957285662756) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 122060555403356) (lf 13221798021)) (node (lf 92919941079177) (lf 8265006121918684200988) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 8707745983091911983112) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 120957285662756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3285391) (lf 8560280149878373056580) (lf 1237015)) (node (lf 1071961176664227982) (lf 9297996777246626889772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 8191075021639542636556) (lf 7852433477) (lf 7852433477)) (node (lf 8892402629997261095088) (lf 140752387571806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990895282853224602) (lf 123155906297886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1414197357364871227) (lf 963886881912307796) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 105785658228184424395685918) (lf 9445723834631716569100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768189) (lf 120957017227296) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 76974940848136) (lf 17114341567) (lf 17114341567)) (node (lf 107598678058756990325784612) (lf 7231970431693979353102) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9482770506747171700928) (lf 8117450188125295378468) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 7305793455477668479024) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 1117024659453181980) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 647179) (lf 8781695088973470040072) (lf 647179) (lf 647179)) (node (lf 139104396091621) (lf 2097280) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910025) (lf 3391869) (lf 8781587036667273412678) (lf 1677910025)) (node (lf 132503030833321) (lf 8412670155297269645356) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272597) (lf 9445471633052583362572) (lf 6510272597) (lf 6510272597)) (node (lf 8389566565) (lf 8560027925209495666714) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 116559775957036) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 131956429357152) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 103363622961166) (lf 8657838175) (lf 8657838175)) (node (lf 14093889002893577404478) (lf 7305793446681575456800) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 99517413531813) (lf 17047617662) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 8117206978352254140424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9003074083391570215076) (lf 8191291195521168441358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 8191345250811324891172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309476966532) (lf 3277145) (lf 8781641067768174051376) (lf 756688309476966532)) (node (lf 103915728511141) (lf 8264916056523206393896) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 84671790792716) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 129754989428796) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 50031738740763) (lf 1144019866924638272) (lf 8191345275000580702288) (lf 50031738740763)) (node (lf 134152768102564) (lf 1008916279371497518) (lf 134152768102564) (lf 134152768102564)) (node (lf 6376087635) (lf 8191147079233580695564) (lf 6376087635) (lf 6376087635)) (node (lf 2039929) (lf 8117414153830718210074) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 16107601972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 8412724220483030745172) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 8117288046444081840142) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153061708313116862) (lf 8560280130087163756576) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3154452519) (lf 8265096191712208519192) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 8117288043145546956808) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 9445795893325266255886) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277089) (lf 120958090969136) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 9518817198302440800262) (lf 3391797) (lf 120959567364166) (lf 9518817198302440800262)) (node (lf 57727649128485) (lf 9150359765465805717532) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 120957017227296) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81605370723245044522893318) (lf 3228009) (lf 8781695117560772362300) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 9150593959243499175976) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 7305604284502109274124) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 127557308317776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537319477261) (lf 13423050780) (lf 9445804952201567518828) (lf 33537319477261)) (node (lf 12416622761) (lf 1080987068756918336) (lf 12416622761) (lf 12416622761)) (node (lf 15101304989) (lf 8707754992490189996044) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 8781713113267584204826) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 15436677222) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 122055320911886) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 130852890460196) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 140752253354076) (lf 1543577607)) (node (lf 128104447402121) (lf 1008916278163537948) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 8191246156226359771144) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 130852890460196) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3424627) (lf 8560289157077627813956) (lf 5838725143)) (node (lf 35737416622121) (lf 1080969475228434476) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714497220) (lf 9445453618654073847820) (lf 134154714497220) (lf 134154714497220)) (node (lf 1007715) (lf 130857722298476) (lf 1007715) (lf 1007715))) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 131955624050772) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 9445732841830971326476) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 130852622024736) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29140078370853) (lf 16107962464) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 7305541231908302716936) (lf 12819226783) (lf 12819226783)) (node (lf 125909316706469) (lf 7305793436785970806798) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482761497348356702400) (lf 8117459195324550135844) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 1810641) (lf 5903597691702104670220) (lf 1810641) (lf 1810641)) (node (lf 16175177901) (lf 114361021104176) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 8781641079862801956934) (lf 10330428900450345598984)) (node (lf 8855301943827497320616) (lf 1080987067414741036) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272537) (lf 108861046964236) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 108861986488346) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326799) (lf 126455380754476) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 131956697792612) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 120955809267726) (lf 70925010329633) (lf 70925010329633)) (node (lf 14093884496544365527102) (lf 8707745996286051516448) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 1114120) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 8191345238716696985614) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162383) (lf 8560289139485441769508) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900812294652502150) (lf 3244381) (lf 9445732861622180626480) (lf 900812294652502150)) (node (lf 130304812916909) (lf 8265006128515753967656) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 96766418878476) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 114362363281476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421711769747) (lf 1144037459110920203) (lf 9445732879214366670928) (lf 87421711769747)) (node (lf 1515687) (lf 9298023803242437673012) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 7231970430594467725324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 8117450182627737239578) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 53328528793629) (lf 116560715481146) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 1080989269122383956) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490593) (lf 6493992582353198022670) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 8560289137286418513952) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11745435815) (lf 9150548914451132366872) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 8560027915313891016712) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071984270166769830) (lf 96767358402586) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3375401) (lf 107764756545596) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 130855172161606) (lf 1204359)) (node (lf 57727649128457) (lf 9150368772665060474908) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 8707655911099364409352) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 130852622024736) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11678236815) (lf 3244397) (lf 8117459212916736180292) (lf 11678236815)) (node (lf 131403519221903) (lf 9150620980841263448104) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 8781343810401557757964) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 122060555403356) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 1080989267780206656) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 8191291194421656813580) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 8117306070738196004896) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454617) (lf 17047289982) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 1135039062794535012) (lf 4228341807) (lf 4228341807)) (node (lf 64328745951333) (lf 140747018862606) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358904001) (lf 7305703376888051138596) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 140752387571806) (lf 2617368583)) (node (lf 101716168319113) (lf 8265096193911231774748) (lf 101716168319113) (lf 101716168319113)) (node (lf 936859236700815496) (lf 8560280116893024223240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 1605700) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3408249) (lf 8707908145663846449220) (lf 14429659287)) (node (lf 1369129474381414440) (lf 954873083708735532) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151175) (lf 7231862344203410636812) (lf 5839151175) (lf 5839151175)) (node (lf 2007251) (lf 6936696432321592819738) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165839) (lf 126455112319016) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261210) (lf 1008923977697722454) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1144037465621446814) (lf 8781713105571002810380) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131228) (lf 8117360113933724549152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348923201055662114) (lf 126459138850916) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356260897) (lf 8707493781512778776584) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108474179749) (lf 8707745986390446866446) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 3211601) (lf 8560181059691454447664) (lf 1188972293469052934)) (node (lf 33538393350157) (lf 8486276979910565527582) (lf 33538393350157) (lf 33538393350157)) (node (lf 1941701) (lf 6936615359831718608908) (lf 1941701) (lf 1941701)) (node (lf 1135039063399366828) (lf 129754184122416) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 87971199107208) (lf 3441023) (lf 8781650087062056714310) (lf 87971199107208)) (node (lf 1080969475564863656) (lf 9150611975841031946284) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120868889) (lf 127552744914956) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 129752707727386) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014032031887) (lf 13423198254) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 136355549610104) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 130851414065166) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 8191246169420499304480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229436549) (lf 8412490000317058220056) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 114358336749576) (lf 141300197728441) (lf 141300197728441)) (node (lf 13208364209916567371814) (lf 9445723835731228196878) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3326223) (lf 8707908128071660404772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 221195) (lf 3162463) (lf 8117450201319434911804) (lf 221195)) (node (lf 1062952877965025420) (lf 1008916278968844328) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 114358605185036) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341934) (lf 129755526299716) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 837756402579759250) (lf 13423018008) (lf 8781650099156684619868) (lf 837756402579759250)) (node (lf 1368215) (lf 7896161325630509187124) (lf 1368215) (lf 1368215)) (node (lf 68725718605853) (lf 8707709956493916209164) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754200461496) (lf 8117459189826991996954) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 53328528777241) (lf 138550948364346) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472885) (lf 8486511197877514797142) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564942032) (lf 7674584203072756809742) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023611969) (lf 9445777888822361391136) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503515811) (lf 9371954879332323426328) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 96766150443016) (lf 680003) (lf 680003)) (node (lf 57731273498665) (lf 114359544709146) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522857) (lf 127555966140476) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9463472261) (lf 3359035) (lf 127557308317776) (lf 9463472261)) (node (lf 89464347790445215167578120) (lf 9297969746852769595420) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 126457260597382) (lf 7674728314962298044424) (lf 126457260597382) (lf 126457260597382)) (node (lf 136905372803273) (lf 103365099356196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 3162479) (lf 8781541999571487998020) (lf 10403111059)) (node (lf 1071961176731410598) (lf 6862999537914772619308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933445) (lf 6936696424625011425292) (lf 5704933445) (lf 5704933445)) (node (lf 132506789224625) (lf 140752253354076) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121508719730843) (lf 139648446742556) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 1144046259633373248) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 8191345237617185357836) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 103364830920736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453079196) (lf 136353669906516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 1144050660901109880) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 8191147080333092323342) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751809) (lf 8781442902787499622436) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 130857722298476) (lf 9597689991)) (node (lf 128105521225897) (lf 9150593952646429409308) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044949476249731208) (lf 8707863076682223829000) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1639370194860933164) (lf 1818718) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429708439) (lf 3539321) (lf 9445795923012080205892) (lf 14429708439)) (node (lf 106114751783081) (lf 131954818514988) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 8191093036038052151308) (lf 122609976533143) (lf 122609976533143)) (node (lf 137455329886418) (lf 6493992588950267789338) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 86441664369572614550798358) (lf 98967589650476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 1117010368754810966) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 87970459942926) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 7305757417884556427296) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063587) (lf 16108011622) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567457) (lf 6493893499862860808200) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074085041039229124) (lf 8191246159524894654478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 8707800048277673082928) (lf 92919001325701)) (node (lf 59927477723173) (lf 9150539910550412492830) (lf 59927477723173) (lf 59927477723173)) (node (lf 1941645) (lf 8190993956846249820172) (lf 1941645) (lf 1941645)) (node (lf 69826438291503) (lf 114361826410556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165808427144) (lf 1638411) (lf 9445777909713082318918) (lf 101165808427144)) (node (lf 134702591025317) (lf 1144046258291195948) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248956272664) (lf 7231916387398939181068) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547861) (lf 8560081968405024210970) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592719) (lf 102266661453876) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 8412679184486756958292) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 7305604285601620901902) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 9445624766435030515744) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526037914533249156) (lf 1008916277895102488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 130851011411976) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 9445732842930482954254) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195163) (lf 103365904662576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1206988891270258698) (lf 3514795) (lf 8117459208518689669180) (lf 1206988891270258698)) (node (lf 26941189316623) (lf 1117002670025932840) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 129751768203276) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107217) (lf 120959567364166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102265185853586) (lf 126454038577176) (lf 9445777921807710224476) (lf 102265185853586)) (node (lf 3825639465) (lf 9150539925943575281722) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 8191237151226128269324) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 8781587012478017601562) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756967207516225564) (lf 16107700288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 1080989269256601686) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 8707601871202370748430) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926620958785) (lf 103365099356196) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8486285992611741450374) (lf 1080956280014962716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 178126521409602) (lf 114358336749576) (lf 178126521409602) (lf 178126521409602)) (node (lf 1621353597059760168) (lf 130852219371546) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440943) (lf 114362363281476) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286727) (lf 3244337) (lf 130855037943876) (lf 286727)) (node (lf 57727112241161) (lf 7895981168451274506268) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 130851011411976) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 107762877497376) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9961593097067773902854) (lf 3457383) (lf 8781641074365243818044) (lf 9961593097067773902854)) (node (lf 11142112670088899641358) (lf 9150548923247225389096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16175079633) (lf 6493947545257412608012) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 140750776959046) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 33537051025421) (lf 98966515908636) (lf 8781695136252470034526) (lf 33537051025421)) (node (lf 8120639529) (lf 1144024269400817728) (lf 8120639529) (lf 8120639529)) (node (lf 15101305045) (lf 8117459182130410602508) (lf 15101305045) (lf 15101305045)) (node (lf 16980598971) (lf 9445723842328297963546) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954589) (lf 14362935382) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298010295745849426076) (lf 1135039062526099552) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 108861181181966) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002361) (lf 122056797306916) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 882795696314450053) (lf 3375425) (lf 127558113624156) (lf 882795696314450053)) (node (lf 128104447402149) (lf 9150449837458353291292) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 8781532959386884407304) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 122056797306916) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080579607) (lf 3309935) (lf 8707854102468317904964) (lf 2080579607)) (node (lf 1450033) (lf 900825490133614636) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 8560009903114404757516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464107209818288) (lf 129757942218856) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8117414157133615939724) (lf 136350046027806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11585104751533025091610) (lf 1008922878186094676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202833862871) (lf 8560289126291302236172) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 122056528871456) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 124255955353763) (lf 139652339056726) (lf 124255955353763) (lf 124255955353763)) (node (lf 12819325103) (lf 6493884492663606050824) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 7305757407988951777294) (lf 128108474425541) (lf 128108474425541)) (node (lf 9482770506747171569856) (lf 8191237164420267802660) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8117450194722365145136) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 1135039057962696732) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876635) (lf 8781713103371979554824) (lf 876635) (lf 876635)) (node (lf 16175177957) (lf 103365904662576) (lf 16175177957) (lf 16175177957))) (node (node (lf 31338296188937) (lf 3416479) (lf 8191345269503022563398) (lf 31338296188937)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885333) (lf 96766418878476) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 8781388854094412939290) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 117659287601196) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 1117015866312949856) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 107761669537806) (lf 6510338081) (lf 6510338081)) (node (lf 14093889002893577273406) (lf 8117450185926272122912) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 95119098552453) (lf 138555109113976) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 84671522357256) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041038983332) (lf 8707800029585975410702) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260685) (lf 8560280132286187012132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 900803497552822404) (lf 3391835) (lf 8560289146082511536176) (lf 900803497552822404)) (node (lf 97318390243469) (lf 8412490009113151242280) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 87970325725196) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 130854501072956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 123158724870211) (lf 8560280156475442823248) (lf 85232590831888008332066826)) (node (lf 134153036538020) (lf 131954818531374) (lf 134153036538020) (lf 134153036538020)) (node (lf 8255168603) (lf 8560081960708442816524) (lf 8255168603) (lf 8255168603)) (node (lf 8658034793) (lf 8560136011600552755226) (lf 8658034793) (lf 8658034793))) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 1080987070099095636) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 8191075022739054264334) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555359906676926) (lf 8707854082677108604960) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6912548903) (lf 8412670144302153367576) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 90169080578056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 9445804900524521013262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 122057602613296) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 122059079008326) (lf 1106053)) (node (lf 31338833158153) (lf 9297933718055750565916) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504854511682) (lf 8117360100739585015816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915977) (lf 122056528871456) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911367) (lf 3309929) (lf 9445777904215524180028) (lf 96217938911367)) (node (lf 131403519221927) (lf 9298167911833444024360) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 8117261023746805940236) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 129756331606096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129505521677) (lf 116558702215196) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 9150593972437638709312) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 8781541968785162420236) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889607277) (lf 90170691190816) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677893785) (lf 1966280) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 59930430972003) (lf 127552879132686) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358969569) (lf 140748495257636) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 127558247841886) (lf 2617319431)) (node (lf 101716705222821) (lf 131954818383900) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 9445624753240890982408) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 140748495257636) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893331) (lf 3473779) (lf 8707863109667572662340) (lf 10268893331)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364932) (lf 90169349013516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1666398940121808978) (lf 140753327095916) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 18144022454287) (lf 13423149096) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528610971) (lf 1117009269243183188) (lf 138001528610971) (lf 138001528610971)) (node (lf 139653010940118) (lf 8707908114877520871436) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304224653501) (lf 140748226822176) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 7674476113383164837896) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 8117450176030667472910) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195139) (lf 8191246171619522560036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3260747) (lf 8781532981377116962864) (lf 1122313)) (node (lf 33538393350181) (lf 7822176178857304195102) (lf 33538393350181) (lf 33538393350181)) (node (lf 1941713) (lf 6051171644292049518604) (lf 1941713) (lf 1941713)) (node (lf 16980484325) (lf 120958090969136) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520954929289) (lf 3359103) (lf 9445723866517553774662) (lf 88520954929289)) (node (lf 1080961229026328744) (lf 9150593961442522431532) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120885273) (lf 114358605185036) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 114359544709146) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365609119) (lf 16107536428) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 1117018065336205412) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 122055320911886) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 8781532972581023940640) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905424130181) (lf 8264843990133075312664) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744801) (lf 96766150443016) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 8560280120191559106574) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 8707863092075386617892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652502148) (lf 3277149) (lf 8707908134668730171440) (lf 900812294652502148)) (node (lf 103915460010125) (lf 9150449844055423057960) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 103363488743436) (lf 7449862223) (lf 7449862223)) (node (lf 139654084813030) (lf 120959433146436) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 102815008792731) (lf 1144037459110920259) (lf 8781713142954398154832) (lf 102815008792731)) (node (lf 1515671) (lf 954873084245606452) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 7305757406889440149516) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 8560172040397571784730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 9298185950421209350228) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 6936714440123032567822) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841345) (lf 8707863089876363362336) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342766215) (lf 8486511163792654336024) (lf 11342766215) (lf 11342766215)) (node (lf 9445602263833815416992) (lf 8707601867903835865096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071983720075411622) (lf 103364428267546) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408169) (lf 108864268189756) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 140750776959046) (lf 1335431)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 7305757404690416893960) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388489) (lf 140748226822176) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95668115988614) (lf 3260781) (lf 8191246189211708604484) (lf 95668115988614)) (node (lf 131403384938639) (lf 1117024660258488360) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9445426597056309575692) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 127558113624156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638235) (lf 16107405340) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 1080990367291850816) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 8560226075896518934540) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 8191093047033168429088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 864779649745649816) (lf 123159530176596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341791) (lf 1144046262049292388) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 7231916388498450808846) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358772929) (lf 8117360116132747804708) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 129757942218856) (lf 4764852231)) (node (lf 128105521160357) (lf 8265105201110486532124) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 8707854069482969071624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930565189677) (lf 1622086) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546515) (lf 3424633) (lf 8781695121958818873412) (lf 10671546515)) (node (lf 97318524526761) (lf 963880282963492908) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376054855) (lf 7305649320498383061004) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 8117288053041151606810) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 16107503656) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705688218) (lf 1026938376207237206) (lf 137451705688218) (lf 137451705688218)) (node (lf 139652943757470) (lf 9445795892225754628108) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445872513900345000124) (lf 8560081971703559094304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927599102173218) (lf 16107995236) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 70922862583857) (lf 8781280757807751200776) (lf 70922862583857) (lf 70922862583857)) (node (lf 134706081079461) (lf 8781532962685419290638) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 9445624768634053771300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 145138219417609) (lf 3244369) (lf 8707755012281399296048) (lf 145138219417609)) (node (lf 59927477755949) (lf 1080958479172468766) (lf 59927477755949) (lf 59927477755949)) (node (lf 1613965) (lf 7231763265011608305676) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 140749300564016) (lf 1957999) (lf 1957999))) (node (node (lf 101165808427158) (lf 3539327) (lf 9445732873716808532038) (lf 101165808427158)) (node (lf 1482805) (lf 1080990365949673516) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 129751768203276) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 130852219371546) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 116559910174766) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 138554572865660) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 140747018862606) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 8560181050895361425440) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 9150359763266782461976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 120955406614536) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208337187768711561254) (lf 8560289127390813863950) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3391763) (lf 8781695104366632828964) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1155085) (lf 3277151) (lf 8560172059089269456956) (lf 1155085)) (node (lf 1062952877763625100) (lf 1026930677478359080) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184724396580942) (lf 120955675049996) (lf 184724396580942) (lf 184724396580942)) (node (lf 139654017630382) (lf 130855037943876) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 86871888846994) (lf 116558433779736) (lf 9445732885811436437596) (lf 86871888846994)) (node (lf 104465954029718) (lf 9150620987438333214772) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725987057749) (lf 8781496932788888633356) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905574121656) (lf 8191246166121964421146) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 53330676293661) (lf 13423345728) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 1080987070233313366) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714698912) (lf 8117306060842591354894) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926889590881) (lf 8781713116566119088160) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745419399) (lf 1080990364607496216) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 103363220307976) (lf 811075) (lf 811075)) (node (lf 66527500754985) (lf 120956614574106) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440941) (lf 129754989428796) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 11074084997) (lf 3391803) (lf 129756331606096) (lf 11074084997)) (node (lf 89464347826474012186542088) (lf 7084387479601361141788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 126458200121478) (lf 8117450172732132589576) (lf 126458200121478) (lf 126458200121478)) (node (lf 136905372803241) (lf 107763145932836) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161207443) (lf 3211631) (lf 9445624786226239815748) (lf 14161207443)) (node (lf 1071953480082833550) (lf 7084360466799689891884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995625029) (lf 7231844329804901122060) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419117745) (lf 127558247841886) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 103914654638221) (lf 13423067166) (lf 103914654638221) (lf 103914654638221)) (node (lf 9150449853405299277976) (lf 9298276011418640646208) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 8560280119092047478796) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 107762877497376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008911880453079192) (lf 138552693194836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 1144052859924365436) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918533) (lf 8560081961807954444302) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303956250817) (lf 8117414159328276348964) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 140753461313646) (lf 10134560903)) (node (lf 128104984289417) (lf 9298167905236374257692) (lf 128104984289417) (lf 128104984289417)) (node (lf 647235) (lf 8781650052977196253192) (lf 647235) (lf 647235)) (node (lf 1639378441399517228) (lf 1900648) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429642887) (lf 3187075) (lf 9445804930211334963268) (lf 14429642887)) (node (lf 132503030849705) (lf 1117002670294368300) (lf 132503030849705) (lf 132503030849705)) (node (lf 122060220809366) (lf 8560027917512914272268) (lf 122060220809366) (lf 122060220809366)) (node (lf 2007157) (lf 7674584209669826576410) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615255) (lf 102266124582956) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 1144031966519083094) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 90169483231246) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8117414157129253093408) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130211) (lf 136354877866086) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 6936615357632695353352) (lf 70922862469153) (lf 70922862469153)) (node (lf 9003074085041039229092) (lf 8707754993589701623822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 8707800041680603316260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370117) (lf 3162451) (lf 8191345257408394657840) (lf 110511187370117)) (node (lf 59926403915789) (lf 9371909846634584522782) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298741900) (lf 8559928838321111941132) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13503584176538450182222) (lf 120958896275516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 14362001475) (lf 8781713137456840015942) (lf 1269787)) (node (lf 134702859460773) (lf 9298276000423524368428) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956256280) (lf 7305703363693911605260) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547829) (lf 8707655920994969059354) (lf 16443547829) (lf 16443547829))) (node (node (lf 7010483411371519295630) (lf 105565196386356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 9150548947436481200212) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 8117261024846317568014) (lf 8657838113) (lf 8657838113)) (node (lf 1153061709118554334) (lf 8560226086891635212320) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 8412526040113556504708) (lf 131954818351128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 140746616209416) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 8707908115977032499214) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440927) (lf 107763951239216) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1206988891270258698) (lf 3391845) (lf 8191246184813662093372) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 7896161319033439420456) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580942) (lf 130851279847436) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 122059079008326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 16107372568) (lf 8781713149551467921500) (lf 1286173)) (node (lf 4362543145) (lf 954873085050912832) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 8560172032700990390284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 9445669799132769419290) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225560) (lf 136352327729216) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7084401006900703232156) (lf 1080989269927690336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214430625952) (lf 8781388847497343172622) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 14167680482238421467232) (lf 107763145932836) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 178127595151426) (lf 120955406614536) (lf 178127595151426) (lf 178127595151426)) (node (lf 1621361843598311464) (lf 140747824168986) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3457327) (lf 120959433146436) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548871) (lf 3309873) (lf 140750642741316) (lf 548871)) (node (lf 31339370061861) (lf 8264916049926136627228) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369674949) (lf 140746616209416) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803303) (lf 108862389141536) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593105863866925062) (lf 3539303) (lf 8560289152679581302844) (lf 9961593105863866925062)) (node (lf 11142328850567662002214) (lf 8412724196293774934056) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 132506252353737) (lf 6936669403027247153164) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 120960238452816) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129237069837) (lf 102265050841116) (lf 8781713150650979549278) (lf 51129237069837)) (node (lf 8120639513) (lf 1080980471687053376) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 8191246158425383026700) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 8560289133987883630618) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 15034024032) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 1144046261780856928) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 114358739402766) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002337) (lf 127554355527716) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3408193) (lf 129757136912476) (lf 1105927)) (node (lf 97318121824393) (lf 9298023790048298139676) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 9445615746041636225032) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 127554355527716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1677910023) (lf 3482023) (lf 8781641078763290329156) (lf 1677910023)) (node (lf 26941189365801) (lf 8265006130714777223212) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960574963908) (lf 8707583855704349605900) (lf 120960574963908) (lf 120960574963908)) (node (lf 9445818464106941382832) (lf 130857453863016) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990895282651873420) (lf 138549069316126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105016045559963) (lf 1026937276695609428) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 8707863078881247084556) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 127554087092256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 6936606350433440595976) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 8117414147233648443406) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770506746634698944) (lf 8707745998485074772004) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8191237171017337569328) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 1144046257217454108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12175328519692063621130) (lf 9445795890026731372552) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980517101) (lf 107763951239216) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797321) (lf 3441021) (lf 8560280150977884684358) (lf 2214797321)) (node (lf 132504104607913) (lf 8412724198492798189612) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167513) (lf 103363488743436) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 9445471640749164757018) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326807) (lf 123156845821996) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 1135030264822464608) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 108861181181966) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186097745982) (lf 8191237162221244547104) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125905692598437) (lf 139654620758136) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 87970057289736) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8781587005880947834894) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8707854084876131860516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812293645844612) (lf 3178845) (lf 8707863098672456384560) (lf 900812293645844612)) (node (lf 130304007577765) (lf 7822257249148155150376) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 90169349013516) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 140750105870396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957989897477251082) (lf 16107765827) (lf 9445723872015111913552) (lf 85232590957989897477251082)) (node (lf 1396149973103722518) (lf 7084387492795500675124) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6376087579) (lf 8707655913298387664908) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710125199416) (lf 8781496940485470027802) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18144022470681) (lf 105565599039546) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665309) (lf 9150593983432754987092) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490641) (lf 8707583856803861233678) (lf 141302345490641) (lf 141302345490641)) (node (lf 2105473) (lf 8781641058972081029152) (lf 2105473) (lf 2105473))) (node (node (lf 6912598055) (lf 9150539907251877609496) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545760) (lf 6493992579054663139336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071984270166999206) (lf 87971265249306) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3227941) (lf 127555160834096) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 127556637229126) (lf 1204357)) (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664488512300269574) (lf 8191147077034557440008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 127554087092256) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10604372102) (lf 3178861) (lf 8781713131959281877052) (lf 10604372102)) (node (lf 105015240155279) (lf 1080989266169593896) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 8191048000041778364428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057856689) (lf 130855843250256) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51131384602653) (lf 117658213859356) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 9445624755439914237964) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 7231862355198526914592) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863938201) (lf 16644636792) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 1080990369707769956) (lf 4362592287) (lf 4362592287)) (node (lf 57731139264581) (lf 129751902421006) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358969537) (lf 6936768495413189017636) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 129757271130206) (lf 4764803079)) (node (lf 97318121808009) (lf 1135017067730141212) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 8707800026287440527368) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960547) (lf 1441840) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671562903) (lf 3539315) (lf 8781650085962545086532) (lf 10671562903)) (node (lf 1369121227842879528) (lf 9298023798844391161900) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184283844) (lf 6493992581253686394892) (lf 134155184283844) (lf 134155184283844)) (node (lf 2056437) (lf 140753461313646) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 123156577386536) (lf 34636831121435) (lf 34636831121435)) (node (lf 104466222637210) (lf 1135023667752697940) (lf 104466222637210) (lf 104466222637210)) (node (lf 123160269340830) (lf 8781695091172493295628) (lf 123160269340830) (lf 123160269340830)) (node (lf 141304224522429) (lf 7231916398394055458848) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 8190984947447971807240) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644037) (lf 8191237152325639897102) (lf 134705812644037) (lf 134705812644037)) (node (lf 3252619) (lf 8560181053094384680996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 145137145552902) (lf 3342667) (lf 8117459201921619902512) (lf 145137145552902)) (node (lf 26941055082509) (lf 8264898036627138740254) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712269) (lf 78074720927756) (lf 1712269) (lf 1712269)) (node (lf 15906676909) (lf 122057602613296) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715631349897) (lf 3383707) (lf 8560289158177139441734) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 9298167914032467279916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120967253) (lf 120955675049996) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 120956614574106) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 136350985551916) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 131956832010342) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 127552879132686) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 9445615759235775758368) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 99517413499013) (lf 900814493674995736) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 107761266884616) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 8707854072781503954958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244303) (lf 8781650068370359042084) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3293533) (lf 9445795912016963928112) (lf 106507)) (node (lf 130304812884133) (lf 9371810772940340330536) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 107761535320076) (lf 6375989263) (lf 6375989263)) (node (lf 131957436235950) (lf 122058944790596) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 102814874558611) (lf 85772107743256) (lf 8560289170271767347292) (lf 102814874558611)) (node (lf 1564839) (lf 1008916279774150708) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 8117414146134136815628) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754200461544) (lf 8781532969282489057306) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 53330676293663) (lf 16107651130) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 1135039061720793172) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474209) (lf 7231862345302922264590) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 8781650066171335786528) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503532199) (lf 1080987066072563736) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 8781388844198808289288) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 107762474844186) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 120958896275516) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 120960238452816) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 6862999529118679597084) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 126458200129735) (lf 8117414143935113560072) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789388457) (lf 1343524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812127763) (lf 3309933) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 131404458745999) (lf 9298275998224501112872) (lf 131404458745999) (lf 131404458745999)) (node (lf 117661972979858) (lf 87970325725196) (lf 117661972979858) (lf 117661972979858)) (node (lf 141303419314385) (lf 129757136912476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 121506840682651) (lf 136349911810076) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 1117024661869101120) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451415) (lf 8707800028486463782924) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889361469) (lf 8781388857392947822624) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008894837821505688) (lf 125358553464916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341883) (lf 1117024664419237990) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 7305703364793423233038) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751857) (lf 8191147092427720228900) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 130857453863016) (lf 4764917767)) (node (lf 128104447385737) (lf 8412724189696705167388) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 8781641045777941495816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429613) (lf 1704016) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3449251) (lf 9445777908613570691140) (lf 14429642899)) (node (lf 106114751783085) (lf 1008916279237279788) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 7674584201973245181964) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 8560009910810986151962) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 136350717116456) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 1035945575461994582) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 9445804899425009385484) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 8781442900588476366880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927599370608674) (lf 136354743648356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738221944865) (lf 78074452492296) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497435301) (lf 9445615749340171108366) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 8117504231320823922724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 8117504237917893689392) (lf 92919001325703)) (node (lf 59926672416781) (lf 954873082769211422) (lf 59926672416781) (lf 59926672416781)) (node (lf 1941725) (lf 7305550241306580729868) (lf 1941725) (lf 1941725)) (node (lf 69826438324327) (lf 107764756545596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101165338640520) (lf 3277185) (lf 8707908146763358076998) (lf 101165338640520)) (node (lf 11363716799950966136868) (lf 1117024660526923820) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1549304248956272724) (lf 130851279847436) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549845) (lf 140747824168986) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592731) (lf 123156980039726) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 139654084493438) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 6051225688587089690638) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 8707755003485306273824) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526040113757855906) (lf 954873082366558232) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 127552476479496) (lf 141300197728433) (lf 141300197728433)) (node (lf 13208364209366475784230) (lf 8707863079980758712334) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3424537) (lf 9445777891021384646692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 147336437276682) (lf 3318163) (lf 8781532987974186729532) (lf 147336437276682)) (node (lf 8707709976289488437388) (lf 1035937876733116456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184724396580942) (lf 122055186694156) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107241) (lf 140750642741316) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102265185861787) (lf 117657945423896) (lf 8707908158857985982556) (lf 102265185861787)) (node (lf 1515577) (lf 1080969476167958586) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 7305793435686459179020) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754200363192) (lf 8707755000186771390490) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10625612834976808796184) (lf 123158187999296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 9150593984532266614870) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 8191093037137563779086) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 9445795903220870905888) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503581351) (lf 6346391615862070296604) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 107761266884616) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 122056126218266) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457325) (lf 130854501072956) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221568645) (lf 3473723) (lf 130855843250256) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 9297996768450533867548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 8191237149027105013768) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 108862657576996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3244399) (lf 8560226106682844512324) (lf 14161240211)) (node (lf 1071961176731410574) (lf 9297969755648862617644) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241820741) (lf 7305631306099873546252) (lf 6241820741) (lf 6241820741)) (node (lf 9445818464107210014928) (lf 129757271130206) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 121508719763613) (lf 116558836432926) (lf 121508719763613) (lf 121508719763613)) (node (lf 34638710399003) (lf 9372062987713613070400) (lf 34638710399003) (lf 34638710399003)) (node (lf 105784551419033653416149022) (lf 8707854071681992327180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 108862389141536) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1008911880453062808) (lf 123159664394326) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 5239505895649074839560) (lf 12953575599) (lf 12953575599)) (node (lf 59930162274341) (lf 8707655914397899292686) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303419248833) (lf 8560136017098110894116) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 7305757426680649449520) (lf 11208302727)) (node (lf 128105521160329) (lf 9371954881531346681884) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 9445732839631948070920) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 1933420) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 8191291226307494019142) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 1144024268058640428) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211594469526) (lf 8707601870102859120652) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389599349) (lf 8117306067439661121562) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615247) (lf 105564659515436) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 1026943873765376096) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 1163278) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 8560136014899087638560) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499043) (lf 16644964472) (lf 99517413499043) (lf 99517413499043)) (node (lf 96716463925156082222497824) (lf 7231763262812585050120) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8707908163813707907236) (lf 9445624756539425865742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 8781587017975575740452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111941) (lf 3211609) (lf 8560280138883256778800) (lf 110512261111941)) (node (lf 59927477723149) (lf 8412724190796216795166) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 8707502790911056789516) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 122058407919676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 15033171979) (lf 9445795924111591833670) (lf 32437673631771)) (node (lf 103366442524836) (lf 9372062976718496792620) (lf 103366442524836) (lf 103366442524836)) (node (lf 6376104027) (lf 7674638245168773726220) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 7231970438291049119770) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104918) (lf 13423247412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 9298122900026426048596) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010214945) (lf 87970459942926) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153061709118554302) (lf 8781587015776552484896) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 8412526040113757855876) (lf 1117002668952191000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695649) (lf 7305604282303086018568) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 8781695092272004923406) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490079) (lf 108863462883376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 94568470126724) (lf 3457381) (lf 8560181066288524214332) (lf 94568470126724)) (node (lf 61026184060943) (lf 8265096200508301541416) (lf 61026184060943) (lf 61026184060943)) (node (lf 22549364817) (lf 140746884644876) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363561) (lf 127556637229126) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143888236557) (lf 136349643374616) (lf 9445795936206219739228) (lf 18143888236557)) (node (lf 4362543129) (lf 1008916280579457088) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 8707745985290935238668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833435) (lf 8191345245313766752282) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756967207516209176) (lf 138551351017536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697964) (lf 9150621011627589025888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 96766553096206) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421467200) (lf 108862657576996) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 26940786663461) (lf 6862963500321660567580) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295834821) (lf 122054918258696) (lf 14295834821) (lf 14295834821)) (node (lf 1621361843598295080) (lf 90170691190816) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3506479) (lf 122058944790596) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p36859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d8a925c04708c6029c2a6924b08a2156c9248f66a497029c231855b1e9a49260a5808ea48f36d42288dd0a48b225c43b87c700ed48ce91c8078814f43ac0539232a487098c16452418e36097c088863d247f448c03d523da44221ba91dc3cd07be0bd291cd1230c7946a612b9158911b084c49645d78122199c4c640a788a21184053858d8a9a156c7b040a788c21154228858d247e48f49208047246e48e4048808f05260a5491d804708c215340538c31244a007c21080cf00c916362a68d1a814f084c22f846108c611042a690f104ae01e48ac87c70f8221dc45f8897100e22343dc863b0566014402a858d071a029c01680c909aa0b9c2fe88192352175a920c46108ca15346e5523f88be11842a690c4a47b1184231854d21e548ee2a6905ca2b3084c8ac52398a9a43ba91bc5dd083e106a919c4611ffd43ae91990eb08ae114c9178679131948d62a68daca467115c229854d2457156485450eb88ae114c23090eb245548c643b8806a1d7115c229845f08ca14dc875922f0cf21d44298866d082636ac849814b0aaa3d0a917c4630a9a429a916c7510f4148ae2a690a0a1d7115c229846308ca14dc297852d0ea2429c6da855502963d32873c14b0a5d438e87190e70a82153487a50e7a1c6439c29c90eaa1c7150c2ac854f21c548a6890841aa44f019c032831701a948960a2814905e944360f2910ca447155423f522190ee225a011c0230811487e18b80d8a43b02dc25e51b3875246ca90dc319048d486618682e0a42f013c3e5c7cb117a1eda64ccc99020e3cca90ac2ed05d2058a909c02900f21f0445f87b9009d213e4278446a4230fbc23b83fb241f20c4429520d80f2482e23b92098f92208c42d5207874e0cba902c3a307c9480e03c87c300a2480645887ba8c370c5430d86f6a3ff1abc37951fd917e22428fdc31b227947e61d1879307d547de05780d4a3eb043476c48cd81be0c92412c825119e2332378c3190de147ce273813501c947c617883eaa3df06441f451eda3ba01e2418c8bf106147ae41d888ea3d30eb414c51e78da246328f2c3ef23bf477c03b51e38c3e45aa8f0c3ef00f2477e1fd91dd8f92208c41c51db907e22c43e7482b905620b4465481b919e206a8ecc3ab0531475e0838deea3ab07bc2f44827904e0efa8e8c39f23a1474e7378def026a35128e8c1eb05760a628e7c6190de147361d6866ea3970c441d182c707c944ce10c82e722661faa8e4c6d905c5471e2d881daa2db04ec173916d0fb9203e0888e608f671ecc40751c586e60c248e1c6d905c11fc645387f0a383325c6678103190522d645b88b4a37f0c2417051bd8d6a1cca8ddcded020e397239ac6d90e6946e63d9882aa36f3c0468e80ff1ec52216453888491531b4c18786f08f6b1ed445486aca36b160c2f4480b918a202a8d9c7070ec120463da881105cd46c641487ef916e1fba440c8cf110146be0fb86670bd51f5e3eb88b7105146b636686f0a35704346f351a98f66221a8d3c6dd05c546961d6876323470a3417a51a1a33e31940818c74a33f041c07f8e0aa33b1c1c35d519b9fd20974662519984be3f6a8cbc6fd0645447e383911ea32b06b410c429f9102233c3f5429d853a0bbc14f5193862e46424eac0ad01ad27464ea84cf13a1464605980d6a31f06840fd518d892212aa39dc141027a0bd239bc73b0d5e1cda8c5c0b32313124425e51878d9e27aa8c2c6b50b7937261c683c305ce44cc4124a6f83e6161c2f345c58d5e1adc25443ed87da374c2a68dc88b7f16fc35885c481b7127c6a540d381b60bb406943ed8ab2153c6e043e987da0ba41f44a6d94de29ac3b78a6ca3070c6436886f4a3032c5c5cc876d173545fe1d18760a2fb0c5c12343cb87ba0f2c17a517b906e17ec3d8c7b1111945e68a89177a2a645d64498833916220ca8b9c311048e45c617783e4a2df0c5437b485f906222fc42f516d916e20528b5c3190ded45a62ca8b9093e327c41788762a2cf0c4418b819c9113224445f8888895f12f41788760894f129c35984ae8ffb229c3fe4a85816a44824f8c4bd0d6e1d72124c1ef0bd5090e12182eb049127ae18c86f493cf459c4f389eb098627c2541c31b0ded2a0618d86f494ff29fc5428a8b09862a0253fd1691506131453f51698992133c53e516793c227a426289e293c3132426789e0a2cb07dc8b1c5830bcd458636786eea2bf02ec29583af22bb12f435b8760a2b7093c8acc07922af0abc401c7c1117e200a8aac08f0122019c03280bb07560c5c890515387de16541fe47af80f21f0c3d7883307f945462ca863aa29f1f148a6c8a310d9452e1f7859f07f945261078050a28f20dc3f4c8770fd1451601a914384fe44ea03cc06f00f14506104913f805e014289ec6cd0de544ee0388086a27300540089137847a019a89ac31307d520ee45e883aa267233c4085131873e0a8a897c22f00cd44b601a8086a25708dc0335129917a1f2a893c0cd05e9449645e87d8a247225c43b87c68fcf22c43f3512183de0bd2190c33b0641447e1d48334a23b06f40e68018a2370c4c0c680d4a23307dc2f64b97972e17cc54a511783de179a88ac4cf09aa132488a461183de184420985e883630be40d8834d05ad44564f28b5b222702cc25e5111847608a417a510f80921072886c57f0ba507160dc81c50031) (ReplayFast.packedGroup 6 0x11ac15288052596159c962c3e90e6e4b1494452cb8a621d441f4873712fe4b1638a871b1ba520161db8255054a48bc937856707d21cdc1db8255054a4a1494486810e2a1c6c87d880518714a1e2429284a4df22341f48531250e024a934c2551e164aec71a846b054a110496492cb258a0554092927507d21cdc9378a270c7a0ee49348caaa597110c2208c4b2482358a962d2c5258f159c44652c584aa0a941f4873724de294c65583b9251309cc557526f8e2a1c6c7b44f0ba57638d493792c908d611a4227812b25123dd46f08d3302aa3c2a944c12b0886110412a92c5258e05549448c60a58f095422092c70e3618f444b88770f8e1f6463e52c79a42025c78152c5888232a47b3871b25893c2e04b8f0aa4df4aec227926ea2031c5438d9100a4df4b2471a846908d6110c220926f18c23784944d2411ba149be96492bb1c6a11a493790fd1a6611a4221844923ca42e2937d2c91c6a11a49448255088210fc31e92c7112a32a469088a310da49ba944c255245e11a4152844308821c6c7b38d21186e0edc03d87c710ee225c403863b05620acc2c5827903fa082404a92891f914b2622592baa58f1104962d2690c794b0e63981111d0d20264118808a583066c0cb831307c94afe24886baa57b0c4c03152578bbe479e37682f490f7495c31e47e1802a07623efc87b0fbd1f66221807a812f04041db8443087e094c8f387c70f7e1f0443b88bd117e201c3ec87e105620acc07280e702ee078c1c9809706060a2295dce3508be38da95cc7510d0a49fc93c866d028e07dc91d52b78b2a1eba95ac55109fd10f621e83fb09ea26aa959c0af244d4ac60638054a55f04c4956c5452557031c0bc52a9887e127c23f92a789fe4a9643488529123224445f8852a54746a403c480584262012950c3e305e2035a402c3b7018e0acc40287bb91621eec02a529f8182067294ec1550249479624f91e4a47f1f143f1817ea2a3110c220923f22a14a6e29680bb097d4a660f5829aa52f0c6c17a529580760242949c03b0036019a948c85b0fcb208c3f2528f829649fa946c71721914a2e91d82f50dda1eaa944c00d002a09cc0ec50c387d209cc50050bfa1a6430c23690bea1a7118c23090d2a50f19a4942c27315554a0e24f854f09f94a061098050a4ff15ac446527d8eb614c293dc01d019e08cc03652798d0a49de3a88670a4eb1a141398a08a4e71b3439c52718e0a0cc2937c5510a0149b618983e2a4d714f42805269888648fa933c68524cb09cc4a652638296023c00980930ad2112c29883ad024e03ec930c7070661497e41187c8a4bb11946a351e78886479a3f1c8a30fc521a645f88688513205445b87fb0511205640a82e6a4b707f403152598ab611fa92bc89524ab453428052538ea2158c29852518aa611fa923c55f08fd49162ac847ea45f00ec04751e7821601ea8d4c7c91046216c23f4a53888248ca528ca510826294a8bdc5951a5d369e2ee86830cdd11768bd83fc87db192c3238386863f01dc3df87c1117a22fc3ec87b901ca000c02840a78ab6369c228831f08ca11cc1f680a71b4e11442a6845d063e011c92485591ed1369e2ac8da6a1d7047c0cf4da788ba0c7c23084651b6e42c4518855b1e9d28c602392488e8f1bac35d445d8a9a0c7c22f845d0ab2427222ec31f08be11442ac90cc863f029c18f845d0a9a114422f846308ca14dc8658db90ea214c40a5855b1ea1117618f80a708be118c23285371b56426c3a885310296156c7a1431f814e118c2328537063e14bc296875108ba36d40a5855b1e9911760538537063e14b43a8852f08a2156c3a3431f8ab648bc22880a723ce1174875846308ca0c7c3a3854d248e2006023808e8e8f118c232854d248e052c7b3431f88a2119429b87510a621d1c2a68801020a0c7a400c8011ac6055475a48018296050c6ae47478a9a369c0a58f3c863f10fc22185370ea214c4095924501ba1144230846308ca11042a6880104be18f403d87110f8e1efc43b88bd100e1f64073831f0ea2114403a87671002097c31e833f0e8e3c8c3a88451029636648d483e10d0e104c58048019eca052c6e7474785620acc13c81e30cea0a242098801105a23543a38b051462060c092522f88ca360c023808f014e052c2ad8f1ca3cf029c23184650a6e479c228845918aa34043a885310296156c64e51e7814e119429b91e708aa48bc91a87510a62052c926c54d2497156c7a251e788c6119429b85d70a9a34842ad875119422f8e0a58530911b1d4429845d78a9a316222ec0a721d6118c232853708e601d42a685d7248e1d44298852d249e02ec25b855b17c611746b18dcd1b9e0f640a691a9082a178c2f2841305ea1ca43d287a706320c6c8f38687178622346cc51e7803e01a2394c7230e521aea8d4d24f1b9a19d433682790d0e366412b915917863c3e020842108352f8e3a8852d08a21cbc6b083d9023e1e948f3850c8baf14dc05390eb0a9a11cc92587510a6214b40a5815902b6156c927804700ea14dc9268be308ba1cbc2eb841b0cea10ec13c8293052a3cbc17a83d30f4a0c6418d8063003a3c3c799c20b22b5175e02385d697c7011c2288f6517c6175e20985d6904b20941e04be388a2011c20d8675084209e41498be323523cca926d24d08a23d22927c67f0bba19b2926c45d246e)) (q (ReplayFast.packedGroup 6 0x231440e47f9919e1fe2439c87711b1219645188d690c7228c43148619162222a42ec8b110c120fe458883e891f22f424747d5917a1f52426c8bd1135212e45e88728d5b22bc356484991561ab2423c8ad0d5913ae43284ea891f21742474447909a111a40bc84b088d204e42484468fab211c22342e7902e0b9a3d6c81305cd02663ea809880171eb40055273822603d2896c46b00e244b230dc79d0c35473e24a921ca3970c648e751878f26472a0d8c6cb0361186630c91869143198429088a110eb228c43a526f8dca17fa934c8310f71499e37289bea4cb12d4223840f109222fc41e52638516463a452c28b05e916be43b88a48b4b16942d786baa4c31cfc33052418aca439a054c3db2119021e01a807107e21ee43e6883d009e01440428087081e02a41cc915183c641e23d7c25d0b3e1eba85fc0710f721f340278085212303040958196a11b00f4846508f87920a44168508d807e0bd2845c62b0cc141e6028804f060644ca817c5650a5d0a7e14f82189ef745d431d47bd90461ef23e4c7c91046216c23c4f6784ba3dea036c23d00d701ac006806c9ecb1c6c2804ee3805e312a0efc23505e9075e0ef801103ad3ace0228295012135960a782f4952f42fc233846921d108fe11f82f490330b9c416881890f71e9c93987a88fb722fc3ed47c18c52189c2c185ec812f10cc311407b9c6a11ac04b8d43012e38d43e0807b01fa025c95d887b089e03f4643844b152d321e0aa902e952f2a5c64d8c87020633ba54bca9701fe04347714a979e7a041c759489784ae331a03dc0971c6a119c03d8e5e911b084c02a47c188ce397a3a7c7b9088722fc3e0407ba576113c03d443d877a399a03dc097257638d415292c90e9e15a403d8f6704e6331c4a682571fe901ee2348443211e33d4842825700f6294c3e48823107210f23a7c097198e025c7fa825725760a943a7848524c91d3e95d844904ae38d404b92c90e9e0a944468737152e378c3408155024a24643ec9151112d2a5e12b8a96911b49d494e888c912f423438990828fb341cc38990788e9f11a4220908f19ea421412b87d90f8e1f2443b8823112e20e431e87132122159c21ec4690e264244224907722a2422c34b843c812f38d423584670e9e353495d844f012e1d3c95d8e3508d6112c6a58111189121b643688a31069025e95d844f1c6a11ac3a78d51012e38d43a7846b1ac9025e71a846b08d24aec04b874f1aa615a422592b91ec9359612a8c490886110403d87c710ee225c31e87151aa91d3e04b92bb1c6a119c3a780fd10f603f4227844b1aca440609f902f81ea3bfe009808e9acb359468d8109191d359608281111dfd21ee2b4814b245e065c0cd83130ad24644297474fa57638d4233874f205e113c43d4a998e3618f243dc46708d23a842258a9904aa119c6b28d1b1a56153c43d4d6584aa110c2208a5324821c5487a4a998d0a095454bc2a524c9200e109807910060aca3a7d2bb089e1d3a402ca97151a1dbc54c474fa576025c152874f04e63d9c6b2880512993d9e2b4814b1bc5359612a894c8e9f025c0a5809304f238d4234874f1aca34cc8858eb584a60ee46ebc07910060ac26b2c74f2576112c71a846904aa44046b2887b0a9e294c69b4d6594a63482403c27315b11d3e95d80970e9e052c2b485310f26201a3a7d2bb012e112c0a5808f00860114049922f0ad2122422485310a5e0eb43a784bf086e1acc39c928a900f498c0cd40979c6a11ac23380972592201c6e58dd71aca09540879260900f4b2404b92bb1c6a119c4038eb50216043c2278d1a9d6b3d84088844f1945201e95d844f1c6a119c04b92c925763ad440382551c6a119c04b92c925763ad41db82a51ece0fa44bd848304e62a927b3c2551c6a119c234809725924aec7b382a524cd49862a8887a9ecf110c22090f3220e49046944eb59ec23db42278441088649046514807876e119c6938eb504a61f6401d87c7012221dc13c880705610cce1d383329d6b119c6938c3b04a61f640178c818f8222fc3dc8c4b818e013a04bd2bb1c6a11a423580971d6a15847b3844f01fa3204625815501ea03dc009809f0136025425f82970a6a1d5c1984eb588963d9c75a8d3b021e352a625cc4b0216043c62c4c4b9ac604446254eb581fa3ad42278c819902042c080810f19193ad60aa80f70a6249f49304c819d6a04440848c809d6b32840828eb49ecf113c9348f67022232a2934c10b021e34827b2c6850ea222343d387a90d9a1ce435b929a90f7110421f871b10f5025e95d844f012d3c2e4c089770ede25f26f1c0930cd214c204bcf0b257638d4235809725923d9462f8dcf1ace094c3ec83b70f8e1f2443b8823100e21c4158827924d249e46f15269887e1c5c861c5570a013d9696480971e164aec7b283b7100a4aec152926902aa049493a90c2a4d30a9496383e9250e0a949374f65854a3d94653825324d20554092927507d21cdc7bb83b90e2e289a934cca704a63d9415292c707d21cdc7bb83b90e2e4a22402c25319a9025e78592bb1c6a11a423582a504aa49a41db92c9100a025c9628e3525763c2c93492c9100a0edc12a82a50ace1a143a892850a5a0e841f180bb097e0c5435986b70e721e8204bc12b076e09541528155024a49d41f48737144e1c5438d8d23012e3c12402c3b704aa) (q (ReplayFast.packedGroup 6 0x50562a98474a82713bc31c5399805e1ee441e804f00a210441819398901b1fc440647ed84321fb42d053438d064d0a3f6c8770fd9504602183caa81f158c985540da7e611daa05d40924124fbaa04c10d00ed501e22f94058ab63b8ca01c09908ed4c1698287b6888f111c8a684fca80347140eb53ff8462099c16953fd87c24fee0a5819aa7f301e49fbc44327ee214c23b53f7805e1efc3e1883b2402013c2658392a7eb0f8416953f188ca4fc423b53f38fa6216a9f8c85122524a129f7c55508ed4fb6965862b27951eb6428847481331ef442d400b801602643d653e1a7c210429cdc5b7273536962328da4a7d720fc42a53e9a54a140a9f3c63b224601e2840c8ad207f482403c4f3b89c2204a6d2c45f08c2118c79d9081207e369483e93e5829649d29f1d275052648941ed822d05914f862f9913ea7bf0c3406a53dda2524f32427c7d3109d4f6e1fe883710721fa43de81b3000a01429ecc4b50a3d451e8a381b2a7af127c9e453d583fa0b329e9d3af27a3056404753cf8b3e0fe29e6c03508d602129e5c83f102d4f2695a886b10660fea9e3d22f07564a529e2c27f01114e2e07c938b01e922de020841b116e10628a1c4712285155e38985570a054f0e4258866a7831c1c1d4875ea77f055491752b3a56601929dec4c307254ad624f92b48b0f07cc2c381a4a777167c9db53b9817613029dbc62b0c75217e1fd885f09b108fe115823ea76b11b43ea53af811e4ebc0485367a6ce01f29bac10d26e94ece01d92b8a76305640ad82f4a75f0eac45253ad803a00ec8975329892a12fa29fc53f26514eae13c8090a7534e9c77152f79dc600bc23384b525ed4e9e3dc844300ed4e9625b8496a747070400c53a190421ab29cfc2e902bd4e76021804505e94b2e23492ca9acb054c6b2539b84ce075a9ccc1e5053e4432640c02919014dd61f89374a72f00540ed53958972125a9c9c04b05e94e3e237938ea723034c477538f826602129c6c3a706614e2e1d39270a7130c3406c5387818e4b129c2c59527074d9c03b53818bba188a9bfc24f00f14d463699350a6fb4d94896530f803a4c3a9bdc6d305c14de625a936ca6ef172c59b5375893e22c29b9c46f026a0222199c70506654dc60a5922ea6df3acc912922e95ab172c56a536d88d2172c206536b849e166c9b4c07926cf47741fe53658f9a4d8e2218078a6c307540ec85b505c14d7e20882790b8e19ba9aec7b10bfd4d6e25a8392a6b3497c42753578d7212f298bc469262d4d560fe8050a50f19dc94353538346176c2c45351861e1bca9a7c01703b11d3e12782090e9e44fa9a6c30f05c14d2e20891db22594cb6996804ea693093c1049202a68f092c03c5345841e4c74934d26900a14d0e93a82931d6605240a2922522220f6c1685341910621dc2d0533f874a49c23a7c74f00f14c6e98d8078a61b007c986533d919e018a99dc7270d7502a613380a8a6731eac3d493378e061d9299ac5a110fe211a999c88505cd4cc6047932f80860bd2978c47125e14cb693483faa6571b7c90c40a9803a19f411782cd211e0b4c146912701514ca626f84fea24f033c8935327897602fa97ec4df25f94c9692f8076a6470e4c990d31f07f54c5e2cd9316a63f20ec417531d8b360ff298dd13f263306b41fe531787fa172c417883b08214c5643a88408bf317f40d685f8a6271d4492753118042099403f530f846e018a986c42100820192985c7510a594c2617a9307816a02e400c5305a2520212981d1fd26031c4c32052ff8d72170a20bc5dd082d4bf629c84fea5f71c4c31e529f87624a7a97cd26907f94bde3db883b07254bd68468062a5e71a64132823105a54bc60149142a5df041c03e52ed84ea0b4a975c7650f4517660d185d8a5d30f840ca52e787c20672972d237083e003420452e38d6e12fa970c23d05a14b7e023827901294b7624f83faa5b7068400c52d987c21a1c16852d79042235296ac63d088a14022d5c5ab0b721aea969c7510f4d4b4606688cea59f007c020842100cd002689284e100120392966c81511a503a689284e101d2002600487d4a597172c20852c98cbe4b1e2d78842a573007495c52c58052013a95cc22f00c54ade30a82d2a5530a4c048529da2220b4294dc4b511894a260a382f4a50f1774337528580520212054c0a900c549e612b80788bb3169c2ec8588a4eb0a4c04951f3805244ea8f2c0470129477e38383a90661455613f912c913704d444d90d38006021254bc62b04fe19824f0c24b05a523662ee841a91af011c91b48cf844e08e417a48c5806a0e4a461c0290f7e44a489d48bf910621f438f48bd89620e4a22ec3ef08b922de01d9154916301bc8ef48af8a9a4aa2456c45f08f122ae12a8896914f01bc8f248a387de4ada3d7c3ef0f5d226e03991f291171b7c255484989aa27821fdc3ef07f50fe61f783f887fb0fbc1fe40e980e603a2073c07301cd10361f8840c88230fc4208440f8be22d4a072c07301c902260388088810701c4041408b80e2022a042c07101090e4e1f8840e86430e4c190407780de01da03ec06f00f920b654b845f21a5208641688208fe720b43f94823916e212240ac8b710291f4e41187d2902722fc409400b917e002a43fc8a710fd1fde45387f689d723142754099918a026243ec8c5118521de462887c903b) (ReplayFast.packedGroup 6 0x55a609589de863f01bc18f556790aa4962ab2d2012561558e0238801083204ac258851eaac30c3416f5533808e2164a9985af088a1972aaad5552275557e0208066aabb00d496552a5a54a1402aadc293169955663699218a60b4c1402755578e7e264a8d6c31b23591f8600687e0aaab1f442d78660aaa70054537841aaaa311a4a8752c988d24b24a87554f88e244eaaa6c4252a97010420d55498dca263aaa3c4650052551623c809900a1550e4568099227d55068ab807ca1d70f54875553f823a09a403f553d813604f407a553b823a01faa9cc223034207528a7d14f00f954de11782d2aa6b16d42d486ba9143023c048812b04f22282a99c85910a216bc42585210a3a04ac2588095083a09e42e38662aa630614400548b8a76522a053c479014e11fa40fc3d907aa1a9a3fbc46308c242ba190c2a9064209843fb881eaa5f007c204552d8e3618ac91c552b861a035aa94c1e52a49549e1cd8748aa4b15fc2ea437586ea1cdaa91c0470bc6106a9f0c85310a22154418883b24024f841fe552188c611ea462c46b1189547e2ad80c7299d5476315863126691d164698744aa37521c8a9535f806a44a441d935f227554660ec81d703460b7435d551780765452072c4e102060392a8ad2b3245d231641d9129006a23140429473896251caa89c02922a206b4028551180524d12a87c02f082154361048050aa17095c5295503a2a61654a815509821a4ea2a83c3fb10da13f2a82c08f033a010c022923aaa0720dc9108638aa031ac425654ff8b5a194aa7ec60122c953ee09f8800a9f310640599226a9ef0434992c501264a21c2a7ac69d091153ce25b809f092d53562ad80c729aa11faa78c20900a921ae43594ef90660fe2a76c3cf059553ae3968652a9d30f3ca73c22d05a551c6086947100f953960aa8800a9c7118c720539380924e4a44dc89b0f7d5386057852ea9bf133c57f447d8ab211f2a6ec69b0c51536e082889aa9b315742a18f6ca9af03fc03b54d581320152a69c04708310f9e18983e6a9a302cc25f490f922e2434262890ea99f00a42329403a806013aa66c00d272d26f62fb85f31379532e48b84cf1221532620893eb08f1531e0958094a71b03e49c680f4a98b117ca61c55b08ed530600b81daa97f152423b54bda72e018aa5dc33b12b952e625894b788d62312a5ac46508ed1eee3dd87c2a96707f402a54b18be2262a283c5070dae1ccaa57c529075e1d8a6bcd4af1ade35e42ca8d7aa95f52bc2cd859f1bb952be6d985971b6152b620d84be92df12f44f3496392c625ec19c896e95cf0d4c1ac834715cd2a6e54d94ab13fa0ce450054ab95360cf41a18a9ca94b097ca5254a9a06a097c7f954a78bba19bc14c8047154312f420e4a9b93fe2a6c1a78aa0a92f094c8cc8fe8849b529ca4b824ca94f529c8cc8cc4a94f32c467354a3823e0e0a551caa329463354a52c2591f11528e551825b04be32b2551d4a3155e2a7c19c8aa2a947528c55083451539528e19f8351153552860578162a93f4be402740b1816202b400c549d88ca44ea90bc029242e44eaa4dc11f0e5e1432a4cc20b151d525e12b8cb0a92b214423c489ba24a44a4237889aa083477403e4fa1806a50a27ccc0b700313e3e0128018966b12d42cb8b3499e71b7c1714cbd84be09747c74cb19962410412c8f989963094c1278fa0849b32c4679824d197d25164a389450992253a59dc0b500312cce65e859f1a59277e014808293b3276459989db0992277a599c4cd09962d124eccb3313b2135459d54938556078c6e4549188ca0222a47c03508d6022aa46c5412917118423e548988ca11e2a43d20f08f1521690783f8a907084c1058bec9963095c128825519611ece3d988caa903206c460547f80520142a3ec10500f951ee024841a96ef00a4a144b67a25244b257ccaf9145a037c52c4b5d8b2a2d2a4f3c9e710922d665ac84cb098e2d9a5accb5d09a22dda424c4d3109213345ac51b58c0646d2a3cca79169617dc5a954778f7e01e2a3ac62b08c61f52291c12b0962148aa39c12b0a5d51c68a784fea8df127c27e546d90a6518aa35c4df08c2204a95ac4e102064ad2a34c0350821519e8a88078a8cb0eac14d54638a9a11daa30c3ab28bf0eb4298545d8e7e1482a2dc317048948e691c807ca8b30f541675457828614baa2ac01f084222daa29d1272679514624f944f87f621b427f544d827e023aa25c13f245d51261459126a2a300a48f9808500a2013c1cc80a5054e4542a23c7c700f151160178392a423153424f9210a887483c1fd51ff820e01da3aec7630eba0ba48ff54418c3e27aaa1fc667287b07dc2f351b1803207c417a43c3a3620f0aa1dc31b01b150e6006801503b950de14b94358292024aa19c427008223628c1c61923061022a18c7a90f4e1b344f553e78b2e4f9aa17c7030f0e1cca5a6c04701212d263b68391078112be35786b30a4a12ba53dc379243129de5a48a7b14ee17c453a4b49969a17dc2fa8b48969b2d442f98b4ca85b454c8bc88332857110442a8478a853119423c93f32275509e3818760a4d7137c935484f80e204d4273884f01094e663e184431066452c9cc83fca84b097403c54238cfa19baa10c46308f14fb61f893eca83f1d44339541d805e5064965541b8bf61ec44215419a7d622b2a0bc3af0ec9)))) (q (q (ReplayFast.packedGroup 6 0x20ccab356a1874a0a6a96fc12b25bd5a7e00b81d4852f056c14b91e49533095454c4eff82aa3bfc07d44ff89c213fa2a5c279169913fe08184fe82f70ef42a5817aad3b08ac2ef8626ad3701cc27093ef2d3351d442841df844a077ab4bc09b01f55a562ef918eacb301ccb2c56938b3e094431d5465900251945a655158076006ca8a42b3877a0acab48c10b1c115a3e01d8047086d46ae147809307420b3a8cfd19f235637d29d1c1d327455a360eb91c505a54d3e007934ea6ab009c9aa87e0ad17446421185e6ad13166c710568784b23e02b42c107229e5a0a9e8c04327a15a0e27081070a015a061ea8386acff0bcc02293aeacfb0a3c0495085808e20040a293ae9dcf3b9c08281111e053b9e7738107210959ee0858e5cacf3382c0888e02acef118c23e51dd80fa47741fd5675820a37a2b39c28f02920252b38c05f00d559be231846121e559b65a6828f0516017c213966ba24e01aa61fc53b0aa630faa59c2d32966067ab34c3d507c2399ab33c28b051e5996998966387b608ec169566188be1184615562d8cfa58b27b8d03f08f12cee29d85531ee1017e5a6828f100200ec11c8b3b00be106c20c80bb22412cee11c823d169a0a3c14588010a0a00ec45b962b083a29bc59d565f8862019a29fc10d0a7d4f8622f802f27c15976349829324ed596eb0894beacb3139c3ea54b3818252cab2bc1d728720af404856558d1e53fab29c02f259559461169632ac9f00ec9e940e789ce04c407355c3ab861402b26c5550abe40aa87ac5490abe43d2b25c08f029e4eba290c5210ce1440624f91e08a431cf42904a0f82aa023a502c117220127de4fb8a050a36283ab24c23300c5591e1fd9645a41e11fab21c461242122bea04810d0886214c45793eeac83214ca45563f88c64842b1ec6e509b958ee9058076ac7310ec20d56378296024ab1ac5cb259158ce16c81d6ac630dfc08a83348b831abc35a85c0ac5f011c400962b08394cc69129330ac5b0a4c99392a90ce20b34167809301720ebc1889120a757009c9d5562b81760bd2b14c37f01da0e1ab13c59b2c11589616682cf06220912b11c84d10a149862369260967700ec467805f167558861ed82d2ac3f56ec428561d87fa586e907948aab5f1c2c329482b8eda20aaa96c25f2a59524e17e9492909f11bc42740e980e603a2004c073001152ae36195ae86031ddc180432186760c82573cae72955586622f93eea7cf09749f3558388c6505289bc42f226d525e2b59582a53711ac94d547d84be51f2a11c337292d32f612b8cbca333095c8cc4849818221227b3c25f1ecd4ffe34793fea64f0a4ca11404980924c9a247c3f3091d44e62179138aa730074a9c546988d651a2a94c5f32a51526e2b7949aa87702cca1d51cb828649fa886c5f322193dee7bd83fc8f331e648fd4cf3861a33ca53dc6d914f5272636791ca938f1194b0b4981938e26043bb89c8ac2f584423c561587aa0b4a464c7f11191584e0208425225d584690783fcac1f0ef4158560d90a6582e2ad94b4ac130ff4b03d20f2841581609e8194ac0708dc035560189be147aaffc62b0cbd57f629e945cabf720bc96e51cda39a19b2ad2c01d2b495686217806d0d3608f4ad08488abf3423403246058b06181488b55f788ca4842afac5b3004557ce017804eabe3117ca8753bb84a24eeaaf7c115064e050407952d1abde01949688066abdf00fc01e9127119e01aaaf6c1432bd7045407a55e98b96197aac0c545096a119c28f5145806a11acac09144a25f007489755e784fe456aaf2c31b0de5578e418889cabc3172c22e55df803e10b489b55dd90a65762aedd53d05e957662329462abaf172c5c755d5872e148297ec49f25f9574e0529078a97f1184a5f55d18962136aae7c029271d57369a88628ab97009c62555c9821a229aae3c7b511821c7aae2c25711455596ab287c2a4d3084c9349152ab8710fc23b55c191f213344cf55bf8da21bbaaded35f0f6d4fe622f93f8a7ab09e49ea55bb87e2137c23387d4ab732154a6155b7805e4d6aa36c465020e01dc221946cab6b083caa35147a28e0ff2ad9c46527dd4ed62378084a5af1a6c244474389be4ed2282c03b25510dae1b5933e87ff14141ff84a6872f0e5c380832325ae1d0a96dc04b25b54d6e233935a895b170422985bc880f101c2dd845709592d2605980d490571be44158b48ab631bf438f55af86aa18dc38e55ad8d8217dc373c3050dcd058e05d8162ab5737ac0838c6a86030c0435f833f0dfa0f04415c82b0e3956a630e916a8f371e6c18a913cab4f1b9469655a5845e0762ad1c6cd0ddd56860c982d2ab3f0eb43b1559d874a0cd2acdc3a50ce15666306866caaab11c4aaa5597a41e11eaacac2f305454e9e01493a700a1564e18586dd03960b8aac7c6d32b1d5646018803310290f0e17e83c30431563e18786f4a6bf11ac9af47fb902a1fec143558d8d6a16eaac5c6b70ebd481618a878f24094a86189818d254149ce09f8eff24e5562637289acab0f1b44540558583ee0a82ac1c755029a14c2ac0d1db259555fe2538994aafb263c43cca8322d601aa3e9c7d310f14f6626f93d8aaf7043403e5579803a0b6411981d4aaef006ca9d5575855e0bf4158557384a655c6088807caadf119401482132a8955b62f0918eaad701e422188532841) (ReplayFast.packedGroup 6 0xeb438187651aae35c47d996eb00524e9c238883101fa42fa6abc50f00de44fc3dc87b7088623146ab807729e303f40cd40538d3215c41f0807900a64d8e3df87c3005244a49008051009e07f406082d1033a09e4041c12b010513766dc8dbb25ba127c29c84df106a218c8a692fd09fa03f4385819f0f56030437184dca43756643d4405380a6036c1fd40538d3215c424484231a8e15c41f0883924be01f407e819f01821ef4017805303fa15c41f080fd03361a6416883ab033e02bc02682a305d6035a6bbc83924be01f4417806f07de18ac88684f32e09355e6be910d1aee35d40a184e11aad463608690c38e26430a7e9c49f1c15311e98e920f2a4101ee03d8e2e987750cc7cd4a59ae961efa412c03b2e1e00749b897128f7708243dd937e8e8f03fc0bc407b9c6e5a943a3807b04ae296203dc7472d4a01ecba78a588e8f5a94bbd807b0e8e095ca15977f25461564716928f1c751d1eb52977b104a01ecba7964700f24784bbf908125461f0c2ac84d124021d1c7e690d1286653c461d4747a6e2311c02a82091f110a5e01d912a80f75a9403d82571c7d01eeb52977b104a29641fb8e3f04ae49e47b891e12102110c230950b0932214c385847f0a6e13d42ac8fd31c76052c03d8047052e4794b7e927f052a1d1c74d407b80f65d84866867f0ea20f643d34fd3a6e250cc73e4c47986a5c9c6234825ad4a20948c68fd304ae228ca158f7108c63f527e9d18d104a1a8cb5283f72436090c21d975f14f2520c1048fd2a43720948c6977b2d4a4dc49b19754a31b2094b52918d04ae228c7b884631d4d463641286a32ef60fdc8c6921b2a4710ec4c6521b80765c3cb65801d131a0334b898430a31b40d4412977b26e2300c1fb843b02961a8c1098a792a46011c8f28419083607ac88b917d24361ac44ee8b53231a134c595552394f2550c9b896bd21ba0924aa29609169e009c207974503d6486a52cd4e31ee12096b528e3f04ae228c7b884611d3a5decb528e3f04ae228cb238f712102478424c92a30ab2549c02384610caa05941fb9371029610ec8f29523083609e4335943f14b220945ab552780f6431ca4d90da904b0e6c03a807925462aec3e3855904e648c4a9383372aea2094158536f80765c3c9b7577bad4a38fc93c844310a6508423f855b1c265a9471f825724f2110c429847f0ab2156c7b8846121025dec1fb8e07008e50ccb7e8e0d100214ac9278e14aeff1184bbec54124195deeb528e3f24f21f0c41991530886214c92c8e0eaef3156c22f920caeef1654af057758fe20862766d0192e963b3208bc11701ed0d961ce836524e15dce3d78e20aee35dac9b4576f88ce5962bb6c1a300315dae2cf85951f75139631884e50fa929062fb8a40aed307dc2f5576784f25d928abd15724f15d9623195feaec7117c9cc5761823e1432bafcbed26d63102a8ec24f1f6118be317951caebb0c2417a575b84ba3de2bacc83326395d5e1388940aeab508423c8461220d5d4e11b8628aea3162c9b4536390a65d3c9b1512b803a44aaba7c24f1f1154ee010953aa8cb011c20d8b4d03ee5192ba6d74b105d5a96b528e36ae9711b4b2c5747a5ba1384ba357498aca49f23a3c5dd0bb2159425d84b70a621d5c33486bb0b621d1aba3d10d105d5d160a580948e1b1c3435657438cd219ac310523da47a1902b52cc692c8e5a92ba0c12b10015cfe428948aae7b1adcb9dc4bf0a695ce62a696d12e6f118c3d65735a7d64d6ab99c03b1d6650dc8938064ad7f449cb5f57318b7e26d2a9dc26d2a755cbe42a948aae5b106c40085e102920514b35c23f2cd55cae273881311395ca6b11908aae4f052c92957258b9617ea3a3c2f503be1d1c31057238e360424280572190aa5232b8fc271070d5c764198855291a3342b8dc431030e2002b8cc6dd05c15c5e99582e10db21432b8ac54113555c4e5a68801029248948d881f72e23473c20e56cb80765c3c00e96cb00c620041119224ae1f00740679648ae1b07ac120570b873e0f92b84c4e727d95c1e893930eae0b0ff48ba863eae0720ecadb5701a5ba3a1a886c62b08d21f5214fc79f07d1031688681e5018a0a7ab7fd211209d56e6adc914aadfb106420e85dd08755bee2f2841cac8f127c2a69646adf31184a8d56f7a5ba382ab7ac85310620fec42a920110a220ec22f96f3a88a131caf956f190624b72b77c45f242117f626985fcaddb206424686acadd74b747d556b39f0a3e2c75c84612d655ba60008742adcf19fc2be56e58b8e106ab71d2dd1d2d531e01394c6ada301ccb6856e18a9a11fab6fc62b0c794b5612a871b021e4b52b6ec7570e115b6e00b81dca68315fc9a085d2adb318ac80f56d78e7a19d2b6ac1a103b55b4e06a8062ada31384a3a56cf894e279ab66c83724421902b65c065261e10c28a3c59f228d565eacb914a8ac71d442b187a8ad93167cb5756c788ea214c418914b1c315b1604d8018ad87167c1288f7aad83127c71c56bf847e018ab5ec46308be4372b5dc431131954562189514ab7320ccadc56b9a41e4c72b5bc2f305d60352b5ac23304460bd2b59c62b2cb15ac605782f4aacf166cab383fca857452c2cf8251106650ac7bd56af8c563deab56c85310625aae8a58c66a793127c270810327915aa624f8994ad4f15242c656a588b238e2b51d1532acf)) (q (ReplayFast.packedGroup 6 0x1a7471b408380a6022c5dc80830b2a0f8490d857126d2092c6e18bcaa96755a40cf521b80a6022c5dc80830b2a0ff441c87bd105e44a41f088a30496486c2b58bfb005201440fe82cb04f244ec2379018a4372fec6e1c59507fa20e43de882f225200a4027938500a2030407e81fd0332277c16548c991921432041cdc304960f8480d857105a60b3c0fe8279180200a49d3805101fa1edc0cd91290105370e8808dc2a347423c8d14dc387c23a2c2b8921b089630ca5dccbb91aae4d8a6e0cd7926d12ee60458bb90d3a361a5dccbb91b8218ac6c84dc187de01bc1f0808b13c216541fe882f106e48843d88bb91b824d8c12582d303fa370c2b894b29b87371c31587430c7217fc6e1870b0dc615ac3d54dc19772022c4f0859507fa20dc3d8922126c6092c2ca83e105a607f46e0844b1b0d55a6057819a9b8337046e885710c5652ce2ff86390dc61c2c3d54bb9811627842ca83fd10721ef441a914d26c6097c12583e10d0e361c5dc8d810ae2112ca7482d3059e3624110829105ea55a46c592fd049603f4a595569828e0674059852ea8271a7460a5363914627826d4c62b22f127860298d4e9193561c3d5408b80a6022c232951b1192278412e936317d527860458053054a1ebc4f048c98116014c0d38da91192097c232951b00de0fbc9b18c43183218aca448853088620c4409807707f613c424c949b18654d8e232951b25d352248a3c85110aa44a490091509193014c0458da9034e1194a8d82a51191377e1a8893a919301e43e192010f7e44a4232956b1192310a6d4c4652a360f843438da92ad230026d4c1a7054a278603c87c324021efc89484652a363004464c02923e6021402881e3073200a404295d3009d06de3d78d688117014c04581b7011615bc02983e10d0e278441c925f00f2097c6c68d812a361cbc23087a70ea2362a0dbc1b704be23248a983fb1b521264a4d49e180a6454c6a7408b80a6022c41b88391066488492f885500ee36346c485952a3611fc22084f90c712326b038d908e3f2154a10421f843e364431fc62b2a42504ca3a421fa84237420dbc8a32ad6377a045d15325ba3732029c05313c25dec31f978125d25e0c2cf936307c21a6411e82d304964b8413c85ef0ece0a9403783ef229620dc41788390fd244a492f807d01fa5e14276856f033604ac80f862b08e25c143ea808b0df600140199147036e0bec363835d043e232438f578587c21a6411e82d304964d8c1f78e8f0c5611c42799016a5d35e0c9b183e10d3208f4169824b25c209e4a19908f051a452c41788392252497c03e900901fa523c893812b25d15e0e9b18e20af035dec9b1863f1b0d4d8e34c842f182918fe1f0977b0d3208f4169824b25c209e44f0863f00f21efc894912d0f5e4d8cab58e2aa6c750cc7bf463fa6c618fc2cf83e12ef61a6411e82d304965c029b1c63f07c25dec34c823d05a6092c9709433211e0a348a5882f1072212c92f807d1b0a03f4893845f25d2067c09585370ad615bc6c593d91b1118fe4f08d3c89e701bc41b882f107248843ea925f0c7e13cc03e52ed8d3217749b1947b25da4442bbdc9e100a61ebc5e453638d324d8a60ac57109112786118869907c2278460a57298932510ea218478982b30542b78d3f0d325ca4baf842f09115d863e7883f25355d7eb818e36aeab449c0cf5729982a112c0298d3f182a5ca45fd956b17b55d1693891df0f4d5ca622582310d320f84168827917f6119403c977f0f7e44a4044812b24a62ffa60ac2310d320f844f08d3f0462014c34c83e12e4e15c424482d305a2108c217826304f215c45fe849f07f620bc41c912924be01f407e811103363054095948eae4f4404b818e86ae27109caaf570388ca3dc2b80d6af1b215af6ab58d52a5eb449c97a51dd893e04448ee552d84c60b4a6e5c1112a59355e12e8d6880a7355c029869907c234fc6e595691c6d372e01480790f864804027844310a620cc8f08dcb2e015a96014862b2aa95666238901eaa4f1f344189700a7bb127c80b4d579aae0974029869907c24f74a938f812ad3092c5bb8279059607f4aa3552784961a641f08231059609e45bb8e36a7bb355c12f825d04964f746b4856f0d320f841188d810596047c39794a3051a0a443d38707066a54f494553dd9aae097c02993dcaa1750842319728a7bb361c6c8942110a620c41fd8499293636029b1c5dd11b2189ca3d804b0dda0bd4976c2910ea619ca2c1c6290c4e160c2e14d579aae0f8434c856f24374d8c03c49df825609e44ef50bf8256066283cc0a507320a0483c4dcb89a252d26abd1e10932526c3d780790f86480434c83e10c6601d46ab8dcb25da07f4028913f00aa009c6b888d90c3e134c13a894e9b97355c029869907c208c484782d1051a26349b4858b009a0fdc21985dd0c421bb46c383f727260bd4bbf96fd0976362a6abc05300f2110c4298d492842354a26ed703105d014e22586990ae2122421183e10f5e014c03c8077049603f416994b3033608c43db812b1efe4f746b4405380a60f8434c85710912486c3a886550f5e108c2f782a50f7e1f0c89492011066355c26e96eb005208c402782d1018209e4ab4819c9aaf1f0c419939908d6119c96e8dca80a71a642b884890f5e108c1f083ef00a6092c16782d303fa08c430f87a90f56) (q (ReplayFast.packedGroup 6 0xf5412589df08962f2c11796132a6e0b2434482792a9e4054aae903caa9f1654720862b08e2232432f87130b96402aa89c5952d4a0ff2019c0331c7926e69c984bb083906de0198053036e26e48b4d39926d12e56acc8e6696271904589870b0ef21ddc3b68b7d22d22e542b488a923660e02554c70b15525a043bb88a915a5203e4078e94a733167c9cc49b9937246b61ea8f66977303f49c249b99772544c12e863307ee16fc4dc8f810d1226d24dcd38301fa18cc1fb85bf131238b4aa78979136a121c4d3819f0ef21dec4dc91ad136d553e319869f1369277e01492c500a203040fe819513be0b22a89c25d27331654713530580524c126b6c04100c5232631586388f7314dc0cf46358c76110423a450980de13aeb4c9420891b20c4428885507fa44a4900951281071ee43e691508067014c69f88c904960974019869b2b42020c7b383d5059e0b4c13c81fd091a2f9401480510f721edc4189129225a5bac211898c891b0f542b6811f2966066c1d5911081071a6c125825f0c6608c404582cd1cce09e422587371fde1c4c96e8991105e108c894912d1fd900ce464825d1a7e020c6b6825d00de0fbc0198f8108ca52244298443106201dc1fe83fb0c6a204c2788e22806708f412f825d049617bc03783ef09da386c1ea961505921a0c13c8f8108ca52248f6942910a621640198035088620c42d7807707fa0fec31a8813091a038471595ff2116549444186ff0a3213aa041c509010547b6232948927e60222284c231003a5c4c464825f049634fc9cc850923da553cb52c83310aa522471b554f88e20fec9ee92111c7147b67478465242240a2284c2311192092c69f825f23da574c1ea82c904f20074b8993990a12162c30a83fd225620bc419802722522154a44954f1d1d574e12f8e30a3db08c400e971323d94e66118868323db022c1668e5b1fda09e47d048c9919247b49cc559982223a6aac3c44509f9549e1c08274a3db112c3d791ed23474b7471150798d3608f4217848900d60334067819323464b825eed14b1c41232669f85ef00a64e64acc88c92b0e069c1528bdd005201e490987bf0f863abc894920108e247cc83c8084919308c434d82a52a4e19542f78bdd00f24da4464858b1d0a4e062119380ab334e6402982310d36022c319844b0e6e55a44e087131fdd561e34d8231085e44e400e96132256471e93d803f0f824d448e386f2aad31c544e0552d893e39eaa93c69b0462423c217912b00d600fc89353bd8e263a1a284c26307aa0b2408f95a503420a8c1d583a5033614241c15399aebe34fa9b1c07908ca00d43df920d23c220ec9de52838ad2122290dc59f22965c1441a8445229a4a0a7e2c59f2d9a452a6e1d20b00f9364624f8dd28107020c12e8d911a7e35b67c0825d1ada2f926c8c08304be014c1188d3f1b22396c04586831d222f4c014824b04be396c1ea82c904f25664747913b2d4a1f3ca93873f24023a249628565018243aa6c8cbcb1adb119412e85ef25d1355e2cf93689a931c541318e5a919311ac9cc4083810638da445c715020a48e210fc5592545022e1ea952c81075c0c04191ed07f6036c2b2977f1a99020e02980831aaa15644d540838d065af2029c08300a60f84045869d0ae2504c212821f1116092c12e953705a60b3c0308279033e4b9c07e812b119216541fe882f2252523c7bf48c99a9201da445c3e10d3a15c4a098425111616541fe882f107244a492f807d01fa067c0cd806102560b4413c948f1c69222e4459413084a15c434e83e111920184168827900f235263df87c3225220cc8a5912d1f5d23261f0819f25ce03f4095807d0f7e1f0c894883322964f347d7488ba82610942b8869d07c208bca9b82d104c609e431f888b0b2a0ff441788392252497c03e80fd0222066c095948f1cb1222e8ee8e608c7f112c71c421f8116020c34e83e126c6092c12e95371ad1022e029808b0d0e087c31f888b04ba097c7c0806f07de1194a44951b10a621447cf8fd5088620c4a3a807707f61264278949b1f89222e5dc976b13c118fe10f808b0d0e014c319806f07ee0fbc6bc83fd106e20bc419922110aa2324125825d04be35f46b98d6d0c5618fca9086391aea14dc38590eb023e14346799680843f022c343808300a6087c4458e37045e0f8412582c904f201bc1f784652912546c4298851088620c4894807707fa0fec04480fd0c6a04ac409819b09e215bc812488bae06222c2ca89e1adb23dea445d7031d15087e04588c90496097c6c38053010608bc1f082c91b1a165400e868700de0fdc1f79153106e20bc419922110aa360410f83e10ade43ac08f949b0e5e0334067819b2d02222c1d58493211a46c2464c08b0d0e27842ca97008117014c04588c91a9209747c0825d08ca546c7c34d49aee22ee6232951b15ef1ebc71348c98116355c0458d490c660fdc0298d7907fa20e492f807d01fa20cc42a883724420f846c691790c82110438584750a6e13e40cf88c91b11022e041805307c208bca9b82d10496022c71b8279045e01e423287bf2a3655ac89490372276423c1468027224e4ae2045cd8707c2020c117953704c6092c029808b2d5e0ff441b88391066488492f885500fa36348bc8641088211d46c08d910a6e0d2c1ab908f2e8a2bda045c0530b2a353a041c08b0106) (ReplayFast.packedGroup 6 0x62c7dcc1fd05913b9e816900d27c222b260cc767012e18cc32a869f0c5600cc1fb8ebd1dce3ee48bc8c19275a5b2c21880cd104930663b386330caa1a7c21d8abb2cee098c4298c1923fa41f638a96de9f733b9c3b380970c66195434f803307ee092c7dc8fc5a75a54dcb8d96ca9f731d9c04b86330caa1a7c1fb95229df716540fe95e09dcf0fdc04b87670c66195434f8ebd2ad62d761fb803304ba227c5ae805f2d752d7631983f70b7e2fac21d8b5c9d7b0134a914e8984c659425f7d76516d316bc42c942093e309747c5450983fa550a04bc0970e2613b43b380330c66142434d934313e208c4045873716d22fbc75e8e891dce14f426f849f2a0d3b9e8ee90889d7b108c4008489027e54c47738a2e97df00cc34d823101162da427686330ece1cdc38996af1b9628142c58b5508d211b4552842320f92da612591ab2cc60b34145933093e300cc28493432f1e025c03a83f7017227c45b487130ece00cc7448ebd0a7a137c5f7914b106a4534a374bef97de3ecc26ec4dd25b93af6389921b1f9d3a260a585692c6e4f4414785310a5e4b8c3af4b698e2613b4b5796df140a167c449846910665baa4f8c69b049646acb31889f04524cc244fc24b235a0b4a05cc4230171142604b80330a124dc4282966d105a227c4f88fb9140b1c4c03783ef0c565b7c91c888f11261f5441984f107f527c601983f72d9603343b3850526e200ecb398763012e13b425385732cda092c12f8a0513e23ee244fc0330a1214149b880970e26227c5b48fc51c552da6389806f07de18acb5796df0b3e223c3a18e2493e3153c24f873f16d114260199343012e27c42848fb90e2600cc5188801169a04fc14997850a7a5a14bbf8efa8a13025c4f885090e261d9c019806f07ee0fbc31596af2dbe162cab5888f2b9a1d0c74449f18a1208c404b803304963af44f897831f73404cb77901e93e30fdc04b850904623af421980330e2613b43b38df30b1657342b989f09d7b00cc3898a31169a0a4c75e901f2c8640c275ec25f049600ccbc0858b1be70ff48ba88c88a13025c0198509113e37cc9a18ebc9d9b167cb824ebd8e263f14baf4df38e2601bc1f7862b2d5e5b7c2cf9239111e488407e81070e8621647dc9583190e3af244fc509012e097444f49f18a9e261a44fcf7f2dde3e02284c033169a0a4cb66978681731a6c24485692f1e2d3402394d308360a2c8e785db034a3e3a04bc0332686025c2258e992f1208c401980970d36022c225978f0a121d9cb57858b154a37cc39f89f1113e02441688093008a02e41e483db05e9227e39f862b0c661d9c39b8279051e49843b1889f173a20fc38a8c172b6e41ea6f9c0332f1208c428496af0b162a94578c44b1d252a96924814b0ad258dc9e8800d002a01143f0828f03b60bd415b830d0339025e28487670066025c1fe96af1ef620dc419844124422154766978b21d1025ebc4823100660fdc04b803b275a5b2c00e9673019a225430492632d7d225601d9673224e0a2c9708187012921968c791268eff59cca2440978b165e24284876700660fdcae680972f0a5dfc7474097af1208c4019877f01160fdc3b3858b2b9a1424315956b1cb61c5431e8e89111e11b439f884d24c2197413c85c7169a025a3bfc3f700661d9cbc4858b2b9a14246f9882d0efe3dc480f477f80665e2411885090b160fdc3b395cd1be610cc5528abf105a18ac7b88e5b0e2a48e431e888f112a21344328e890e7e19742e386250dc64d443ae877f069e2bc255fc3d524852a963b382b9051e0afc0eb8763154a4d4455f8771157937ce0198801169a04fc0a482b905164cc4b288e410c5655ac72d888b1be557361189249146258dc00680150fc210cc15c95cd03b55e2601993432f12112c284978d0b3e5abc8144ecd94623b32bc6d78d2f115e3e34d842f245e01b40c48488af1b112c71149f18846534c4f88b56af1300cc9a19788af17555c74750e9a1d2156431a57898a125e1e6ab9019ad5e167c80c4ecd9d9a40a2bc2c21f21d1355e6ab8f8a9f7355ac7dc5019aad63e02284c0330496097cbbd823120321424bc1c29324831a0c166501984621a6c225808b1fdd1426019824b2ef608c412f83f70a125b2c718803b2ce60f54a2482c8940b00ecb39801d26e208c47f883d52d7e0a2c16445099c8200ccbbd83ef140a14245fe900b2db2405a284ca311002405c811813f0a12139c7674a058c5608c412f824b0ece00cc5028ecd105a49041fe8837106616bc42a901924c209e416483d51cb6555e2a38474a483092c12f8231140a00cc3b38ecd07ee10cc2c587e12ce61d8caab9019a01a2ffcb6c90189d9b15949204a058c5600cc1f78a31140a5e042c5871f87fa20bc419871f1d995e060eb908505b238c2bbdc25d1c2d5d7e7df8bef1f665c06b7a9244adb35bd4a10558b89ce1422920d2492482052cb1b8043097e14c4147958aad9b09745188b4d1f023e2c7c282790e7e542a413c59f0b2a3f5a405c80b104d3f562cf85951fa945762ee841728f619b48e6915ca3930e0c8e4837cad4b1c4cb6f569984c60b2aaa7c5c30c49544e36e9218977308c400e971293bf1adc399405380261062019c053114600ca0dbd6cd07f9014e12f8e3100662ee402981b71a7e00cca89859507fa20e43de882f107644a441b85af2442))))) (q (q (q (ReplayFast.packedGroup 6 0x14242cf914b2e0a20e4385925f00fa03f42e483e10ae21eac0cd86ed2449172680a8d772055142603a869b08960a3c1458f8d07c215c428485c904ea4cc417686ed25161ea439187648b931a6cb3345098296066c07e90412345138eab58fc088bb40641e1c0970066092c12e825f078614245a6888b08ba138c81e445d88ba407a284c25f0496025c019828b051e27c481e8ff707c210d422e8aa9203d117681b91531066215401988ad1832404a21ac2310d320b4a1e1c25f04ba092c04b803300de0fbc31583c3169a58dc44584350122024c0138045027e11742718e67157e07f428485952eee0ff477c974d21a914260498149012201145ae44e387c21a74167445d95ae1a747eb8fd11f6a3b1c2369708886b00cc04b824b04ba097c1e18b4d111610d422e85cf17ea2fe477d8abe88bb097c7f98c01201e406c2848abe886b00cc1e18b4d2c6e20b404b824b04ba097c44583f7086a18ac319806f07de16fc578859507fa3e145a58837105e1a7c91087b10e8613943ea83e11192138c16481fd08ba17fc2e486bf2b8d2bc67cf8fbb17d63ebc7eb83d91f72550a445d669059e0b2434c869b03fa08c45f88fc12a863ed21e1c62b04be0974125809700660a9413c828b051e222c1e18af116262d742ca83fd106e16bc5ff84692bd12ffe80a8aa91fd92d761258ff320722aa65549330962718ac7c38be52c6a3dfa578c2a50066025c13c888b078618ac12f825d049601bc1f78a31100204fc589859507fa20bc5ae8af108da59643a1844b1d9d2bc6518903315e23fc25aecf852e963ae2589c24b1fe63e1c81c8af1a10a2aa634e94e887870fdc38f8435078616541fe88370b5e173c5fc8bfb0b965d922e7c59507fa20cc42a882f10765084b299008878718ac12f825d02ca3fcc60090392036403c1ec950b2a864b244ba85cf07220f0a38fc62b07de28c4400813f1552165438f4aa9a03640b4ac58ed0911700cc147828b0496222c34d96649117025c12f96690066092c1f7888b155208c41698699180e4084b6c9014955309747c68f7f1f022f9434c845f005e227c0fe95449117097cb34824b1462200409f888b04620b4c34c90332042562c76b488b84ba3e047c2958b1d71025e4458033007659cc94a828b012e296689393b2812f2d74019888b252a09e4a25850526e2025c31983f707de16fc5788a591faa0ff441b88392442497c03e80fd15521902578c06f04ba27c47c28eb90c563522445c03316ba025c3b3888b05263acca1b8689169a58dc33786710bd21ad43b04ad7859e0b341ed8244954b50dc759829304960b3c502c3db2661222e0198b1315e2222c502859507fa20dc91086410e2a3b2c38a828b051e3fdc99883d504c60b646f94a05812e3a9a445caf1162600cc5ae80970c565abc2ca8a05012604fc552826315ae372c445844b1e012b5eb5785951cc12a960198b1315e22814049814901220114b57858b1dce1f82502d6af0b2a162c0198b5d012e1d9c319828f154a1d8c56b82b904c6112c50287370e2a372c5ce873f21dd2b5e13c8ad7011e301438a8bfe95af1d9c3f09439057a0aec4548aab15b61dc456b4c05828a02347309651275d2a96147828b1dce2a92502d6af0b2a421c841846d14092ffe31596df111e21349308e9c95e3097c1258b1300662d7404b8af117fe40dc2ca83fd106e20bc910883b180a3b2e0488093008a3fdc7e59224980b0a2c1479013180a3fdc99883d505b237cc31c8441288a12c476595b720613b2e0a585690a5d37ce3858713070e047c8144bff95e22c4c0198b5d07de18ac7e2859507fa37cc41b882f0e2616bc41d8bff012258dc0498027027e4b2c765974b20192ffe13c9261231e4034b298bfea31f492401392cb21d3112c8054fc584be00cc04b8fc50122024c02281491fe64cc47e5c22d157d3f1612f824b0066025c145828f1fe64cc41ea965105b2162c6f9870b0e260e1c08f902495e339040198b4d04f2200409f8a3116ba025c03783ef0c563f142ca83fd1be620dc38985af24c22bc27e2d02d1da23526236972b24c12c4e6a480971d863902554c715206e1d9c7fb83d515522c4a761d3992d5d2aa615c8aa894b30fbc31596af0b3e16547e58ec314b201e26a4cd4904ba3f142ca83fd105e27c441d8be52ca63dfa7e2c25d012e3e1a6a4c25d012e00cc5188b4d13e23e147c382790c564984af1915296bb025c5ae8fc521d200ccbb8901b0b2a3acc8a98837244219046a493e2a1d32d7480f809716ba3f14b5790898b2a3a2a7e2cb5d0066092c12e8fc51d664f8c7c04fc596ba097c72d83d504ba092c04b8767006618cc34f82cf05a60a2c1478f811dcf08b49984ebd9efe5ddc7c34c1994622d3414990372df240c25aec0970ece00cc31983f718322d7475e85050d3e3b9c21893ad0b7e3f545a54ee7806614149b88097100205144128fd507fa3dec419844110aa555c8184ebd8066025c5ae8ebd18323b9c1498b4d2c6e59847b84ee787ee10ec3b386330d3e310c2ca86e5169645845a94ebd87ee01347b88ebd0876294c03c8941058a110c4ba88530ef211fa5aec033012e30643b3863307ee092c12e8ee7009a141434f8fc516b93b9e1fb843b1dce301475993e317c93b9e3b383f71d7a1a7c149927525522d34b1b80271dce151c23089872a8a) (ReplayFast.packedGroup 6 0x158e45183b380663c9a0b6c0790886214c3df912908ca484c942816d296905660ac83b310ca547c69f8e3d0b2a454c9c2965b106603fc42a847f02e6527c01380951bd2055471d43b384f22ddc69f82931c7a1654b048e40850b098c08d934f01e905de08580c718964ac40bb802b005a0bf41d9913282b338dc5e58609050a01e43e192010dc61d1c2b18293113e182414293690b160a942f7956b00f25d8c371844310a61d1c92394bf0f5e0564118856305261a0c445823107ee10cc3398628913f572c04a467380f2110c42994bf202a403437693b08ac701e415285ef2ad65d8c809415980f21f0c4198fb31f5a227c7da86830ea219cc2ef815924a65baa0acc68302b6056417a83cb0dda158cb7547478dc60a1403c82a50bde55acbb187af0c1200cc7888f5904621a0c3a3488b808a5a523a3d56b1eb201e422188530f8620cc9b4858b07ee5dfc96e9245086638547a98f510c4618a4929815b02b2495a371c28526d2162c30483f7008e222c37182310e8e55b48f289f10d061774b7e86730c4202ec1d791e722bd27c62ad94e324191d1eab582931c811b8e14280790886214c44594bf0c12011c3e287e30f862174ab593690b161ebc1fb889f23ca1d1c34185dd2dfa19cc25880bb075e031c2ad911109b61b8c310474782563f3c0aa80c70ab61d1c762489f8526355a445c609008e0a149b4858b2ad61ebc01983f7111608c444f956d23ca230c34185dd2dfa19cc31080bb075e14ac8af815f0dda3592461d56b0066384a44fd56b00660a4c709488b808e0fdc78b82930d06177404a96fd0ce65dfc2958f14850b182441382851116501c71a488b8462097c12580331116227c78d8f1f1e561a0c16583d72e023cb244fc0332db23c7a445c03305263c7cb6c8f2a850b209c118824b0c120fdc0238865111655b48f282850d06177416596fd0ce6457c05d83ca91170a4c142c2851c812206b2d9030850b102c04085ef054a5d04142486580663802413c7af1c2d1fe61eb82ca850b1ebca10885310b2215442d88310b5e48043f283fd189600b406392b10ab605f417e82190fd622043fc95252eca0e3414246099c6e2f2c69f84650c12484c8f087b989a24832304cd3f0f5e17bc3044635a912059e232885310a221542219129240201dc94281672589182623292e888bb156c90643c38d0626320a4c8c300f102e610f8d92812f1cf478587710ee626b2019c03301724a5401980b9007659cc1458a5900660a2c1e180b9007659cc28286090f72052404b845c82932bc40a4445d8f720f0c01980b90a0a2aa480f4097806618243dc8097017214141e1845d07c20a2c01d967308e62aa47ea83fd106e20e4419922124be215403e80fd0c6a14dcbaa47b9878600cc05c850504ba227c4f881fd00be3af2304c097006602e428283c308ba0f84145803b2ce60af434e860915523f541fe8f7b107220cc220925f10aa407c03e8475224e03f43dc4609a6e200ec1f7825d1ece3e1c7c09153224e20bc03196b3001e04fcaf5445da07a11746d4903888bb09747c643c3806602e401d9673047a0f0c04a877f08ba0a5c987818725c21824432477f87c21a64970445d812e00cc05c8505047a0f0c22e824b04be59a416443c3817200cc1e1803b0efe4c3a391c1150329138e07e8dc28787025c01980b90a0a0a2c27183c30e3f3904b5785c98b3e385a1e1c23d007659cc125825f113e0f0cb34843489c700cc14580b9007659cc28280970d320f0cb83845d9f1a5b2481e43c384ba5c1c7c640b980660fdc05c82931d6650dc5a6963708ba138c344866f0ce217a435a83c30ec1138e22e803301724aa4013829309c61a1c96c8aa50b91187ea1b8eb3266117260fe920311463002271c03301720a4c5a6809709c64054840902089c73acc125825d27c63e3222ec033268602e21e1c4372825052601980971faa0ff441c925f00fa03f481e83e10ae21a740cd819f02964ce418d9330817339041e180331b5202e422e87230122024c022814909c608b491244e38066025c0498091008a138c58982d0829300cc04b83c308ba02e439180930122011427181492c6e2d34315871f08960b4412283190b92173e2b893388b9336a431583ef104e436c87d83fd08d213ca271c3db2449117601980b92c6e0f0c04b845d0126112c0a485c909c608c455f888a8b931a6c1f08c150ae20b4430f933889c702e4019845d08962d341e180971f1a167c2e4914a88bb02e41e184e3046211741f0869905a1138e01980b90786025c2e784e307c20b44114823b244a024a56bd74b10a1138e04b96c909c5173e31586991ef6167c27140b9878636a404b83f70172173c5ae8ea9182a10dc019844b0c560fbc8128ad72bf527ae99c943113d61abc3b24b5d9b52025c589c69d1d512bc60198da90c560fbc2258e272732452c417902515ae35dc8074ad79462200409f8ed12e9640b238fc69d104e3dea2e7c0b907861c7cab58bfb0b9e406a38fc0b90e3e00ca554d3692ad65daa05cc033051e0a2c03a80b904621c8c34d844b01162aa41f085712e8a2b5c99c86ed26612b5e0a58eff024e066a554c0b904621c8c34d808b08960f0c04b888b9cce4774815472387861426ab58e3688bb025cab59020817300cc145862b0786025c319807507ee117434d844b0172)) (q (ReplayFast.packedGroup 6 0x43bc94d90c68f3747ec3cd819e97d70ba41514bdd987e30c42a38c388e771cec07a4b79847a1a3c135961496bb154c38b95c29627054417a4a59896a27862a188c38e7e2de2432c45f27ed209e4c784d311e51ee613594ea8f6b478490984650f711d1e0838eb08e3f109c20c47118aa63cb22b1d20f29691586b2283fc81074e0c03b93a7088606b4041448bab5e570a0b5c46502ce05ac23b41738abe52d20b5c16b02e64c121d9c82f107244a43de83b287874b1423294b5010a030429b90be876751fc9ea91f2850b44a48f9421b88e2139c09a945c82ef05dc142871f0436141443283b30b2a36a41fe883924be01f40858e6487670f0c71e421b8e3e228c38f81770ac60f0c142804d006601d415283b30e8e069c11796131cc2042c03e87c70f7e1f0c9109129107620cc1fe83fb0b3a164441388c3225a51a4a5b81e709161584094890104361fac3da862d0e2218f22b0c83b296e12c489493cd025600d49c7902d0ac214ba461c3c31cfd209e1e18d4e8e8f0ecc38f83c3050a1d1c085807d0f8620cc8a58e268e8f1ebc7cf43b387860eca2b1c3c3050a05dc019871f0ac614144138e5b11861d1a413c177104e158e38f83c3050a21942b18e5b1187042c03e87c3106642241fe456390ca1c7c1e180790886214c451960b1a9d0f0e1428177006608f41e1801d0ac61a6c217913700d600fc01e83e70496227cba894dc913f0c6c06a43e7859a0b4c1cf83cb07cd158e2b18e3702ee209e28282852ba627c443245639c6e1c7c413856315521c7c413856300f2110c4298177286653146a3456382ee1c7c019943300f247843df84431076214c6af94b50ac6381a413c71f104e01e422188532c161c7cb5e482791861c7e14295d28d9f4d4437986cf03b518261d186708ac7130ca5b43c382ee0f0c28285630e3d0f0e0198177050a158c30483c3085e2f74413904087870f0c30487af0ac605dc14280790f8e488444f898d085e5dca44fc69b0d323efc72d907d1f81209eb488e5a8c13158c304463f851a227a2b1cf67050b0a149b4803302ee18fc1318a590ac518fe14293690c7e4e623a3cf5d1b523d7a31fc1770ac614141428b130c7e4eb421787470b1627823a3c1770ac618fc13193b3007600cc413463f96262194142874707fa20e492f807d021a18fc71b474782ee08f42b180330b162d74917869b085e1d1a5aec59f1c422c4e43281770ac6141414287af00f255ac2218853248e2c4c9d68263084e10d484090e09627141471547478c5201ac18d91f68ac70a140bb80330e8e0074117826316264da42c596510fc2075c2b18b5d225e2534031848701aa563c059894496bb228c7454563850a158c5548b13050a228c6a7456396260a142b14b138e8e098c0bb822f003a0a144328d3f26d2162c3f091371c6e0a14554c079088658323a3c28522d205dc3a3828522d25dcc142860980f2110c42987af0c1205dcab5960b1afa50ccbbc8d708b0b0f5c169428582ee00cc31983f704960a14bbd93ad27662aa494a922f085e1612554c177050a0fdc319824b2ef62aa401993ad15e310c49d98801169a1616057828f01aa55e416c83cf2ca216142dd86af0daa58a419a837e9553092cbbd80331c0210d455483fd1066215471b92471c852aa60bb824b050a5dec0198a59a76600ec2c58827aca20354057808e886b0f5c21a4285849605dc52c859507fa20bc894883b050a209c11796131a7e38d401a912d259609e4720868905992a96212955e94b3092c0bb8033050a296471e822f003a1a6c217913729d201ac01e80d494b305dc12e82851f0e1d1e34d842f13190a16bbd88651a7e38dc3a380fd01fe043471c8de9050a0ff44bcc83310aa582a142c177045e0074125858b2ca207649a782852912068407c83a72c56214c19588312a320fec24c8496913f0a4417a474780ee110c42994888dc756cc15bd209281105de0928bca82eb03e404f86ba82b34444166412582b204948a9883924be1ef40bb817510ca50249c288a301fa042c07f824b056e024c048800d002a009c022804300a207f416481d507425d7215bc2931c82092c8a9882f107620dc91085950bde2324b29870b1c620a3c1458293056e26d4a7491652c5e43a215bc2bf070e38d46f482d9008e592a0bac159024a05dc8a988390f7a16542f7863307ee16fc4329385136a262424389a702e605d40278979004e0afc0484177a2a620e43de86e310c905c61e782d0824b38f43a3812526d2162c0ac8033054a1a6c44f8171129a098c0bb80790f8620cc019844b2ded05c6118869b00f21f0c419807508462d34a698629128250ec2258263056e23ccb7b812912ea05c4485417780f21f143f187c324021ebc7718c4b004e023c09581771fd9227e0ac812510ca478406392130896036a3a3c7af1f0e04940ac869b131a00cc3a380790f8648043d784231dc63dfa3a3c7af1bfd18263d780331e19049671e8159104e219412f824b006601d434d82310c120b34169828b0e8e4e0c2c587e103ae2454047830906e2359422581248e8f08c434d82cd051646ac07f8e311bd253a4997964a8c13219412f860900ee1f0c90086e3a70e34fa304c24b01fa03fc69f8e311bd200a4304858b07fa19ce41c87bd18951826118869b03ae4d3c07c836105a5056671b81591795) (q (ReplayFast.packedGroup 6 0x16fc7dd806b1f721a7415c84871ce2165c44a89d3158e56fc2688ac29f73141494a828b0bd605cc7dc4fbba45e47dc18d817315e24a5470e8505051617ac31985bf1f760ae473888958b2e22527ddce710b2e2a3c5c785f517213ee67388e690b2e575a7daca771ce13ece05984c09f3f05cc6644f8784ba3df27afcfeb04b23df2623c1731cd50ece1d9807895e300ecaef88c39c6605ce57893b302e64c4422788c3030248ba578cc471c2d230e7af88c307ee00ec98893ad04ca116457893b3245e02bc9e3803b00360994988850502be03ac00c976d14de4ecc057822f275a230c1fb803b0862446c8fb841d05a60c3488996570d6616ea578ca0f15e2048a7afc23d2526006c01d8063262248bc05791f722360c3413292b703ad311e0b9844f1ebe00ec623967302e6006c7c3828b1f3e017c7d7d12700c53e7e145801b007659cc1fb965f04724cc27c3c173188e00ecb39801b07ee2d3404a965f028a233a7afc173188e006c01d9673047a229603180cf019a229494a4c47988e3d762828e40988f05cc2278c471dc638da78ac4df289d311e78a88c31d1a230c7528e110ab6311a78acf151c6e452c4198855106e16bc910862b0b3e05cc11e801b0076018c23196c908ea18e4125807f08b248bc94a80af04f2446c84582d30ed61a64b268f2c9e2b230c71f4ee3ac0e452a716c69304960f2c1694e2b9e2a04a407a4c19893e31d2568c45b18d1299698e8c7893e3118c2308d28820333c40808ca49187116c0b9c17318d122565688a650bea2b4a440c4df093e041ca27477f870e58a4090417397ea11340b94723828a20920b9c17317e9138e60c8f8683f704fc39141739c6e05cc1fb88c303f610c4282803b26e220040a2908507b6017c271824b05a61a4cb398b4d0516449c41294e3076622048758e171c7a438c7ae44e39c6e05cc1fb88c303f610c4282803b26e242141ed9673169a0a2c893805f0efe1614a7184e31103115c2b944e3a1d6067c87184e28eff20040a28825027e38c4b3a8e171c7a190e7af807c83f705cc6188b79076638dc3478173112a05cc3478b79186207eca25828b047a00ecb3993710a0a38c43bf83e10c864cc23bfce412cea01f422188532cee390a321c6ed063a0b9435786d925d518368dd8105022237d20fdc23d0076018c008850502e64dc446184270d1e2de4b3980950efe0b440a2813f07b6062c26082f503f618344f3849907f620e4419925f10aa01f432196771cca04146fd4643acd204146fe43e78e7e26c20b9cbf5252a0a3c14588c307ee27c4125888107ce05cc9d984311f3e190a1f3c88113e2092c1fb9295118608bc0b993b3051e0a2c2188801015e0bd41f3830d0c8a075a440c457110200ec047815513e2467c1d98e370496141403b844310a638b471e8ee3284238aa716c23d0d1e0b4c1e7964e910338dc22b85751f5e27c47009295051e230c1fb85052d4e3ecc2188e3d00be22042c28763136238ac716873f1c493ece11e8427125e20b423b8853088620c4a0483fd035a388a7d7c3b313e3380428289f11c6d3e7e9e893b301aa594432294e88c872004057815f05ea594416c94e90626190cb14458584d6161215bc2b72c313dee086967a9ecf16bc32e4f5faeb21f0a7aed31d1066215423a8e36925b08e401d808f028a24b27acc0fb01ea0454198492d80764eba461d29511860af44c648c391864eb40bb85051c7e38f471b8ee3125a38acb04898d0bee1a4cabe4f1b8d72179a771d6271c81161634985849103589c2cd8880918700ec11e806b1dc659cca248ee326e259b411e806b019a130401d967302ee141404a877f030e06243b192e10d1e3a347558e811d3e3ab425a854111853b8e0bb8e3f047a00ec0358ee3011d3c5e29384bc9e2b03ec07a836306d20b4a788d01104ba3dfa785c55521e93bee70380ff1be13be65118a3d0eda28fa773c35114193b1e7b38ec69dc702bc34780d506260c6c169864f0c513b5e057831301a93b3e07d81269d9735f49a74ec7a94a3fd2762c54f2c793af601a93169d6315a40cd4dffa966035a6f9c49f1d2d370ea8981d49afb08b411082f4822f0504193811681cb04b486980e49aef1abcac64d718756066a2b1c5632639355e8f08c3f893e3a5260cc2591fe5020e0418e3c91630104212841881072fd42268d3f010630141f78c191d0e382408693dd1161306660c8c398dc638e260cd5f71c15020e69f808317ea30145bc8c192e4d30c613381729833092c0b98beb180e0964afb8e5c980f57dc7114c0588ae2fd25f5d6871cb52f1ea198d468e57117c23b4711a36207d417a448d821a39721e1ce39021a3802041cbf5089a020a1d9ce3104b2385a041ce3701062fd469f84570f6a57dc5ea41738d1e08c42d6968d2ca905ae1758bea810734fc5fa83c31c6e1a3c24681730e2211940b586e32cf2020a0b9c46504961a3c5e583b307fa162c329872b1c8638040b38172891b115c2468711978e1b8c5ea448d8496115c23283b307fa162c3dc848d296a05ac371871082d71194705816b01050f0e22b83c317f6396c7438bff8222229a5fdd5f71c710f0e22b868f1c6e11941ea95f717aa123423e8e9b0f72162c1fe938301fa0f0a246c48d10a52fe60638e10878700a44178839106644a43de885507852fd60bb8e3e97e3) (ReplayFast.packedGroup 6 0xa43394ff78aaa4fbc429886923fa4b527f8c2572af61f1c3e29221229a4bec222918c9fb70c4c06b4fd788c6518a573c05f01052a6e0c983131691203616b880d0439291e30386ef0dee1ac417585e6943b291c521876f1471286654d8ae7143a285c19d8a18943b0d341a08a1c9fab09647ed4e5d820e2b9c72e4fcf95ce31b27e5d0e3133e26b4262899492ff1da44bf4fc58dca33c27e0c0910756023a7ddce0f1d2a043463c4fb9803a4e5c0344f9f803a076418596b5211a5b127b3c495016e02827aec02927693ce6a0c95f09e3f0e8c1ce87089df71ccc1bf4edf84ba4f9c2208f709daf011c20d4e2d88ca47ca712c6f30c413596a1093f325e1311e02f807a983725b44b08345135d2fbe15182c880b7016c02b8018975b10fca27495d92ba259c1a2897e81cb039458ac8512b650396894912501c9289ea88808293b7110c41887bd2635221651383451439211e12e942522464eda32ec6f513cd15ee000800728e913a63d587a70dda1d5417a40e181c223ec71a40e1914a011c71b846301c2017c2bd80d3108e156c063847710aa480442e805511e6107c63c865d09d211448d0880102aa318a2bdce37008e038402f80d30ab6548442c88550b5e480442e8847018e01542bd8c790cba152cbb2457b883e276c4ee86990af5211e2ad952110a6110ca0487f188a238e232ec5c70bea574420e45178b1618e2274d52110b2216c3f285af02f24b7cbb244e5824223ba0bec7c50fc65d040bc41258aea1e9a070c05f02fa38cc58a80e108c6017c092838faa3631e2070c05f01c205f65e7805f02ee2e82070cb1511f60384734805f024a31c2070ce3308c618ac02f81251dc611e4429883107fa16742c8846308f2214c41883fd10b216bc1fd885b0fca215442e920110a20fbc02385ef054a156c0638c4b09360154000802d00561f541c784e518ee283c63180e109d205f442382fd2ee913963ea84e5108e22143f8952504321974182851709b50e3e0bf817905fa0e3c8994b1580be2c545d6817718352c5602f8c73024a39aa57ac25d2ad52bc607f8eea90871cfc7b3884295ab48046254a93a8d659023d6c5550f592986a038bca93eb116c71f49cb861a5c5a4a5d4ef0f8523ee47d8e36925b055429748fb80be38045e58469280910d613184349187560c44896a4844f089cadb424586320912452c05f179522560aa80f49127138408190c290c300bc416c46927d91f9eb5290b08faf4f2cadb45fba2a64c7cb2945f98b96083c2cb941b2aa1151696591eb0c7514264e5956113f9141636c82e48767017c5e7424982ee381202fcf5d1186017c9d684211c6a1414461824900be08bc9d98e3b2c9e0c349cd8e3e84930924461803b2bbe0eca282c8c30076577c124942110b216bc71e85cb2ece4a521d9c7e71c79092646184491c6d05ce948817880bf017c7ae40cb95062dfa051c545096a2dca02fc03b00be59cc051801b125a2292051c0a30892230a051c3b30a12017c9b880a31c421f9c71240a395e2017c0b9801f0a124dc405188931999028e01d80910b96102c01d967302ca141402682a50516449c2f5933d00c6028c0a282b505760af45308ad5162a27d412c838f05fe0efc3eb80ca82e7017c284817326e239ac3f38e6e80bf017c22788c328aa092471a442b94de06949ab841c8493017c22a840b00be2bc4a8a405f80be05cc2158e3280bf092465681730492017c0d9d45518dd06ae5c58a8313e5017e1248c71252a2bc402f81b30492102c282828b0bd60a3c6398c790b9605cc01d8c6f003e335444993d12c9e233c716806315060c340d585858dca3362124ce1704920ece0b98e3328aa38d2124c5090366017c5788e37076600ec04a85cb0816092c0b98505115a216442887b1107617e49b68e33003e20b4430824900c2133447d43b388162bc4282828b0bd6172c45689bb10a6216415e84430f620ecc2fc8e3f0b0a1b9472141ab95ea06ac549450995e238f20d9caf1036614242fd929491271f9c63b45fba8aa141414585eb18f217ec66547e7844e4de2124c2490bd6018c17591f68bf7172c4dd82b9129506ce0b98c472ad631ba02fcaf1112a10ac02f8e170496515401d825d19a6165c3f381b3012a332c23185cb192e007c43081fd0bf61ec442c94c290c3018c76b82c8905b007c95941b384ba09e40d98cca8fcf3334215c01f0856545a02fc05f1c4255ac6564227907e5c820d9c5cb17dd017e44a862b15e200ec2828edf03fa08e4113805f049220b42cb863b111e224c44c883b0fce218492f8f1f012a35940d9972518e106ce03e81b31df600149654f1f856a0af456a8e34905b141457888951dbe017c11c964f105a3c7c7b88c789e3f2bc47454edf803e00ec03384211dbe02442cb82791c6e4edc4479221109a2164bb295210b96156c78f4edf9d1655ac66949d393a63df244ac8951dbe05cc7be4edf82e6274e12e8cc8912b05cc3198af10b7e225402f9295057a3ee470e489582e62bc444a8e6b08c639c44e98597276e226492f80791f3d274e7b88cb2912b18cc57881730a0a4a54917828b051e2254212954d29a659c42f380b32c561ae435886b506260c3425e93bf0a4e0cd4244869d0572112c090873306fa2a6c76f87d919d63ce407f8a0c912b05cc57892951c3a141414585eb0c66)))) (q (q (ReplayFast.packedGroup 6 0x7860d78449089e31bc340869b0d2e11240d7844d1ce6120c15089d908962b6c0f0922f05f603f407a85c3a3ae39b217dc07d0f8e16bc6a28e6f1cee391c73a84710e7e2a5a0f0c1af0d361a0434b861d03c20ad430e80cd019e1a0424182a1089a11241d582fb030e06bc34d8adb0d2e1304225844f0c4a469c2e18a0b04ee251217dc1f705e90786067935123f61bcc357829d030e06041d5844d0892113ca25827114160cd450c8e56835f187406682b509820a84224844b094e033c241844d089e013417d8c190daa1e5c34b86810c0e184c9a891fb0de6567c52a86bd14ae0eac0c08187224e07845978a2915fa0d5c0d747978b7e2ccc593475d8d36504c54142fb889a2fd422596c1089211343ae82b50c3a0334260844b094e120c22786d51506563c34287970f3a282c46c41af94e22c9c5948aed0be606bc17d880c94171134227829d04e248bc0c0838691b309dc4278ab28ebb187406682b50982112422584a70906113434d868111b21b543ae944b05391b565928b2309922cb22e1c6d5237a170a4ecc00f0026019a46ccdf3093e393474c862b13b1213e65e8cb08ebb1a5c340875d0c3a47ec9a8861309060a8422684490d36033415a84c10896129c46c884f1416295c52acb2514fa144c5388b2715da2cc452a8b2e94fb2d6c53e8b6115e62d7c28a8a55835e1dac7e84a0b875652824ecd6c31c45213e1f78df301b6127c73d8e931bea3a6401a862b109d004600a801100cd236606786f30d5e47ec9a884490896129c226844f245e00ec7e08181030e09c419a8385154609347338fef093e153c56042a18c3a033c241844d08961124227827903fa015c0f582bd21621a5c34088d905420e7c1d583ad033614c407e84a713b231bc56d95411c8d27664ec8a0b1c9a3ac460c8a551a453ac6aa08e5d849e095c7e34a558a862c92505cfc320ba456c68d49d9893e2c942a785391a5641ac7e8824f2a8123667e0829a8c3b120c15a806b03d60af441288d90c3a1a041509371245e051426089d891b3120c15a882511b2295417684c126e2282a56dd1231ce52a6e60c8c6e9417282c0354a5580d642c400e95f8941707ac41282bd05312366241806b11b21a14ad489d891b32094241806b057a4a62412c39f0756067215ac0412a9a109420c81f7104a23642448667056a0af430582a115360e7c50542b5aa9a109446c84890cce0ad41258825008210640358a55153707dca1f86b9224e518488948d9856a2094aa681f7084a010420c844d089615c42b484851536019400e8adb03220e7c46c4adbaa9a109402084190ae215a4225844d03ee0ad42428a9b00d620942248a0b15b621e45a984a71cb92d5e5a98b010ee22d5a72ecb2b09a627726f6cdf31ce52e765ce9180941701042128065003a0ad412582f105d20eac1d28a0b03292a6e12580cf031e2a6c8939113075a0e9435986b70de61ccc1c182e11432399c6b8c981155746045ce8dec856b553421280410832113422582b52256007493d806500ce0334914839f07560eb41d28d710ae2063c2b48485239e444c0e280190d661adc0dd8733070e28645558e669ae31224298943f05bf1ae488942b585be113c22684251ae20ad246cc18b11b10ad603582b504e12e763b88b9c9bdb1da458c4b9d8eee2e726b8c2df104a55340fb842500821064226844b089e033c6f68d710ae215a454d912722260e9435986b705c61ccca934d7183ee122433382b905420e7c6b84ded831e122433382b905392c3e3b58b0c96071da43b78b0e939f537c58142df904a109402084192a9a0b7c4e782f105d20e7c1d583ad074a282c0c784890a62199c88986b9287e2956ad0829c941710940208419089a112c2278065033a003c2b8856901f612f409386b30d6e0b8c77d49cf85be2094aa681f7084a273c0c28181091201ac15e86670541273e41284490896129c212954d141601ac52a857115b621e44e74adb83ee08f42ee82a0939f2af455984d3139d295624491670c1642c2505d54d03ee449a16fc8252a9a07dc2128a55141604ac16f912711b30104035819505760c4415088d904812b66188970a85bf112c22682e9073e0eb41d28a5105be066c50c8571090a399c39b8aab95562b643b68ada94ab29541d583a501ed2956a9e88252a9a07dc21282f5224e01ac11c829894a30ba41e383a52391282e412954d0b8e109402084191416568452a8689052212242b4816314a129560fb82a30bce0bc41cf83ab0d723ac425e4a0baa9a07dc14e91d90cce2952412d54d03ee10940208419089a112c2279371289648bc02f8fc1028a12f441286b30d6e1ae417a912700d608fc1888319061650fc60a84890e6654c4138833515460e04733824d141639746f64a0b9f9e3f145054e5d9cba240a599d0e11665252e4a5807ca24b095caa0512384ba095c7c850f59ce6336c1288cb2a1d343847398597196543862ca859b197d434e01d8298a17f48548b350b1857a5c3256acad50f9d4226253898290e31f0c41992dc8a7f14fc438925f2811421eb9a8476a0fb4d6c98a9580a083150423b93eb253540f614992d8a06719d433787510d511eb689487aca05744a48a1501f8082106c3028066a03304646435015941e055477f80452d42024a54cc62b1531404e0aa8530a01315ac9694673a5ba) (q (ReplayFast.packedGroup 6 0x4bc4b7887cc8fdf09fc79947998d721ac4254461d88e24f121dfc66729f90bf6a3d9188856b065c7ed819a852f10bc34b8c14835f1c4c38d8e6680af113414b861d17ea112422584a70c3a0a5c0d78481090a15a42b882b5089a113c02b922f27720bf4a968b2a86ef095ca8e42fd9306127c74984b51671015e406837703d6015c17e82e905310bf60f5853705fa0bc414c42fda3a207ac17e80fd03d6213c3cc824111020efa3cbcb6f160e1db45b843bf83d603f442784c1094e09e43cb83bf0fde20a612b974e8fdf5d6c8308df31e2a419a3cbc0fd04960dec03e87970fdd1e6613c823710f2217c8ea86b10d6a1ccc3cb87ef00ed0bf68ec819480af07ac06680cf031e064c0c48057109e0a641d280f7105208dc14e866d05fa47540e286b901410dde253806b031e064c1bb88d90f324d44b8f48d991b207dc31385bf28f2389c752825d273209c455c48d9853220a61388a5086ef01ac06780cd002209e400e86cf00ce00fc4148377109f0eb417a4829909e1fbc9a3437783261e5c427837703b6162c1fe882f10522caa427c7e10b160ff44178983105344a424f80db225a39ea406c4a704f21cdc414806b00222764067818f032606247d980f511b2213c00e86cf1019213e13b884f1566127c30689f71d25236606780cd075a1d8c8d987610d5e0bd490c86f304e654e4b4e8a190b7e51e4730482983d647a4414480d8f2e2e54406482995b207ac39b88d910521e5c5ca48d990f22206307885f8cda0a72414c73704f22fd440691e90f2d20365fa87ef00fa399c12f825320dd1fbe3df87c3225220cc1fd849f1b2244b4866479795562e74582461d852e06bc240844b0892113c2538c1913050efe5598abd098a2ad217ec3a514a20e0c1be82370db246f48ea4297835e120414b8485089215c443c8e711cee0af63728b52852f0a5c0d784810ad215c415a8449089e0bf415e8c6e85fb01b402f823d1cde39dc06680cf031e06247d989d9096a469431f80f51cea474c39f8a5c857b112472381af0ad211247378297035e12042428569056a112413c84b5057a01ac7d989a0857b07f411b915b1c390a5e15a84491cd106be14b8449056a39a414b81af056a112c22482fd26e248bc0a284c11cda4dc415e8e6e85fb0a5c2248d4504f22d9c14b844b089239b43df82fd052e085c0d78489085e112c224861d094e0efc03087ef0f2e092cb0a91228fdf1efc045879704ae3f723cbc9ab133213dc03e43bf877e067c07e879700fa092c12b95371c8d1e5e7c3807c877f129c13c83d922de0efc4f3461d9cae097cab843bf896244b48ed94b685fb11242268e73052f0ad4226844b04f20bf430e9011052e373c89687cd10625b8a14bd01125ba20bc4258835229a0efc41d912904f23a7c14b8d508c3b0bf410b82b5089a112c9b8944b0c3a434477b90c90a72220230ed3711d2e4b744178835109645341df8e9e85fb085c0d78489085e0ad4226844b08920bf49b8944b245e4ee430e879720461e5c3f7882f107612d4812859526da2dec2df936f20511fbe8a98e948f2f4dc401992dd105e20d441c884b229a497c1df879700fa095c7f24797a6e2041c6fb461d8066402c24f83fb1072497c30e86d5820e37c217ec217006606bc244842f056a112c17e86d50ebb431cae2904e8dab00cc24f83fb1072497c93c8fde8c3b01f4309c2571fbd0bf610b8033053a112c15a81af091210bc10b82fd25ba20e492f861304f220bc41d9129052e187412b807d020e03f436a81431a711b5693e852f032e0334067805900ba4ca48d8461d80663502309d2dd105e44a413c912d25ba20bc4258835229a0efc01986131b350efe97e80fd077d184e96e883924be20bc425825700fa03f46c583bf893e14e426f8467096a217c848851e85fb00cc13c82fd077e454c4179129225a36221dfd05f1b9a2fc441e844324f10bf601982fd0b2a417c6e69279118a1efa17ec27907fa20bc894883b052e362217dc4bf0d7217a215ec539096a2dd2150d2c703c10a5ea479473296d085e2278c6883c3172c31584690cbd06be0d782bd0c3a015c0fe84490896129c0668483056a1134227827903c20e7c1d583ad1f82066c29880fd0982085c36a95a90d0a0a7210bc2171ce631bc8928e46842f127c7268c19224a37ca0f0c61d035e07ac89341af856a07840d7801d0892112c30e84a7019a120c033803b042e0a743428879052e0eac93e84c10daa26142618986852f00fc8694217835e00742418067002207842268449056a46bc0d3844b0c3a129c0678165009a0a9415c82bf0eba56940ea86dd0b76486435c8337211a53441c486d514fe273c17e83bf10521fbc10b81e516a22cdc2648b4083c306bc241869b052e1a0414e41af8c3a033c24182b5089a112415081af03c21a5c34086130de60bec88c954e85f71ae435a82fa8c271acc35782fba9a20bec29641e1835e0a8430e80cd09060ad4226844b0892113c8d786130b7e129c3c58bf503c2127c7118e9526d639320f0c1e1097e1acc5408b27273229dc752478b894e30643cb4613889211342df82b5235e120c150861d089e09e463786130eba3ed2309ce711c3a3ccc72342fb8cd20eb43af41e18a5a1b543c58a82835f112430e80cd09060ad422684c1035e39cc0f085bf1ce239bc7348b351c39) (ReplayFast.packedGroup 6 0x208446582e10d7a299a526ca7709f20c3401184f505de0f943b383e3030e064c6fb932b0d7e293457c85f705c21acc36e911516d61e4c2984af98ece13e435f86e7116621f44b58a67869656c2526ca4d14ce0e5406f834b0dfa2dc4ad84a77aab2008c27a830d05de0f8c0c681932656272e4e58910948b00ec04a4a1d9222133c48649cb943a243244bce45112e398a182c91912361da448b421d860a078c10e44f589ea008c99589cb07d2064c0c6890d26a2532a50ec4cf122d27663ba876b1495272e186923b01a926ee2f785e914ed0a7e0c9829e934b28ec51b85f713f1103e2078b4a89eb0c3427a89a48b1b15042c649a5a656471449480fd139638e2494c0fd1df607b2490ce4502220424642451b9e021b947824513899e2712288c51b0a2624a428889208a2b399c72f85471cb5144e28985151349267e047829883eb0e7c0fa975c8f3b0c3427a462780965bea306c7751489008e18680d70c1a0c3417086b301421b74011956100ba016406a83c91fa206fc00c460d861a03546fb8187031a03da27ac19301a90b160d081d8844318347e28c6c83a33ed472b41018f3a22a2011d21900461b7416382c5061a55843f0912f01ad008e011956081a32ccc67e4023a4321b4c11080d10c4e446c9888023032613d2011d2190da60c3431380d1044226ec1e48d7d0046276406b4023a65637dc11092190db21b4c36e80d10c4e26ec0c383c92eba3a4c6be83e122364c4401186af018203cc50e912f03a204045a78083133d2a3e0e7801883a31d7c14682cd04ce074250ecdf724321b74369911b2656088406886271376061c07983c92eba35f4060803f03ea1f841338ee49377446c98884f59f76242a080ca1d1d5103461108df7061a189c88d89cb2622064c068805f045e276454780f50202242a0e8d311137635f474982cd049607440118af91d663244678810909e93b963139311133e52a46be975d059a3a4c0e8802315f3020c78a8c20933f2be46484627846218a431381d11faa0b3228dc9b1133e146c49141019dca04046484ee59dda3b940858eb69ddb041407f8f3e8fb33bb43ec8e629ddb1c5c38a90a484bf097c80144f5945228bc27a8a2a969f3bb4851810920e908862f7958f04412a3e1d08fce84430c34b8c822093770e8cbae4221861a035c1868221058a5584ad281a12eba0f2406a42219376558454782cd044207444da49bb969e2a3c15f8fd5126a17d44dd4fd5873e07dcbae4fcf81f205725a7c22124321b744db4a8faac2072c16389b5044355845478221169e0f2450d4b4f951e3f3cab0440f881e2d3a7e7c22f27112a3e9ef858b1bee0f240c3818d01ee2a3c7e74fc58c1a318c0848c74951f558418681bf039e0b14547975d03f23f1400c4fcf8b163f3cab04fd1861a035c89381a12b493f3e1e4830d2eba0684ad280d69f8b0b8435980a09f6b04447364f87ab3231fa5cbc5f715992a3e5478b9717213c569098bf51b612a7e087825b0e362a7a77dc4fb09f22652759cd1d17ea428a758c39d06610116022808e9d27011414580949bef0c341ce82e10d5e0cc227bc1ed122213d448641ed9232267427b89ae83d307b40f448bd917a515a6f8c8ad27d652da6cdc669053536462a787132d05362e389926a86bf00d41af92ca95e711ac5794b15a812043491f412d88ca04b40429129162932f6099861c996311944178833225220ec42a93cd296e144c23b41e983d200625d6c49f175a48421abc59f06ad32060889366986715549f493ee8eab1d541d5853089832004047804309812fc65f8905f041230ca5f8c20b041e30325cac59f0b2e428a5c7c4e7026241f25bdd29b263e452a575c4e100e62182435c6af2309140e24f886b0a052a7e8a58ecd106a111492a4a918d725402547ca9f151e17c45484a9f8bee17d45c74a9da39e006420a80bd0981039623280e492972164a31488188865902423d4752e6d0d7e9f5948886bb00bc44043598b3e211a1abc25d12950d3e1a7835706be0d645754357869e2abc1ae8a9c869f0d4c1ab834f153d2dc6a40832495d3078c153919494370c2c17a4a17875a4cda301c60322c50d261a4834106b60d6450f43498692285c1af8ae886930d241a38a1a96df466c7bc4b679d8e331a5b0d38f27e652fa5afc01f084201040344b5b8412084c7134ab3a8462aca555c73d15552c0e3b88b0296b3093c7ea488b844a222a5a8c68127012d061f8976e9677095cbad4b378aaa2cea54bc26329d10e2e0fb968a86030e2c180484990922d622d4c471152d068e2d481a28f731a4c3dc4b35829a5d22598c2672ca902de05b9328810f11ac04348a188da2282597d39324512cae2369532964b52bcacf8092964719942964b0799025022582c29d15c91eb622f87ad22a92bf6432807695e700d43a886710cda09e42e3934a95db11948204ad98a82421a560c42325ad2af61f8910c9573110c42996e0956b110caee4ab3a3323fd2551c2372e2529fe020912a94fb116c6234a5dad7211e22b0c59b0ac1162610994d48347068c2f1858894af1f7409d4a55841251fa528c47901324b12505c41f25d927de12b970282b34aa402182930d0646ac0ac44ef90a613bca9049cfa40220cc98c947e928b4aa4759941091b30824aa1488188be500a42fc6b90b79213e8e68298901b))) (q (ReplayFast.packedGroup 6 0x1f54003914285430a849bc4843805e4d6c23385cb10852b7e1278f7095bb2e2c5c6877716212abe396868b0ca5058617682e902c12ab656e8aaf0ed22ab256ec7710eda2b72558cae115621ddc56f4aab95562e745584afb86120c440ed44a58dae129257cc2090f952bc617782e9048d2ba6305911694ef0e840b0444789be11b42234a6d8e2648f46c54101845e04040088dc300d5299e341823d211e08aa52fc737035e2db252dcd7d05a1294631593e69133095c9db8899149f497c93c4a4d849e4832522c73d0ce128e62329486946b4f349f988ac943b20bc41988c510aa14dc39549cf896e1072331c029139e1f3ca4e446f88de09fc39f866282bf3f040af49cb805249a24dbd2f928fd268e02585e508352676953847492e74d7ca3b451f88be12d42a0851e8f9700a4a3f87cb228525ae2a6920c92cb02c406a45458c56151249bd35d106d24ce276919f114d24c608384e1289d24a639286ba924f026c76549258aea15f4491c67924ed1e163c29426923f0eac98448cd87565ac216bc6c706a20b5a465c6d12bc91b4e369934c918f03b490340bd817a3e62460c491295921d611e97128caf12d422284410a82230443a851d0cae52349f5840c9183215ca46422b845600fc01e966a84570194033822b224d22ee232846318c1224611881d6902304fc93a48098b8e5d92402c42f25051fce02396388f3b2fd473947458ee2264a373ca6d100a1db43bb877917151b76158876d0b5115ee1388938843b1afc10e87690fe622ec373408988c6223c4268899101244a413f85a9228602241589575072215ec28c95910dfe1d12312c463225209fc2d4914301120ac4aba86f9072215ec28c95910e89143601a902a899f152c8ac44ab926e24cc2f88930880b259419c8972872b224423d43738ab2395206fc02908ca11e4a1482c72a8e21440f1830322522ba404287eb00bb0e64052881080b326b44d787691361008ea95879d00ba008c1b88373061a4f7c1e391a72b26074c06f839500b2133a1cac50d03a6564c36e8067080a12ac24993a281bf017418693df234e074cac9802301be0e54460803f00cd146e5198a35098a28ea06fc02300ba18943ce93df07b20c348d381c103a6564c1e3818706e20d841b981ed099e037c4e544cfa11a019a06fc059099e247c4cc899b01be25aa267c4cf135a25b44d5892301bf185406f80f70a35133e26184cf1346006407b8f669183101425348b59fba095c66448218e262e12306ca390c1a290a1a5c05f06960faa40fc39f057e0faa40dcccf0de73f8c1278f8285c70b8c67c46c587461e3c1f544f589ea31ba27bd19f23810176a95802306de0174679830d09ee13e600e84f880ff008403f467b96de09446564513803601fa27ace6d021a381202ec79d00b90d2e1d0839f14890176312802306de144c011837106e607b402e4101845e13d202ec62500ba008c1b989871322040431b867b136d04061a581011d2d18963698023061a189202ec023061a017436986258c4a1bca163c46514a10b1603d904a80bb01743ce82c506963f8c18682c68cf7133c4cb42c580460dc41b981ec80bb0c3406b802327be0f1c1b7806100ba19ec162975c8cf7008c1b793df2aee064c1a5810106e20dcc28981ed0c37397430d462587b2035230dcd1f04a232e2289c947129e133c4a1434b8f3a0d2a27dc82916dd0d2ea95802306e20dcc2868cf306de00741a584f984460b121a5c023072a4f7a080c30d004604041a584f7872a03520f7d1b703de32440868eb683df07bc8db44f5803a1f840334395878e449a1a5c10100464e241e3975c85c72bc47a24101861a0404163c02307aa03520f7c103020e32920f6c92909ed0406a9581ef00460dbc0808cf3034200740ec410180460dcc1b78653058e04041b8830d05de0e541b0845705c619ec33c83eb030e114c07b81ec864b3a6c0838c7e83db07b4192834b143a24a474d434b869613d406f89110eea246227ac9730eea25b21a5c9230eea249a192c91712e2037c49241ed864a37d449481ed12221dd448b43259e0a3bf4b238ef085c7008c1b9836f061a0b1c06a8653089a207a163c023061a0dcc1b7865305de0e540f7868b0d1a19dc1f58187064a0b1467984572a56423403384270c360b8c35986af29a21d7c1634325861a0c9400e80d6864b008c1b9836f061a0bbc329868b07d6061c33b868d072a07bc67982e308ae1acc35786d30ebe035c02e86250bc25344163c5331f9507be18681ef064a33ca0f7c02306e60dbc32981ef08ae0b1ca95822b00c20404812898f29622622163c02306de0dc418683730ca60bbc1638395069613da1cac1930f3e0faa1a5c02306e60dbc32982c705de0c341a583eb0f3e24a21a5c02306e6064c4944023861a13d40119561064b088c06b4023a38a0c349bd8325069637dc4b8830d004613d417783e3032637dc267896c86970c94186802309ea0bbc1f1819314ee0f943b3818709f213ec362834b0dfa299c46388c1116a206c17086dd072a144c2678a4f2b5a297a289c023061a13d417783e3030e24921cac395119913e6186802309ea0bbc1f18193135e144c192d32b133a0c3401184f505de0f8c0c9932b132a29dc186802309ea0bbc1f2876707c6061c6fb932b09f2293452d8afb072a037c1a586fd064a) (q (ReplayFast.packedGroup 6 0x3e423edd0e9285638ca0bdc57511bd04c67ff93bf1b05039e1f8845f0aaa11ec42984df10b61f94428884b0fb63fdc08196d10262039c0bd95d4a1d311cc70e90e1988e34f2289c2690232144a869cdb300be412a858d003188e363a848cd7b188e3e9a843c45f08e611e4428935f2dce2312530ca611c01311647d8c44818b00bc1ae95f100a203141fe405d806a50844289429225201749e6507da1fa23ec6e75075ac225862837d06f08a638ca837c45f2422116c63a443d876e10f279dc0731e7541ae22f896aa083117c03c920d0f7e14dc4624505923214144825033885a08f400f85b303b254bc0ed826326553fd62a9963a957b3fd4b0182370b6600f49ef94cc89df18ac037825d284a48cc3df844309de2af23acc7590e1140ae3a885749feb10b48954f1984ae3c6259bcb371ed13fae13794fe9fb70274a9a4fd5845e017c133868f0b5a4ffc16684f922613ce624f83f88a2f47f428b4af384f250a252bd12910a257624edc67915e5221e24f854d289d05c611d8170908b174c7ea4815907a276c422465980e2117c1f8885310a244a441d912d279a57c4a2295430502196414180ab041a204c3a18a568fbb518c2e9c071005e117c1f8885310a22154894883b240244b49e695f1288a01440f383990156083440a88190fba221c2e98581102651ac270813a94af20542708a5680bb3ce40f39543058e0c0c02e4eb3a7623aca7eac45f28c53f4604c948a9ecb04447b24ac980521194aa382c708f250a4100820d10a244a404280a515913f3e390933a9f8b1bd43d54fbb8dea1e82773c4992a5d32f6726849f1c8d0d163b6877113890d0e9f98cbc83f30d141a1891883e707cc0fc80189d8f0eb43884d9b88be532264cc9b50bee26fa5cec3f109be49925b5cb6b01fe47d25b5cc991bcd2d9e5b587aa9013011c5a6827910121072416c02f09be20b2564c3990ff517ce5648ac70be6298a597c45f118a5252574c5ab2ec92b6e24f8e228823117c39593eb08211ece0f5866e8e3b396c9068c6c85af1b1c16b87b30e392aae8679105220641946ea8d2504ae2a3e13f937c94974744338480b85d60c2c3e041b18552202c0d84a49a79e45d4b494a258286088250fc59b0b3e41b2504c193226928067f0827f1b0d27f617682f3048d27260578a7693730eb46cd48c18082106236dc7670db5169e2d39352916b0c6c8c846c5862a1b12445c2951115225e17689b88db711cc87140e182ca0382203c6db080d22161ce830906c20f923ffc36923bd1f7e3ef87fe8c2f185c2df486b873e1822294c52923651fae4e98e728e3f2b6c87a425f9992097c7f546d1916a39ca2dec5c318dd16ae6c18b9d1fb91426175917085af0be416b408780f2110c0434507a29e140215dc311057508669af885080bb01743f58218895f084c3e544ad84aa3f820dfc1bf151d12a617691f0869f010438f424d910a0ce41a88a1e838f0334060801f0892004c1268565031e06240c9856b08aa019c4358453038e102424985c50f32141c25486df0da2028407b83a9064e0e9429a88c1095a445c33884af225e0b0c1a78ec7144a334a1a7caad1cce0d3c5008ee70a1112b611e82370c1609dc27d8aab1cce0d3c48141c7803e004c03384532b2627242d580a11ece1acc35c8535285e1d6c1d483810442071c11e823704ee13ec48141c780ce12b434f912f038e286444b8a088b5703dc04f832d07520c9c2d585a504ea1cdc2de8a251d8e2ab4733959913fa3b9c5004a2598fe09d45568b670dca0d3c5258a490eda28922dec27518f21cdc2718aad1d510936009801f08a2114c22a85bd029a49f4298852f07460ea41d680b71ece3e6420d8067203e10243cc911715d24b8411b8273049a25022dec45300260334067801f00ce08ac59796b5016e515c05086b30d72124c2de840890d7004c06680cf003e019c890886b0a6a552c05b486b819a033c00f801300ce44842b584490a4a449c968822b2d6a07ac7e28fbb0ebe1024229886a9f8b114c8194fbb8a5e14d42b2856b0b8a1d7a7dac4a7092d3e6608a814301ed3c5e677938c9e2b45549f994209bef1d643384cef813e54d2562c13d2d2d274626f853d2a0d12364e8848d0216043c63a4827904e260a45cce6704a63952459cd9d010636c243fd0f721464eec87c487d84ae09fc8ab44af895e1aa43384417883e105a355d1fd10d2154c389958725f518de2bf88228b4306b431b86c30bee56b445c88b310fe21f42d086ab2955022604496de93a359e463244d593a2134426a8ac499370ba417582ed28a5123664d848d1bee33ba64dd67919353bf601e96c49df70c4c1cf88cd05ea02cc29a42bb873e0aec1f54eed89a24782058c0bb1e2d016e18b80b100b6035a160c31105820f92772c31105820f8a765c7c900f93ade9c9841c9d674e7404a436f86120dbc1f24e5d8cda07dc3384df7821e31b26e1c6770cd92e568528b951f4533ce03983ef2e8d32161278cc881a343a40684b9d84fe40125c6c44f09f719ec27d8cd495630d144fe467b89f619ea556caad15610e562a9839526012e2e127910090e321c493c41b78b2a06da5b9c46524192dc65c18b850eee2c2a5b7c9af16db26b43bb897696d719943d24b4f90a649125a5c2571ee12c46905927895c30f6480447d58b962dca003d1290c56) (ReplayFast.packedGroup 6 0x41048234b3b91a62362564c453085a2b24729879f10525d5a564ce2f085a114c3cf82572ead2366010879f08a23322043c02111b22b2404387dd1623115c82547dd88a63fa2043c087284a09744328aed0fb9021e5f38b3b010d2b2646c802111a6114446f874f049e2bb48208c1e91bf115c7d348d98f3e12845d28caf0caa2b22250c79f043223645d142198f3e32b2010c21900423ff422984a120c23e5412e970289431e7c229861b2101086610c802108be12847c8854d241a097446f904a8943114c7298c0f1c3108660108219108a389a10cc0210942234c4228fa72bb219dc10c48d384ae4202250c4530942234a52bc27914ad234e7148845956a4dfa3c9c24f0c6f154c5b944a18a9a117c588405d84e22aea010c021006a1e7c22f87db00ba336c6728ce1003e10b45768ce32bb22144894883b227651a413c85c70cea1d6c115405d8f3e333c3cf84a119a61e7caec88510c6e017467f46378f3e18b62298cd4872b154c23d8853072a1aac259c58b1dcd12863cf8cd308be11e4428883b28d252dc42c887310a647f401a942904fa1f6c01086550f3e153494d84b3195a09443c987130d560e5497d84a1098a18b431b877d11a61d2a3c9c45f08f2214441d929b22524f34095879f0f2633ec93f8d028f271e7c2168cd90cfe2632010c0210f2621146048bb388a6304a422c79317fa21143c995d910a6110c9bf8be4908b1e4c010879f17661e7c2298ba88f271e4c0108655108a31148308def88a64112622c74f1f8e114c7d14845abb20adc22f885310a221542e9844322524804a334793804219543cf845f0fb605944228ce7195e33842e984772916154c3c98ce2908b00843cf88451a3e347465c86772b7a2952422c79f0caa1f6c0b2884519661e7c2298cbe981f2ad4a12416d8f3e32cc46c8cda8043008422f816d13ee30345f3825d241a14ec3eed041181d05b63cf8ba28043117c20587dd02ca0084a05816d169609747ca47dd8caa117c6228b4b0fba3932622c79f18d623646334c3d95da38ea61bc579130d044e08993109863027c07d4c278ea2309a5edc4df0a764a94a454bd7a3be03da56cc05f1aa129f622d8eaa948b017c69f42c5858a367a3cfc4590f3d27d604e96b493b71554700479f8f3e115471948df88a6391a3eec45f0fba3862072c0e51bd1215e8748bc88f5b127c4c1479fadde38e23c9c9db1ca9196e22f8ad88823165479c43bda53643c2136c75b029a14d20fad61f291504b69b890a081cf031c5e540c58d0e507a02ec67726bd00863ed805d18d238f406286831c72380401082192c31031671c8e0113ea00840628fe7006a04b42aa86330caa117c2398ff71da211ec5b0885910a221cc894912d279a09e409588df0ece1c4c1de86a9148a1e02062c03516c2421c71d40219c72117c7008411018a017c6a7931101fa08bc132855500421a0c13682d30762039c95c80c110ae05fa073c015007a07d40ea40c588aa0a942aa8655034e117c07393ef10a6214442a88311076480460080c52001039e0739619034e1954152855510a6214442a8831107648045db80c51a89104622a89f50c6611cc719807b1a7d09b611b82652481039e132815880bb1f6c0738a7d18d2380413684550c6611cc6a78035204a155475387ad16c254844289129225a4f3413c812b00ba3944132822f059a0b2434f879f0f2614c4816405d9ce201745eb426d9c02115469f8e391c8238cc2aa952110a244a4896827910b221cc01a87ad00ba104432d8bcb046e38bc13282c9059a0ec434c8e430e261e0203fcd43023209b403f4a7d81ce1f6c4fa8cd319aa38046188a7d1892335c3d68cc494fb348462c907519c11a2e345857c91f7116c81340e78fb623ec0738c6894c3114c693417ba21a34ca073ce0114c230dc22a86330aaa0fc4239911901ce18aca90906f10a639bc0bd946a81cf11cc53e8bdb0c66117c239807b209a41dc073826d1dde046403f4a7da15e29f461e4c3788aa380461b847308b641bc8014c3788e6501c22d8c452171298622a8def0c6638042398a6120de3ff2530c1a708e643cc853854914fa01ec3958c37054a214c4288a6110a937be22a847308b641f48524a61906220ec90080c491f731a47008a6108aa44148988def08e623ec5edc05f17b537be22f863308e601ec1f88e752d3637bc9df8bf6a263441422a8a6108e644c447d805f186d44c6319847300f639b288cc633034e11cc88c912580f638ca88cd61910aa4804428883b10a620c42aa8473054a23ec0628e74a20b501c7005077a09a3fdc83b4a6194c2116c8824a6188e629f4530507d810241f403d511588ae311a3edc7db18d144362298d00a20b115473951038766360a869d0d3184543d622b8bd8a1d3017c69e50e188e6430e03d8d509e2b01ec6ee405d9e2a3b8c02e5075a2aa4fcc92c47db88b21f6a837c8fb00f531166238c4500f510f6b0894c4877710f472a83bb1c89295e52b912c9fe7111486147dba0de1f6c63441ad8e2606b446445218256148242bc7e310ad237e81c90371fe640b408c875101ea02dc29a489f913e1f023edc4550fb5216e6c6805f1fcd1f6e71f8e011c7229843ed95f71c651f6e3ed885a90af215c9f7485b90b6237c83a88df1b0541d602f8fdc91bf167c83a485b88e643843f2cd6f00be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321415782790a420252096cc5526e233ea055c5592b11008632b8e17004202ac10795428157117c0108adf025a502c05582c486bb0a4417a91272c090b16162840b08be0084096940b1c0213b476f85ef08e6153483584770496214c221807723fe236469f80fd00be10e45e28987190e04fc2b98e930d260f849fa945b03290b1622f8021025a502c56f82c501570d7caec8aed10a621442219129107647fc89693cd28d252dc05583990b9a04ee14387df02750b1622f812d2816380456f854d08ee214c22191ff17e635fca258ec8825b04b422980211dbe409c228812d825a0084456885310a220c498e82c506ba19f45fb805f26be360a1aec8ad10a620c498e9005115a214c418931d06be440a162c021115a214c418931d08be2b7c7ee412d80420b145fa80211dbe117c56f835d025a01e21aec45f0f7e1f0c221883b1066214c98e847721a614dc94d835c858b117c56f8edf08e6412c162931d19622874833435d918a42b215bc67929d500860108656845315cc4d541ad835a5a92043c4a71536260a010c229280e021c01082a502ee0adc114835d00ee03f4041845f1c024844b7a82270e5611f429b843d08ae0ecc7e1966927f510f67e693fd1fb10ece0888f8286bb117c3df87c310764804419950f227e57cc1fd83fd03ca0c0c2bf86c90fd90ade043845f045200bc40a96f507261cac26584c3265908a6010808715ce117c9088bfd010e0084573817721e9021e70b80871c7905ee1359458810f10f404382b702f61b8c114977882f70084700835d20d60ecc0bd95d88767092c12e82591796114c11e8e6307aa295c164435da10208a612e8228856f021c21e845f1ffa0adc31a817b28c50ade21e80871ffa1b8c010843d056e38044148f5f16f22fda15bd06b1ff905ee32c85d2825b1e7c3f54087887a00840bd812d1a7e0ecc04393f904b20adc70088650a9a47fc1ae80c108a6398c1ea81fb1da50ece043822988a6409a096c8a5025a114c6a8412d8452117c09642299786114c2168dcf04ba2bd4bbc8dd10a3e380210cc22904763aca0bdc43d0042117c0bd855b08ee214c22194091ff905ee700817b043211cc205804d08661a3c4c6421988be0ecc6d68bbf0a9a2de490682591b4505ee10c82a508be434c0bd825d00be48d4906417b983a2efc61184ef02f526162298e3e91b32b646014829a1020974739451f803e299a21ec4570879128612c8d80887b117c7b8825d1c7d08663cf87eb27f105ee9a18c24810f09749fc40218a3e236428f8e190042147c414808708be115c10c845f24224fe46064087804220a4043936308be484422b817a810f20a428f80210942380415b8457130a395482f8e0108be156c906843d049609642c58086930b380422b82b70f3e117c2af88df90364832250c8290a3e00843cf845f08ae237c9b896ef20ba206c25048dfa422366242dc49f1b3120a601087af0a3e0fdc3cf8473058a13ec9b147dd8ade5c523edd2111a41196e9088c588a3f147c32bc79f18d1147e84080210a3e195c22b845f16963e2232bc45f00422d2c127936308ae438228fc45f043348440bdc79f103504b612e896a804300847174087955e3912010c021174a385a010c08708a20084043c79f1991008610c87db00421e7c667879f08be153423b885110aa44a49009141010e05ec8aa812d14c208ac9b88ba2825b195c096422b88a6317a043c45f0a9a11dc42a920122822144894879f010e34bc5d891550c56317409693711a49021e128845f0a9a11dc42a920122822144894879f010e45546278ba3003e05b6216803b1f8208aa096c45f0a9a11dc42883f12dd2196a043c54d0f3e117c2058bb5003e10b41ca808718c200ec9b88d2900ca12d47d98984810f1e7c69b8aed1a5215ac4c34021804205b4043812d0a3e3f723a7d3711c01147e2288e1908be147c42d88df08a638042ad920d08ee097442990610886502228fc45f0a3e30342a6920d04ba2eca28fd3f904ba1f72096c08702da008422f8d951ad604b4906854d08a23662096c25d08a6367a043c16d08be147c4148ac9049e04b404384a1169648342ad8e0126e2115c856408788be115c5a58086825b05b4564824f0e9e147c414845f16221284906854d025a4932588c45f12d63072564c16d0a3e3df4414c4511052093c3a7845f15921284906854d0ab6380446f937121dd2b2622f8b4b241a15342298c349053389c228879f08be20a446f84531c02156c23b885308862b247e384fb2af52b2612b957b1c4520a62298bc910ca20a403c451f82da008422f851f1ade093c5a5920d1b66153422b8dac8a3f05b401084511a7a093c22f8453169648342a68dce8943117cbbe416d80421e7c22f87db094231540b68ba908f2512c9b8922f10a2322467d812b1096139c28f44a18f3e128463548d98f3e31aa250c7db0f3e128462e8e270f3e23642288d1c91b31e7c22f854d08ee214442a884b240245045d89371245e349409593d889431f6c46c84a111bf007c216973291b31e7c62740879f4e1d3c61140218042021c46c8e271ca2117c9bf87bf088644a442993cd02562bb4816925308fa40e2043c021010e23645648b3b16222cbc700960b10a6110c9bf88de965f2f9c2b28b2e97cf2bb47d28ba5849e420259dc08711b22b248918aed1676) (ReplayFast.packedGroup 6 0x6cc42b8457056e559c68e42b782ca155415b85550ac10ade0f78bac8367058c0d9937108ae32842299647193906ce157816303660adca19856308ae34722b1d71d26390adea198c79263a20ccb978cd0855f058c06282b3222a402c15982b7055e22bc70042b78566058c1578e01051a031464591150ac63412159c0c505650abe0b180c5109e0abc9bf844310a60adc22b8e7a856f4dc4a458e7c855f017c724428d82c6017c0628457051a0abc15b943318d222bc40d80790f8620cc98e9024856f115c02f82b718e2440480548158aaa2eb2157c16300be0314157815508a6024c13c82b3286639c47ee8f3319910ace2298e68855f0a340b184570076017c453943308a60abc67e88150b82428a157c457119e0abc9bf844310a652fc7ff42af88ae233c1058cf919f6155423084df29162164428923110960abc33c8d03190a0aca467d047208a170466d48a788ae03142298cf7212a1704849468f88a6425a146c163289638020b1c45708b624dc14688c52866058c4538fb71a22439498e883924be1a3a453c937119e0a344629433114e572468a48a7926e233c1468a5714c2229c65b4a57851a295a530c9370b364e0c1468c7294af04346394937851a114c735428d88b60a32467c1631c010a3622b828d119e24dc52b88af1b11295e1468c48926f0a340b18d5e919f0a34432c4531b051706230940a851b2314a1984650b822194afb88cf051a389c2ad8936851b0a34711493795ce4834127905e919f32e41468d1c90cb114c7fe85c10dc6215e2298c6e902b114c85545c188ca2314a1981630b8257dc7898a5d1ec5190eb0d931c8b83058c2298f1c8ac715540818bac89430eec484448b8b16122a1aec0c51c910ade4328cca851b156c2b1416388b6058a11cc4651a7905ee9bf87c31066166c9ee83f882c7115c32184a1118a50cc2298857056e058c52b8cb71a2a337c6888d190b36082c24f86e5126e0fe20b1c453118a12843218857056e19f4135817b2c2a20541468239119e449c1ae85c102c50adea1982b7199a295e71094331d164dac72546438942396c462943308a6190c639885714ae389c87282592201295e52b8bff1f6d295e12c859b26d6320482b485788a61284735464398e639ac5738beb1cb65a246408e868c73082c93744a188ae23142298c690942190c31c943314ae215ca198a5714c2389c5c58d9c94c3295c6a0936b1a79295e6d68d6f1b2a1534522d1a926fd18e646284530c71190e2508c69118a114c32186391489226e76d9065020e226c8ff4a45abee11944cec81b1ee125ae31382f491b3134c4ca464398d2128446284530c7211944b588d31efa093c7ee4639a86619f4135817b2c2a20541469127119e170433e826b2c2a0f5415b916b0ae6067425380bb1f9512864628c690c722674a1984a10c86215e6cc8d7526d63732321c64311b2389a321c64316b234f2250cae71a96013432184a110ad190e69e86431a8526764ce95f715ce388c51ac46514b92676afb899d2e052876bbf90ee933b2d647ca82531f3918e663484530c7125ae7d18adf208918e66a28e1d08ca18e483982591ee118e629086388b83225c0a384bb0cd614d20b1d43322d60f542b9819d094e058c4f342b78cfa09ac40a9615056e564c2e048d996b24402469c46512d523160628e3486bb0f541ae48ad849e2dca452c2532e0509065af824105da12f2432c24f1fbd213e0628cca905311842328dba902b0a441e482ce9023099cb1641f78ad607da3fec58b04964d9a0fbc67924ee1d4426181f7104a0a623f6c4e113391b0e361882a8fbf1adc05046438222190a2e0c3d504d61ee439685c10f9358c4b40435d822a0a341ae479f87b215ca3c3c6790e5a2b823c0c26f2c651df69c18ffa8e570d7c07d468f9e42502480b45cd8cfa0a4c0aa85cd0ce1195e0a6927c8c6b14f468c45cd82522f5a1afd1df0ce10b9e55682ad163a2c3c58f42878f0e509a0fac84f0cdd078e2538a9b1219031671b8021804211443474021804238e2036c4571c710086036845f0042195c03685cd018a041c07e81e300de34fc6f48e41190e18ac0fa8e3a83c701b422f802108be195c03685cd11a60314083940b1c0238bc69f88111bd100860f1802128c5078e22f87c88043195c03c802f0042069c22f885110aa44a4900912d279a014402782a703c602941cc915106060b9ca0e87fd050d05a60fe8abe80db01b45e540c595fa195a036c0c5004218d4036868e818b1df406281690d1e195c51a8df1025612c41af8e010cae38c461e8111205e38e21afc4511ef505a60b480c58efa00d406280210e5618d20b4c5cd0cae117cae98eca818b3804347877d1c7a1734456885910e6214c8fe8869006a366c2e38fa104f237c42588a35025621445b0835f0c6a390471d8535118a0314228873d0a6e390c0b48e388efb291431a472b845e2bcc55f468f8cae173431a865982ee38ca31ccab500ed17b60f985ec8c6b117c2e68657169638ba2e6c5cd1c7d174e0888e448b9b115c2298e392dde38ca2c9d1bf2a6d14860888e568a3f24bc156897689df094c7f744c38cf219b223ec7190b2618e221ec26f056d10e62ca849f2909102e270972280db577c2168015206601b21d9c00f29810b1637b926682d31c4c3be87810be205a47f98638855f)) (q (ReplayFast.packedGroup 6 0x106215bd3a32386194a159c81100090a367858b3684d73954372905e84b3477cacd8330848b05343ad8532841f1da481c41ef887610620dac5750cb905ee33387f282cf07d417984bd0c4d001622d800481ff24ec49e8339127d001671b84570009002e2928418800b385c07f800517fa059cada8c69036a1184002800b0a82237a005c00502f6002a0b3c1b518d20014005824503de00a49a48def0a82059a0f7c02903de4d241074245836a31a4002800b048a0acc12c826b11ae3ff2135c46120be093cbbe4259aab60aca122c00b18d200140da828d03df556c04141b598d2001400581b52b6a00a404081ef00524d241228def00524d241228167204a114c2ee8dc30ea248aa0b3c67d08ca52d4906885110aa059c125825922524804716947f04f207f494382cb1ec60f5484142458102020c107d05f250e09e415b41ef88a64284041934920b906d66348005001603fc0bd81b50bde083c12181ef1b32291449a86790ab2374a0f7cc69000a002c5a682791e663f8a0dac0ff001631a4002817b03de0acc16a8b4d04f206d4122826b11ae48aa16ad0ef11ae4282159c4531b5907be0058c69000a05ec0da81ef18d20014005881b23c209142ac8e5509a21eea135cbf122b6417a122c7510986177481241efa0ba093c77687ba836b05ec0da8a451b3106d65a682790ac63f8a0bdd55b1b1100160da800501fe07bc51a817a83df001413580ff176d06d6002826b18d2002c07f81b503de57dc122853b08a6152c604424588ca091422985dd183e30246e18793184d09162a682b283df2eec229824f22022efa0dac00504d631a407f808302f7114c5fb41638a4a15e2002c26b18d207bc00295b50a9a29146a0400583de09ac00281630c8600a443240058cfa07bc10785ef18d2002c07f8005005251fc90187b7049644a471682790cde1794b12400583de31a4135800b000a15340da867d041e03fc22985ef1b5e10ec4d1817b1b6e1b9453c824516a506d669d820f2aca5022002c1ef041e31a4135931d0b364d1441b883327064f6c00287e910aa03f40868111049606d492882d51abe350cb40872d1b2507be634826b001607bc230853b09164a1c13c84e30a5650348f9454b88c22932295c54b2419138e22980831c65122e0f7853b08c231a4135848b09c614ac01493491fcd14ae5268d9c89c714ec230867d291a48344288855049644a49008d8d1c5a51fc13c81fd05960f54271448b83de14ec2308c6904d6122c906940b049e3cd2245c0830b82114c7a441ef8a9a07ba15bce2d0cc64d920f7c26b056e31a4005865503de0594295928708a609e42b0848b1b2a158e104915a8ac3059432a848b2202152e1278d7e8a57059432a848b148a3672245c465149a122a0f7c2b718d209ac22981ef0a563cbc04c8d608a572c1c06387bb1b290ade2a6826b18d2195415b816508a60a940418d830917119401494cf296a214c4288855088644a490091ff010a44eca3f80a50732080409d42b798d209ac04184531b063c740b394b48567293460842af8a561072135c54d18d2002caad8a451c5d0866258851c836715e449741a9818e325a0bdc7510ad60f84a188a728017002c0628e7a801703fc427800b02f60acc5c5835c82f70314157817b036606a49a181efab9238020d4c2930cfa433c0d493e50aa63804a04810d0f8a110c9c1914d10a62d740f7848a836719f41498671264e03140d993430bbe38042aa94090f8a453422990952cba1d6c84e82191d6609ac83885cd0e2e5a0c774426b84d653b20d9c0c50d1d05ee0d9820f2c5a092c0bd9202855f118429d920d049658b20d9c0c517a105ee01392a8801703fc062800b02f64dfc3e19201036630a452a8db88367093c88080c5108a06ca0d4d0cf1246436a0bdcc571a0a2eac04cc46528c6026452a400b818a402c07f80c518e205ec00580832bee365a005c0ff018a31c400581a883df09ac83f41a9835206ce2298daa835351b42298ee882f7002c0bd80c51a8e083c36a93a682f703145ef946d1781002e06282b30016392406281a9018a020c98e859b10664e0c42a810d24a238040bd95111b76472c6df417b9856472c616400b81ba03140bd8c0b1b2e002c827417b818a05ec0d4cc29144e36e20bdc6430105002e1f7802900e214eca4593f110a6215409b8139106248041fd83fd28fe127410682010352002a0b1cfd1229103fe22d8457056e058c15781b301fe3884a19817b1d15058e07f81ef02c50ade07f8c72855f058c07f81b328aa39aa0f7c05f1fc106ce0628e7901ff116c22b80ff0366058c0f782b718ce0abc70088af1d7e1584a6b42af80be4dc4b2382ae856f017ca258c671c0222bc40d855b25450abe7e1828d88c226720f7d4551ef906ce0628e1f01ff116c0b1828d055e06cc2a582b702ca50cc02f80ff26fe1f0c419931d08ae07bc40a902481ff158c2cd8edb01fe156c5d6845720bd158e0b2938308ae2daa2b0c44310a649622a5c1630e9e0adc0d982af051a152c9bf824f0f8620cc98e856082bf057c0474561a866158c22b85611439158ebbf8f068a970adc0d98163051a115c2a5856100be39322b0c4e1020e221a2a5c05f1bd50ade0d982af02c60adc2a5943328aa400215bc2af056e058a2a5c54b1e650ade02f94551c8d06ce1579433051a) (q (ReplayFast.packedGroup 6 0x1c9c39089a508a60074020806300ca088c25382b726de07d42098233238600740d1865103ba1aec00b849681ff0d0407f491fa38a25823cac609101d0ade33c824d891a04a448a41f78cf203c400286530496269400e804100c601941198223038a06e40e1824d26de07d43c781f7033a065c1e682b71dfa049a0fbc679000a08cc11181f50f1e07dc29b8795032a049c07784050e391e563ca8a4a8f1f0b2c542424d800a070c0dc801d044608cc33c848d0252247c4e294410d5e09641268ee50f1e0e7c338424d8ece00140d38633049927163d587a10ea63b9248fc679124a15d448f87510b9926ce21d82f393460bca4d2c679133b114ca9149818f4e1eac3a9929692ff003cb6d497d800a19444b8d34f01f5258632881d692bb068c35d82591861256e72d8e5f17b63fba407c80f18f105d6393872104b205d2422c1270cf203c4002864b269e03ec8ef853121c61db440a88451d5124ee32581d6926f0aa450987771429248e72d8e670ab211fc429844300fa31b246fc14105e5233eb5a841924fa473a45cd2db0db303ec8ef82590ce20cb414c435f803a54f41af83b32d6a0b2c36c80f686bf03d407c92db23b20d7a457d53d01ea0adc1d9471d9cb6397c230871c8bcb399c7c385e51d51229e25585f70bea26ca44dc971138a0cfc4be434593020d144bf897c90cb065430888852dba1aea107c9011226245c48c891b0bee083a42bc907122e24641808908908b298c5cb8ac6904b2b3c5668777154d206e5348a6b15160c04546417b82f602423dbc0410f6d08764fc8a3d147628fc4d2821d14211ede332915f0839184625b841d0cca14d21d7c8250cf200140d183af230e060c33a85310c2214448718c1b1cbd0ebe0ce88c7075e1eda40ac8b919b1204672d8e670ab21db23f4d0e300b11eee0248572855f199415747b7880a1eda0fcc91913b22442082ce67020a07e23b6cadd16062e243b68b0c8f6f025c73341b38af206cc4bb82ad128d025e04b89808f6725dc4ab82a9128d1d3e72d92a319e11cae2ac854d21f50d06395834129751cae4ad834d12cd1bf616580fb0db30cb412c4663933e19c2321c1bf0ca5182664c89348ac7397414c8670880b2574202833f06a2256a299c7ab0e9a4cea245d05f19ca226c6ce43c985ea0eae21d89a282c327f40b0824683f324140fc890685af0f34b858608849b241448389191212093437e82d686930b2c3ad85cc85970ebc1d58670856f0b041ef923b02c344843d94105820a190c69141058222041478240f181e2001415b867d02c2049c245853282c3058472d92c3000a0b2c15b41b583060b4a078c2b702c2396c33e800504ce03c414883c90ce20ebc8ef8a19024e026c07d40f1800a0adc13381611cb619f433180f1024e026c1ad856305a64fd40c890e3036903c60028e5b01e2193436c40f18c9a099c33e80f106921cac11040f1a3be0cbc0788e5d06b6588439d46d98e9e1b64110474f84ce0d2419786d9813603d2331c005056e02a4133962d02c2396c33e84530ca614cca1c81d724e2049c6be8a1907c247443388663284d0ade09482b68c6b344431a8d12856f0adc00282670cfa1b6424586528a9708bc2a542b7891a058415b8e5a8e57026c07c42cb815219f422982ca86930d245068ab113fd1b6636c91bf29ce470a347c7510ad61ea2331c4bb03dd0b2e21d8a2c82c305841108127059519765c38b830ee22c2a321c109192917964fd8a411485173633684130a690b3e0028267059d058633e800504ce05842f291cb028614cc2da864d0ac6026c67786d3237e1d5c6b8866d0e1214d473380ef08263e1c2e64563828603d407d91df04b214c419681910ac30d6c16945338cfa158c2b085328bcb04a424682ca8a9700746b642cb8cfa24520b0c00502c20b2c2b0854a8bbf177c9c18e768bbf34ac681961d1a4517365178a0306aa28822b0c2670cfa0ba415991c30396194a2a5c67d091614ce1338653238a152c16942cb82c219f4002809b0ac200140b0856301360b2c1adc22d27264472165c0050cfa05842b1864d01360b2c054826708a617349fa82d3032210ec871835a8a5714cc2958d1b270642821adcaef156e0d6c5a345cd9cbe4fd41698e670322151c21d8b428b83214c4288443225252740148077174d158e04d867d04ce194c0eb854b0ac30a440a0872a8a9735f49388ac4813719f4133800f002e026c04f81d503ba54d41168d7d0c7e37da165c161000a19f413382cb1e2e54f407c91df065a397417a8d7d2c4114ce2a3853b21524e0c691452b8aa63a8a0b0c67d000a04a40b0848b04ce194c16591c3045a4d3a245c2670b6a072c8df82d285974e2c3294161825212340b082b7800a099c48182cf120a0d6c1a0891924e2241a159c67d05220b2a0dac961128e0d6c1a089af24e225b20b0c2b3000a099c229867d1cbe122c2958533008208bc09481610da606d4a89830d269e0ada0dac129091a129c2ba8a331476134c4e64161800a00741178267034654e40eb81d50b6a005c07c80f51e2e05841d386b705ea58ac20380af03690b2e33883a3059514ce5de8ba717c21b8c60b452b88a60134246812909c710ec48542cf8cfa0a4433883a3059d130e07e8461025611dc4298851088644a403b8f5d18a5122e2a4853b1e790bceb1582d5a726) (ReplayFast.packedGroup 6 0x3fe02081f7238613e4369801d00c64d3c07f822106120eea07fc73b23ee03d2079c18300a6001405680f10386075c8b580f30252049c3238005003a077400b81d70466010407f8105031a0f9478f91ef1d620ebc0324105868a0d4207fc7b723be03ea079c647000a00740ee801709f2075c002823301e60fa48c383e51e3e3ac439d8221060a0412079c00502ea06e433487b723be03cc07f82211c8a248c49b89088387192c0c141b9868a083a0c1c0530082001400e80ad03721b4c0fb91c305c2194c35781c3039e096403186090252063c0c68ea916e2060c44d8775138107de00e8233061a018a0e7c6d303860d7a0dcc053000a007405680f10372194c0ee8017039e04a4093936f079a22e20e7c65327160ada0dcc00500a6007405680f1039e08cc0dc82c103ee049c3288efd0dee060c196840485830fa416b82c083ef0adc00281b903b708cc00e8efd2d6a0cb416580f6839f092c0028053003a010405680f100c6076c0d08a83049a449c30480cf101e3aa416b8915053e1ffc3ad90e312c61c72029c1cf0c8e014a0bace671f0e2424482834d1205014e0ba80f115e2058417581cf015a07dc0948127079a20040299166853f0a7c4bd430b91e2253c269894280a70a6433882870e0614942298f590876014a14fc9bf0ee2270a0fbc2b702ea03c40028af102c20c2c0e7865112fe4e2a0e7c1cf01e202b40ba916b22e600140fb8127053e477c07783450c960d4418581c903d2091a1a8ce67102a24fc6ef8950853f07dc0938129039e03c4056817522d62bc48b989fd000a192c229829f01f6003c00b81dd0756286a14fc0fd030a03ac0a1829f080a0c2c0dd81c92726006214fce670a2a2db44ad41f7839e03c4056817522d645cc0028633041e0d148ef81f70442128442b420f9cce3e1c10789091232070c1a8890483ef07dc07b420f9cce3e1c484891906aa240a0fbcaf1000a192c22980f9001e005c0ee830b1365073e0ba80f115e20584185831905d602b48b98183080a477c3388d7105323e1c023808f240e03b448a41839cce27044df877712f505d607880ad000a05d40e781831506191c0fb92a1030e0a7c96082f107460e74011820f076603ca0fbc005015a060c54180f102ea073c0fb8127031e06041b7934f01f6477c2988345102a251c294892a86cb25b44bb833f135d07de0c1800501e202b40ba81cf06de075c9a786d30776088407a80f90312050c8ef80971f0e0d920c1c175000a07dc0c186492801060e0fb800501e202b40ba81cf0a12049c0c1864b0a3d14a672a8ea904262f74748451f83ae4d3c44280fa8a1307dc00280f1015a05d428485e512760c26369830907ca0e8c1074509800a03c4056817507420f94184893a841f088410741f7800a03c4056817503ee049c323850906de075c9a787e108a603ec36991df068a395421d841b0cce205449f892b055624e2284c005015a05d4093864701e2073c0c280ed0286192c0eb86d306ca226c28483450cca147c4538e5104a631e228fc93f0eee2542284c815129224ac2fb8ea886cb391473385150a3e20920fbc1750c8e03c400280ad02ea073c0cf819503ee1b4c1b7934f0776088407c852906c90eee48489011226246448b89030eee16821b7c64b02e90d961a28f871ccd07de002893b02e9073e1f4848d0252242448089130776073c323891906a2241436989170eee17dc7b941cf9c8a2f841098f3e82eb05d40028365134a05d407880ad049a0d940c08801024e00143298453087607dc18681cf13aa22e2196c2590e0e0cb472e82f486cb05d40568a8306bf1824407891482eb03c4056824d000a05d41af812703060dbc1b2897c86df1424329860d06de0c2416b460d8766533407d82590e0e0e74331435f82ea03c40568005123e0014229835f09c608842f2c0f501ee22141d9435f849a0b2c0c583e5062a17943ca860c82eb03c4056824d000a05d4093835f079a258439a86510e0a25c21e6c2cb028604fca138e5d23b219c21afc175024e03c4056824d000a194c229824b087607dc36994791d5235c48ef835f033a14dc4b4874f13220cfc4ba435f830a050c1a0d0e3168507de4d183b3299a10640fb88010db107de09f91d922be19c20bac0ad049a06540cf84530ae6289427140ad800a07dc056804106820c5c1118061083202cc5a4923b015a07dc33c800506820c5c030804108322d24059954b06be1c9c3908a810d1e09648e7912105963b3c33c8005034605d4110890a86bf19e43299009239e07121a0c0ad000a00740fb8679049a03341a0923b00465b521a0c67903ee00141268341024e063c0c089810e4e1c844ae4341800a02b433c80f103ee09340d1834102ea0ada1a0c0410cf240241a086d30c861e8c8e787530c4e449a1a0d36f06be0ade1108914815b07dc33c80f1015a0c5c5788160815b03c433c81f7049a0d040c383cd07be20049c980ad0f12158a056c0050cf209341e6818725420adc32180ad00450ade002865308a622bc15b4341800a19e40fb824d0682049c0c781811302269653d8960930319e43d587a70da61d4c3a683b31eb10d0600281f706821c9c90c8960868319e40fb824d2012114c4c083410876004c8e7841893031eaca598981116a189a1a0c18901ea0ade11084e283ef19e4078800503ee)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3ab81c3066a1aec0e58383096e06d4297410589ee244202cc9b112da01641cb40978cfa001413782cf0ac1003e00780530e5a15cc04b40f1a69e1f8424b83ff0831037645486f103ad025e029800f0c8e1cb487189aa801f114c002805304de003c33c867d0c8a03c416c809701ba19941d1917f020a3adc35b89fd09790376007867d000a014c078809706c20dc433c88a905b2191422d826f03664d3c07c8573066e19543f480ed12360e5c4834097801e19e40788053000a0b64322867d08a609bc0d38633012e19a433291b3070604140e48af1048e3adc0f48f6701ba0454075816303d503ae0758e370abe38020f5c95712ee251c190896c820b1f84b1c4097801e19e42b9809681e757bcaed4097801e0014029826f0cfa03c416c81b30cf222a405f8e55020a0014029826f001e19f433c80f111520b640d9845308b6025c07941cf958e2c241568a86824b28dc4fc8a23140e28ec2d08a3c817f2ab43b686e7017e0b9c1568b030eea2c82079cdff033d025e07e809701e63a440928853088605ec03b8d230a7634aa0bdc92f12ee251c4d785a1135903c600786450cfa114c002805304de075c07883110756091a078c005001e1914029826f03ae19e41c3837f236603c4007867d000a1914029826f03ae19e41bf91b303660bac1c3916b15e250e422d817b0242025cb148e55133e03ac3d941b395e227f4123912103d619d2078c0fd001e19e48b5845b0a6e0d14748847f01e2214a0bdc053000a09bc1c38115001e19140eb943908a605ec85f412588f2118475140f1888601dc63f40bf836614f42a99058801f114c002805304de068c329800f05b2072c0e081d3017e0d841b8886b27260064078812502c245fc35b84070ae607b474d89ab0366405c2a38bdd126a084c87741b3a0ba151c82b412590d64e4c1eb917f0d6e48740f740f19cba1c247ed82f4817f0014029826f0ca6003c0e981c103960b642c5845308b603c405f812502c31d343a995352726006404e849512d50496029800504de116c22986530b16003c16c81cb01e202fc8d988a9070603f42b9858b01e6438c5b840bf9cba19c405f8125115235c472a81059d220a340d940bf817e563c3d140bf915235c405f80fd064a0e0c74883a505ea54f42de8df52c3a3c22078c00500a609bc329800f03a607040e582d908a607dcb4c40ed864a37f2007c453020a003c578816106320c5c21d84a7104d02fe3d18222801f0014082805304de194c22981a3001e03c4076886b039e083c1e9874d2a6a10ec9c989a305e60bd406980be841f1b142bc83eb095245fc18986b7080e25ba0e7c0ed01e2001402981cf0aea0f4c13786530b6a3eea0e7c579039e03ac4d540ed88b60414078800500a609bc00786530b6a114c1c3837f02420c9c076832b100254d42b191b3041e15d47e2420f90020bac0fa84a7092e104c4c640f1800a014c137800f08b60414329858b08a603c41e383d107b20a448d9838501fa06444d5852b041d0a4672e82f50522062c50487ba852310ec1a041cf839e26aa12cc9bf13861da44e040f188a610ec029800504de0e1c08a837f0ca616d419b863301e2447c0b287a30dea0bdc4c8899312ea257c363882a81e3268c029800504de0dfc22d810508a646cc0788670844735c407940f184de0dfc1d2838701e254c414c40f184de0e1c07e86530b1603c2107c77d0c690416002805304de194c22d8105045a083c167835b1afa4e4c04d809d016a0484a9a808f070a0e1c3838a4a841f0014082822d00a609bc32981bd039a114c0e1867103ef10ec0ed41c387aa0dfc1d487070385076e148863f272602f420c41cf93861dac4e041c387aa1f22082c45308760014029826f001e0acc22d810505a615d41e783d705e6438c0c180f509ee28aa0c1c12106c603ea082c08b000903c6871916116e203ca029c45b00a503ae1468e9080a7014c3228053000a16d4075801d037201040788183237e21ac08281c3224e193ca9c41c3800a010400e85b700c606f4b5a8efd024e088425380bd121d060e02980eb01e2060c12641b99502010430c806283070104002801d0b6a4dbcb8782e1038603340dc81270302063c327818300c2233c88e41b983860334002801d0082073c0de80610832016c24a81b90141073e0e180050b6a0104b8782e10c9e54e400791270dfa0ada0e1c00500825c3c00e8063044606f40e181271dfa447432682f519de03bc3ac41c3803a065416593072d6906e60de81da8307003c45c4175808200740348419037a02f4b5a4105803a0f8c936964881ff1eac81587a281d7014c32280ea817f12e405f40f38bbe3a42007c00f2d3d03ae00280530b6e548a056c0ad01d60d4c1a3896681d724f419e893e815b241c481833b1211014e0298041000a007405680f10c66060c07986d303ee470c17086b30dbe192c07f8129024e059408281bb00323bf47cf80ef01d605d40dc818d23de14c44b741b9868a399c40a889b127e2544180893c82eb19943ad9710820b0014029801d01e202b40c180f30c9603fc094804103ee470c3698063031a06040c7884481ff01040fb82e10d66470c369801d01fe06ec00c8105044202847b3890305e2107440a83e50cca0d12082c1bb008207dc8e186d31f3e04140dc8885074203da082c7b717ad) (ReplayFast.packedGroup 6 0x3ca02cc005001e114c0118053094e10f4871857304de075c45482dd269e4dbc0549577034601a402c87250c8e1aec8e68497082651e404d848a80b30014007802300a610f4871857304de075c45480a902ca18cc32a865300b246cc332881b012e25dc4d689af134e2dbc2d04059a1c615cc4549577066e02fc076812506ce0162034c00f000a014c137802300d1025e41285f31d5101a60208005003a13e47d740678082268c8938068804700142da800f00a619143268097016a008c492857d0ea2397403386f501fe21ac1eb8efb02ea17349d891d880cf025c00780b5000a014c322864d003a008c2be85b507a606e407f40238b6a010400e826f0346019c43580230316019403185cd223a5ad43ab8fda80cf010400e8067039644741bf8387031e061403285cd069227d48ce40678082007403380630692062489385cd0a4a189a05ec23305b20f44067831c816b003c04b864d0c8a00142da8053016a03c437a80bd10d6057491683ea82bb014c0078097000a02d4078822f02b9058e25d8161813a3ed205ec0050c9a116c2da845304de068c0ae81cb01790576020801d02a3018c06a84bb29c103c60028053001e025c05a801d0082193422d85b508a609bc0d1823305b24af405ec38706fe129c3bf81210a6253cc8ce40b58f0e02a432b80b522c21d5ca9a84b70c4e14bc8938163028e5ad417a83d10639025e0298097017a1e7c2ba40bd800a16d40a8800f0dea191404b886b003a193422980bd02ba0fac3d081610e9a03c20aec00500a6003c0a8809707ae438c02f80bd0b6a1bd400e845b08a6129c0ae89c912ca035400b80b3030603d427b851a82bb00142a5800e817b00142da815100a6003c37a8645012e21ac229826f07b2438c05e8023819a008ca9c912682a3025c2298053062a0f4c1e8831321c615e432280bd894e2e0c5b284d313dd025e002800f003a193432285b508a6025c37a80bd0ae61e8c0b0874d0ea603c62538017034254d49ca82f4817b0014029800f0082193422d826f017a03c40e5911d06fe0e1c077812081e300142da809700a61bd4322864d0f56438c5b8826f01e2026c72a40f1800a014c322826f05a502f600285b5012e014c00786f50c8a19343d590e316e201040548e55017a44748e78419083a01843c7819c817b09bc04d4097801e010400280972e1e15d204bc005001e193400e86450b6a025c0dc87aa81372c2c56582ad1511025e002800f012e014c137864d05b20dfc174864508b646cc2b1936f0efe200204bc053000a191454b400f800a014c04d843d02a2025c0ab800e812f0014029809b087a05440ae800f8afa00140d1805304de026c04b800f02a203c40d9864708a610f421d89a3048e02f40eb87e10976149c16e80d710ca1aec0dac3672db906ce3298731125103c613784b70c4e091c078415d800a014c04d843d02a215f4002805304de0b640de864706fe0fb404d9439012e0bac3c0917d08a610f40e18151001e068c0c2843b094e184420d86e1233a199c1a28e55061625d41548952813700142db8151001e1914326815d10d606d40d9809a836b014c0a883d107a615f20aec645000a19342db8151001e05740d9809b05961d6c29a41b3800a16dc29284b7039a19c4a9a83a52db905763268645012e003c002805304de0ba416c81b30ea20574b1488010ac50576002805304de0b64326815d070e116c09041b382ba15f40a8415d80a61934002826f05b20e1c1bf86450b6a16dc0a8800f03461e1c08a818f030a458421d831d094e057429a8419233a004c24b415d8a4a3d9c33684152239054604b800f00a600140d9843d038205440ab83eb074249f20abc3110f0105460e081b3000a014c22d800f08a609bc0a8864702ba074c93e8157074e04841c1415d85da0ba416c94392c72199c3328b4d0a6258a40ae415188b60704002805304de06cc00781a30ca61cc439286bb096e189c29782cb037a0bd40a881b4837b003c0028053036609bc329873103461c9435d84b708a606f20e0c0530366003c22981c10c8e195c0e983d10391074e9c981cd0a5e0abc29641cd89760f220e4c165000a09bc19b863305ee1e0416c916728720abc21d8993132226243618974838722a48b581d68383001402981b3001e114c13781a30ca61cc439286bb096e189c2978245028e0bd40dec2d9287207ba0dac4f7024224520d9c6451339058e16c81c103a64c2205ac6451cba14c43388be323b1025e002800f08b602d433e845300a609bc0d18097087a194c74487310e4a1aec25b857d017b09b404dc43b05a9025e22d80b500a6193405e809707ae15f204bc67d000a09bc169809703960e1c04d8120817b0014229867d04de10ec05e8671059a072c0e140bd87aa19f413782d3152e07340de81da816b0014029800f059e19f4229826f034602d43298e890e621c949c986bb096e07ba05ac00500a6003c167867d04de068c2da80b5079e02f40b187570d7633bc25b835b1d6e19ac16641639cba2c4c29840bd800a003c029816308a613dc09084e2816b0014167867d04de0b4c04b81cd037a35f405a80bd0a5d058e33e826f0346058c3298e890e621c9435d84b70c4e14bc122928882c719f413781a30b6a19340b18f992bda0cac677416382c63974298852d05962a5cb15416387aa)) (q (ReplayFast.packedGroup 6 0x33da10ec0211cd103e624a80f884371c8c40042199c6e590c71d420f83ca38ca0f9c1f3000d081e6858adf1f6107fe0108e8083ef29347c441f584fe2b920f2c1e51c7d07ce2d485190c39079622a81e483df293470f41ed8042332a0dcd01f037107ae0108e3483a71084020801f03a507a69dc84c083cf133459c41e59c6e38ec63481df88c22d2a0eec4911181076e8aa90ec83a7106478791cf03e6074c24881412a5d074e8898240839f453c7b241418d66217a062c141064e03120e6c5972931072e020842d0c1e106a0e4c25104ae32da0e2c4652a35070e0108d071dbe3eb20e0d3992e6106f68d492788377007c020842129f24c320dcd18b2a5d06d62138a7e83671264a4d8e628363107c2ee82fd082d068e55c9278811321640448850831709fcbb241838036109c45b4089811248c42d7862482f7109c4c641758f8e16bc91887bf1b5e18948574167804240320b1c2572ad5058620f94648063095c315827f08e2226443e91430b52455430e95750cbe0794a94803107364cca0aed553153902fe05f8c7c82af270cacf8958828f011c39f84610a8e21440a38b2b109609e42e391e50a4610720a8c0051ce9053621f9324828f011c2a3846d0e7e21644288b2b0b5e212c2e39261083a111410c413da4223f22092c0051c8104161298dd6820309fc236873f1e66093c9bf95e726fa1f1c3df820703fe48c42d79129056211bc330861d076a16042ea8137266503fe14e895881ef156445640f3abee418a078d0f32bee376206fc7d3043503763b380b480a71b3402980dc819f1974067877b0ee62e6a067c65d16361dbc58b40c5822a03da05fce99020e37ea05ec0211fd902d622b90e3045102ce13f89588097012c73d40af861e202a054d1610385027622f8828800f01c4003409b8b2a037a04bc6330cf501a600e810080c31d9c3ec40598a9a2eb2029d351227a08d40eb404b8daa31c2011c023022204246454049968a1d1457f402399da3b84083907a802f052cb9d400f99ba174c8274005818a38d4002800f002e17746e187030cee47342d681a30046225c3a881df0c424d4436694cd139e1aea011c6770bba47346e185ad250e068ca1382870f0a1e24ba18533046a077c25c8eb6802f003c33b80050b5a115c2ee8dc31fd6477c8e6845b002e225c3a881df0c424d441d994cd083a457c07d8221024e245200bc00f0cee00142d6845729fe092c94385dd1b863fac8ef8b31239a09e422d94330346005c3a6802303ea0bac112804b0c4e18848e792050f1a190c20291911cb6397c2308541241a093472f846108ee06740cf80fd098617045cf40238bba011c445841d239e071431086ed0dd20bd425c86ba802f17748e687610d6e1abc0b385dd239a011c445841d294e473c17681c51c49003e22b800500a6003c229801d004610f400b80490afa01640ab8061045e0fac1d183a10a61018613781d7269e47141b084a72dba4e94a8c4059800a10f42be81a300b21d6c05f80610d7612dc296406184de0b74398837f074e14c202cc005087a15f402c823304de13e422981a305ea12ec44b80610e621c940b186ba80c32c8c3294059800a0074020878102a1012600b800500a6008c21e800f009a0cdc32a857901d601240ab834b00b208bc15d84a907d629dc1c4839d074625b433a89b10e020c8c40e88d10e961444209898680b3055c21e826f03ae01648e2881f0ca501660ab843d04de069c0eb934f115247141b0837108b6194c07c867d23f213dc10e4049800a014c011843d002e03ac2bc800f009201641788069135a026c03095c1097a124404b409b800a014c011843d002e03ac61b406980b20ba41788017001e0104002801d2da50166024800500a6008c21e801701d615e4007826f09f2010422981a30c66195402c822f2d6a01a420e809b0e621c940b086ba8137194c04d86670f663952034c041003a069c05980bb00ca104c4cf89a9135a269c4ab81e70be21b049a04059809200140298023087a005c0758579001e007413784f900821e040eb934f05ea116c03180af0166107402c837901ea041202cc653013619f472a817b039d0126002805304de008c21e81c2802f0014007801d00a609bc01184f9087a010422981a30152016425381c3017a01a4067912705ea02d40a38049002e02740ee81b3238a0dc443240cf8eb6053405f86bb096e14d205fc72506525b7205ac01d04de13e40d1912705ea051c0248017013a077435d81950e4a06d202cc059000a003c011805304de0f1c21e916f000a13e48938453094e438c2b98097935a236447c4059800a014c011843d0ae60162034c2dd0e621b8202cc00500a6003c0118059012e10f48718068812f09bc08a809703763e7c193814101ed025e08a801d04de07741be8017064e03d409e96b480d3025c02c8005001e0074020845300d206ec00c8f6708320184b674069800a014c011843d04de003c054809700b200749b7816509f2114c25380bf00c2449caa58389016a001413783370ca6199c03440bf8082067403291d913ce104c8af8674816b191c5a1409b8ca619943b64097800a01640298023087a45aa034cb3f15de2bfc57182f903622ada02cc005001e0074020805304de008c27c8059078e3eba02cc0050046014c137934f0f02003c27c8059022a) (q (ReplayFast.packedGroup 6 0x82c0e691611529072e00f81ca835f1c4c9bf92330f8e1f142229221229a13f40bdc4b32601047608e8e53023a3f7405a811d04a611643b3817b2a761cdc05a953b2ad239120bdcc471c6e02d408e825308b205ec6cc85530e26216c908843f2a0d05ee71b84651c6e047405a876706e65b1a08ec11d1ce6047471b80b504a605eca9d8e63077211643b3953b0e6e398c4e0897b035e1c5c0da90f722de499a0d7c7670e6e398c010928d138105ee623811d1c6e02d4129845902f642446e7849f24220fec22f8463106e36f46f087b128663c546bc863882f71194afb824d1f8d047612980b5023a38dc22c87672a761cdc4e08325035e1c5402081b521065c3c162411d9c6e02d412984590ece05ec11a832d00820794518818321c615cc2df8fc106522df408e9577172a0cac410432d82f611643b38d8300764dc4871857306520474abb8fc1245e4ee45ba832b170a1c4c84984b521410cae3b3879b06ea509c06743298ece018439b8b84846b02040f2c21d038250cc11a41c18b5603fa0bdc1c102f60792192c0210ece1cdc0d789c10e2a41ea129c2531ca6094c723832504a6311c71b8d41003a071411b971305950c961298fdd1c6e02d41298c47064a3144657855908ca565a192ce37016a025c10f430b88be565a180c24b015226fa129c2531c7d0bf6127821e83ef11942ac81f6853335bc6da855908c62932129cc691c6e02d412b821e80631efc89487c70b5e48c4018829881e7129436b89de816b03cc22a80b4843309fc74140b5816a39dc71b80f3016a395422d845904a654ec10c8eac84a73a6c39b8ead035f06bc4e041ff8042351a0e8c27f205106ce65e84a7133102d671b80b501e611642b5830b1c7103ce71b80b5036603cc229800508ae4dc40e88db71bca58fc6e941d188ca401c9088e9a81e706cc22981d11c6e06cc00280b526e2115c079942110a620c465e83fb1c8d07d6824921120bd03ce079904c83a306cc22980b51c6e06cc002937103a231bc45d944308ae2a6a0e8c0b5036638dc0fa81ff000a07420ffc56b060107469b881ff1b0615aca448853088640fc125807701fa115c0e8872d07b20e1cac787aa83ff4dc422b825303fe118c11242538ad61194129827f284255acb0b91ed10a6092c2c5812b0886194c03b85310f1253c2129c4652e06585c12582530b16194c3968e6483ff36d422b96471ba107d671b81ed1c6e00840d98005016a4dc40ff8d47004211940fa9421207e092c129824f1cb21cb4a7f8f7e83ff008400284311a8e119417c81f58042426c9088457219506ce0d98e2e838b071472841b39c6e02d40d9832503fe3ab42108f0f26e20bf4a4b95851aa207d47554327914a398a192ce37036602d419381ed19b24dc4a4b82fd064a0ca42288c5886533c3c9b89585084207d466b43279c6e02d49b889f71aaa02d471b81b313ee0c84192937108a2352a192c421062315ac188432180424dc46a343178bc208fc8938b5e836738dc05a8317064231ec73993711aa23ab423281b31d2d0c866348e37016a38cc9b895c5064227dc5a58d4f2866538a190c02124ba2d2a18bce37016a0c8475684ed1bda129c2b5831686470084afb8dbc86430c8463f88711ced0c8605a856b09da129c71b832118de153424f8b64864321c471943178a9a2d9218ac3d1078e0bd2188c54d16850c2e2a689aa861300c48654301884e0d3c180954a860b14344174301897612dc2ed85e124763f3c27442fd8ad6108417e89a30cae449a17ed4330ea201042b5842116be10644d19431097648ea167c143022b04540cd41cb8396460a05ac1df08b602d422981de8437008474140b5816a33240ef845703be02d410d800513e2484463a421b816a31ca078c0212dfd02fe01d84272e5902d60ef8457016a38dc0ef800501e2001425380bf0fee08744cc8801289616f448a963b0302134447e40bf84360bf421f84632cde221ca2580be84371184010977f2422093c73d821b1c4502d60ef84571c6e077c00280b501e30b3c83490472c7e417205ace3703be001405a8fff01e2118c17ed211204502d67198e3703be02d423085412efe484423b824b10a620c41fe858b0ca61cb427742f984fe2c12079c0f31b41008e29d80232c750b9e98f955c85c3416c010905485bb00847c941df83be38ba16bc02119b906e698680410842007ca1981b908310b5676f8f92859f391cb218e4c8597008472441cf8222137c29c81ce858350cc672400f80423914827800f0e362f6a107d2310b5e44a401841df83be083a15dc01d2d6a019a15bc25104ae32ca159d4db0f7e51f2157d7292935077e0ef8e3e83673dc412981b3288509b62a4826c855350b46c64219a8563e320efc21908b2077a0f2c02128563dfa0efce371c7601ec0ef8c491c7638dc15481e503be11842a0847b10a244a463295cf1745079671b8e3b03ca077c157801d03da2a8c230838e855f07040bd8021285632d2156c02118ad0aa671b8e3b08c20aa45a58cd8855338dc10c87dd1c750a6674594331d1d0a463158a48851b119c3eb428788b231ca137ca392dc5093601090c914ba093487b426d868611fa126c427048f129c6f98982848b127c990929a843308641074241830650cc6da42358b7e26d47be85972001086610c8e38844b036ca2142238042) (ReplayFast.packedGroup 6 0xccc5b3411d88a2001a05fc60b1e1d014e2108041083212eca4b82ba800f001c717403188c63682003ce33023a0174003807b08ae0472003ce37000e00c40da81ea806307240188e3700422f1c002803100a642c2018c0051c6e008401894332e06095c8084031823a38dc018846500160abc05a4031800a00c2029d5c51a9d00c62328b4b064d001e08e8031000e116463740078062014c0038b4d017e09e40d940078062360c08e84570016014c018811d08b205d40e086a31ce61c7c13886a503b6001a0e0c005286639cc7be8edf200105d67358031823a05d4018805d88b231a2018c11d08ae0704018811d08b213ec03c805d1ad23e2c0598f8883b715bc213811f29360f64397834f2a961244a5183870c0e176c36f919d0f49072608e800b08ae1a8a0e0c03100a6047422c800509f650cc00281c0806304740ba8053023a072422b800b00621a8a0e4d43320364dac7c040538392014c08e845903da014c143811c80a7047422b811d00a63e0422b87af2039072610e8ffa82eb115c03d40078ece109c03c8b73000e525c1a7954b0976181c30585e105ea48ec893831d05ca1b7c26a40078f7e44a43e385af244211940e480072dbe16a430e851902e907262a090ae80bb5c0ca15956b1bc1014e010837725763dc2018c45900ba01e43e3922100a600c46e28dc7277635ca018c45900ba01e42f780311d19014e03c87c310660ff403c87bf2252014c2cf90c103b637120e0d7031b8101760e4805d1a2d06ce7388f331c39047608e8e32835f432493c87bf22521f1c2d792310612432208ec11d1c7104b612b80b300f10476b238e3681ef09fc66b40df91562acc66a40dd81be4dca05ac6a9000a1a9a059c7c7041e1efa02ec1c9049e3ef2029cfa91ae62a3c7df400b8016114c00584570366047400584570016116c05a805d001603749b8800500a607040bd8c4880a738cc02e80b50016001405980dd01ee390423187672422087cb0b824b0b16194c029812d084e5d4a096c76706021b9481240f79c82118c9b8850f01ee06bc32d812c835f33240bdd5f718e903de9b880f70532591c17e8d7481ef05ec0d780f71f4506be3c98e1c82f7591c379821e816702cc16580b31c950476229800a8167002c00280b501ba4dc402e8021053a256410c8d8480bb002c05a80dd26e2001414e8d8701663a3a005c00b1ca6047422880b500ba04740d7845500165154210876703ee05ec128822903ca0af46964229857a37720f2c0b5001604740d7842100ba11543b381f702f6094412c822903c9096615e90f684a3108412c422988aa1564232847b10a6110c21081f728aa55cc731822905f240ea114c767084205ec02084190976268c15d831505d21d6c37b829e83cb02d408e81af0ece10840f241f7a8aa15640fb943319aa08a41288d7a83ef10840fb8cbf1a5a082c15e81cb14f107dea2a81f705fa35ea128ca4d08c63782114c8ad1c5106be08e8451035e02d402e800b023a007c3b382c1047226fc01086e521ad06be08e8455016a01740058767035e4dc42ac8228835f00846858dbd1f621e4c864405d9d1a002e00584550239002e08e845100ba047400f80b50ece002c1608239035e1c4c13589be835f02d43b3811d00ba270439b81af058a4b3a0d7c0b50ece047400f805d058208e400581af004226fc3729052835f392c005c05d023a007c05a8767035e0b04128870b0e2608e416b80410842156400589aa85af0084805425995060b5a005c7670ae6002c12c42d783962d7a128c0b50ece047402e825105ae4b3c16289c085af02d43b3811d003e01741608239035e00844df86e5201d0b162108041058a54bc2dc911d08321ccc8e78f670e0a3e62162c6d70b8a1cca160c42d02f5094605a87670e6e22ac40341af816a4ef405a8767023a2704128842d2b4606ba128c0b50ece047402e817b10f206be0d789be84732a0c9a8916b22c252f20d7c6e5203505ee11b85b32bea18a49a888cb1f71017608e8455023a114405a817b00ba04743b381af06e608e4670945518a21194657847b10a647f404b8713118619046748597058108e60bd805d016a1d9c1b9811d035e3864a2a825d16e63664389825d284a294c90541af82f6017416b817b00ba0b740bd805d016a1d9c1b9825d16e602d43b383730042365c9b8822882f7392c02ec11d08a206bc02e80b5023a05ec65c8713047251542108c4d08ca505442c85af04a250cc660818b0b8e552a128c7671c4e1b945a995a316a908e60108cb482f706bc02e80b5023a08e4a2a825102f63164232855908f6214c42c91fd246216bc3d882c51a3a50cc690827f0dba5b7a162c20b0dca165c2ff417b884205ec5a7423984a206bc02e80b5023a08e421682510042341468492510b2e4c0c4294239835e017405a8239023905ee8fe817b0d5508e600f80211a0a230c11c97331a1906be08e8451016a017417e8f83023a0b142109455016a017417e81ae858b02d402e82fd04a7008470f424d88ca118462d423980420e540e6c46518ad06be12b82390729017608e805d085a02d40d78451039908d63728597172107363b38fb721ca1b940e691e3137d01760e4805c83cb438c2b98b42835f02d40e4811d1c42153c0d7842d1d16082c37281e4835f06bc63941e58b2e17fc4449300839b))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac033811d09da15d42c680d311f2114c5fc411d94624214176865529f62d34023813b097a1ae48e7827908c6047409c8ed70b8e5d942d7894a8277011ca69841d083e50f453786b90142100c00c411d946253ec400812b08c612c43168453029a0474a31413985d6100c20080191d12069209bd48b10b221442d7884b101212c409d411d90a62144221884b00ee04ec6934085810a118ca3184ed091a214c221807718d102b60238b4d10020a2c0a7842a810b53ec0239673065e42141ed84ed0442049c7188909120e0bb40568339067e2414282891905b606fc13387df0e71019e22a806718d2118c2a6963b022238c2033c067010a31a4231940b1abe00a4231940b026e2ddc131811d2a8a09e479681fd07ae0b2209bcaf51e19021603380850456114ca8f8ca6810b019c2318453010a502c6b34085aa3e3ca2033c98500ce31a469f816508c600a409b8e3d29122ddcaa282c710a621441408283042a110c89491ff010a02948b64137805201bc315863307aa059423186550a762a4ca458b732c76214c428824b01fa47f489491f3010a09e41408283025604dc09c87671c7a11f4aa282c703fa085406087f903321e441f983f52926206447187410d5904e628784ed08e61a7c2b981c080cf26140f58067189e13b40f58139083e0f540b281690052336465686992852551c1638b01050208340618dc882d3560c42991fd195a06b4aa34067883e13b409c806715ea35a2033c5ef15ea019c0b48f8d0d320c420b4c4630c6e451cac140678c563e1403784ed08e62a4c03388e70d3215ca0a6c1071bf10146b298f3b1079005e0a5808f00264f4477f8f5923be1adc00b40239c6601440118169029a05b670994090886214ca71946282d30144aad8e3302d211540f641699c6601440118e0113b60a4ca04810d0f861f1490087e3018e312ca6381788047008c720414d88aa31f2074c21b146253ec074844310a6522c818413b88c214ecb0040e9a3fe3b52011c02327ca556c22a8cd1044e332a011d34324ea04fc9548043004e4f94a1b955b052603a409d80231afa40f2011c021004643540a68ef48047008403a84ed08c255140b480228277008403a8473000a3c4403c844310a604eca4690ce8277522c0e140e9804249d409f93e52ab611cc00290d11dee22048ff40519c6611540b68d3f01d2014463e41398b4e16cc118841f2bea098c44887e10b8a106436f92be80a304e401484650a9a576490694cf10a2215406180c9225248048f9808500a20e648a882010ff503a62398005036603a40ba81af0276072401495d910aa48048a48e28839311cc0029034835f00840d7417581d206cc2398005004205b409c8175035f3c4446941758276303c713413b835e05d209cc02908ca059409c40e982da06cc0b2813b1c7a03a40f5413b8052119409cd48916ee04ec42895472252081410a8085027204dc3fd413b80521194a448b7710a621441639547088644a410291ff010a0e64052813a838314ec4748a9280cf14eca4588e500cd06ce22a8c68835f1a0c20f84170bba12ec25b866d239a1d5c88885a50c45031613180c5124e57b20bac683083e282c8ae414d820e154c389814d1fe905b669f8135aa3e3802074c683083e03a208ec46509da0f0c7fa40e98bba16cc118862281bf18ac27084632a42211c429885107ea0fcc43480e90a02465c38c870f274102fe11886830bba598c6d3908f112e18fa033d46b10a5014e3b3804b8cfe077a007c1af1b71002e71b800b017e07aa005c00708a2001c229800b000e003c22a8e370096037c05a81ed0d46014c03340df809638dc003800f08aa002c08e804128aa108422981d30d46037c20c84b1199e093463b853b291621444259601189204d4641411d800e1154427804b8016012c3518453000d012e00384511c5e38dc0258005001602d4003800f118a014c06f8e3f1c7238ec12b948b10a6110c9778de881bf10840208419239e007c0d980de8097001c007800b016a00142288067009638dc010905305aa4152025ce37004200141bb800708aa007c08e803b289609c4048922f0096240c13c818124b6550208ece37004200141bb800702da05d419084650a9a04720bad7031b7105b60108455013a081c0b68541023905b601081c3219d047601081ee80cf3c3c2f186650842010420c83d9003e074c2b584b70a621ca432b82f316ce0c6403340dfabde019a007c00708a20474003801f02da001c00581c1023a4dc40039455000a115406f8e4505c2003c9b8905719be416425681ce823b072405f811d02e902fe0038453286602fa0bac007001605d40e0c4530d4505d600580b5000e072422a81c11c8a00147878665039605d402981dd03b631aa0eec1b3259d076e72281db1b32418476c82b320b9076e559892100fa110c429948b1fc9072e0e08e4a839307041ae400f8042003c82841c1823a001c46280df08a602fe0038421003e002c35186a5017e2d7c0668f0f0c020c5c204834f292e462a06fc007118a002c0029433016a3c3c3328e3108aa05d406f805304e6108496781b30442049c50141b3846610840208419239e268c00f88df223a10240ee85c5097a0bc47ac41759e1e01042108419134650cc22a801f03a609dc2b591cb097614c409394972476019c50d81cb1432) (ReplayFast.packedGroup 6 0x2e404d8473054a01ec01081190646432422c80e11a15046602c80b914720fec1fe86c92ade1194152807f01360fdc08c856508b20494aa382c708f208241018851268244a4942812b0332494c08841998bba13444d4412581c234ca08cc09b04de02e6092809b08e60164152807b0172046422c8e010ab606f462441698ab606f205cc07f00b2026c08c81250172116423982a500f6354c6248473054a01ec93c8b4b2b8a110c2308dd510a6014c9228dda8173049404d847300b20a9403d802108b2351c092807f00b2026c23982a500f604646a98b350a1e05941fb80b9087604444d1876724a6503c3a8962b13260bdc1ef897507221d2446a91b90782095415440b988e6026c02c82a500f6312403f8059013611cc152807b0232354c12b93130171049604d847300b20a9403d96471a95046604d847302320162084c463288501fe5e58109013611cc02c82a500f605a422c942b2842214c8fe8d65024a352c54c807f1a7904966b28d891aca04920b4c473054a01ec6b28d50824b0fbcb9c8d3882330a948614105876e0412084c09b023204245d084631696026c60141099aca11cc152807b1892359423982a500f6118c5a58d8e81372f2c22d809b18d1038607087b4813707ac22b809a817f11cc092409b80b2026c08480be81c31194a44954710a20a9c14240bf88e618cc05f8473000a0382084c4631aca089204dc169021211cc04d410988e60014084416988e601645a6827907ee118ca10956b2c2e510c429885910aa093c2d787b1240205a42f78213111a1fcc2e385fc82d31b24037863307de126c0a3c62f1026198432f86ff0afe4cd2091c68325390476232849f1865046602c8bca822311cc05a9522821f034c21d88f280b3016471740e3851e50d202cc05908b2038a075c24d071e31ea071c0590046301463440bfa04e026e002902880b302fc01184730042016404d80052ab64324071964321a1038e93a80212ab611cc00293e502aa38049e48ef68137026c011805914fa58fc47d4059817e0164aad81ea80b3026c05f802301c601640758109ac7e3902075d66f01d609a408e931102323a6401083ef0c565084b0b885110aa162c9008e8926aa4ebc04780bb021e4314ba58ef281d759bc1f7811d02123a6498882652a3618cc23994212c2e216442a858b0b5e48049aa80911f82023cb2582790516053c463822d2116075c39e86d32eba409497980eb0af21cdc1b288108213008481181ad1e063bcc0238801021e02ec0af405981c6026c05f80230246016480c8169028e390202cc10902d20162084c111190d01660a38ed5028e016408181091e81051e1f797391dc63ae2091c0bf01c6026c011812304d2047474c84632842585c42a858b24023a240a34123833204740919310833300840aa88011cf5051e9aa93d2823b40a47718f8281c7026c05f802324e6038c08e81992a76051c2e4961c8333008c04d80bf01c604740cc931101fa38ec29d84df2916214c43485010e3638c20ccc023013602fc071811d24e6008c0a3853b2c3a522c2cf88531c3621a42058de8828f0fbc75097391dc63b0208ed66f2a3649cc01083ef03324c4481181ad1e063bcca1081472a623c1408e8f00835b01cc27384eb205106661f790291dc618aca108ebf15ae3f0a071d27307ee0fbc2398a312c6e052c9248433051e247400688db2a7e0cbc4b480e302eb129c3d640e38042432c77980e309d505b62538b26817f02fc69f4169a622044607e8058817f008cafb81690136008c6a5811108e6001405f8e9700521194a8d816d1c46099474a868304622bcc166416d805211cc2cf914b136e20bc41981fd22522154a4e94b504f24b6487140bf88e6001474b84650042546c0b68e2304ca3a5405f8e7a82db11942cf961682d338e401181692c7e354a0b4cbfb00450446a8f8f2281d311942318dd08137008c04d80e908e600145fa40e9999e591c011409b8136008c0888e392c7e03a40b641118046333cb1f8c7c8137008c04d8e9901c357dc6a9409b88c6026c01183ef01c201bc04194212c4e58242c7859910a63dc4a21844300ee38e4088849d09e2204c318826110461fd2070c0232c7e333a04dc023013605dc0108d052c7e343204dc023013605dc63e817707de11cc231862b01c250844289211194228c4a7d8d1b2e96323204dc02302ee22ec3ed802302ee22ec908862b28422144894885323fa585c2c8859d28860fbc62c80710052551c163809b250a527427583030c7a0e6405282810df65bb20a6c0d311e104ee32a85ef083e105c2ee85b30bb212dc4c589890afe174444188770b461af436086cb0d76263c4af8757249e4d4209ccb5303ce277209bc4611a9904761f08699008e28c484296730dda4ce2011c0231c65043e5b488088047008c3f84017abda005a084c10f0212379a011c0231c5d0216232853b09be5cfc033d129109644ec28e82792dad00c6232803080472f2c71984551c66008c03381eb010a07ac033811d026e11cc0708e00826f04dc03381eb0276155423981eb00ce04dc08e80d30caa13b409c413b823a20040aa8fd71bce214c22191ff18c904e60238b4d1002283c14584f702422444477857d0a4e2fe43dc813b29a504de0f58067023a04e423980e1100204ac09b8e0c8277180c20e413988e6)) (q (ReplayFast.packedGroup 6 0x3ac0118e39013201a401181b513b6014c23984a7019a02f421a857d2d5103360118e01262203f402f871b023a34fa04cce390132008c98880fd00be03342aa80f70222144c0728d4f1a72036c27f886d08210446011805f1cc2350c4bc841081ef1554011805f0e3604746a785950a050336011931101fa017c7e980cd1c0634ec289854d08ca1fb46f340cd8e36383c2ca854d0a0501a61329311045e006ca9f811300d2033411780150fc207542d886150b2503ae01180b9003603dc43a80b500ba03ac700811113b6094c54f914b10662154ad98835229a008c02f92b50232144c6a141198046006c43a805f0616356a088c023003621d402f8119229620cc42a8110823300847d540eb804602e400d80f710ea02d415281652a7e04640758da5242103ae70b871b04b603aa08cc0230172006c07b887500ba0b5a07bc0b500ba03dc08c80530b7e4e64253849f132d0466711914b10662154705802300be0446b058d4a81ef014c2df80b52732008c05c801b00ba54fc07484a70a9a127c5b1856b14bd03ae7668441242103a602e8e38819b326c03180cd031e06340c082c90a6214bc7b38ec68133008c1329311045e006c02984732a7e01a421880412572326c0c7818d0302026497a945f05910386011801b10ea026a06fc49f09b103262088d0881730214010802300ba032405c8bb918e102e6011802100be014c60c84a72d56260c419842710aa02e4a318d0481930214011805f00ba306463c859507f220cc42a847908fe11942eb40c3983205b205cc45f039902d60298e32806311cc03d8f371f3600c4adc40a780a63f72052c22f003a018c06a8263045e017c17582e9079e2fba04dc053043902660d095a52a2654e204bc053044502261789594810b31bc029c1eb004611cc029800b0375019e0058e0080a7008c02f8d3f00a606cc37187f080a7008c02981eb0842268c02084191e1e178c70080410842007c897930d034a00640e38a9c80a71144029405591860222029c1eb00a6008c2108041003e11cc00595df25a24b3c1778f0f22c6445c3cc952e80a7014c02a80230082108400f8f0f02ba106202ac1b90045014e01184210082106425d801f244d012e025948c8057040c015404b90b221442d7802da25207ca011c023179500ae231862b00e6037c0978008804702e402980230042012c0528067005633dc84b8257042655bc8ac9203275636aa015c053004602e404b825724f21f0c221920110a6021410988032ade4564940942100aa0bfc1c6802b005a0a22042c053004602e404b808500ce012c4fb8db0810b021402980230172025c12b80670096026426790b4813303a404b408580ce012c2398b4d0fe6199ca91406780a6008c010809900ce0214ab78d8480cf026402980230172019c109809b04ae45649d592028137026405281ec8133026c04c80530046021405c809704ae3dc4ab781368137114402980230132021410980b90136095c93c88031ee255bc0de87c3076210fc29b920100aa0304053819d033e04ac0a180fd063e15346ae40a78ab615346b1409b8136026404280a70caa143c23980a500a6008c15282130096038405a87670ea215ac075847f1362215490080550192030c07b8b7704fa09ec966874881ef029462740eb8a9a333a070c0530046084c025893501c21d442b5927723a250c2070c0a500a6008c1098935009645ac2c289be814f029402980230b12325a04dc4510132029c05c80530046095c04d40a7814a014c011804b017218cc0708c4e8133021402980230172025c12b84ce812f0294634408580a6008c05c804b0132114404b8053004602e493c844310a611fc12b8f7108c255ac042804b0e56029c075928f21dd03ae05c80530046068c04b40a7adc243e204cc09704ae5c0c6a7408588a2021204bc0a50096334a042c0a500a6008c02580b9010a32940d18f62810b0214052804b00a6008c05c81691a390216052804b2446214c221940918f1019e0108e7f009702940758451014e02940108c710172014c0118097014e0294088824d01ee012c23d88552402214c8fe885101d618cc20f85dd246e105c0d895f5004e12c4972858b013204640338085088a186c31d4119aa1a313204ccc5b1976026468d409783d6029407580530042025c07b81a7027503de0298023014a03ac0f582a50222107c053829d12a603dc6274097814a014c01182a503d603ac05c841f0c66025cbab411183d60294075805300460a9446b8160814b1154052404b80a6008c15280b90c6611cc36d804b21c503ae0298cc9014f02e4029802324f2110c42980a681d302e40298163004503861528473053a1a8c4ac956f1b1a09fc81b40b99c7e114c052c0531c65026e03c844310a63dc423f854d01d1014e0298bca80ff153402cc43908fd014e05c8135024a116402c80b90136044403f846508f22144894954700525274155827d0422080c0708a3907f60ff436482a50232164463e82c708ca11e44289129250a029442c887308e601ec075805319b2126c26884d30f062064386411981c231ea088c059017228e41fd83fd2ade00a423282a5004201fc1fb8119169650a42c89547058e11e413d827d04222144894928502560294092856508b207b463e92530222066499985d0824b591c71c411980b2) (q (ReplayFast.packedGroup 6 0x4cc127817b26d601e43e392212202113443f417b8fde4002099c4a71c4e45147118133093e260c2128e1e826711340994173884a260a029c11302a202d40988053023338647238bcd2a223942029c053089a38640b985690caa16fc08c8425250632f425386a102f639cc50f8b2682f7372c72283d9059e56ac1ab8e46823311c408c9053209241b41f892dd143e18ac12e84f282e7411482f859b263a20bc41d955d209e109465e84a7089a16fc593405399ca32bc66d8a65105e20ecaae8cdd084a014a0b7c1511c5d04be0978be481d703ac71341698d2230520b3cc0d025a30d20a8c0b518d2044c0a841638ae24b9a0b0c7e7215905760418e6c82a311345fa8e32828f1c4c11a85972b462e4a0a1c7a9142e1eaa09dc62b027504f65d78d070bf2349a09dc713088d04de24d84a3028d04d6604812d1845047608c906520da41245bd90528233047408c40b9810602e2099cf91025a3e9a098c44b016904be5ad87ca8037006c90b4125889a02d208ec25d0b2e4edc761888f208620ecaae4119a0963af482a4113889202d2088c44b0155027604e825d017903860418e70813b02f404e859701c10426226800481ef113c05a40eba28a387a014c02901d503c634d8231003a584c89c842f226e580c244803f0ace1f0436786eb2bc903ae56a92f081cb0b7c88b40e1806a151206dcaf9183900f6214823d0d36577c035803f007a227a066d76122a90316315827f006a4554aaa87cf0e7a20fca5c852c8037006c50040bf803630ba05ec01b1d1902e600d909e816b006c71b40ab80363fea054c01b2035029e00d9020813b006c73c409b80362fa204cc01b1c4101a614e895480cf006c5e9405d884a584c029c44d0f15012e00d8e868077006c725403180363822011c01b18e500862538cbd1329006e02e84630036012c01d8067281638e200dce2f08c6006c011805f00ce0894011805f00a6351400dc067009630e4700804b08ca01a4908806909da006c02984730046001c0188267045e018c0028fd508ca02a42a6802100824ae4060847710aa217473b8e710dca136c05589bf096215cc0c78193122e0b24290841d0b860efc062406980d2006c02984730046001c0188267045e018c0028fd5003a119404080a90106585c2c581d914de26f425540218042014c2398431212e552484e406980a6019c73640638d264fd2018c03100bb02fc00d403180ba01a40b2846500a6008c0338063016a0264b13803101e2156c0fa8427003611cc4c3868b1319026605a806715b60422018c8ad26fe093c3e387bf246244a40184097834a006202ec0b500ba025c031c0b500ce018c00d405d80d2019c02e84652816388a034c0691c01025e232808114ba020a034c05308e6008c003804b08ca020400d800500d25224429883100ce025c041931d0279025e029847302a2006a042c083000d01a602984730046001c025808100ce02d40348c07016901a6b13808280cf115c00d405d80ba006a031c45b02f5017622d8c6680972b4400dc01b1c7d00ae1de90c8803700ac0258169003500ae00d80b5004611cc623802b00c601740da802102ee365a031c01b009602d40118473188e00ac02996a31165017600d80b5005605dc3d780848097006c05a8e0100a6008c2398033000d00ee0118473054a019a015c01b08ca2d2c015403184fe18740b782b08057008c0158031007606d40e280a70077006c5fa80b4806300ac00d8465004611cc01d800b0096546c02e943300c60d64018406380763de202ecaf70035012e23980230076002c00d80531e5e448c554403b80362fd401d9703003500ee00d807500a61faa015c01b0056008c239800b00423cc4232845d0042184a015c01b17ea026a00dc01b007601740158023030634fa015c01b004611cc04d8c4703fd006e011805d08e6006c005802b0102025c01080630096380404c8133297e21448949491013a50cc0e8964300d10276010809b2c86402a025c023009609b40b3842700460104136846520464fbc42c85af2dca062a04cc02100464034a199030809711cc011800b1e4a11940254097803638ba042c053004611cc3f28c471ad501fe61d8f9280d3014c01185ab28663fe2031c4590075006e011803b00ba006c43a802b00be0274070845900424844011801b10ea402a01dc023005601740428473188e31dc01d81b5055a017401d8023036a2bb4638403b804600ac2398085188e093401d405d805602d471e96f90b2a008c2398c47138e353202ccd250822346a02ad14b07f2127c65c403b8a825ab423a402b81d201a402e80592c8e11cc011800b00a601fc2a6802b0076380401080850036060c9e393bf245e3ba49e8812b020608fc0319223018205ca015c4730046002c2a6850f00a6026402a8e0101360104a1984270836171c04b824108c63fdca90885100a6008c098802b1ab1025e029846508f621642d7818b20090156011805318aa025c0da846528660adc23d80551a010266011854d00a6008482180412866109c20d904d0b8e548442c85af15d101fe23980230016014c67c90452496008484980412866109c0c1841b214e36b42e395212c46062a02cc069016a017403f80e900b238f203fc09908e6008c005807f1e4d0266239802300163c8a02cc55500b101a602e80b9016a) (ReplayFast.packedGroup 6 0x57fc2d492312a521be4b0788be801f00a413f801b003e11c432a8081006231a40258257151e00fc00781668063001c1fb84a70aa2127c0188023007726544cc8487130500c60968028801f003caff85c72a99001e71984550892001a014c01f1c5d001e229801f00621954040827f0076007c00d803100ce09fc04080070caa10b455e8028807f16bca23403b8d4603fa014c29d09f615ea00dc0650036007c0148673014e00ea018c01f0075006e003801b0062112470240318036007c04084710caa031c90b84490b55006e0038031003e11c404080c70035007e01f801f179500fe03280c700a6007c003803f022601042f7844b021d01060408083022100fe0328053160e38e201ec0c70aa22c52016c075021a0b8a00fc04d003e001c0408655016a00f40898041045e099c34a82cd05a600b404483c5007e0292020c79d00a500f602980b50892196200fc0b5003e04c45e5805300ca001c0408655007a04342a8844900e21a6c11e842f00d60304a0487c50fc605fc1d88040807b014c003808102ba1954812823d259e00f2038c0530102038200fc125003e014c5fa8e7314a2387200fc4490bde014c003865500e2007c04c845108423c3c04d8b5f2d6e458c04e409ba22e181404d40998132014a04ec5e701371e642044099813a0262038c0bf14a2026a032c0071c0101666f988f4805b0e7c0b5802c80a7085c05a404185a205ac04480d4800f0494003403f807e0a8a016c22f04ce00740299360800f03dc08c8059000e00b4020880d1805010602c80651fd100b602c8081005a069c08c80e9008204dc02c8007180501065fa8e52800f0164040802d023202d4003865500ca01c402080b9048a3a0205cd06701724342020c01d036a0102038c065016a0164040802d000e195407480711ca609fc06680c9052e10bc0da90df225649ec0078eb50a8603748468e63022e3bda064c01d00824042038c0b5000e112c878406580b204645fa8c7a80b304641f7800700e218ac03280e500b203240968fe480b3046402c806501ca18ac1f7800700e203245d7880d19c5019608c862b07de01c401980e900ca03263a195fa80cb0464019800718ed016608c8081005a02d4003801d00ca047402c842f07ee13b40ba405989da18ac1f7847100e21954020805909be1d0c40b882f107e104494d8d09025a414a02cc0c900b1047603280e581d204b471740c9825a020432a8aab026a20f4418915280cb04643158081005a0fbc05a800708e201c432a96130066047407484ed00b2137c3a18817105e20fc94d80c880b3341c69282e700b1010621280411162553455280e500c904761179613003a0a5c217913722721a6c8e34007800e02d2029c1f10545001e227800702ca020402981a702de04740978633179604de1f7827f08e201c497884af0f9a1f4441885af07fa04dc1fd412f82de31a408e800702922034097414998d205bc13f80b5000e11c4097814904ae04ce2258e96825f04b4601411d816a1134634816f04fe0a94089800708e22fdc36881488233044c71940078102059407b8006802f539400b410187e20a32078cbf917b1031600e8238810b119c9ec406385d659fa010c4671739002e3158cd6800f31a40898053000e0a9413f800b02f60a94005827f0042018c276849f094e021205cc30525b9021602b895480c71954152808500c6002a042c00b003a0462031c063025a113474040638896451474a4021803a0084152800b154a07f443e810080430a940058569004211348599145213100860628e68800f31a408980530caa001c03184ed0042127c042856901e20a5c0998e54804313b432a80ab0ad203c414b8e550a9e0082031c65500c6021407880a788963932042c5ef0109018e32a80ab01e2112c822400780a631a4089811d1c6604bc24f84ed0caa001c11784a70172010495c80c101062fd41fd826700c620d44318ec5014d02e6003822f003a02e4218965f17ea29c401f826700c617ac11c8b290bea2cb208cc0410231047663481131c660474097ce2f089a2fd208ec00717ea115c0254119884a22c4aa68aa52e1e4a0c25d9121089a525c35040eb9ae240e206dc54f0ed902ce34e933880a73804016c0b5026205440898053016605bc63480db005a127c13f865500d100b613f8471005a3df4127814917ed00b623882971c3a093c9bf87c70f7e48842d780eb005a04062268e7281d711340b040db81d6036c57c8183049e01e43e39221277616bc14b811902021134aa690ff0b8e11ba080c24f151e04048664119889a43c206dc27f025a429434680db2142195414b90a90e7e055a075c12d089a3f1a059c119025e046463480b301d6093c3f791011ce101a6253806881d702cc70e849f01d6109484440b3823a388c127936b26fe2a3c87790c70f8e02ccaa684250b5e43dc2e3816908de43ea08ed0a30fde3e8a08cc11918d2391c7f1844d023904d6832955d20a1047670c849f0b7e047450f842502d9014e0898151016a04c4029816f030231a409a818b101a2e2c5f2418b9f062be40c1c44d02cd04d613f84711c3a093c0a4844d0269036e06d8fa2830309fc0bdc42f00ae254a099c54f2afd014e0898151016a04c40298133025f31a4097817b15f24dac600417b849e09fc23887ef02923082099cc690caa)))) (q (q (ReplayFast.packedGroup 6 0x412203dce2700f6022c60c8d2d052234ba045ce272692093c6218ec3013501ee65e906d06ae3392008c44d182a112421b80110c41013e35b86b30d3a1eac9fa837b0e7100ae0a5856b016a112c924804527a258dc009800d2476066c5f194971d8e013c8b3844f0d3a022c0158126809f58dc0a58045000a0a6a00bc56b21cd0016089807b2492010c023802700264dc40a58109251e00142b480ab2c6e50dc2978be31bc61d5c335844f002e0cd405c861f017e03040628c1907f620e43de804f1745031645a94d12326464415a8127086e007c189830d01fa0dfc3fe8620817f065c0ce83d1024d02e600296370ad249240a5844f04f2042401393e526e22f3c3688c6f1fba01e603c87c70f8648c490082b1253e013a055c14b1bc64a0a03dd3e508ae112c03d8451015500169f28005224902a670a810b18fd029e0638e14814b14e4a28409da5ba05dc41c8a4f1ca9026e62083f7048616fca418bed0b3629d204cceff2782404a04ac543114102260ad967c8003000496e400f8ebe056c007408580de2182041c68905a102066788ba71cc633d467685fb19d500e6ace8335074e025201bd4170eca003e1d680928007119c0074001896a119c24f853909be20bc41a883b1096218c8a6935b081a021428e84d701be13f40008003006e00e41cd86f90d7e0c1cadd848f10321604356407f8d0e0a4c9548093128a010c0a98a5a800f001c69f407180e2266c26688f480e3131c26288fe805b50243e287e3005901b634e8449008e3f0440080630846534c05d84bd2c560f2c88886b30d6e1bb416987a30b06098c39c406b890e2cf2032d17700c901a62b394f480cf18ac93040658b2a232202ed3c300af137cafe40558c56210a01dc4e7020100d62a89409018e05f2016c551255500aeb1b9249051e004c00b402386d23bfc090401b80ea0b8c0168746800f006c08480f7000d007e35989de800f044c0038e32803b26bcad189ac800f38fc05a800718d2007400f825724f2478490987bf098e20eca5b8e34803f38fc4e5825724f24da43e1858b240251fc0fe8b511c7900766348bf51c5d004635992fe800f00445e580b5003e01540038035089600ec00e802300563a02011c01f003a41e4011403b88962fd401d8e2926d63a92015c02b049e186c1228fcc8077007c011856900ca01aa01ac007016a112c2128246800f02d400f8055007600d4340801d089610bc02b800704ae1ebc88089731f55001e00f8033000e26242cf8f9700fe09147ca4057816a015401d8035003e0074034403588964e6400f803307fa20bc41a88391076453492f927900ae15a40328e5500ba11ac01a83930962515c033806d20be364476d406d87fa20e492f825d24f2007c0198e55036e1c4c7f140679f2a364475d405da7320ff441c925f24f2007c0198f9320a61d7412e8713036d015e00f939907fa20e492f927900ce00cc7ef403b80aa02d42259433084a16fc9cc84a700762c9a02ac01f016a01540368d0b00ae112c00e8d1f048a349a02bc055003e02d40368d0b197e015c6738d2d1666082c2258d1f25ba091441b8d270f62019469a95a70bfd015e00f80b50d12112c83c8d2d263a20bc41d805d1a1651a42e3805680ab007c05a806d010201c42b48065003a112c5998055105e20ec2df82a519962e341388ccf08d600d41c98ac7093e132456195bf15a501c604080b500e210bc1528b8d2ead01c605a806d089601c202bc0570cdd020600f80b50102007400f80b501020194036844b166616fc02a882f1076331434480570cde171ca348cb51a1234140a38d0e810302d400f806d0896020483c8070810332bc66e8b7b19c501c65998055105e334441d929b199501b62259433084a1e2a008cbcb002231a2035c01f20aa418472a846b006a127c96e854f105e24c441d88bd1db900ae03c87bf107644040154023a0aa41841229066803b1a0440240119c7e007400f80b500460a5c340842f286608dc402927b00221b3c31480698b160ff441788391076497c0344023816a112c00f8033094e00ec1fd882f106a20e441d8863229a497c0b9927900d215a401180c51caa39242358035072612c4a2b88491c9a36447628eda80d349e400f80331c924a6c727403b803e00cc01d8cbc80cf007c019882f107220ec92f929b24f23f92032c297004501666c88de680a73f4c702404b993e2fd47a1404197ea328200fce010036042400f801a80632444243891480471a14018401f816a112471980f707ee007c09884a70046034c025804100a603c402c405387ee129c93c87c324024e1c0338bd50d02127c4cc404b974219cc63a402380460104a19804b1d2e4dd4740404b84ae440471c404187ee129c020804b04ae228c74a8551093e3fc429f8ea91d3a1a142b38b648097572474b403b84ae57146ab402387ee129c0118c1918ea154401d4041817a5714054400f896a003a01fc0c71741007e07b801f18d100c63a885670a62122472e930b084a19b405d82fa80531124739401f9c5e2fd408c401b800e3902007c3931082218c26d400780ca001c036800e800f00a413f800707ee13b400d400f9c7e003c22c8e39000e00a413f83f70037007c32a8081093e01a2007c007005218ac13f8471001e13b463492791132095c43e810524662a3c01f87c70b3a) (q (ReplayFast.packedGroup 6 0x12d406989e8804f001c000869b00c6013c2f580450896003c226805f179601ac2bb8027018e15740448079219e54242278d2480f3001c2ae805f1796031c03185eb0dca01e404585cb1d41022e372855d21a20076389801c811343bc86290f30dca172c03cc0cb13d901ae007844b204600041ed869b001e0114225805b0ec611342428007027e00fc0ce87371506036a013c5771ec23d4c7b68f6f1ed61c4c2a786e50b96009a027c0070896000434d800f00a6018c02f804e808b001c22580010d36003c029806300be0114027d4fb08922d3403584bd009d01ae00386b90bce120c76b404f800e15dc023841d29a60e2c52386b91522034c4b74045800e003c751844b00021a6c22680630bd607a4757804500d60594227804e80d7001c0f4806b1a1e49cc7ad406b800e3a8c0359273027e34d4698809304f20a82035cea3096a15dc7b48f730a721f52022c0070002112c0078ea31d5e07a434d805b0ec6113402f8bcb00de0114742806b1ed23dcc4168f7680d7001c000800f1d463abc742869b089a04fc04982791d520a8475640459d46059497b8577219a14440868044809f343c6988cab096a172c9bb84870145004e39f84b500d62962001c02f00050006003800f009e016c3b1844d089200040098ea300be2f2c03c9273089653ec044807b0116401a03cc0070002017c0694013800e003c029805f0896004c2bb80d906360c4c0674013800e513409f801301ea035c88d818f0636033a000c44b000101a665181771e8d018684a81771a0d0006003807900d21134007805b0ec6013c224805f1796113c0308001013215dca6c8ac103d2026c04e8f6d21e25724693409d8e7e29644f980c71ead026e7a590ad25ee426204cc007089a0f6c0fd84a70e6e37b43cb4001800e0184007844f00f211342249107217243f404c800129f63a0a030c007001e113c03c8069089a016c3b1804f0892018404c83db03f6129c39b8797153600cc73a4099800e017c5e58099006300c46544061800e003c0308577158226ac47e81e909962682030c0070c56113c224844d027e598c1ed8195049607ec25380fd0e6e1e5c54d803300c248e204cc165018e15742bb89ee80f3001c007804f1d461124226805f1796112c044844f00f1022e003805f179605dc26e8d2280f301e48034089800e43fc88590bb09be4b7429c84dd08da20bc86f884b0846558a03dd09d02ee343a03cc17718fd01a6003805b00a6018c17a4053800e010c0a7808e809f112c003806900a6018c40085eb00b6003c3b18007001e023c04185770126004c02d848101f603d47ac804f03221abc377840f01d501a60038053011e020c009800f089a016c22584490aee35dc7ac40538896001c03c844f00f604fc0a7805b001e1d8c226806308920bd454b873702521234034857703f245bc3cb8ef90aba014a041c00709121124b474079800e01ec09f814f0896001c02f80d3001e15dc227848908925a3c21b809100f2027c8e7841d07161ac4377896e80f7001c09f814f001e018c02f9189089201ea034c00700be2f2c73380a9014e01a203dc007089615dc54884890bce10dcb47841c80bb11b402e926a80f3001c02f80ad1f1d01b624f8cfc80b7001c147815301250056003829301050036003806305264aa4344804d05a2003400a8489236a2bea026c00705261a2433740319e9a05dc7ba4023800a008c09084f7006211240f1403180b6001403a80230242013408685510062242a034c00700be4e42026c04d089239b2026c00700ea00141fb84a7009a2f2c9df919f024201a4226890d1d2e4e1461f842f121501a624f890c809b013402dc0051c010136002804d01a6008c0638075233e1392011c023001e016a008ccf901a6004464e405ba02a001a011c007001e001408480b5277e112c034805b0892113c01186d101a6129c07388f5197a306412b8df28047001c05a844f08960424007800500da09cc0118c8680db001c00293bf00d2016c073814c80d35394003405b800e0014007810900da01d40348079016e225405a844b0252016c0aa80fb06d20a5403d90131372253203dc481090a2aea03cc00700ea02d4084800f02aa0014496853509023bfc64387ff00b62502036c0b5000a113c6324069800e0554049405b9c223c6464b404f86da4cfa007c0b5000e016c0278043002605540028089089e003c34d91111c55003e003815501260a4c027801301f6010c02384492d1e01a49e0973d000e016c0278043008e05540498293001e12fc35c84492d1e113435985bb0026225407d808906620d8c1b69769089e02643af86ef090a103c6b890fb1a6242dc04e9108801f001c0aa892d0a6a159c007405b800e3bfc64380ef000e225408d815501f6477c2858530809f283c0034045825600b201fc13f022900ae26f80a4804f2e04ad18b7e802f1a6c244955b1002534c03680b10d6e00da008c4ed0aa200fc54d89e2800b001c05a93d10ad228c40088005029614c429792e3001d004605a856b2c6e1d542b5814b27a2011491d95052c6e492400680130e220c6c00b9249002a004c006805b0ad6052c0cd80fd27a20114225844d146200ac0029371097e1ae42f6804f00221a5c0a08483089226ec227963704f24924013802b0ad600149b8814b00f62f3c38f8cfd00f2) (ReplayFast.packedGroup 6 0x8c002801d001a006434e87630d36018c0c48187089e4cc418d968f0896264c03480490a861dac029401d81c6001a00cc0070046018c9988019016a113c05a844b0002088409381e28033001c01183db05da02d4227844b001a0014031800100be2f2c54b8025005e023c01f80370072007c00c8587034a1ae43588a9100962a8400e404b800e113c22586330ae2061424080b115361ccc026401f800e00bc05a800100c60bb454b80230c66112c02f844f004a00fc01c800d000a00dc04783db17963d9c0508493009615c40c284811536007c026d4d307021e5c05780128097001c1768023016a000405086b91ece00bc048800d091200741c5841c807f1adc35a80a1012d0076003802307b602d4227800d000a017c5e5801d05a6598c18c93390099007600380b5089e112c0178091199e001c05a84890046018c22583db05da0034002805f094e2a6c21b801d2b3e00fc067879706f61e6a01fc0b500460034025402f800e008c05a844b07b60bb4227800d000a000402f8047001600bcb0a82d100a2023418d84a71536333c03882b526720dec01f804a80e3001c227844b000a15c40c78b25090228a45ab80ec80a3001c05a844f08960b44046819d0902021a017c007008e008c31980b508962a5c227800d047616fc0288b33005e020a026c763019e004e0098d30805f113c24080c2801b001c9548689286e4d0caad800500c6013401785e90d6a00343b04051800e000402f8bcb1a0233dc6448cfd19f20fc4234805080a733ec69480651a49012e0008c951a1e34dc6798d02805f01c40034023805e04c4011402f826200bc07b80b50002346c6478ca3020613849eb8052805f02d422580070002143c05a802f1002012c023815f0176534c21180632ab6443c2f386b10dea11245a688cd152212044f34071852619c2017c0f7199603dc64b800700be2f2c0178b8f01ee0004631406b800e000402f8bcb1916324c648862b2c690156003800100be2f2c035807119160154649407196825d2c686406b9a4a32445a08d08804703dc01180b480d3001c05a86890d361a74000805f1796325469b8d311a462bac687405b816a1a2434e8ea31a52346c389806500a7112467d404f997633047138cc300aa32d2025c2ed273d0116003862b008e1cfc04a403f96e200fc3bc8775162d00fe58c877b1731007634c801c8003000405a4031800e017c5e58031007e05dc69085fb1a0900fe01f9092802b33f467d80151a05010684990a3007f428402a90a68027004c6814031a15205dc6914027800e017c5e580110e26005c7348e6f00aa401200bc177001d005667b80551a010046003805f17963a8c26f801102ee004e68785fb1a6d0046681909d010a42f2007c06519ad00362b880828003112400040039a5204f46924001800e000c2268053001e0004006801308461a7402d80630796004424089ea8023001c001804710022d342268053001e000400680130846005420e94fb0256018c1e5805b05ea180c1c586b508962a4434e82d30902001c12580370d3a112c02f8bcb089e050c43d87a706362a5c3858011002e05dc010cdf323c1005e54d81a916662792008cbcb09ea004403e87c50fc6005c7a3802d2141005e00b92ad1e89005e29c84df0a0d005600380530002018c1e5844d001e004c2118b4d0d3a112c02d84bd0d6e00dc24089eb10f61e9c169837b06d603e2009c0070896018ca698ed7097a005c78d4003889e001c225800f00be2f2c0018ccb19a2332426e8cce8007001c000800d001e014c009805f002a059406c83dd0d3a016c18d93390a6e487c169824b03d2112c2268bcb0042000c01f803102ca424c01384df28e2237426288e08043001c00a844b001e017c5e5802125ee54248504015800e0034000869d0896003c029844d00b6018c00a944d027e15c41f08093003a020a010c00700be2f2c0178013001a0004225800f00a6113402d8177004212d42338df326450086003805f179605dc34e844b00c643c41e582f52a120c6c2e78020807f001c02f8bcb25ee43740bb909a806357240bb90c8804f4bdc037846d0136424c31584df26b2502200ac03100420054025402180d23db200ac00700be2f2c01795b7107a20c400a809b193a3d14315806f0041005696e80408027001c00080150896003c02f8bcb0026031c7068e071c161374702401da3ce050a00ac007027e058a009c007001e0004225805f089a004c21b81e900a6016c03184a711ee479c0384013800e112c02f8bcb2826113c00988f3000e017c5e580c7049206a2009c4a717f2026c6f989d6801b001c000869d001e014c02d806300be556c14981e9079601fc17a8123002a10dca2d83190271000e03090d08003001c00780010526024c09f80030d12556c029844d00b6018c17a8159222205c4225844f0aee003413a4003800e4aa4344844b0aee020a000c00700a6018c000805b05ea003c02781e9008a112c34d8763089a017c5e580270a86000c00983db090a001c09f803f033a1cdc541876c8027150c2bb8f2b0e7e004c00e8f550dca06aa00ec0c10a861cfc4f08013013a23ac47684c702763d42001c0070a86017c5e58165018e15dc03586e5000606ac39f90cb003a4372035c00700be2f2c06381650a8601ac1f390d880d7001c2a181e900be))) (q (ReplayFast.packedGroup 5 0x1d40008ee909c24abc016803d0aa2018409583b129ee4f4404785670e1613a40414015800e017c5e595090005004e0038003001e01d4000805f1796112c009801b002a006400b807b2a123d3a00cc0070002000c00d805f17963d149d49092802f000c00b94091e39005e003805f1796000c00087bf0f861f1441d9201229a005c8c688930aae10fcb798ee8802f000c0008058802b001c00080030896003c009801b100204ac78e80070006017c5e580770f8a1f8c063802d02f21574854401382ee000a007c0bd005202f40998001000624cc00780011bf1003e0018107000a00ac74f400ba15642cc85b8d8b2145000e05a844f0006049463d4003816a112405a844f016a008c00e80190d361a7400680050002002c0018d031a6e32546958d3107de5d348a94003800602d4011800d001609e400e80190d360014000800f19fa32441f78016801f000c13c80b50046003400a801f001e1c4c38a801300ce2274418915319d6047c67c401399ea047c690400f800e00540118013210a000c05a800d001609e401c8043001d007e00380150046004c8428003016a00340058279003e00bc01c80438086540c680404380ca019c4e9889d0a2e3a2201cd1790c7a3404447884d00cd00be003801f0046004c84280b5003a006400182b9057e0014319800d0d3a1d8c000832f005e2864187830d033e15b400787371559003e319800f04bd00be675806519e9007e0038023003a00640098801028a4214023800305720afc031870b0e2a331c003800100be5a041c182d92b3a009401f4015804602d400e8019000a112c02d4013800e000c05a8023001a002c13c801d00321a6c34e800500be2f2c00a806b07de004c00b9153106e20bc2d780551a0e0784694401780e634bc6a48d248007001c05a8023003a006434d869d0c660034002806300be2f2c0488b4d0126010c095801f00960124161844f002a00e46be8a1b0c2e013c068800304b6020402680fd023e01a4017871300ba005c697404d833e0e1c243856d01e62a6c593404b800e008c00e80631409012605a82c90496113c01cc007003e02d45a68023003a006434d869d0c66003402f8bcb0072067c07e804921d60204009800700be2f2c05a8023003a006434e800d000a1a6c00a83ef0e2a014c66b862b2dbe01544474049800e017c5e580b50046007400c869d169a0034002869b002a024c0958069005e1c4c0298a6d00ba45ea01cc00700be2f2c05a8023003a006434e800d000a1a6c00a856d00d200bc389805319ae27446d4806c805f02d4011801d00321a6c34e800d000a00c468e401f800e02d40498b4d0122) (q (ReplayFast.packedGroup 4 0x1140c480b31de10046003800f0026003422480090016018c00e8005000600cc998831b07b601bc02f8bcb09ce39d4315803b1cd220040228189016639da005c005000600cc73740098892003c00180130066001473780070026018c00e800f000600cc22493310002002434d96630896092c2e1807d0f7e002c7348423002a242a005c0071076017cadb8bca8013112c003801300c60074002800d0006112499883db05da01d4000805f002e00640cf819d0256002434e89eb27ea2a5c041837b004a1e9c01f80368013001c0078003002600cc22480010b8600340048b4d04f2002c73b8d8b10de16bc03390048017000485490a71dd6139c0224009800e11240078003002600cc00680050002017c5e5800b10ce20ec008862b00120104854400988da212c02b80091de10046003805f179656dc84d400b8892003c0018013006600340028075001600c46c580108033001c0078003002600cc224800d000a15c400c9531000601d47fe8027200100662408013001e000c01984490002170c4854017800e003c00180130066112400085c300c6007499883db00ea049c0cf84811215005600395311581004e2248003001e05dc2258ffd1e3a001c00080030026112c00d800f00be2f2c00a8035000e017c5e5800328121f143f1869d00c6) (ReplayFast.packedGroup 2 0x9880b5089238cc226844f000231ec00180210003000471c849f089e31a412b91e118d1000e07b8c691c7e095c000ce2f016a113405a800f00060004009800d00661124004800b0022001426f844b1dd500160038001000600cc777862b0016018c00e800526620c6c1ed806f00be2f2c0808ee91002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36859 : (runProg 6 (evenMask 217) (s36859,get4 s36859 0) p36859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h36 h38 h44 h56 h72 h74 h85 h102 h103 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s36859 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R (R Z7593 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z992,Z5091,Z992,Z992⟩,⟨(R u102 Z1750 102),(R (R Z6814 u21 21) u85 85),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2674,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z300,Z3784,Z7703,Z300⟩,⟨Z1167,Z5387,Z1167,Z1167⟩,⟨(R u102 Z2048 102),Z6917,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z2891,(R (R Z7262 u10 10) u74 74),Z2891,Z2891⟩⟩,⟨⟨Z674,(R (R Z4752 u8 8) u72 72),Z7842,Z674⟩,⟨(R u27 Z1401 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6999,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z7384,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z804,(R (R Z4858 u8 8) u72 72),Z804,Z804⟩,⟨Z1549,Z5845,Z1549,Z1549⟩,⟨(R u57 Z2499 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3288 u56 56),(R (R Z7493 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R (R Z7611 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z1016,(R Z5138 u36 36),Z1016,Z1016⟩,⟨Z1848,Z6844,Z1848,Z1848⟩,⟨Z2695,(R (R Z7207 u10 10) u74 74),Z2695,Z2695⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3822,Z7754,(R (R Z455 u74 74) u89 89)⟩,⟨Z1199,Z5443,Z1199,Z1199⟩,⟨(R u44 Z2129 44),Z6940,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2907,(R (R Z7285 u10 10) u74 74),Z2907,Z2907⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4776 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1468 u21 21) u25 25),Z5752,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨Z2406,Z7025,Z2406,Z2406⟩,⟨Z3186,(R (R Z7415 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),(R (R Z6714 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2563,Z7116,Z2563,Z2563⟩,⟨Z3311,Z7519,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7640,(R u65 Z118 65)⟩,⟨Z1037,(R Z5179 u56 56),Z1037,Z1037⟩,⟨(R u37 Z1880 37),Z6878,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3873,Z7773,Z565⟩,⟨Z1238,Z5474,Z1238,Z1238⟩,⟨(R (R Z2221 u108 108) u123 123),Z6957,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2948 57),Z7315,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z753,(R (R (R Z4803 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1505,(R Z5769 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2440 44),(R (R Z7041 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3225,Z7442,Z3225,Z3225⟩⟩,⟨⟨Z918,(R (R (R Z4899 u8 8) u56 56) u72 72),Z918,Z918⟩,⟨Z1629,Z6739,Z1629,Z1629⟩,⟨Z2591,Z7146,Z2591,Z2591⟩,⟨Z3373,Z7545,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z187,Z3727,Z7675,Z187⟩,⟨(R Z1117 u21 21),(R Z5303 u56 56),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1960 37),Z6899,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2830 u56 56),(R (R Z7244 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z622,(R (R Z4039 u8 8) u72 72),Z7796,Z622⟩,⟨(R (R Z1356 u74 74) u89 89),Z5508,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u37 Z2285 37),Z6976,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2998,Z7344,Z2998,Z2998⟩⟩,⟨⟨Z775,(R (R Z4831 u8 8) u72 72),Z775,Z775⟩,⟨Z1527,Z5795,Z1527,Z1527⟩,⟨Z2463,Z7072,Z2463,Z2463⟩,⟨(R Z3260 u123 123),Z7474,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z936,Z5021,Z936,Z936⟩,⟨Z1652,Z6782,Z1652,Z1652⟩,⟨Z2630,Z7170,Z2630,Z2630⟩,⟨Z3470,(R (R Z7570 u21 21) u85 85),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,(R (R Z7597 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z1001,(R Z5098 u56 56),Z1001,Z1001⟩,⟨(R Z1762 u97 97),Z6819,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2679,(R (R Z7194 u10 10) u74 74),Z2679,Z2679⟩⟩,⟨⟨(R Z324 u8 8),Z3794,Z7725,(R Z324 u8 8)⟩,⟨(R Z1174 u21 21),(R Z5399 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2062 u72 72) u103 103),Z6922,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2895,(R (R Z7267 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨Z681,(R (R Z4757 u8 8) u72 72),Z7850,Z681⟩,⟨(R u91 Z1421 91),Z5732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u102 Z2369 102),Z7005,(R u102 Z2369 102),(R u102 Z2369 102)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7391,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z810,(R (R (R Z4862 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7101 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3294,(R (R Z7498 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R (R Z7621 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1022,(R Z5148 u36 36),Z1022,Z1022⟩,⟨Z1856,Z6850,Z1856,Z1856⟩,⟨Z2699,(R (R Z7212 u10 10) u74 74),Z2699,Z2699⟩⟩,⟨⟨(R u27 Z522 27),Z3833,Z7758,(R u27 Z522 27)⟩,⟨Z1203,Z5458,Z1203,Z1203⟩,⟨(R (R Z2166 u74 74) u108 108),Z6944,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2911,(R (R Z7289 u10 10) u74 74),Z2911,Z2911⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4783 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1477,(R Z5756 u36 36),Z1477,Z1477⟩,⟨Z2418,Z7029,Z2418,Z2418⟩,⟨Z3197,(R (R Z7420 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z887,(R (R Z4884 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1592 91),Z6721,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,Z7124,Z2574,Z2574⟩,⟨Z3315,Z7531,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,Z7648,(R u65 Z129 65)⟩,⟨Z1041,Z5190,Z1041,Z1041⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z6884 u10 10) u74 74),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2794,(R (R Z7229 u10 10) u74 74),Z2794,Z2794⟩⟩,⟨⟨(R u44 Z585 44),Z3877,Z7784,(R u44 Z585 44)⟩,⟨(R Z1248 u72 72),Z5489,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2229 44),(R (R Z6961 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,(R (R Z4807 u8 8) u72 72),Z758,Z758⟩,⟨Z1509,(R Z5774 u36 36),Z1509,Z1509⟩,⟨Z2444,(R (R Z7045 u10 10) u74 74),Z2444,Z2444⟩,⟨(R Z3236 u59 59),Z7449,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z923,(R (R Z4903 u8 8) u72 72),Z923,Z923⟩,⟨Z1640,(R (R Z6750 u10 10) u74 74),Z1640,Z1640⟩,⟨Z2595,Z7151,Z2595,Z2595⟩,⟨Z3380,Z7555,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z191,Z3743,Z7680,Z191⟩,⟨Z1135,Z5356,Z1135,Z1135⟩,⟨(R u37 Z1970 37),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,(R (R Z7248 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨Z643,(R Z4659 u56 56),Z7810,Z643⟩,⟨(R u91 Z1379 91),Z5596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2296 37),Z6980,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3089,Z7353,Z3089,Z3089⟩⟩,⟨⟨Z780,(R (R (R Z4839 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨Z1534,Z5801,Z1534,Z1534⟩,⟨Z2470,(R (R Z7082 u21 21) u85 85),Z2470,Z2470⟩,⟨Z3265,Z7478,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z964 91),Z5029,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,Z6798,Z1656,Z1656⟩,⟨(R Z2644 u123 123),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3495,(R (R Z7575 u21 21) u85 85),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R Z7602 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1006,Z5108,Z1006,Z1006⟩,⟨(R Z1788 u36 36),Z6825,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2683,(R (R Z7199 u10 10) u74 74),Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3811,Z7732,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1183,(R Z5408 u56 56),Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z6928,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2899,(R (R Z7271 u10 10) u74 74),Z2899,Z2899⟩⟩,⟨⟨Z691,(R (R Z4761 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1425 91),Z5737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z7010,Z2388,Z2388⟩,⟨Z3167,Z7402,Z3167,Z3167⟩⟩,⟨⟨Z819,(R (R (R Z4866 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨(R u27 Z1560 27),(R Z5857 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,(R (R Z7105 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3298,Z7502,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R (R Z7625 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z1028,(R Z5156 u36 36),Z1028,Z1028⟩,⟨(R Z1865 u108 108),Z6869,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3854,Z7762,(R u91 Z546 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5463,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,Z6948,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z7294 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,(R (R Z4793 u8 8) u72 72),Z728,Z728⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5760 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7033,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3202,Z7425,Z3202,Z3202⟩⟩,⟨⟨Z901,(R (R Z4888 u8 8) u72 72),Z901,Z901⟩,⟨Z1606,Z6727,Z1606,Z1606⟩,⟨Z2582,Z7133,Z2582,Z2582⟩,⟨Z3326,Z7536,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3689,Z7655,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1108,(R Z5212 u36 36),Z1108,Z1108⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6889,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u102 Z2799 102),(R (R Z7234 u10 10) u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z612 u74 74),Z3882,Z7788,(R Z612 u74 74)⟩,⟨(R Z1252 u72 72),Z5494,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2236 44),(R (R Z6966 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z763,(R (R Z4811 u8 8) u72 72),Z763,Z763⟩,⟨Z1513,(R Z5780 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2448 44),(R (R Z7050 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3245,Z7455,Z3245,Z3245⟩⟩,⟨⟨Z927,Z4957,Z927,Z927⟩,⟨Z1644,(R (R Z6755 u10 10) u74 74),Z1644,Z1644⟩,⟨(R Z2615 u59 59),Z7161,(R Z2615 u59 59),(R Z2615 u59 59)⟩,⟨Z3388,Z7560,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3749,Z7688,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1144 u85 85),(R Z5373 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6908 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7253 u10 10) u74 74),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z656,(R (R Z4736 u8 8) u72 72),Z7834,Z656⟩,⟨(R u91 Z1388 91),(R Z5616 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z6988,Z2336,Z2336⟩,⟨(R Z3100 u123 123),Z7361,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z789,(R (R Z4846 u8 8) u72 72),Z789,Z789⟩,⟨Z1538,(R Z5813 u56 56),Z1538,Z1538⟩,⟨Z2481,Z7086,Z2481,Z2481⟩,⟨Z3271,Z7482,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z973 91),Z5039,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6805,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R (R Z7179 u10 10) u74 74),Z2649,Z2649⟩,⟨Z3512,(R (R Z7583 u21 21) u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3579,(R (R Z7607 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1011,Z5116,Z1011,Z1011⟩,⟨(R (R Z1813 u97 97) u103 103),Z6835,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2688,(R (R Z7203 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3817,Z7738,(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1195 u85 85),Z5417,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z6934,Z2117,Z2117⟩,⟨Z2903,(R (R Z7281 u10 10) u74 74),Z2903,Z2903⟩⟩,⟨⟨Z705,(R (R Z4766 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1429 91),(R Z5748 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2398,Z7015,Z2398,Z2398⟩,⟨Z3175,(R (R Z7411 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z826,(R (R (R Z4872 u8 8) u56 56) u72 72),Z826,Z826⟩,⟨(R u27 Z1570 27),(R Z5869 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2555,Z7112,Z2555,Z2555⟩,⟨Z3302,Z7509,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7629 u21 21) u85 85),(R u1 Z104 1)⟩,⟨Z1032,(R Z5174 u56 56),Z1032,Z1032⟩,⟨(R Z1869 u108 108),Z6873,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3862,Z7766,(R u91 Z555 91)⟩,⟨Z1231,(R Z5467 u36 36),Z1231,Z1231⟩,⟨Z2211,Z6953,Z2211,Z2211⟩,⟨(R u121 Z2942 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,(R (R Z4799 u8 8) u72 72),Z744,Z744⟩,⟨Z1501,(R (R Z5764 u36 36) u56 56),Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R (R Z7037 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3209,Z7434,Z3209,Z3209⟩⟩,⟨⟨Z910,(R (R Z4892 u8 8) u72 72),Z910,Z910⟩,⟨Z1621,(R (R Z6735 u21 21) u85 85),Z1621,Z1621⟩,⟨Z2587,Z7139,Z2587,Z2587⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3694,Z7662,Z176⟩,⟨Z1112,(R (R Z5273 u36 36) u56 56),Z1112,Z1112⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6895,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2819,(R (R Z7239 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨(R Z616 u108 108),Z3891,Z7792,(R Z616 u108 108)⟩,⟨Z1344,(R Z5504 u56 56),Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6970 u21 21) u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7337,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z768,(R (R (R Z4822 u8 8) u56 56) u72 72),Z768,Z768⟩,⟨Z1517,Z5789,Z1517,Z1517⟩,⟨(R u44 Z2452 44),Z7058,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3252,Z7459,Z3252,Z3252⟩⟩,⟨⟨Z932,(R Z5013 u36 36),Z932,Z932⟩,⟨Z1648,(R (R Z6761 u10 10) u74 74),Z1648,Z1648⟩,⟨Z2621,Z7165,Z2621,Z2621⟩,⟨Z3441,Z7565,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3757,Z7696,(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1148,(R (R Z5378 u36 36) u56 56),Z1148,Z1148⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6913 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2887,(R (R Z7257 u10 10) u74 74),Z2887,Z2887⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4744 u8 8) u72 72),Z7838,(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),(R (R Z5668 u36 36) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z6995,Z2345,Z2345⟩,⟨(R u57 Z3106 57),Z7369,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4853 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,Z5822,Z1545,Z1545⟩,⟨Z2485,Z7091,Z2485,Z2485⟩,⟨Z3280,(R (R Z7489 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z982 91),Z5081,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6809 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7185 u10 10) u74 74),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3536,(R (R Z7588 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R (R Z7594 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z995,(R Z5092 u36 36),Z995,Z995⟩,⟨(R u102 Z1751 102),(R (R Z6815 u21 21) u85 85),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2676,(R (R Z7191 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R Z321 u8 8),Z3786,Z7719,(R Z321 u8 8)⟩,⟨Z1168,Z5390,Z1168,Z1168⟩,⟨(R u102 Z2049 102),(R (R Z6919 u21 21) u85 85),(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨Z2892,(R (R Z7263 u10 10) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z675,(R (R Z4753 u8 8) u72 72),Z7843,Z675⟩,⟨(R u27 Z1402 27),(R Z5714 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2355 u38 38),Z7000,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3132 121),Z7386,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,(R (R (R Z4859 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1550,(R Z5847 u56 56),Z1550,Z1550⟩,⟨(R u121 Z2516 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3290 u56 56),(R (R Z7495 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7618 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z1018,Z5141,Z1018,Z1018⟩,⟨Z1850,Z6845,Z1850,Z1850⟩,⟨Z2696,(R (R Z7209 u10 10) u74 74),Z2696,Z2696⟩⟩,⟨⟨Z512,Z3823,Z7755,Z512⟩,⟨(R Z1200 u85 85),Z5452,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2131 44),Z6941,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2908,(R (R Z7286 u10 10) u74 74),Z2908,Z2908⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4777 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5753 u36 36),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2407,Z7026,Z2407,Z2407⟩,⟨Z3188,(R (R Z7417 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4880 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R (R Z6718 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2565,Z7118,Z2565,Z2565⟩,⟨Z3312,Z7525,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7643,(R u65 Z125 65)⟩,⟨Z1038,(R Z5187 u56 56),Z1038,Z1038⟩,⟨(R u37 Z1881 37),Z6879,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2790,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u44 Z574 44),Z3874,Z7774,(R u44 Z574 44)⟩,⟨Z1240,Z5475,Z1240,Z1240⟩,⟨(R u44 Z2224 44),Z6958,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2951 57),Z7316,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,(R (R Z4804 u8 8) u72 72),Z754,Z754⟩,⟨Z1506,(R (R Z5770 u36 36) u56 56),Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R Z7042 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3233 u59 59),Z7444,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z920,(R (R (R Z4900 u8 8) u56 56) u72 72),Z920,Z920⟩,⟨Z1631,Z6742,Z1631,Z1631⟩,⟨Z2592,Z7147,Z2592,Z2592⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3729,Z7676,(R Z188 u72 72)⟩,⟨Z1132,Z5320,Z1132,Z1132⟩,⟨(R u37 Z1961 37),(R (R Z6901 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2831 u56 56),(R (R Z7245 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z634,Z4551,Z7803,Z634⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5544 u36 36),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u37 Z2287 37),Z6977,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3052,Z7347,Z3052,Z3052⟩⟩,⟨⟨Z776,(R (R (R Z4834 u8 8) u56 56) u72 72),Z776,Z776⟩,⟨Z1529,Z5796,Z1529,Z1529⟩,⟨Z2464,Z7076,Z2464,Z2464⟩,⟨(R Z3262 u123 123),Z7475,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u27 Z941 27),Z5022,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6787,Z1653,Z1653⟩,⟨Z2632,Z7171,Z2632,Z2632⟩,⟨Z3472,(R (R Z7572 u21 21) u85 85),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3564,(R (R Z7599 u21 21) u85 85),(R (R u1 Z18 1) u2 2)⟩,⟨Z1002,Z5099,Z1002,Z1002⟩,⟨Z1765,Z6820,Z1765,Z1765⟩,⟨Z2680,(R (R Z7196 u10 10) u74 74),Z2680,Z2680⟩⟩,⟨⟨Z326,Z3795,Z7728,Z326⟩,⟨Z1180,Z5400,Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z6923,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2896,(R (R Z7268 u10 10) u74 74),Z2896,Z2896⟩⟩,⟨⟨Z685,(R (R (R Z4758 u8 8) u36 36) u72 72),Z7852,Z685⟩,⟨(R u91 Z1422 91),(R Z5734 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u102 Z2370 102),Z7006,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨Z3158,Z7395,Z3158,Z3158⟩⟩,⟨⟨Z813,(R (R (R Z4863 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z7102 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3295,(R (R Z7499 u21 21) u85 85),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R (R Z7622 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1025,(R Z5150 u36 36),Z1025,Z1025⟩,⟨Z1857,Z6851,Z1857,Z1857⟩,⟨(R u37 Z2703 37),(R (R Z7213 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3837,Z7759,(R u27 Z531 27)⟩,⟨Z1206,(R Z5460 u56 56),Z1206,Z1206⟩,⟨(R (R Z2167 u74 74) u108 108),Z6945,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z724,(R (R Z4784 u8 8) u72 72),Z724,Z724⟩,⟨Z1483,(R (R Z5757 u36 36) u56 56),Z1483,Z1483⟩,⟨Z2427,Z7030,Z2427,Z2427⟩,⟨Z3198,(R (R Z7421 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z894,(R (R (R Z4885 u8 8) u56 56) u72 72),Z894,Z894⟩,⟨(R u91 Z1596 91),Z6722,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2577,Z7128,Z2577,Z2577⟩,⟨Z3316,Z7533,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7649,(R u65 Z130 65)⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6886,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R u102 Z2795 102),(R (R Z7230 u10 10) u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z586 u10 10),Z3879,Z7785,(R Z586 u10 10)⟩,⟨Z1249,(R Z5490 u56 56),Z1249,Z1249⟩,⟨(R u44 Z2230 44),(R (R Z6962 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z759,(R (R Z4808 u8 8) u72 72),Z759,Z759⟩,⟨Z1510,(R (R Z5775 u36 36) u56 56),Z1510,Z1510⟩,⟨Z2445,(R (R Z7047 u10 10) u74 74),Z2445,Z2445⟩,⟨(R Z3237 u59 59),Z7450,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z924,Z4906,Z924,Z924⟩,⟨Z1641,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z1641,Z1641⟩,⟨Z2600,Z7158,Z2600,Z2600⟩,⟨Z3382,Z7557,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3745,Z7681,(R Z192 u72 72)⟩,⟨Z1136,Z5366,Z1136,Z1136⟩,⟨(R u37 Z1971 37),(R (R Z6905 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R Z7249 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z645,Z4669,Z7811,Z645⟩,⟨(R u91 Z1380 91),Z5606,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,Z6982,Z2299,Z2299⟩,⟨Z3093,Z7356,Z3093,Z3093⟩⟩,⟨⟨Z781,(R (R Z4840 u8 8) u72 72),Z781,Z781⟩,⟨Z1535,(R Z5803 u56 56),Z1535,Z1535⟩,⟨Z2471,Z7083,Z2471,Z2471⟩,⟨Z3267,Z7479,Z3267,Z3267⟩⟩,⟨⟨(R u91 Z967 91),Z5033,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,Z6802,Z1657,Z1657⟩,⟨(R Z2645 u123 123),(R (R Z7176 u10 10) u74 74),(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3508,(R (R Z7578 u21 21) u85 85),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R Z7603 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1008,Z5112,Z1008,Z1008⟩,⟨Z1799,Z6826,Z1799,Z1799⟩,⟨Z2684,(R (R Z7200 u10 10) u74 74),Z2684,Z2684⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3813,Z7735,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1184,Z5409,Z1184,Z1184⟩,⟨(R u121 Z2100 121),Z6930,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,(R (R Z7278 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z699,(R (R Z4762 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1426 91),(R Z5739 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z7011,Z2389,Z2389⟩,⟨Z3172,Z7405,Z3172,Z3172⟩⟩,⟨⟨Z822,(R (R (R Z4867 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨(R u27 Z1564 27),(R Z5858 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2552,(R (R Z7106 u21 21) u85 85),Z2552,Z2552⟩,⟨Z3299,Z7503,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R Z7626 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z1029,Z5158,Z1029,Z1029⟩,⟨(R Z1866 u108 108),Z6870,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2753,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3859,Z7763,(R u91 Z548 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5464 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),Z6949,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2933 121),Z7296,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z733,(R (R Z4794 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1496 u89 89),(R Z5761 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2433 u103 103),Z7034,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3205,Z7428,Z3205,Z3205⟩⟩,⟨⟨(R Z906 u2 2),(R (R Z4889 u8 8) u72 72),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1609,Z6728,Z1609,Z1609⟩,⟨Z2583,Z7134,Z2583,Z2583⟩,⟨Z3339,Z7537,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3690,Z7656,(R (R Z165 u2 2) u36 36)⟩,⟨Z1109,Z5217,Z1109,Z1109⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6890,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R Z2801 u117 117),(R (R Z7235 u10 10) u74 74),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3883,Z7789,(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1253 u72 72),Z5496,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2239 44),(R (R Z6967 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z764,(R (R (R Z4816 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1514,(R (R Z5783 u36 36) u56 56),Z1514,Z1514⟩,⟨Z2449,(R (R Z7051 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3246,Z7456,Z3246,Z3246⟩⟩,⟨⟨Z929,Z4960,Z929,Z929⟩,⟨Z1645,(R (R Z6756 u10 10) u74 74),Z1645,Z1645⟩,⟨(R Z2616 u59 59),Z7162,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3750,Z7691,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1145 u85 85),(R Z5375 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,(R (R Z6909 u10 10) u74 74),Z2011,Z2011⟩,⟨(R Z2857 u103 103),(R (R Z7254 u10 10) u74 74),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4741 u8 8) u36 36) u72 72),Z7835,(R Z665 u69 69)⟩,⟨(R u91 Z1390 91),Z5617,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,⟨(R (R Z3101 u108 108) u123 123),Z7364,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z790,(R (R Z4847 u8 8) u72 72),Z790,Z790⟩,⟨Z1539,Z5818,Z1539,Z1539⟩,⟨(R Z2482 u108 108),Z7087,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3274,Z7485,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z977 91),Z5041,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6806 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2651,(R (R Z7180 u10 10) u74 74),Z2651,Z2651⟩,⟨Z3515,(R (R Z7584 u21 21) u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7608 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1012,Z5125,Z1012,Z1012⟩,⟨(R (R Z1814 u97 97) u103 103),Z6840,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2690,(R (R Z7204 u10 10) u74 74),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z443 65),Z3818,Z7739,(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z5431,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2119 44),Z6935,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2904,(R (R Z7282 u10 10) u74 74),Z2904,Z2904⟩⟩,⟨⟨Z707,(R (R Z4767 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1430 91),(R Z5749 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z7022,Z2401,Z2401⟩,⟨Z3178,(R (R Z7412 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4873 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),(R Z5870 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2557,Z7113,Z2557,Z2557⟩,⟨Z3303,Z7510,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7630 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z1033,Z5175,Z1033,Z1033⟩,⟨(R Z1870 u108 108),Z6875,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3864,Z7767,(R u91 Z557 91)⟩,⟨Z1232,(R (R Z5469 u36 36) u56 56),Z1232,Z1232⟩,⟨Z2214,Z6954,Z2214,Z2214⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7308,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z747,(R (R Z4800 u8 8) u72 72),Z747,Z747⟩,⟨Z1502,(R Z5765 u36 36),Z1502,Z1502⟩,⟨Z2437,(R (R Z7038 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3210,Z7435,Z3210,Z3210⟩⟩,⟨⟨Z911,(R (R (R Z4894 u8 8) u56 56) u72 72),Z911,Z911⟩,⟨Z1622,Z6736,Z1622,Z1622⟩,⟨Z2588,Z7140,Z2588,Z2588⟩,⟨Z3353,Z7542,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z181,Z3696,Z7664,Z181⟩,⟨Z1113,Z5282,Z1113,Z1113⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6896,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2824,(R (R Z7240 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z4009 u8 8) u36 36) u72 72),Z7793,(R (R Z617 u74 74) u108 108)⟩,⟨Z1348,(R Z5505 u56 56),Z1348,Z1348⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6972,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7339,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z770,(R (R Z4826 u8 8) u72 72),Z770,Z770⟩,⟨Z1518,Z5790,Z1518,Z1518⟩,⟨(R u44 Z2453 44),Z7059,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3257,Z7460,Z3257,Z3257⟩⟩,⟨⟨Z933,(R Z5014 u36 36),Z933,Z933⟩,⟨Z1649,(R (R Z6762 u10 10) u74 74),Z1649,Z1649⟩,⟨Z2623,Z7166,Z2623,Z2623⟩,⟨Z3443,(R (R Z7567 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3763,Z7699,(R (R Z271 u8 8) u38 38)⟩,⟨Z1154,(R Z5379 u36 36),Z1154,Z1154⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6914 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2888,(R (R Z7259 u10 10) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4746 u8 8) u72 72),Z7839,(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z5677,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z6996,Z2348,Z2348⟩,⟨(R u57 Z3111 57),Z7375,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,(R Z5824 u56 56),Z1546,Z1546⟩,⟨(R Z2486 u108 108),Z7092,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3283,(R (R Z7490 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z985,(R Z5084 u56 56),Z985,Z985⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z6810 u21 21) u85 85),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7186 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3539,(R (R Z7589 u21 21) u85 85),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R Z7595 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z999,Z5094,Z999,Z999⟩,⟨Z1752,(R (R Z6816 u21 21) u85 85),Z1752,Z1752⟩,⟨Z2677,(R (R Z7192 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R Z322 u8 8),Z3789,Z7721,(R Z322 u8 8)⟩,⟨(R Z1169 u21 21),Z5394,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u102 Z2051 102),Z6920,(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨Z2893,(R (R Z7264 u10 10) u74 74),Z2893,Z2893⟩⟩,⟨⟨Z679,(R (R Z4755 u8 8) u72 72),Z7844,Z679⟩,⟨(R u27 Z1403 27),(R Z5716 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u102 Z2366 102),Z7003,(R u102 Z2366 102),(R u102 Z2366 102)⟩,⟨(R u121 Z3138 121),Z7387,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z807,(R (R (R Z4860 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨Z1551,(R Z5848 u56 56),Z1551,Z1551⟩,⟨(R u121 Z2523 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3291,(R (R Z7496 u21 21) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3614,(R (R Z7619 u21 21) u85 85),(R Z87 u74 74)⟩,⟨Z1019,Z5145,Z1019,Z1019⟩,⟨Z1851,Z6846,Z1851,Z1851⟩,⟨Z2697,(R (R Z7210 u10 10) u74 74),Z2697,Z2697⟩⟩,⟨⟨(R u27 Z518 27),Z3824,Z7756,(R u27 Z518 27)⟩,⟨Z1201,(R Z5454 u36 36),Z1201,Z1201⟩,⟨(R Z2164 u108 108),Z6942,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2909,(R (R Z7287 u10 10) u74 74),Z2909,Z2909⟩⟩,⟨⟨Z721,(R (R Z4781 u8 8) u72 72),Z721,Z721⟩,⟨(R Z1470 u25 25),(R Z5754 u36 36),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2414,Z7027,Z2414,Z2414⟩,⟨Z3193,(R (R Z7418 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4882 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1590 91),Z6719,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2570,Z7119,Z2570,Z2570⟩,⟨Z3313,Z7526,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7646,(R u65 Z126 65)⟩,⟨Z1039,(R Z5188 u56 56),Z1039,Z1039⟩,⟨(R u37 Z1885 37),Z6881,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u102 Z2791 102),(R (R Z7227 u10 10) u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z582,Z3875,Z7782,Z582⟩,⟨Z1242,Z5478,Z1242,Z1242⟩,⟨(R u44 Z2226 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),Z7318,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,(R (R Z4805 u8 8) u72 72),Z755,Z755⟩,⟨Z1507,(R Z5771 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R (R Z7043 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3234 u59 59),Z7447,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z921,(R (R Z4901 u8 8) u72 72),Z921,Z921⟩,⟨Z1634,(R (R Z6748 u10 10) u74 74),Z1634,Z1634⟩,⟨Z2593,Z7149,Z2593,Z2593⟩,⟨Z3376,Z7553,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3735,Z7678,(R Z189 u72 72)⟩,⟨Z1133,Z5321,Z1133,Z1133⟩,⟨(R u37 Z1962 37),(R (R Z6902 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,(R (R Z7246 u10 10) u74 74),Z2837,Z2837⟩⟩,⟨⟨Z640,(R Z4563 u36 36),Z7804,Z640⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z5547 u36 36) u56 56),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u37 Z2290 37),Z6978,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u44 Z3069 44),Z7349,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z777,(R (R Z4836 u8 8) u72 72),Z777,Z777⟩,⟨Z1530,(R Z5798 u56 56),Z1530,Z1530⟩,⟨Z2465,Z7077,Z2465,Z2465⟩,⟨(R Z3263 u123 123),Z7476,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u27 Z945 27),Z5023,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R (R Z6793 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2639,Z7172,Z2639,Z2639⟩,⟨Z3475,(R (R Z7573 u21 21) u85 85),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R (R Z7600 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z1003,Z5100,Z1003,Z1003⟩,⟨(R Z1786 u36 36),Z6823,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,(R (R Z7197 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨Z343,Z3799,Z7729,Z343⟩,⟨Z1181,Z5401,Z1181,Z1181⟩,⟨(R u57 Z2070 57),Z6926,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2897,(R (R Z7269 u10 10) u74 74),Z2897,Z2897⟩⟩,⟨⟨Z686,(R (R Z4759 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1423 91),Z5735,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u109 109),Z7007,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3160,(R (R Z7398 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z815,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z815,Z815⟩,⟨(R u27 Z1558 27),Z5852,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2542,(R (R Z7103 u21 21) u85 85),Z2542,Z2542⟩,⟨Z3296,(R (R Z7500 u21 21) u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z7623 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z1026,(R (R Z5153 u36 36) u56 56),Z1026,Z1026⟩,⟨Z1860,Z6855,Z1860,Z1860⟩,⟨(R u37 Z2708 37),(R (R Z7214 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3839,Z7760,(R u91 Z541 91)⟩,⟨Z1212,Z5461,Z1212,Z1212⟩,⟨(R Z2168 u74 74),(R (R Z6946 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7291 u10 10) u74 74),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z726,(R (R (R Z4789 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨Z1489,(R Z5758 u36 36),Z1489,Z1489⟩,⟨(R (R Z2429 u103 103) u109 109),Z7031,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3199,(R (R Z7422 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z896,(R (R Z4886 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1597 91),Z6723,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,Z7131,Z2580,Z2580⟩,⟨Z3319,Z7534,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z7650,Z141⟩,⟨Z1106,Z5199,Z1106,Z1106⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6887,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R u102 Z2796 102),(R (R Z7232 u10 10) u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z596,Z3880,Z7786,Z596⟩,⟨(R Z1250 u72 72),Z5491,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2233 44),(R (R Z6963 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),(R (R Z7324 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z760,(R (R (R Z4809 u8 8) u56 56) u72 72),Z760,Z760⟩,⟨Z1511,(R Z5776 u36 36),Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R (R Z7048 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,Z7451,Z3239,Z3239⟩⟩,⟨⟨Z925,Z4914,Z925,Z925⟩,⟨Z1642,(R (R Z6752 u10 10) u74 74),Z1642,Z1642⟩,⟨Z2604,Z7159,Z2604,Z2604⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3746,Z7682,(R Z193 u72 72)⟩,⟨Z1138,Z5370,Z1138,Z1138⟩,⟨(R u37 Z1972 37),(R (R Z6906 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7251 u10 10) u74 74),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z647,Z4671,Z7815,Z647⟩,⟨(R u91 Z1381 91),(R Z5608 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6983,Z2329,Z2329⟩,⟨Z3096,Z7358,Z3096,Z3096⟩⟩,⟨⟨Z784,(R (R Z4842 u8 8) u72 72),Z784,Z784⟩,⟨Z1536,Z5805,Z1536,Z1536⟩,⟨Z2476,Z7084,Z2476,Z2476⟩,⟨Z3268,Z7480,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z970 91),Z5037,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1658,Z6803,Z1658,Z1658⟩,⟨(R Z2646 u123 123),(R (R Z7177 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3509,(R (R Z7579 u21 21) u85 85),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7604 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1009,Z5113,Z1009,Z1009⟩,⟨Z1811,Z6830,Z1811,Z1811⟩,⟨Z2685,(R (R Z7201 u10 10) u74 74),Z2685,Z2685⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3814,Z7736,(R (R Z352 u69 69) u103 103)⟩,⟨Z1193,(R Z5412 u56 56),Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z6931,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2901,(R (R Z7279 u10 10) u74 74),Z2901,Z2901⟩⟩,⟨⟨Z700,(R (R (R Z4764 u8 8) u56 56) u72 72),Z700,Z700⟩,⟨(R u91 Z1427 91),(R Z5743 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z7012,Z2392,Z2392⟩,⟨Z3173,Z7406,Z3173,Z3173⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4869 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5859 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,Z7108,Z2553,Z2553⟩,⟨Z3300,Z7506,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R (R Z7627 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1030,Z5165,Z1030,Z1030⟩,⟨Z1867,Z6871,Z1867,Z1867⟩,⟨Z2760,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z550 91),Z3860,Z7764,(R u91 Z550 91)⟩,⟨Z1228,(R Z5465 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2175 44),Z6950,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7301,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,(R (R (R Z4795 u8 8) u56 56) u72 72),Z739,Z739⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5762 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7035,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3207,Z7430,Z3207,Z3207⟩⟩,⟨⟨(R Z907 u2 2),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1615,Z6729,Z1615,Z1615⟩,⟨Z2585,Z7135,Z2585,Z2585⟩,⟨Z3341,Z7538,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3691,Z7657,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1110,(R Z5218 u56 56),Z1110,Z1110⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6891,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2806,(R (R Z7237 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3886,Z7790,(R (R Z614 u74 74) u108 108)⟩,⟨Z1307,(R Z5499 u56 56),Z1307,Z1307⟩,⟨(R u44 Z2242 44),(R (R Z6968 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z765,(R (R Z4817 u8 8) u72 72),Z765,Z765⟩,⟨Z1515,(R (R Z5784 u36 36) u56 56),Z1515,Z1515⟩,⟨Z2450,(R (R Z7052 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3247,Z7457,Z3247,Z3247⟩⟩,⟨⟨Z930,Z4963,Z930,Z930⟩,⟨Z1646,(R (R Z6758 u10 10) u74 74),Z1646,Z1646⟩,⟨(R Z2618 u59 59),Z7163,(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3403,Z7562,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z247,Z3754,Z7693,Z247⟩,⟨(R Z1146 u85 85),(R Z5376 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6911 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7255 u10 10) u74 74),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4742 u8 8) u72 72),Z7836,(R (R Z666 u69 69) u109 109)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5644,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2341,Z6990,Z2341,Z2341⟩,⟨(R (R Z3102 u108 108) u123 123),Z7365,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z793,(R (R (R Z4849 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨Z1541,(R Z5819 u56 56),Z1541,Z1541⟩,⟨(R Z2483 u108 108),Z7089,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3276,Z7486,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z979 91),(R Z5047 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6807 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2656,(R (R Z7182 u10 10) u74 74),Z2656,Z2656⟩,⟨Z3530,(R (R Z7585 u21 21) u85 85),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3591,(R (R Z7609 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1013,Z5127,Z1013,Z1013⟩,⟨(R (R Z1817 u97 97) u103 103),Z6842,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2691,(R (R Z7205 u10 10) u74 74),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z447 65),Z3820,Z7740,(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),Z5432,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2122,Z6936,Z2122,Z2122⟩,⟨Z2905,(R (R Z7283 u10 10) u74 74),Z2905,Z2905⟩⟩,⟨⟨Z711,(R (R (R Z4774 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨Z1446,Z5750,Z1446,Z1446⟩,⟨Z2403,Z7023,Z2403,Z2403⟩,⟨Z3180,(R (R Z7413 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4874 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5871 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2558,Z7114,Z2558,Z2558⟩,⟨Z3308,Z7516,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7632 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1034,Z5176,Z1034,Z1034⟩,⟨(R u37 Z1878 37),Z6876,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3866,Z7768,(R u91 Z558 91)⟩,⟨Z1234,(R Z5470 u36 36),Z1234,Z1234⟩,⟨(R (R Z2219 u108 108) u123 123),Z6955,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2946,Z7312,Z2946,Z2946⟩⟩,⟨⟨Z751,(R (R Z4801 u8 8) u72 72),Z751,Z751⟩,⟨Z1503,(R Z5767 u36 36),Z1503,Z1503⟩,⟨Z2438,(R (R Z7039 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3211,Z7438,Z3211,Z3211⟩⟩,⟨⟨Z913,(R (R Z4895 u8 8) u72 72),Z913,Z913⟩,⟨Z1626,Z6737,Z1626,Z1626⟩,⟨Z2589,Z7142,Z2589,Z2589⟩,⟨Z3359,Z7543,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z182,Z3697,Z7673,Z182⟩,⟨Z1114,Z5291,Z1114,Z1114⟩,⟨(R u102 Z1957 102),Z6897,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2827 u56 56),(R (R Z7242 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z618,(R (R Z4019 u8 8) u72 72),Z7794,Z618⟩,⟨Z1351,Z5506,Z1351,Z1351⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6973,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7340,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z771,(R (R Z4827 u8 8) u72 72),Z771,Z771⟩,⟨Z1519,Z5793,Z1519,Z1519⟩,⟨(R u44 Z2454 44),Z7062,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3258 u123 123),Z7464,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z934,(R (R Z5017 u36 36) u56 56),Z934,Z934⟩,⟨Z1650,(R (R Z6763 u10 10) u74 74),Z1650,Z1650⟩,⟨Z2626,Z7167,Z2626,Z2626⟩,⟨Z3463,(R (R Z7568 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3776,Z7700,(R (R Z272 u2 2) u38 38)⟩,⟨Z1156,Z5382,Z1156,Z1156⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6915 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2889,(R (R Z7260 u10 10) u74 74),Z2889,Z2889⟩⟩,⟨⟨Z671,(R (R (R Z4747 u8 8) u56 56) u72 72),Z7840,Z671⟩,⟨(R u27 Z1399 27),(R Z5708 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6997,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),Z7376,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4856 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1547,(R Z5839 u56 56),Z1547,Z1547⟩,⟨(R Z2487 u108 108),Z7093,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3285 u56 56),(R (R Z7491 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z989,Z5089,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6812 u21 21) u85 85),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7187 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3540,(R (R Z7591 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R (R Z7596 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1000,Z5095,Z1000,Z1000⟩,⟨(R u102 Z1755 102),(R (R Z6817 u21 21) u85 85),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2678,(R (R Z7193 u10 10) u74 74),Z2678,Z2678⟩⟩,⟨⟨(R Z323 u8 8),Z3792,Z7723,(R Z323 u8 8)⟩,⟨(R Z1170 u21 21),Z5397,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2054,Z6921,Z2054,Z2054⟩,⟨Z2894,(R (R Z7266 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨Z680,(R (R Z4756 u8 8) u72 72),Z7846,Z680⟩,⟨(R u27 Z1404 27),(R Z5721 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,Z7004,Z2367,Z2367⟩,⟨(R u121 Z3144 121),Z7388,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,(R (R (R Z4861 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1552,(R Z5849 u56 56),Z1552,Z1552⟩,⟨(R u121 Z2529 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3293,(R (R Z7497 u21 21) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R Z7620 u21 21) u85 85),Z88⟩,⟨Z1021,Z5146,Z1021,Z1021⟩,⟨Z1854,Z6847,Z1854,Z1854⟩,⟨Z2698,(R (R Z7211 u10 10) u74 74),Z2698,Z2698⟩⟩,⟨⟨(R u27 Z520 27),Z3830,Z7757,(R u27 Z520 27)⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨(R (R Z2165 u74 74) u108 108),Z6943,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2910,(R (R Z7288 u10 10) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4782 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1476,(R Z5755 u36 36),Z1476,Z1476⟩,⟨Z2415,Z7028,Z2415,Z2415⟩,⟨Z3195,(R (R Z7419 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z883,(R (R Z4883 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1591 91),Z6720,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z7122,Z2571,Z2571⟩,⟨Z3314,Z7528,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7647,(R u65 Z127 65)⟩,⟨Z1040,(R Z5189 u56 56),Z1040,Z1040⟩,⟨(R (R u37 Z1888 37) u38 38),Z6882,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z7228 u10 10) u74 74),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u44 Z583 44),Z3876,Z7783,(R u44 Z583 44)⟩,⟨Z1245,Z5488,Z1245,Z1245⟩,⟨(R u44 Z2227 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),Z7319,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z757,(R (R Z4806 u8 8) u72 72),Z757,Z757⟩,⟨Z1508,(R Z5772 u36 36),Z1508,Z1508⟩,⟨Z2443,(R (R Z7044 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3235,Z7448,Z3235,Z3235⟩⟩,⟨⟨Z922,(R (R Z4902 u8 8) u72 72),Z922,Z922⟩,⟨Z1635,(R (R Z6749 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2594,Z7150,Z2594,Z2594⟩,⟨Z3378,Z7554,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3742,Z7679,(R Z190 u72 72)⟩,⟨Z1134,Z5354,Z1134,Z1134⟩,⟨(R u37 Z1969 37),(R (R Z6903 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,(R (R Z7247 u10 10) u74 74),Z2839,Z2839⟩⟩,⟨⟨Z642,(R (R Z4575 u36 36) u56 56),Z7807,Z642⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5587,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2291 37),Z6979,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u59 59),Z7351,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z778,(R (R Z4838 u8 8) u72 72),Z778,Z778⟩,⟨Z1532,Z5799,Z1532,Z1532⟩,⟨Z2469,Z7079,Z2469,Z2469⟩,⟨Z3264,Z7477,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z954 27),Z5026,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1655,Z6794,Z1655,Z1655⟩,⟨(R Z2642 u123 123),(R (R Z7173 u10 10) u74 74),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3491,(R (R Z7574 u21 21) u85 85),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R (R Z7601 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1005,Z5101,Z1005,Z1005⟩,⟨(R Z1787 u36 36),Z6824,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,(R (R Z7198 u10 10) u74 74),Z2682,Z2682⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3810,Z7730,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1182,(R Z5404 u56 56),Z1182,Z1182⟩,⟨Z2086,Z6927,Z2086,Z2086⟩,⟨Z2898,(R (R Z7270 u10 10) u74 74),Z2898,Z2898⟩⟩,⟨⟨Z687,(R (R Z4760 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z7008,Z2382,Z2382⟩,⟨Z3166,Z7401,Z3166,Z3166⟩⟩,⟨⟨Z816,(R (R (R Z4865 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨(R u27 Z1559 27),(R Z5853 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2544,(R (R Z7104 u21 21) u85 85),Z2544,Z2544⟩,⟨Z3297,Z7501,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R (R Z7624 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z1027,(R Z5155 u36 36),Z1027,Z1027⟩,⟨Z1863,Z6860,Z1863,Z1863⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,Z7761,(R u91 Z544 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5462,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6947,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z727,(R (R Z4792 u8 8) u72 72),Z727,Z727⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5759 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7032,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3200,Z7424,Z3200,Z3200⟩⟩,⟨⟨Z898,(R (R Z4887 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1598 91),Z6726,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2581,Z7132,Z2581,Z2581⟩,⟨Z3322,Z7535,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3670,Z7654,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1107,Z5201,Z1107,Z1107⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z6888 u21 21) u85 85),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R u102 Z2798 102),(R (R Z7233 u10 10) u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z608,Z3881,Z7787,Z608⟩,⟨(R Z1251 u72 72),Z5492,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2235 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z761,(R (R Z4810 u8 8) u72 72),Z761,Z761⟩,⟨Z1512,(R (R Z5779 u36 36) u56 56),Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R (R Z7049 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,Z7452,Z3240,Z3240⟩⟩,⟨⟨Z926,(R Z4956 u36 36),Z926,Z926⟩,⟨Z1643,(R (R Z6754 u10 10) u74 74),Z1643,Z1643⟩,⟨Z2613,Z7160,Z2613,Z2613⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3747,Z7686,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1139,Z5372,Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R (R Z6907 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7252 u10 10) u74 74),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z650,(R (R Z4733 u8 8) u72 72),Z7833,Z650⟩,⟨(R u91 Z1387 91),(R Z5610 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,Z6986,Z2332,Z2332⟩,⟨(R (R Z3099 u108 108) u123 123),Z7360,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z787,(R (R (R Z4845 u8 8) u56 56) u72 72),Z787,Z787⟩,⟨Z1537,(R Z5812 u56 56),Z1537,Z1537⟩,⟨Z2477,Z7085,Z2477,Z2477⟩,⟨Z3270,Z7481,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z971 91),(R Z5038 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6804,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,(R (R Z7178 u10 10) u74 74),Z2647,Z2647⟩,⟨Z3510,(R (R Z7582 u21 21) u85 85),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R (R Z7606 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1010,Z5115,Z1010,Z1010⟩,⟨(R (R Z1812 u97 97) u103 103),Z6833,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2686,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z417 1),Z3816,Z7737,(R u1 Z417 1)⟩,⟨Z1194,Z5415,Z1194,Z1194⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6933 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2902,(R (R Z7280 u10 10) u74 74),Z2902,Z2902⟩⟩,⟨⟨Z701,(R (R Z4765 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1428 91),(R Z5747 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2394,Z7013,Z2394,Z2394⟩,⟨Z3174,Z7409,Z3174,Z3174⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4870 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1566 27),(R Z5863 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,Z7109,Z2554,Z2554⟩,⟨Z3301,Z7507,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R (R Z7628 u21 21) u85 85),(R u1 Z103 1)⟩,⟨Z1031,Z5172,Z1031,Z1031⟩,⟨(R Z1868 u108 108),Z6872,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2771,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3861,Z7765,(R u91 Z554 91)⟩,⟨Z1229,(R Z5466 u36 36),Z1229,Z1229⟩,⟨Z2207,Z6951,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7303,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,(R (R Z4796 u8 8) u72 72),Z742,Z742⟩,⟨Z1500,(R Z5763 u36 36),Z1500,Z1500⟩,⟨Z2435,Z7036,Z2435,Z2435⟩,⟨Z3208,Z7432,Z3208,Z3208⟩⟩,⟨⟨(R Z908 u2 2),(R (R Z4891 u8 8) u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1620,(R (R Z6731 u10 10) u74 74),Z1620,Z1620⟩,⟨Z2586,Z7136,Z2586,Z2586⟩,⟨Z3351,Z7540,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3692,Z7661,Z175⟩,⟨Z1111,(R Z5268 u36 36),Z1111,Z1111⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6892,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2817,(R (R Z7238 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3890,Z7791,(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1329 u25 25),(R Z5503 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6969 u21 21) u85 85),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2978 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z766,(R (R Z4819 u8 8) u72 72),Z766,Z766⟩,⟨Z1516,(R (R Z5785 u36 36) u56 56),Z1516,Z1516⟩,⟨Z2451,Z7054,Z2451,Z2451⟩,⟨Z3251,Z7458,Z3251,Z3251⟩⟩,⟨⟨Z931,(R Z5012 u36 36),Z931,Z931⟩,⟨Z1647,(R (R Z6760 u10 10) u74 74),Z1647,Z1647⟩,⟨(R Z2620 u59 59),Z7164,(R Z2620 u59 59),(R Z2620 u59 59)⟩,⟨Z3434,Z7563,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3756,Z7695,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1147,(R Z5377 u36 36),Z1147,Z1147⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6912 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2886,(R (R Z7256 u10 10) u74 74),Z2886,Z2886⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4743 u8 8) u72 72),Z7837,(R (R Z668 u69 69) u109 109)⟩,⟨Z1394,(R Z5659 u56 56),Z1394,Z1394⟩,⟨Z2342,Z6992,Z2342,Z2342⟩,⟨(R (R Z3103 u108 108) u123 123),Z7367,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4852 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,Z5820,Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z7090,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3277,Z7487,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z980 91),Z5058,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,(R (R Z6808 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2662,(R (R Z7183 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3531,(R (R Z7586 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7610 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z1014,Z5136,Z1014,Z1014⟩,⟨Z1847,Z6843,Z1847,Z1847⟩,⟨Z2693,(R (R Z7206 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3821,Z7744,(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5441,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2128 44),Z6937,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2906,(R (R Z7284 u10 10) u74 74),Z2906,Z2906⟩⟩,⟨⟨Z713,(R (R Z4775 u8 8) u72 72),Z713,Z713⟩,⟨Z1450,Z5751,Z1450,Z1450⟩,⟨Z2404,Z7024,Z2404,Z2404⟩,⟨Z3181,(R (R Z7414 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4876 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),Z6713,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z7115,Z2560,Z2560⟩,⟨Z3310,Z7518,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7634,(R u65 Z117 65)⟩,⟨Z1035,Z5177,Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z6877,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z560,Z3868,Z7771,Z560⟩,⟨Z1236,(R Z5472 u36 36),Z1236,Z1236⟩,⟨(R (R Z2220 u108 108) u123 123),Z6956,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2947 57),Z7314,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z752,(R (R Z4802 u8 8) u72 72),Z752,Z752⟩,⟨Z1504,(R Z5768 u36 36),Z1504,Z1504⟩,⟨Z2439,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z2439,Z2439⟩,⟨Z3219,Z7440,Z3219,Z3219⟩⟩,⟨⟨Z914,(R (R (R Z4898 u8 8) u56 56) u72 72),Z914,Z914⟩,⟨Z1627,Z6738,Z1627,Z1627⟩,⟨Z2590,Z7144,Z2590,Z2590⟩,⟨Z3372,Z7544,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z183,Z3726,Z7674,Z183⟩,⟨Z1115,Z5292,Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z6898,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2829 u56 56),(R (R Z7243 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z621,(R (R Z4021 u8 8) u72 72),Z7795,Z621⟩,⟨(R (R Z1354 u74 74) u89 89),Z5507,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u37 Z2278 37),Z6974,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7343,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z773,(R (R (R Z4828 u8 8) u36 36) u72 72),Z773,Z773⟩,⟨Z1520,Z5794,Z1520,Z1520⟩,⟨Z2455,(R (R Z7069 u21 21) u85 85),Z2455,Z2455⟩,⟨(R Z3259 u123 123),Z7466,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z935,(R Z5018 u36 36),Z935,Z935⟩,⟨Z1651,Z6770,Z1651,Z1651⟩,⟨Z2627,Z7168,Z2627,Z2627⟩,⟨Z3465,(R (R Z7569 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3780,Z7701,(R (R Z294 u69 69) u72 72)⟩,⟨Z1158,Z5383,Z1158,Z1158⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6916 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2890,(R (R Z7261 u10 10) u74 74),Z2890,Z2890⟩⟩,⟨⟨Z673,(R (R Z4748 u8 8) u72 72),Z7841,Z673⟩,⟨(R u27 Z1400 27),(R Z5710 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6998,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3117 57),Z7383,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4857 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1548,Z5844,Z1548,Z1548⟩,⟨(R u57 Z2490 57),(R (R Z7095 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3286 u56 56),(R (R Z7492 u21 21) u85 85),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z990,Z5090,Z990,Z990⟩,⟨(R u102 Z1749 102),(R (R Z6813 u21 21) u85 85),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7188 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3542,(R (R Z7592 u21 21) u85 85),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36859 ok36859)
