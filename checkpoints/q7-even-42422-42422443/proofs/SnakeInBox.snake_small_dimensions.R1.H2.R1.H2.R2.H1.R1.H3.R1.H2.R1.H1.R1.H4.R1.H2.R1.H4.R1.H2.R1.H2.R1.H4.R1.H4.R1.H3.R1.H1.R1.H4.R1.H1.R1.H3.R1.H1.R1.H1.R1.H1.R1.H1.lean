import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s43391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104127525053) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 85771235885084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 9298185920734395400222) (lf 141300197744829) (lf 141300197744829)) (node (lf 140202699579551) (lf 114359947362336) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5301985295) (lf 3293449) (lf 5301985295) (lf 5301985295)) (node (lf 130304812884133) (lf 105559559266368) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028807) (lf 109962706092076) (lf 7047028807) (lf 7047028807)) (node (lf 57731273482311) (lf 120960238452816) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10671562903) (lf 3440961) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 98966247473176) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027423944) (lf 138550948364346) (lf 14027423944) (lf 14027423944)) (node (lf 16040943843) (lf 1044923081459761178) (lf 16040943843) (lf 16040943843))) (node (node (lf 855771900802154638) (lf 3309933) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221912093) (lf 9150422815860589019164) (lf 35738221912093) (lf 35738221912093)) (node (lf 14430052505) (lf 11811577904) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 8560226095687728234544) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204357) (lf 141304358985951) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 13087522846) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 7379535391378320605224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12987084341976450596896) (lf 129753378816036) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5436219425) (lf 3408153) (lf 5436219425) (lf 5436219425)) (node (lf 97318524477583) (lf 116561319559252) (lf 97318524477583) (lf 97318524477583)) (node (lf 745549) (lf 138550008840236) (lf 745549) (lf 745549)) (node (lf 1071984270166999206) (lf 130857453863016) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 101715631349909) (lf 3195211) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 8412426952121298173980) (lf 1564839) (lf 1564839)) (node (lf 8043744303020015894674) (lf 8412670170690432434248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127393965) (lf 7305757417884556427296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 53330676293657) (lf 3424633) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 954848889352650780) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241869851) (lf 90169483231246) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259417144) (lf 8191291225207982391364) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 303109) (lf 70927023841345) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 878307491996762156) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926090784102505085681668) (lf 9150548923247225389096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971941) (lf 108863462883376) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 29139004497941) (lf 3260709) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 138547794247776) (lf 3288719405) (lf 3288719405)) (node (lf 1925339) (lf 837768493180338228) (lf 1925339) (lf 1925339)) (node (lf 13282128667113555558440) (lf 8117360104038119899150) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 33537051025429) (lf 3424599) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 117112149942421) (lf 136352864600136) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654017663206) (lf 9445804910420125663264) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11208532131) (lf 3211649) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8486529180390187106332) (lf 1564735) (lf 1564735)) (node (lf 68725987057749) (lf 9932455956) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8707854103567829532742) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13356032135) (lf 1157564759124410560) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 107214464090164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98531217785703672605851654) (lf 6862999537914772619308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 140750105870396) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 99516071190661) (lf 3506485) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995961000) (lf 17047249022) (lf 105564995961000) (lf 105564995961000)) (node (lf 15906611405) (lf 139650057355316) (lf 15906611405) (lf 15906611405)) (node (lf 9150634525732254580904) (lf 8117288049742616723476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 16778756283) (lf 8412499009715336232988) (lf 16778756283) (lf 16778756283)) (node (lf 12618104422856248672278) (lf 16912449632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 137455329886418) (lf 1071964470836232234) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 125905424130211) (lf 711654512359882780) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 92369580261406) (lf 12819226783) (lf 12819226783)) (node (lf 1135028616360984732) (lf 12616957978) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 548869) (lf 9445872513899808129212) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 10470121500) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 9298275992726942973982) (lf 106115557171377) (lf 106115557171377)) (node (lf 139652943757470) (lf 129753110380576) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 95667109314694) (lf 3244303) (lf 95667109314694) (lf 95667109314694)) (node (lf 129754989961380) (lf 1116998270033264704) (lf 129754989961380) (lf 129754989961380)) (node (lf 7047094345) (lf 116559775957036) (lf 7047094345) (lf 7047094345)) (node (lf 61029808136231) (lf 130855843250256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14429642899) (lf 3195205) (lf 14429642899) (lf 14429642899)) (node (lf 846777897163456660) (lf 105563317338136) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712328) (lf 900825485033406528) (lf 1712328) (lf 1712328)) (node (lf 68726792429613) (lf 936856480001851418) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 999903581552427150) (lf 3285391) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570810909) (lf 864776896805077020) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711852185) (lf 13288128563) (lf 16711852185) (lf 16711852185)) (node (lf 16443547829) (lf 8560172059089269456956) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204359) (lf 141304358756543) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 810740301231980584) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 9297996775047603634216) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 12616957994) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221903) (lf 1144030866671910996) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 105564793733166) (lf 876623) (lf 876623)) (node (lf 1908841) (lf 140753461313646) (lf 1908841) (lf 1908841))) (node (node (lf 828750302635278484) (lf 3342667) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 9298122893429356281928) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930401964) (lf 8191237162221244547104) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557073053) (lf 9150539909450900865052) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255135771) (lf 107761669537806) (lf 8255135771) (lf 8255135771)) (node (lf 17249018089) (lf 8191345268403510935620) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4630814725) (lf 70926889590881) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 11543863340) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125907840344261) (lf 1116985074618466344) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162274341) (lf 127555160834096) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 139651063988320) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 864790090944610356) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 8117414147233648443406) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 51129505521685) (lf 3244381) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 7084324429206577840156) (lf 16711622825) (lf 16711622825)) (node (lf 16443416773) (lf 1026937269984690260) (lf 16443416773) (lf 16443416773)) (node (lf 1144045712696983726) (lf 7231970443788607258660) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29140078370853) (lf 878300893584719896) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341807) (lf 126454307012636) (lf 4228341807) (lf 4228341807)) (node (lf 105181121531399715726983244) (lf 108861583835156) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816699) (lf 8191345275000580702288) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 335897) (lf 3162371) (lf 335897) (lf 335897)) (node (lf 33538393350187) (lf 1144021519816441908) (lf 33538393350187) (lf 33538393350187)) (node (lf 127008023044231) (lf 7084387488397454164012) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474179749) (lf 122058944790596) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 6641530511650192507012) (lf 3424567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417811) (lf 6198808653873847435288) (lf 417811) (lf 417811)) (node (lf 7449747535) (lf 9298023806540972556346) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 8191201126827155750932) (lf 7449976939) (lf 7449976939))) (node (node (lf 52229017165851) (lf 3375461) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 6862999529118679597084) (lf 35738222026797) (lf 35738222026797)) (node (lf 14430134471) (lf 136354743648356) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 1062963868517138474) (lf 8121131093) (lf 8121131093))) (node (node (lf 99517413531813) (lf 774704907143184412) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 774706003769131038) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 14764703770) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)))) (node (node (node (node (lf 155659) (lf 70927023726687) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 1134992877333479452) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 774711501327269928) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010329681) (lf 96768029491236) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 401423) (lf 3391763) (lf 401423) (lf 401423)) (node (lf 61026184060971) (lf 109960491696200) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027399367) (lf 9298122878036193493036) (lf 14027399367) (lf 14027399367)) (node (lf 128108608643271) (lf 129757136912476) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675319459988) (lf 138548666662936) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6107586579) (lf 12885688384) (lf 6107586579) (lf 6107586579)) (node (lf 13429788191944845393964) (lf 999913472794427418) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 9371810766343270563868) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136353804877976) (lf 14898937907) (lf 136353804877976) (lf 136353804877976)) (node (lf 974951) (lf 8560181066288524214332) (lf 974951) (lf 974951)))) (node (node (node (lf 1335435) (lf 1153061709118554334) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 954855489308098600) (lf 3825606697) (lf 3825606697)) (node (lf 811075) (lf 8412616109902717845544) (lf 811075) (lf 811075)) (node (lf 8634112179769926238370) (lf 14764703786) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161191059) (lf 3359007) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410598) (lf 1144031962425442390) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876635) (lf 9298122879135705120814) (lf 876635) (lf 876635)) (node (lf 66527500755017) (lf 7674566188674247294990) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 85232590831888008332066826) (lf 3260753) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 7379454319987958022172) (lf 8120639541) (lf 8120639541)) (node (lf 64327135043605) (lf 1135017065582428232) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 8560181050895361425440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 864779649745649816) (lf 3375485) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 9150548916650155622428) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967070931) (lf 122055320911886) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410180968632) (lf 8560289157077627813956) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1105927) (lf 14167680482238421467200) (lf 1105927) (lf 1105927)) (node (lf 25841543503907) (lf 954870335063883822) (lf 25841543503907) (lf 25841543503907)) (node (lf 8412670172896167502018) (lf 126455112319016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304034852) (lf 107764756545596) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 15436177510) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241755205) (lf 109963242962996) (lf 6241755205) (lf 6241755205)) (node (lf 128108608430249) (lf 7674737325460087685134) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 121506840682645) (lf 3162463) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064422427) (lf 774704904257503260) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330671253) (lf 139652204838996) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 7674728330355460833316) (lf 1007699) (lf 1007699))) (node (node (lf 88253503491431971867082756) (lf 83572212629528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 138548935098396) (lf 8523341855) (lf 8523341855)) (node (lf 139103053766869) (lf 127553281785876) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 8781695128555888640080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083657146372) (lf 3293443) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 59927477723179) (lf 1026927929907249210) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486466154191170060422) (lf 9150422824656682041388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 140750642741316) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 702645111196188696) (lf 33538661720085) (lf 33538661720085)) (node (lf 5302181903) (lf 9298059835337991585850) (lf 5302181903) (lf 5302181903)) (node (lf 7449960547) (lf 9445669795834234535956) (lf 7449960547) (lf 7449960547))) (node (node (lf 86441664369572614550765582) (lf 3359079) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064504349) (lf 98966515908636) (lf 33539064504349) (lf 33539064504349)) (node (lf 122609976631495) (lf 139653412798566) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 7305793455477668479024) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229469349) (lf 878300893853155356) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 9297996769550045495326) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69825364418591) (lf 15972810778) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)))) (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 954870333990141982) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 9371720700947792756776) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555735073) (lf 114360215797796) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5436219407) (lf 3227925) (lf 5436219407) (lf 5436219407)) (node (lf 34637770743823) (lf 13423370312) (lf 34637770743823) (lf 34637770743823)) (node (lf 15638012101) (lf 1144008871808598060) (lf 15638012101) (lf 15638012101)) (node (lf 131407143526599) (lf 129757271130206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10330428900450345598996) (lf 3260743) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 6862900449926877265948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916691) (lf 136352327729216) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 738678302637850656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214830105) (lf 3539315) (lf 2214830105) (lf 2214830105)) (node (lf 106115557187757) (lf 8486403079600620503068) (lf 106115557187757) (lf 106115557187757)) (node (lf 1794139) (lf 15972810803) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 8117459212916736180292) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597603) (lf 1148555359906676926) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 11275427880) (lf 128104447402149) (lf 128104447402149)) (node (lf 1859779) (lf 954855486422417448) (lf 1859779) (lf 1859779)) (node (lf 59930162520133) (lf 15972810794) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 29138736029715) (lf 3522847) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664227982) (lf 1138784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925325) (lf 136351119769646) (lf 1925325) (lf 1925325)) (node (lf 66527500738601) (lf 8560027918612425900046) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8412471988117571960860) (lf 12953526453) (lf 12953526453)) (node (lf 14295916741) (lf 9150611991234194735176) (lf 14295916741) (lf 14295916741)) (node (lf 13503584176538181550126) (lf 8191345248612301635616) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 10469769244) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555817045) (lf 140747018862606) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 8560226107782356140102) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 141304358969537) (lf 10134610055) (lf 10134610055)) (node (lf 32438747488291) (lf 878307492533633076) (lf 32438747488291) (lf 32438747488291)) (node (lf 8412670172895966150788) (lf 9298275998224501112872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 122058407919676) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 99516339626131) (lf 3440943) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 16644595832) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832771277) (lf 1135006070466150452) (lf 14832771277) (lf 14832771277)) (node (lf 136904835670185) (lf 8781650056275731136526) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120957017759892) (lf 3293535) (lf 120957017759892) (lf 120957017759892)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 936845484885409834) (lf 2007251) (lf 2007251))) (node (node (lf 88255274414894044026257412) (lf 1116976279800709144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 995415378645057692) (lf 10737680410) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 70926889361469) (lf 8781713150650979549278) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1171595) (lf 3547567) (lf 1171595) (lf 1171595)) (node (lf 59927477723173) (lf 1135009370007896122) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003056068993060733092) (lf 127556637229126) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5838675991) (lf 3277117) (lf 5838675991) (lf 5838675991)) (node (lf 93091568007182266614972436) (lf 92369177608216) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 125356808634426) (lf 1712209) (lf 1712209)) (node (lf 8255266859) (lf 9445723839029763080212) (lf 8255266859) (lf 8255266859))) (node (node (lf 122606352326799) (lf 3178861) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 7822257242551085383708) (lf 68723570860061) (lf 68723570860061)) (node (lf 14430150857) (lf 9529876494) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 8781532981377116962864) (lf 16980582645) (lf 16980582645))) (node (node (lf 125905692565637) (lf 900827138327379996) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228421268019740704) (lf 9298122870339612098590) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 105785658228184424395685918) (lf 96767761055776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224522429))))) (node (node (node (node (node (lf 90117) (lf 9445872513900345131228) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 107212853477404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 9298194927933650157598) (lf 106115691323553) (lf 106115691323553)) (node (lf 139652943790294) (lf 120957017227296) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 81605370723245044522893318) (lf 3326217) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103365905588388) (lf 107215269396544) (lf 103365905588388) (lf 103365905588388)) (node (lf 57729796874309) (lf 9150485875051465343020) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 122059750096976) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10268893319) (lf 3522881) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 7379535382582227583000) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027423944) (lf 139650460008506) (lf 14027423944) (lf 14027423944)) (node (lf 16846282987) (lf 846766893925957658) (lf 16846282987) (lf 16846282987))) (node (node (lf 999887088878010510) (lf 3342701) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711868569) (lf 11812134960) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 8781587024572645507120) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335429) (lf 141304358985919) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 1116979578335592478) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 837761896110571560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12987084341976316379168) (lf 130852890460196) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 14228217940) (lf 131403519221927) (lf 131403519221927)) (node (lf 876621) (lf 139649520484396) (lf 876621) (lf 876621)) (node (lf 1044962122311188646) (lf 140753058660456) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10805780629) (lf 3244363) (lf 10805780629) (lf 10805780629)) (node (lf 1564823) (lf 86871887822876) (lf 1564823) (lf 1564823)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598604) (lf 7674692299359418548256) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 6510092321) (lf 3449251) (lf 6510092321) (lf 6510092321)) (node (lf 106115557138605) (lf 8412670146501176623132) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255168603) (lf 9529802766) (lf 8255168603) (lf 8255168603)) (node (lf 17249018101) (lf 8560226106682844512324) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 565253) (lf 70927023808609) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 954870334929666092) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 9298122875837170237480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64328477483045) (lf 114361021104176) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719401) (lf 138551552344160) (lf 3288719401) (lf 3288719401)) (node (lf 1794187) (lf 102266661453876) (lf 1794187) (lf 1794187)) (node (lf 13282196222757367775272) (lf 8560081961807954444302) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 51129237069845) (lf 3490135) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 6420241642551826022428) (lf 12953526425) (lf 12953526425)) (node (lf 14832804037) (lf 138551887888456) (lf 14832804037) (lf 14832804037)) (node (lf 131407344877742) (lf 846766893926006820) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15235063971) (lf 3277185) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 125354795368476) (lf 4362592303) (lf 4362592303)) (node (lf 53332555767837) (lf 96766955749396) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8781650087062056714310) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 891803995751956615) (lf 141304291885248) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 90068884532267569981440010) (lf 12080734260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 108864805060676) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995944616) (lf 1144050654123114616) (lf 105564995944616) (lf 105564995944616)) (node (lf 1062970472298815684) (lf 7379562422871689527354) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1117020816129196200) (lf 8707583860102396117012) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 18144022454295) (lf 3490145) (lf 18144022454295) (lf 18144022454295)) (node (lf 16778772667) (lf 95667980976156) (lf 16778772667) (lf 16778772667)) (node (lf 12618104419007622332438) (lf 17046683744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 990906273405468714) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499043) (lf 878288799225069596) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 9150341752166807830558) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 13153894426) (lf 1826911) (lf 1826911)) (lf 141304224768237)))) (node (node (node (node (lf 155655) (lf 9335178535360133824700) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 13087506460) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 9372080983420424912926) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690051153) (lf 130852622024736) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 95668115988618) (lf 3260687) (lf 95668115988618) (lf 95668115988618)) (node (lf 1062952877965025444) (lf 1116999922857476160) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455614661) (lf 9298113870836938735660) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 140751448047696) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10671546503) (lf 3227973) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925860) (lf 10201333784) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 109964048269376) (lf 1728595) (lf 1728595)) (node (lf 13429788191944845590604) (lf 1044942872669356058) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 105563585773596) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711753881) (lf 13288529990) (lf 16711753881) (lf 16711753881)) (node (lf 16443416757) (lf 8781532987974186729532) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 140204578824415) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 837761898996252712) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 15772459235) (lf 13153894442) (lf 15772459235) (lf 15772459235))) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 131403384938639) (lf 117657073090646) (lf 131403384938639) (lf 131403384938639)) (node (lf 647179) (lf 109962840309806) (lf 647179) (lf 647179)) (node (lf 66527500755045) (lf 6936642382528994508814) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 32437673631771) (lf 3178833) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 6346436651858344083484) (lf 4362543157) (lf 4362543157)) (node (lf 64327672045637) (lf 1026930672914923592) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298226494919463764140) (lf 8560172043696106668064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 9298113862040845713436) (lf 139101174472877) (lf 139101174472877)) (node (lf 14967087323) (lf 108861181181966) (lf 14967087323) (lf 14967087323)) (node (lf 141303956185273) (lf 8560280149878373056580) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 70926889590849) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 13087637548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377215173) (lf 1134999473396383784) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328208785445) (lf 129754184122416) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 15301959780) (lf 4362477613) (lf 4362477613)) (node (lf 5436448837) (lf 105565196386356) (lf 5436448837) (lf 5436448837)) (node (lf 128108608659625) (lf 8560172033800502018062) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 51131384602653) (lf 3277149) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 7379472334386467536924) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 14227865684) (lf 14295802005) (lf 14295802005)) (node (lf 1007733) (lf 7305757420083579682852) (lf 1007733) (lf 1007733))) (node (node (lf 55528357437477) (lf 837753098071392280) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 9150620974244193681436) (lf 4228341791) (lf 4228341791)) (node (lf 105180088500219139439820828) (lf 114359142055956) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846250171) (lf 9445723872015111913552) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 598041) (lf 3195139) (lf 598041) (lf 598041)) (node (lf 59926672416811) (lf 954870335869190202) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575462789314) (lf 7379535393577343860780) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134706081079493) (lf 127556503011396) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 6346382606463792283672) (lf 1482805) (lf 1482805)) (node (lf 5436465167) (lf 900822186498523194) (lf 5436465167) (lf 5436465167)) (node (lf 7315742819) (lf 7674728321559367811092) (lf 7315742819) (lf 7315742819))) (node (node (lf 52228882915343) (lf 3391845) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026781) (lf 7084360458003596869660) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967038151) (lf 138553766936676) (lf 14967038151) (lf 14967038151)) (node (lf 8121131061) (lf 1153049056546455594) (lf 8121131061) (lf 8121131061))) (node (node (lf 95119098552453) (lf 878296495806578716) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221944865) (lf 9150359766565317345310) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690001951) (lf 14898937882) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)))) (node (node (node (node (lf 286731) (lf 70927023595583) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 1144000076588236828) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 8412490009113151242280) (lf 141300197728417) (lf 141300197728417)) (node (lf 53332689952801) (lf 103365099356196) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 663567) (lf 3424531) (lf 663567) (lf 663567)) (node (lf 61026184060943) (lf 13422362635) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 11543511084) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 130856648556636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 139648178307096) (lf 516153) (lf 516153)) (node (lf 102157552558725185994768402) (lf 1135012667535917120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110016824868412175078228012) (lf 1044949469739221018) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 53328528793625) (lf 3391859) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714816837451367415836) (lf 7822320292945868685340) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117010369560772760) (lf 14899142750) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974935) (lf 8781541995173441486908) (lf 974935) (lf 974935)))) (node (node (node (lf 1597579) (lf 1153061709118554302) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 954870334661230632) (lf 7046832169) (lf 7046832169)) (node (lf 1614019) (lf 8486403086197690269736) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 14898937898) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3408159) (lf 14161207443) (lf 14161207443)) (node (lf 1071953480082833550) (lf 1144031966183538774) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 99740291233317385855844362) (lf 11677728814) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500754985) (lf 8191075022739054264334) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 85232590957989897477251082) (lf 3293521) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 7822176177757792567324) (lf 4362543129) (lf 4362543129)) (node (lf 12544308438262509879364) (lf 1144024264971386952) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13503584176538450182222) (lf 8560226086891635212320) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 105563922088092) (lf 3391869) (lf 105563922088092) (lf 105563922088092)) (node (lf 139100905971869) (lf 9371909845535072895004) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846151899) (lf 127552879132686) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 8781695121958818873412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 14167680482238421270592) (lf 122887) (lf 122887)) (node (lf 32438747504683) (lf 107214061436974) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 136350717116456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132963) (lf 108864268189756) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 83418980840616371656237060) (lf 3309867) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 15436636262) (lf 106114751783085) (lf 106114751783085)) (node (lf 7315497029) (lf 9298059832039456702516) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899593) (lf 8191246159524894654478) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 121508719763613) (lf 3211615) (lf 121508719763613) (lf 121508719763613)) (node (lf 34638576050203) (lf 8412490002516081475612) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705007206549) (lf 14362083414) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 7674737337554715590692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414894044227608610) (lf 107212585041944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575611) (lf 139648446742556) (lf 12953575611) (lf 12953575611)) (node (lf 139103053717661) (lf 129752305074196) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727731888189) (lf 9445777915210640457808) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 33538393350181) (lf 12483387450) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 9297996777246626889772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229124) (lf 114362497499206) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7822230220957885309060) (lf 3506491) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325524299797) (lf 8486204919017992585240) (lf 64325524299797) (lf 64325524299797)) (node (lf 7449862223) (lf 9298122885732774887482) (lf 7449862223) (lf 7449862223)) (node (lf 8255299691) (lf 8191345242015231868948) (lf 8255299691) (lf 8255299691))) (node (node (lf 88521357582479) (lf 3408231) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 9297969746852769595420) (lf 68723570860085) (lf 68723570860085)) (node (lf 118211661586583) (lf 138555109113976) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 7674728336952530599984) (lf 7852564565) (lf 7852564565))) (node (node (lf 125905424130181) (lf 837755301926486044) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 900806793335734302) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 105785658228184424664186958) (lf 17180917786) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719037)))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 963857191004717086) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 783718700582027304) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010313249) (lf 120957285662756) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 401441) (lf 3277077) (lf 401441) (lf 401441)) (node (lf 61027123585067) (lf 1135017070347386952) (lf 61027123585067) (lf 61027123585067)) (node (lf 15638077641) (lf 125355869110316) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526567) (lf 130856782774366) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 88520954929301) (lf 3293511) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 7379409283991684235292) (lf 1564857) (lf 1564857)) (node (lf 14698602707) (lf 138551351017536) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590605) (lf 936836688792338464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6509830173) (lf 3252619) (lf 6509830173) (lf 6509830173)) (node (lf 106115557187741) (lf 109961632350236) (lf 106115557187741) (lf 106115557187741)) (node (lf 6376104027) (lf 81373390077966) (lf 6376104027) (lf 6376104027)) (node (lf 113643749955258445950943288) (lf 8560181070686570725444) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 7158066364012550996100) (lf 2105473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 13087604776) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 116559507521576) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 17180917802) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 786499) (lf 1450033) (lf 1450033)) (node (lf 1679499) (lf 139649654702126) (lf 1679499) (lf 1679499)) (node (lf 57731139051561) (lf 8707601871202370748430) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 18143888236565) (lf 3490133) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 8486258964412544385052) (lf 12416622761) (lf 12416622761)) (node (lf 14295916693) (lf 9298185943824139583560) (lf 14295916693) (lf 14295916693)) (node (lf 131407411994799) (lf 8560280130087163756576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401632412) (lf 1116978477548699676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68725987057755) (lf 9932324884) (lf 68725987057755) (lf 68725987057755)) (node (lf 114248139091603012690067514) (lf 8781587036667273412678) (lf 114248139091603012690067514) (lf 114248139091603012690067514)))) (node (node (node (lf 11208351879) (lf 141304224751809) (lf 11208351879) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 954870335466537012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 127555966140476) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544936) (lf 16912572540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906513101) (lf 125356405981236) (lf 15906513101) (lf 15906513101)) (node (lf 1117020816129425608) (lf 8707908115977032499214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 120958896832669) (lf 3318163) (lf 120958896832669) (lf 120958896832669)) (node (lf 12752224443) (lf 7379481341585722294300) (lf 12752224443) (lf 12752224443)) (node (lf 52232641470535) (lf 15301640288) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 1044931877552914474) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044227608580) (lf 1116999920173121560) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 6641584558137745408030) (lf 12819325103) (lf 12819325103)) (node (lf 1135028616763703452) (lf 11006148634) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366109) (lf 9445795942803289505896) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 1144016569262653498) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 9298023798844391161900) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 129755660517446) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5838659603) (lf 3326269) (lf 5838659603) (lf 5838659603)) (node (lf 103916265447589) (lf 9297933715856727310360) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 9298185936127558189114) (lf 6510223437) (lf 6510223437)) (node (lf 16040960235) (lf 9445777882225291624468) (lf 16040960235) (lf 16040960235))) (node (node (lf 122608365609119) (lf 3195245) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 837755299040804892) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711868629) (lf 9530433550) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 8560181059691454447664) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229436549) (lf 954848892238331932) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 1026907583170740254) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 105785658223678075989245982) (lf 103364830920736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 139104664527069))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131196) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1026927927893983260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 136350046027806) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610177982622) (lf 122056528871456) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 96217938911367) (lf 3162383) (lf 96217938911367) (lf 96217938911367)) (node (lf 129754184655012) (lf 12886040640) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436416069) (lf 9371846803936382615596) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 127557308317776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429659287) (lf 3547567) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460757) (lf 102264782405656) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027423944) (lf 9298276008120105762874) (lf 14027423944) (lf 14027423944)) (node (lf 1126030764565946594) (lf 936845484885409818) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 999903581619609750) (lf 3211631) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 33538661785629) (lf 9371783744745506291740) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711852233) (lf 12616958003) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 7305793462074738245692) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597573) (lf 141304358887647) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1144001176099864606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 102265856147496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040483) (lf 140748495257636) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 14228676692) (lf 105015240155279) (lf 105015240155279)) (node (lf 647235) (lf 9372062976718496792620) (lf 647235) (lf 647235)) (node (lf 1071984270166769830) (lf 130857722298476) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 12416393365) (lf 3260747) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 9150296715071022415900) (lf 1368215) (lf 1368215)) (node (lf 51132995625029) (lf 9298113886230101524552) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135037413930598572) (lf 8191201133424225517600) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88521357631641) (lf 3473785) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557138589) (lf 8486457122796149047324) (lf 106115557138589) (lf 106115557138589)) (node (lf 6376087579) (lf 96766553096206) (lf 6376087579) (lf 6376087579)) (node (lf 16712114409) (lf 8707800059272789360708) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483200005) (lf 70927023808577) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173604) (lf 107213927219244) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 97926681115941660810297348) (lf 1026913080728879144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 120958090969136) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801155093) (lf 3326245) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477615) (lf 139647305891936) (lf 4362477615) (lf 4362477615)) (node (lf 1925259) (lf 9297996781644673400884) (lf 1925259) (lf 1925259)) (node (lf 13282196222757233557544) (lf 7231970431693979353102) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 51131384569883) (lf 3178845) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 6641602571436743295004) (lf 16711688377) (lf 16711688377)) (node (lf 16443482325) (lf 139651399532616) (lf 16443482325) (lf 16443482325)) (node (lf 139654017663150) (lf 936838887815594020) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 124255955353763) (lf 109964249595915) (lf 124255955353763) (lf 124255955353763)) (node (lf 4362592287) (lf 9150611967044938924060) (lf 4362592287) (lf 4362592287)) (node (lf 68725987057693) (lf 103364025614356) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 9445777909713082318918) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 598023) (lf 141304291852480) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 13087703092) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 98967589650476) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 114362363281476) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 117108525670533) (lf 3359031) (lf 117108525670533) (lf 117108525670533)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 5436465223) (lf 864793389479493690) (lf 5436465223) (lf 5436465223)) (node (lf 1117020815994978472) (lf 7231862348601457147924) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 18144022454287) (lf 3514795) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 9150368772665060474908) (lf 1548349) (lf 1548349)) (node (lf 12618104422856248573974) (lf 1135043453861691488) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389599349) (lf 999913472794427434) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905692565667) (lf 756690508633669660) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 9297915704756752678942) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034775) (lf 13288128538) (lf 53332690034775) (lf 53332690034775)) (lf 141304224768221)))) (node (node (node (node (lf 286727) (lf 9445872510601273245884) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1116978478823964700) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728441) (lf 6862963506918730334248) (lf 141300197728441) (lf 141300197728441)) (node (lf 70925010329693) (lf 140748226822176) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 783713206178758790) (lf 3293455) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 963864884700430380) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 122060555403356) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429708439) (lf 3260741) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925844) (lf 1134990677303361560) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 13429788191944845590572) (lf 999907975236206618) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2214846493) (lf 3342703) (lf 2214846493) (lf 2214846493)) (node (lf 95507501207548606221221916) (lf 9150449837458353291292) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136353804878024) (lf 13959299123) (lf 136353804878024) (lf 136353804878024)) (node (lf 991351) (lf 9445615774628938547260) (lf 991351) (lf 991351)))) (node (node (node (lf 1597575) (lf 140204578693311) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 837761894164414504) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 7822320299542938452008) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 13288128554) (lf 15772475619) (lf 15772475619))) (node (node (lf 82814444134824463330082835) (lf 3293467) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458745999) (lf 14362435670) (lf 131404458745999) (lf 131404458745999)) (node (lf 745539) (lf 954858784957300782) (lf 745539) (lf 745539)) (node (lf 57731273498697) (lf 846754799297970190) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639465) (lf 6420223628153316507676) (lf 3825639465) (lf 3825639465)) (node (lf 51132995510293) (lf 13422559304) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135037413527748780) (lf 8707745996286051516448) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 864779649745649816) (lf 3219847) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472861) (lf 963856088607408156) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832853203) (lf 114358739402766) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 8707854102468317904964) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13221666949) (lf 70926889394241) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432255142) (lf 1135001673426501676) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 125907571875973) (lf 1144006672785342504) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 130853695766576) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 83418980840616371656237074) (lf 3195179) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477609) (lf 15302418532) (lf 4362477609) (lf 4362477609)) (node (lf 6241787981) (lf 9298023803242437673012) (lf 6241787981) (lf 6241787981)) (node (lf 136904835915977) (lf 8707745986390446866446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 51131384569877) (lf 3293533) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150449853405299277976) (lf 7822194192156302082076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16443416725) (lf 9298185950421209350228) (lf 16443416725) (lf 16443416725)) (node (lf 958563) (lf 8117414159328276348964) (lf 958563) (lf 958563))) (node (node (lf 55528894308389) (lf 878307490654584856) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 9298194926834138529820) (lf 8523341883) (lf 8523341883)) (node (lf 105181121531399715726917660) (lf 120956211920916) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846119099) (lf 8781650092559614853200) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 598057) (lf 3227907) (lf 598057) (lf 598057)) (node (lf 33538124898341) (lf 102263910301754) (lf 33538124898341) (lf 33538124898341)) (node (lf 963880284776317062) (lf 837764095133827116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134706081079461) (lf 129755526299716) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230220957885309074) (lf 3359035) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538930286629) (lf 7084252369413516525592) (lf 33538930286629) (lf 33538930286629)) (node (lf 6375989319) (lf 109963645616186) (lf 6375989319) (lf 6375989319)) (node (lf 8255283307) (lf 8191237155624174780436) (lf 8255283307) (lf 8255283307))) (node (node (lf 86440483642843358226989070) (lf 3457381) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311931) (lf 7379508363183486566428) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967038103) (lf 139653278580836) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 7231970450385677025328) (lf 8389566565) (lf 8389566565))) (node (node (lf 125905692598437) (lf 783712106397941788) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567473) (lf 9297933719155262193694) (lf 70922862567473) (lf 70922862567473)) (node (lf 69825498701855) (lf 15570108442) (lf 69825498701855) (lf 69825498701855)) (lf 139105067049149)))) (node (node (node (node (lf 286739) (lf 69827243663455) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1144021518205829148) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 94569274638376) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329633) (lf 107763145932836) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 3288604687) (lf 3178773) (lf 3288604687) (lf 3288604687)) (node (lf 25841409253391) (lf 13422911560) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 1116987273641721900) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 140752253354076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214797333) (lf 3211591) (lf 2214797333) (lf 2214797333)) (node (lf 466967) (lf 6198817663272125448220) (lf 466967) (lf 466967)) (node (lf 14430150867) (lf 1144019866924875840) (lf 14430150867) (lf 14430150867)) (node (lf 13429788191944442740780) (lf 1153035862406725658) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 4362346527) (lf 3473779) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899516968988) (lf 900805693824106524) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136353804779672) (lf 15570108467) (lf 136353804779672) (lf 136353804779672)) (node (lf 2039929) (lf 8560280145480326545468) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 1153061709118423230) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 92368305651752) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 57731139264581) (lf 15570108458) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 115458788458643) (lf 3440927) (lf 115458788458643) (lf 115458788458643)) (node (lf 1071961176731410574) (lf 126453166162016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1679555) (lf 1135002771931267118) (lf 1679555) (lf 1679555)) (node (lf 57731273269289) (lf 8560009904213916385294) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 85232590957988797898440714) (lf 3277139) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 7895963154052764991516) (lf 8120705081) (lf 8120705081)) (node (lf 12544308438262509879316) (lf 8486529204579442917448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13503516619794991923246) (lf 8781587015776552484896) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105563922088088) (lf 3416479) (lf 105563922088088) (lf 105563922088088)) (node (lf 139100905906333) (lf 1026906483659112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 1126021967399051474) (lf 129751902421006) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8523849851) (lf 9445777908613570691140) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 581639) (lf 141304359002361) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 11678081070) (lf 32438613270563) (lf 32438613270563)) (node (lf 8412634141899923931268) (lf 138549740404776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 114361826410556) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 86321931657363) (lf 3326251) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 1144040758518464614) (lf 106114751783081) (lf 106114751783081)) (node (lf 7315628109) (lf 116560312827956) (lf 7315628109) (lf 7315628109)) (node (lf 136904835899561) (lf 8560226076996030562318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 121508719730837) (lf 3244383) (lf 121508719730837) (lf 121508719730837)) (node (lf 67623924883483) (lf 94568469331996) (lf 67623924883483) (lf 67623924883483)) (node (lf 134704470204565) (lf 9298185951520720978006) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056437) (lf 8117504231320823922724) (lf 2056437) (lf 2056437))) (node (node (lf 88255274378863047984037892) (lf 10201686040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 139103053652125) (lf 130851816718356) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889492573) (lf 9445777921807710224476) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 221195) (lf 3326211) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 13087752250) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 120959567364166) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 85772107743256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989263) (lf 12483035194) (lf 6375989263) (lf 6375989263)) (node (lf 7449960491) (lf 8560280123490093989908) (lf 7449960491) (lf 7449960491))) (node (node (lf 122606352326807) (lf 3211625) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 7084387479601361141788) (lf 33539064438813) (lf 33539064438813)) (node (lf 122609976533143) (lf 139654620758136) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 8560172052492199690288) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413499013) (lf 878304192388087836) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 109961766567966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105784551419033653416149022) (lf 90170691190816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653533)))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 86870747512862) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 7379508369780556333096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010214945) (lf 122056797306916) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 663585) (lf 3326229) (lf 663585) (lf 663585)) (node (lf 61026049810447) (lf 1144024265844047944) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044949476249747652) (lf 126455380754476) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143297191) (lf 140752387571806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893333) (lf 3342663) (lf 10268893333) (lf 10268893333)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 999887084515049504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4362346521) (lf 3375481) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472891) (lf 9150485866255372320796) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241869907) (lf 9529671694) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 9445624786226239815748) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1089541) (lf 70927023841401) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 837764098019508268) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 9298113868637915480104) (lf 55531042054213) (lf 55531042054213)) (node (lf 64328745951333) (lf 103365904662576) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 29139004465171) (lf 3195173) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 1597536) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794243) (lf 7084387492795500675124) (lf 1794243) (lf 1794243)) (node (lf 66527500509225) (lf 882783596853936142) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 33537319477275) (lf 3359063) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 92369446043676) (lf 12416622745) (lf 12416622745)) (node (lf 121510330785989) (lf 126457259802696) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773485231) (lf 8781650066171335786528) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (node (lf 9298010295745849426076) (lf 1134992876326617116) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68725718605909) (lf 87970862596116) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 9445669823322025230406) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 141304291885304) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 98965375418420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687899719) (lf 783720899605282860) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 129754989428796) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 86321931657349) (lf 3391797) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318457409704) (lf 16913031292) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832738501) (lf 136351522422836) (lf 14832738501) (lf 14832738501)) (node (lf 1117020816129425576) (lf 990873288056193044) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 120958896808084) (lf 3342687) (lf 120958896808084) (lf 120958896808084)) (node (lf 137451705696443) (lf 7822203199355556839452) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232641372183) (lf 1135032458745249888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 936856480001851434) (lf 2056403) (lf 2056403))) (node (node (lf 95119098552483) (lf 1143997877564981272) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 7379454321087469649950) (lf 12819325087) (lf 12819325087)) (node (lf 1135028616763637916) (lf 344090) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 68726792364093))) (node (node (node (lf 3154370575) (lf 3178761) (lf 3154370575) (lf 3154370575)) (node (lf 130304007577765) (lf 1144021520219095098) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 130855172161606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5838725143) (lf 3350935) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 9371720692151699734552) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 9298194943326812946490) (lf 6510223433) (lf 6510223433)) (node (lf 15906726115) (lf 846764694902669338) (lf 15906726115) (lf 15906726115))) (node (node (lf 122606218043535) (lf 3244397) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977629) (lf 8412553052910864777244) (lf 35738221977629) (lf 35738221977629)) (node (lf 14430150809) (lf 10737836064) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 8117504237917893689392) (lf 16712114389) (lf 16712114389))) (node (node (lf 6641602578041397330052) (lf 954870333855924252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 10603986974) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612375) (lf 107762877497376) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527037))))) (node (node (node (node (node (lf 286725) (lf 9445872513900345000124) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 1035935127148740636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 139648580960286) (lf 141300197744801) (lf 141300197744801)) (node (lf 139652943790238) (lf 127554087092256) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 86871016292486) (lf 3211535) (lf 86871016292486) (lf 86871016292486)) (node (lf 129754989985965) (lf 13087801408) (lf 129754989985965) (lf 129754989985965)) (node (lf 7047028805) (lf 954857685445673004) (lf 7047028805) (lf 7047028805)) (node (lf 61029808365639) (lf 129756331606096) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10671546515) (lf 3178821) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 7822284261949826400280) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712332) (lf 9372080998813587701818) (lf 1712332) (lf 1712332)) (node (lf 1941613) (lf 1044938474622779418) (lf 1941613) (lf 1941613))) (node (node (lf 999903581619609742) (lf 3260783) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 68723570810925) (lf 7822284264148849655836) (lf 68723570810925) (lf 68723570810925)) (node (lf 14295834777) (lf 12617441340) (lf 14295834777) (lf 14295834777)) (node (lf 16443547861) (lf 8117450201319434911804) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1138823) (lf 141304358887615) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 9150422822457658785832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181475939) (lf 11811553322) (lf 7181475939) (lf 7181475939))) (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (node (lf 131404458762415) (lf 1135023663659057236) (lf 131404458762415) (lf 131404458762415)) (node (lf 745551) (lf 9297996778346138517550) (lf 745551) (lf 745551)) (node (lf 1071983720075411622) (lf 140753327095916) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12416458905) (lf 3293515) (lf 12416458905) (lf 12416458905)) (node (lf 104465954029718) (lf 9297870667660967264284) (lf 104465954029718) (lf 104465954029718)) (node (lf 51132995624981) (lf 963880277863219272) (lf 51132995624981) (lf 51132995624981)) (node (lf 1067481769849749676) (lf 8560136014899087638560) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 106113677910173) (lf 3506553) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472885) (lf 116558702215196) (lf 139101174472885) (lf 139101174472885)) (node (lf 6107586587) (lf 103363622961166) (lf 6107586587) (lf 6107586587)) (node (lf 16712114361) (lf 8781587035567761784900) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630683653) (lf 70927023611969) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 1026927928967725100) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943859833552900) (lf 11275075624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328745918533) (lf 122057602613296) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 139646433230915) (lf 35737416605737) (lf 35737416605737)) (node (lf 1053962173263921290) (lf 7822284277342989189172) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 136904835916005) (lf 7305757407988951777294) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 33537319477269) (lf 3195229) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 14832803989) (lf 9298276015816687157320) (lf 14832803989) (lf 14832803989)) (node (lf 139654017630382) (lf 7674638258362913259556) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1351717) (lf 878287699444989976) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 9298185919634883772444) (lf 8523358271) (lf 8523358271)) (node (lf 68725718556701) (lf 107762072190996) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 8781713137456840015942) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2751668231) (lf 141304157634752) (lf 2751668231) (lf 2751668231)) (node (lf 26941055131685) (lf 1144013270727770164) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 9297969755648862617644) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705812644005) (lf 120959433146436) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117110136348821) (lf 3408183) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 6376005711) (lf 105565599039546) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 7305757411287486660628) (lf 1925227) (lf 1925227))) (node (node (lf 34636831121435) (lf 3539297) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026805) (lf 9297942725255005323292) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967038163) (lf 126459138850916) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 1044949469739221034) (lf 8121131109) (lf 8121131109))) (node (node (lf 125906229436579) (lf 878294296783290396) (lf 125906229436579) (lf 125906229436579)) (node (lf 9371810785588751483038) (lf 7379472335485979164702) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701915) (lf 13959299098) (lf 69825498701915) (lf 69825498701915)) (lf 141304224768189)))) (node (node (node (node (lf 548871) (lf 2089087) (lf 548871) (lf 548871)) (node (lf 6912532515) (lf 1116999920441557020) (lf 6912532515) (lf 6912532515)) (node (lf 106115557105825) (lf 7379472340983537303592) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690051105) (lf 11006197796) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 270351) (lf 3326223) (lf 270351) (lf 270351)) (node (lf 26941189349391) (lf 1144021520621748288) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 9150548925446248644652) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777123) (lf 127558113624156) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14429642887) (lf 3293509) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296204436) (lf 136349643374616) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6107619411) (lf 117660629778496) (lf 6107619411) (lf 6107619411)) (node (lf 13429720636300764741676) (lf 990906273405468698) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2214846489) (lf 3482023) (lf 2214846489) (lf 2214846489)) (node (lf 95509714830349899919687708) (lf 9298023790048298139676) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 117661972889752) (lf 13959618640) (lf 117661972889752) (lf 117661972889752)) (node (lf 1040503) (lf 8191246184813662093372) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 900827139132686376) (lf 7046766629) (lf 7046766629)) (node (lf 680003) (lf 900812290893873192) (lf 680003) (lf 680003)) (node (lf 15504007331) (lf 13959299114) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659219) (lf 3326235) (lf 10134659219) (lf 10134659219)) (node (lf 855780697969049742) (lf 14362894422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876611) (lf 9298113871936450363438) (lf 876611) (lf 876611)) (node (lf 57731273498665) (lf 6936696425724523053070) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 85231410240267290920763402) (lf 3244369) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045589) (lf 1117002666804510792) (lf 64327672045589) (lf 64327672045589)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999))) (node (node (lf 88521290514584) (lf 3342715) (lf 88521290514584) (lf 88521290514584)) (node (lf 103915996946589) (lf 117658213859356) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846135515) (lf 120955809267726) (lf 16846135515) (lf 16846135515)) (node (lf 16712016057) (lf 8781641078763290329156) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221798021) (lf 70926620958785) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432255140) (lf 1144021519279570988) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 125908377247941) (lf 125355600674856) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598382910851810972958756) (lf 140749300564016) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 83418980840614172431630340) (lf 3244331) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681343016) (lf 1135032463510175844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7315529805) (lf 900818887963639860) (lf 7315529805) (lf 7315529805)) (node (lf 136904835915945) (lf 8781532962685419290638) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 103914654638229) (lf 3342685) (lf 103914654638229) (lf 103914654638229)) (node (lf 1531963) (lf 7895981168451274506268) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 138552693194836) (lf 134705007206597) (lf 134705007206597)) (node (lf 958547) (lf 8781496945983028166692) (lf 958547) (lf 958547))) (node (node (lf 55528894341157) (lf 954870333587488792) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 136349911810076) (lf 4228243487) (lf 4228243487)) (node (lf 105181121517887267174711324) (lf 122055723565076) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9372081034554964132026) (lf 9445732879214366670928) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4899282969) (lf 3260675) (lf 4899282969) (lf 4899282969)) (node (lf 59926403964965) (lf 107214866743354) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 102266124582956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497435301) (lf 130855037943876) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230218758660702340) (lf 3391803) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 7379400274593406222360) (lf 33538930286613) (lf 33538930286613)) (node (lf 7449731143) (lf 9150485882748046737466) (lf 7449731143) (lf 7449731143)) (node (lf 7315742763) (lf 8117504222524730900500) (lf 7315742763) (lf 7315742763))) (node (node (lf 86441664369572614550798358) (lf 3539301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 810733701276532764) (lf 33539064504365) (lf 33539064504365)) (node (lf 14430036119) (lf 136354877866086) (lf 14430036119) (lf 14430036119)) (node (lf 8389566549) (lf 7305757426680649449520) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517145063557) (lf 878297595318222876) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862567457) (lf 9297942726354516951070) (lf 70922862567457) (lf 70922862567457)) (node (lf 52232909938719) (lf 15838576666) (lf 52232909938719) (lf 52232909938719)) (lf 141304224719085)))) (node (node (node (node (lf 548883) (lf 69827243532351) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 756691608145297438) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 9297933724652820332584) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010313297) (lf 108862657576996) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5436088335) (lf 3195157) (lf 5436088335) (lf 5436088335)) (node (lf 61026049810471) (lf 13422362691) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399365) (lf 1135001672419639340) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 127558247841886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410069) (lf 3227975) (lf 3825410069) (lf 3825410069)) (node (lf 516135) (lf 6346391615862070296604) (lf 516135) (lf 516135)) (node (lf 14698586323) (lf 126456722931776) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639781) (lf 1044956066809085978) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6509830175) (lf 3506547) (lf 6509830175) (lf 6509830175)) (node (lf 106115557187765) (lf 8412616103305648078876) (lf 106115557187765) (lf 106115557187765)) (node (lf 136353670561944) (lf 15570231400) (lf 136353670561944) (lf 136353670561944)) (node (lf 70926621122665) (lf 7674737355146901635140) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 107213658783784) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 9150485872852442087464) (lf 1728707) (lf 1728707)) (node (lf 57731139264549) (lf 15838576682) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1220629) (lf 3490079) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 786443) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794253) (lf 125356003328046) (lf 1794253) (lf 1794253)) (node (lf 66527500738633) (lf 7231862345302922264590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85232590957989897410068490) (lf 3375445) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 756690505747988508) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 125357748158536) (lf 14832804051) (lf 14832804051)) (node (lf 13503584176538449985582) (lf 9445669802431304302624) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 105563922071704) (lf 3506557) (lf 105563922071704) (lf 105563922071704)) (node (lf 7084401006900703232156) (lf 1035913683048071196) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1810525) (lf 130851414065166) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8191291226307494019142) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764852231) (lf 141304359002305) (lf 4764852231) (lf 4764852231)) (node (lf 58826892337187) (lf 13087653934) (lf 58826892337187) (lf 58826892337187)) (node (lf 8412670170696942895236) (lf 139649252048936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 120958896275516) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 99516071190675) (lf 3359023) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 16644137080) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432133) (lf 12080382004) (lf 14027432133) (lf 14027432133)) (node (lf 128108474212521) (lf 9445723835731228196878) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 103364831715476) (lf 3277151) (lf 103364831715476) (lf 103364831715476)) (node (lf 94902964506261946789871642) (lf 9150359765465805717532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9003002017000365523092) (lf 9298276023513268551766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 882802288551657514) (lf 2007267) (lf 2007267))) (node (node (lf 88255274414891845003001860) (lf 13087473688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 1135028616763703500) (lf 140747421515796) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889492541) (lf 9445777922907221852254) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 59927477755949) (lf 1116994971498381370) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453701) (lf 864785692898099244) (lf 44535120453701) (lf 44535120453701)) (node (lf 8707908163813707907236) (lf 122059079008326) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2080579607) (lf 3195197) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 6346436649659320827928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731087) (lf 1135009369001033786) (lf 7449731087) (lf 7449731087)) (node (lf 7181459499) (lf 8707854076080038838292) (lf 7181459499) (lf 7181459499))) (node (node (lf 105014166282383) (lf 3309929) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 7379535384781250838556) (lf 68723570860077) (lf 68723570860077)) (node (lf 999917328870719638) (lf 139654889193596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852433461) (lf 8707746005082144538672) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229502117) (lf 878307490923020316) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288176160) (lf 9298059819944828796958) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 105785658228184424664121374) (lf 10737762336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653501)))) (node (node (node (node (lf 1138821) (lf 141304358985967) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 107212987695134) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 98967321215016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976450695200) (lf 127554355527716) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 663601) (lf 3375385) (lf 663601) (lf 663601)) (node (lf 91277957943850287122137102) (lf 116557561462868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 647245) (lf 136350985551916) (lf 647245) (lf 647245)) (node (lf 1071984270166999238) (lf 129757942218856) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10805780631) (lf 3162443) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 711654509474201628) (lf 1515671) (lf 1515671)) (node (lf 14698569875) (lf 954873078608461896) (lf 14698569875) (lf 14698569875)) (node (lf 130307497500845) (lf 8560081971703559094304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6509830169) (lf 3408249) (lf 6509830169) (lf 6509830169)) (node (lf 103916399599773) (lf 9298059818845317169180) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255152219) (lf 87970459942926) (lf 8255152219) (lf 8255152219)) (node (lf 13872496543863466164280) (lf 8117504248913009967172) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 172037) (lf 70927023841377) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 878304193461829676) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943860034904130) (lf 963862685677174824) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930430971973) (lf 107763951239216) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 136348770959456) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925315) (lf 7379535397975390371892) (lf 1925315) (lf 1925315)) (node (lf 13282196222757368004680) (lf 7231916388498450808846) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 51129505521691) (lf 3408215) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 9150341751067296202780) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 9150620998433449492552) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773452463) (lf 9445732852826087604256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (node (lf 9298023808193998979228) (lf 1144000075715575836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68725718605853) (lf 90169885884436) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 8560280150977884684358) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355901063) (lf 1157564759124410560) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267570048622602) (lf 98962489499700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98530627489893313900199942) (lf 95669054717996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081112293) (lf 130854501072956) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995961004) (lf 17046790270) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906480325) (lf 138550545711156) (lf 15906480325) (lf 15906480325)) (node (lf 1049465172316979368) (lf 7231844334202947633172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 990895282853224596) (lf 3375457) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 137451705696443) (lf 783712103512260636) (lf 137451705696443) (lf 137451705696443)) (node (lf 12618104422856248672326) (lf 16643981408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859795) (lf 1044942872669356074) (lf 1859795) (lf 1859795))) (node (node (lf 99517145063587) (lf 1144021517937393688) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 756691605259616286) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 11811553306) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658288700))) (node (node (node (lf 5301854223) (lf 3211529) (lf 5301854223) (lf 5301854223)) (node (lf 130304812916909) (lf 954870336271843392) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416071) (lf 900814489917128748) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 140750776959046) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3408193) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 136351925076026) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16846266603) (lf 999887084514967578) (lf 16846266603) (lf 16846266603))) (node (node (lf 122608365592719) (lf 3260781) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 102265050841116) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711868617) (lf 10738393120) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 8191291214212866113584) (lf 16712114357) (lf 16712114357))) (node (node (lf 8412526040113757855906) (lf 963877533110681628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 125354929586206) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202699612319) (lf 108862389141536) (lf 140202699612319) (lf 140202699612319)) (lf 139104664395965))))))
set_option maxRecDepth 524288 in
private def p43391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef44ea85210ace20d485f8a6d87c61d0a52ec2d713ba0a0a518ca1714ce0d044e88031003e2b5c85283d9083e0b5c5188a5d0409299e55c909b15ad28c64e89051142e28c452ec7d1142e131426184bb15722b5c421884f214a2b6c54287bd0bb20d041ec8833083e108416a81ab0e86165c2c882190d96119483f4a3195722b5c4278a31150a0d0420f83d9214928c65188a6314e62b2c5428a49039e0b541b78f4304a62952518c84f157127463c189d10ba6201c40487bd146228d68528ad69463285c26284bb069216143d886d50a021c9c4ee828305ae284e55c8a01a0b62b7a4eec23f20c527463c19051142e13140198031146227443de88070a6e2b5c4eac3490f621b3c36a86310ec1274650b84c3005e007c4e88a89069216142c4857b0f6203a430186cf13ba275455c49d1942e130c0198027068228d456b85850b1215ec3d8846d0c061b3c4ee89d514da297450089d115220dc40608ee693bb009c019846d14f6299c5098ab1153a277456a83710182117477349d593aa2ab45318a0914e603042f483711dd128d6017801f01d2162456b4a318f0628c451a8806946314dc5188a358f7a4292518c783213a20148528a170682131425d83d91066107c16a82d70e861c9c3148760942f285c8568ab8942f28c482b8ab91086285c84990a1068628e456f83d908420d941d583a7149242645314a31a0ae2ae44278843212642845428a3915be42d42c09076942f2ae482b909b0976285c207850720c528a62819062942f42840d58a092142424c82b8a1720ee429250bd089214206a40d59093024642e426184bb0afa16042ec8503142e41bc8314a17946a28c45148a171dba28aa837c403212612ec85081ab098615f42ec88090b02140c83781232172047c09390570f2a42d4861871d0dca3a3c85d8dd0a14b429455c50c39012131425d8031003e0b740fe87270f02201c3ad8679064e088437150c1829a37a2849d09320ad41be25d8033003e15f42c08452957f2afc83748e387be42c243cc87911c50bde17282f6a17f1ef44184939936a24e285ec0931b5d42ee03c81431b3a024c6f34abf957e04ec0a48de8a1730e9c19c90b78f0a0c3285ac6bd152942ce4dd899c9193263c46450b18f920d8a857c33904053b7606385c302563b72480c9011343268c4d050ada136415a855c3e52153159c3024adb898a12ec56f8adb10121ef439390a78f02201a852c84315bd21de43b89a6a1471ef440249a59192263c4d250a193aa01a451c509f86720c3284ecab92137213c5425099866e1e34172876b0392425e3cf82f5212b23744cf509395b6212455c4ae38a8e03c20c3c4c3097617620c1c1830646061a55fce0302863762511cabf09860ce421083d907ae2b8c3038a230bda064c79290919dfe0d4478e508f8f0a201a846c7850f7a201a481c879120541be8378dbaa11718a4339508987a60d6a843c0b7023142163bd907f063a1ec24c8c77f067e1ec243dc87b13221d4a841c4c30976054c2ec48a191ba2282840c31d063620cc3ad86a0a0ff18a4351507d91fe23764da88dca0f71f2441a48e590f6239418c4971937625c283cc7790f6141de1ec87bd205e20d255ac7bd0ec12a465558ab508ba2a42817c4c300f200cc0188027003e181481781a9030141d63c4830ea0e70f8c41b82a3064d41c625d88a2a0df36f409f8dcc9147126c282487790ee228a836c7c90ec10ad63c88625056941ae018801f040608041d88286a0d33844833ce2720cb09bc725506380f240f681e906181260244721505b908e2a1282bd05720b5417e6d0905d8126386282dca3915ae2a542c5806913a924f64dd893ca0b31ef4419505780da28e215ac45d0d190ace1598321056941560918151036d414e0e0822491372434406c989113520264068755101141463e18360a09f1e0c405467d9b3e02746d64677843a18bc35044278cee1d5c33e4423884e0c6c211504d86360c84125504b9a3235cc4208d74a09305442a885d8a08f1e1c3395045868e0932821c417080a0c9a820c56b08d940fe811863f12ef243c360887390e625da81ecdad013e369281dd021204640e64be90379336242a81ac341049a40ce190841e8acb1e4c2b248d9853e0c6446c89a311d111be21a846e95132b8c55f8847151140c61a083470369093e10c86a48493092418e824ea05f040407f8605098600ea816c079011140ae11090298c521a82813c3471fe1097603b825ca04b26ac46550238856134c31f804308854086269863f0e1d407e4c4894aa03b10ac3248442a03710ac26986490092110a80cc21d04361d0a469c87311a5405e37d84c6a02b0124215844303b2404e48788c392b6230a808c5b10ec1403e37d8726919b26b4466500d910a22ea7f9cff31199402e37a829104b940262b090078ea624fc802c9b51325400e45d90019356244a7ffc8bd135a21fa7fec6ef0e1d3fee26d85049ff309f43934885935622127fbc9ab11493fd64538ff3935a221a45fc99b117d258e4b2896281bb14342b040d581aa037401d4ff184320c9a7f7c3df0f920d7a7f6c1e103e600ea7f5c73f1fd308843534fe79ade1abc62946ad8d5a35027f2c2190d413f8e2bb81050b2d3f8619582e5039e0dec17a4fdf848608ec193468b8c4a1a2a7eec1dd03d600ea3ccc78d0f31) (q (ReplayFast.packedGroup 6 0x22520c9d0d109ca064c72a45d58b5643620c9d0d109e213940c98dac811701e4043805900b6429403c808b055a021c02c805b21a5064e0c990d109da13942ea81791d0517568688193225613b427285d51ed243be74081451bcd3da67418139057616ac86590fd036606bc1a1841e8bab43442728e8721a244bc2ea84e51ed201e40458e81051a1f7471790ef1bcd175627284ed1d06139489585ab2196181c74384e51ed201e415d808701163a2c016873d0fae0a1c2638ca10baa2d52897d0d1225644bc1f48193036a06cc898c12302b93da613b8f68a25f13b42728e8307da13948658e8a9e4714543b04193a1a2064c272809b1e45264e4c98752a20704041f08180916f00ac1004193a1a213c42728dad21a2139474390d109ca440c70084a9093e09dc0c981611d021f748974193a1a2440c0c943eb92ca22da0c9c2bb09ca13bc7008e8922160a1c156827722620fac0ad8192a263052c740419396922c5c5a8841d03260d0c5755111827a379a881d0d12222440a7b4c2691ed1440e2728e0122063a1a897c71112f226ac452912ea20709dc1f582bb0846440a888d0d109ca3a1c868911109da13947415111a1a209dc24f84a922221c4489589791356229427290cb02c23804897c4ab094e379c09e8133225b0d44717512b89de13947445111a1a213c42728dad0fa213b42728e8309de139415d8e89104a4442861c825096e12e486190fb0e8205d411090a4a1a3434472951298b96449e4a3892ca24b25ec4d6892ca223218c42e8345083a05fc156860709821d12884c4dd2221225e4d68896a20f044c0da50d1a1a2441c884512386461072888c4332222175a883d0eb220d44462a7853d22214486412911f8a0215e4301511d90c621741a2841c9133266c44c511b9342258288cc8a5222f26ac48349419346250288ac5790c09444e2d585dca223131c887c7030e021d82886c1792185442e03c808aa21339ec3ee8e74a19f433c1a888d1115604ca883c09f1ce5441610182ff064d3eee7e18fbb09e63eda7e1c4e909ce3f0a881c28718f1428e2d590cb2146181a868d0d1012236aa880c1510bb143fe26c8502a1fb20bc30350fb904a1d1287cc7791015412626e9048a1ef1f0c1ae50f5898e43ce21c8760a1e30d441c848f7935a23da877c351219e0e4446589ab11e943b630685cca1a3394c04f90d11ce637940a28e7521d7136428350dd8aa203aa868d0dd095612a4253849f21a2058473d8de50e2225e44d588a5026643a61a88e2ca1a3379403c90d10115433e25584a9219d439e1f182b0a1cb0bfc07750e3a14a06d2868d0dd0952127c73d871121a243868128978951312ac2538a88a1bf148c2e750dd84ee39ea86dc5430bb143662a385d8a1af207c3a24947935a251a86ac7a910c9434e0da8127064d434625584a9051a38b4867c35104bd43362d58606a19716ac86150818f5a4202864c6930e85431e0218645045e25de4bb8442a18b054c0db48ab931222aa861c8250c0d1f9e3f387f30ec142ee3d68594a16b048c859c54b01d542b613d82d8a1571ea4433494d93022532852c40708320c9a850c693091e11ba84ec5470b21426e19390430f5a219a84cc7ad0b21425e0bc8604a127013426e855108a541f60b98177064d26064ad8980a0f7013c22b507789821812838c3df20f541be1a4824ca0b7037c82bc33d061940be09181b69e9301e47a1c31f06360622494c92909653c66484892c9dd30f741ad4ee787b2107a51ed0630976141a4f9ca3d13e60ddc4f44a3d86f20e2c51e49e193c201f44f649b9a16626e276ec9ad12f52b7e261902f07b2180a1acc2e702560d6256dc2e706b12b564dd89b8955b41f41f94aa386921ec254ec5a502d604c2548c32308492a260528130921326b44844a85a00225e253dc951135624aa476c9bb11d929de1f082ae94c7086435143f191fe0fc252ec02f003e048c0754a5587aa2952524c421064604a2509c6530ec1280607e850d0ac5275684a82f693a30d2483c41cf839e284c50b81cf14ce0d243bc87b10d9e00cc2628031146218c425d907113a201e43de88e313aa1d0c1f18215055e08fc1688727100629741d9807914c62b2c5008a4894bb130c25d83b70bb2151c18741cf93a2285c1a083ad039e1e045188ad7141242943c083a7075a0d042628079006600bc013801f0f7a0f6441a905914aa1d0c10c86cb0c5241fc820856b091a41dc339824d01d220042078abe94ab085416a82ae94631b543d841cf93a20e9c1d58365142e00c400f820514621aa48388ab914c62b2c52482e50eea073c4ee8ad70db22a5427e8e1894630eac00f83a7006208141d6839d068228c4123840f05aa007c01882051572298c5398acb1492282452a81cf04a6066c78c4a31898a0c8410a82190e864164852907915ad28a62b58604944714dc3b04a01839e417a4eec78d0662425a4ecc4bb145127563de87610f7a130c85f90ab1065274650b89d106761e1418581f103d20c3482884c5098612ec3938809100a151c3de85d9214a037c0a889d514ce29dc51189d893ab12ec4c886d90a0227724e8d051142e131426184bb006600c4017801f13a228c41a487790f621b6436a84530a0227544ee8ab914c629cc5518a951596280421e8a5d14920dbc0e78f4893ab0d243bc87b10d9e) (ReplayFast.packedGroup 6 0x266e02e90a0933301740434997847e0b8a4bbc42b12ed265624390c693271dac4ee498f890e40fa4c4c7af2101259638190d6920b1e4c500481d80ea2a723c8c26720c9096e03b825a84c301dc130468b8f221a2a346c7910d191106215844084c701dc131425f80ee097a3cec077201511162158444888f10ac223443f885610fa221c42b08850d5e17383568abf1e4c2af45618f26158206ec79301b91e363c6879c8f431e343d0479b8f1a1e6a3cfc78d0f3d158e3c985628f1f1e3c40e481b8f1e206a09bc075026d04be03a812e826b01d409a413380ea04ca230c42d08c11ab635586ac826301d409842f585ca0bd217cc2e505f1020e039808288bf10b422f48fd9f7613947e148b9920a22e218cc9a3063102b64d180ac90eb23f443a48fb91fa23ea46ac8fd11a9231647e88c4915f23f4457489d91fa2272447c8fd111d23a64d688e890d726b443548bd935a22f24a1c965128524ee4b2893a92db263c4b6496b936a264a437c9b510dd25464da89b2926b26d44b548ef936a23ba46bc9bb11ad22c64dd88b08a27262428949279312270a436c99b10d9245e4cd8916912726ac4494869935621a2492c9ab12a11eee4d787ba8ea726643a94923932e1d4a490c9950ea5144e49a851289672494259491f924612ca474c9210965239e49384b29127247c259431991d20c62448c8e7063102b644980ac90df2244056401b90de006a435c86b003521d643a801a90e321c400d486d90da006a434c869003545b621584870c7e010c8a6c4d3229928c61a48a30a0f710cc83d50858d8e4212811c487204511ce21a847288d710d4235408d80f20232290c4370a41114e21984529fc31dd47f04471886a11c2236c43508d918c621c863088a310cc22844598866116222bc43308ad11562198454810f01e404351638866458a849c4332125073e41d81ce942f20ec50b516b8e6e17dc8b4c98712af26244ab51678d3a08928b2c32702420bfc0745163809e13742a7867108b13f362d78fcca2c310d42469092a1b7137486d408980f241540918415035e41f402d82a10111262e150832692b7256c4c5515f8caa19943b0515d89ba10cc2a18458a2b7204439b51598b56425a8abc2a90e8545561468734a2a7012c100515188060a9c170514f8dd21cda8a6c443229340e438751479ca218fc72d488391fa220a89ec0931ca944be3c08804a25710cc26e8543009e114a88fc7dd0b99433e24d8594a00b0c643a9900511cd12ae25584a7219d081e120832683ff081c01181fea22301e402d82ab011143e619c834301d13f362d687609f773eec27684ef1f9943467f486dca1874444700503b91a622b2475c319120a23aa813c86321f221927c6c7a90b2d229e4d688a69f0f00d40774c898b2e1b9481386da951f1b9437186290d4d2a2e36e857f0dbd229621984d708a5118e86884f108c6369c23190d109da3964452813908c6064c81d90eb138337ec6f0813f1cad229623190d1114a13b472c497b83da09224a5c437098d2296231819321a20aec895894b114a451c40482871cae397473088f90faa32824a5d12b08c60aec72e88f9225d244e219804f08a9242e7c387d51f1923e61358e28914b13bc72f4463a1a2322423184ed09e236c2231c4631912064c86884f121d636bc0a28d9c90a32a0c5478843151512964a589891219127e2d585d888c7322486884f11b6a430c86884f10326447c64484ab0952129c24f827708c605842528db91b3a0fb43eb871112f225fc4d58989114a23e44a58a8902620e546cd80a305d621442eac4d90ba92146253849f101236bc5c785cf0352148c07644a582c209dc15d84ab0952129c24f81a7034a36e46ce83ed0fae1c444bc897f1356262445288f912962a2409883951b36028c1758151101236bc63d85cf0516148c02580ee88c709dc2788db907da1f5c24f84a90e2225f44cd890b12f626b44e089791356244c283805509e2129424f84b709ae181c3028da9101e1564021847b2046110c42884631b6618cc3ca867f09361b6a861d0d109e213bc0c9911f191236dc283850909b2430c89e4c89a23e064c86884ed191204e481d9148a2970d040db51498a0e13648a0ce8d028a37aa81dc179035e141c25b86050b021422644c19321a2322481d84ed1d31445e3e38834a22b1f74388503b89da09dc25485070a12135c23a8c5b1d2e40ec7344c5b8936142262ccc591896210c62d48cba22e232a644c193223e43ac0bc82bb22820a1c8a388090a0e14248a484b7222a44dc6508c9319121704748514984ee32843eb87dd1d29451e8869145896e141a8a0d0d109de3a9413b8193223e43ac03c8179010e007401490d109de12a424f85070a1212dc30291151d261f74388897f131223e48a0839505d616040d7914381de05728a0c1790a0e12dc302850907d216040da5133904e0ab43a2511fa1a2447c04d9132a27f0f741af513389da381288fc19321a213bc899911f2243448409e814b1bd1448670181451bb1447e09c84d90b5617742ec913f0f064484402882b223d44fe705813d1be144f6412886310ca1de440585b30afe180a89dc75b0e0644e63518748a26b186c2e65133a25644d4899913784d238da89ad12b04ee44ce15d912f82b60a1c5aa512ba1d6064a869c2eb01dd3da645280cb1356))) (q (ReplayFast.packedGroup 6 0x18cc72f915d135e16fc7b74f93885a3e3c72f89af20fa3dbc20a8127027206da7c7c42d0d0640fc48a891b11d2256c97687329edf05840bc8e591bc23c8605291ea9d8f139427384e91e423e4c7b78ec71f1e4bc60bc89aea5df133c71486ef00ee0144132809304de37ec71e8da71ca6384c02d842d09ca4ba472f8683207e245448d891711d2256c39992ed125e13fa976c80f0b32179c72c92eb82f2181a974c9af055241f420a823d05b14b9e04e8e54a5cb4b9472a45bf9ca6395c21685bea5cb396c0498e2925c71bbc71e8da71ca6280427280551cbe40fc341891b12b64a1c39a52e18092232c80e514d8856453280ec4d320394b7e37d8744a56b1e2495a52dd815e0c9a96dc1bb0886232c12e52d9a2de239a96bd1ef02694b5691c85f4a5a7152c24c8452a55f01d43778929115e235495752d1a0260752967c03b01b20812966c26b204123661e488d8a47f13bc91f52cba3b6110a964c98b02fb05f404352afa55e04c2963c5b30b624a72962c6ef04d61c3c961c98111cd4b062d984c6a57f01243248446a57b1bbc44952bb922e247a95cc56f08d94ade4c88590a56b07dc18552b38dde23a294ac54b25294ac6377826b04b94abe00a825ca55b0cc43cd52ab864a0ac28a6c63f22994aa64658442912b21a443e889500e2072406452a789a61102952c5dd0bb21e0c3df8760a54712544d152a1886a1254820527f814a49fa904c04724113fce14e8ff2a53f0184350846aa53b19643358760a537407c2595299879e08443439004911b256c44652978a864a562468452a1eb1fa492990f4a5271e0433a50218dde4082948c4f31125262e043898b20594a3e15582ad064d4a3629f9252a5170234944c17d02fe0c9a4c5c3e11315478630791e0a50f0a3481652858b56175a941c45308aa19548f1528183ce00ea93fc16924fb169409850e5824a439293dc6f504b949e602c805b064d499626f9264a07f13bc81f49238b4e16a429a893b124549de13e81fe927314342b08535127224fa93ac04d24e7137c2a58452a4e300ac101526f824a0474193526d886a405a935c061064d49a62b38520a4cf1ba4387455389c21fec2a985dea4cb19bc7fc52638cde2a72930c2150561497e469887086a70d4c1aa9004a4bb1a4c36f525b8d2e11c292cc0e90f1603aa92bc54701d9495638e82e2a4a71bfc928c6fd0ec1493e07480eb0f160c2a926c729098e1f442cc85cea4971e24188524983fa0804336830ca48f0a34922c67f0e85490e3e885c8a3171bd40dd918aa4833f343b086ff098d489603c86fb0cc6489291fc6f511d148f635b8b3ea47718cc221523991d2254a91bc43309be131a8eac4ef23a948d683f8742a46715a429050b3809a42ca8a9c4df22a548c637d90c8a45f16240db522d83861a44318522b8ad248a60588520a44f00d410051538cde244a079d153061903b6079802101d948964da921aa447049c0db521989c219b432d9218a4431fa43b0521f89be1964335844b1f9a177c38b84c6a43b26bc154911102ee05cc83e8fdf082a0b8290dc4e10e46252e3fd87e91f9a252c3b052199f9a17742ec87e91445485e37d89af055244440bc87430e8a1a8c3e3875f0b693fe637d8ff8a16b013485a520989a2482290ac45508a6131c32c866b0a2e16cc3b052138a5a032a908c7ef0ec1483e270920d8fea1c8a905c645088548262968440a40f013c3378458a40b126422a520390ce2194900c7bd107147fe1ef87c91071284e32f8a1292db19344b68920a3fb215440351fba0fa021c8858059054a0c9a8fcc2e305ba100c0d38415054247de0438059064d47d62a58458a3e702e403851f18fa2173a8e6c4df239947be45584b2a3db08f417151eb8b4a47a649488af0261479e37f91e58dfa478e29c85490ec147862cd85caa3bf15d408851dd88be476c22051d58c8a11e48ea51dba002241a8ecc56f0221475e3228487088547562218683120e400423051d38402474620181c10571473e331872686bf1f0c201835ea39b19bc39351cb89be19ac395878308b147263c18806a38f400443e51ada35a46f28e2c8751221470e4128602a383260443851bf82463e328dec0a5028604c28ddc649014a134c21580750dde06ec2598929123e22ac4629037026207640638446a3730c9c8dbc107021600ea8dac0a5026146ce3e887129fe7020c7f9825ca3631e1c2ab51af89aa1f5438a51ada23245e28d5c1bb04b946a6349846aa34f241c2d08892a34b02e40e851a38f0e19d28d0cff50105467e2be846ca33b15ac235519b8dde46660dd88751251465e23d8440a32b464c12e45bf89aa16fa8c9c8d51251464624a846e936b070c4da518f883606d28c6c96b12e5462e14e825ca313166c4945187838200ea8c2c5a10265460e2a08760a3031f542e7517f88360b828bec04d08b145ee32e86710ec145e62968446a2ef1dec8bac6c70c5219d28b9c9030ea545c641288628b7f3b7447485bf0e2145960259164a2df256c39a50c79fee16848638130a1af3fdc2d08135218f005c44950818b4241960528134a07f1a0c230500b88c23f0e39a8fbb92b6246a54ec4dd009a154422c4a01855240b24eec175064d270e24790929377046c0908326936b195c4d9c68f0c6126be154910a935b017404649ab8d2a08924d1c69308dd) (q (ReplayFast.packedGroup 6 0x404c0ed537b8ca63f329bccd9d014a366a9bbc109007526562158994a6eb1e2c187535ba6b638f29b9ce4b1b6a0264743537184e638829b7ce1f0c923a7a9b6cfcd0fe215142ed536b9d0a132c73553698a8a3f329b3cad512bd4d9602b84f101054d8e24384811f2d4d561c4837119e14d4e9aa9352a6c309d413b8e12a6bf130425b8722a55b1dac956535d8d662f229adc2791c214d6602580e8a6af02bc0744d6b99da2e6c0958bf499b735ac67c837319b51b26364907ea5bb012c96e80eaa6ab4d5462986bb1ad14d5635e86b7189d4d4e61a8d370d7235029a8c57708ca165a9a7c6e909d2224a2fcc1610ab217e29a6c1610c094d2e02e9040a56716842e648d78b36139c47448c780ee4aca2f0c8d7118d176e2ed84b70bc14d2640885f6a68f0d1c1255345881e0b7a22fc05708bd46f684080d106e6173a255c5a12379020625285ce80ff020403f84aaa68723ec4a75341882606da99fc3511252235412f533d824210540db533b888212942e5533980b641f299bc4cb08814cd617e80e8a6671bbc130533180aa117a490c5a52369232646489208e5b1d9c3cc47258e4a12e4396532f84421a82996c03b04360c9a995c7bf0f82131a939c04d091a49ca994c01d00560812993c2ad264b05dc88553238522097a990c43309ba131a98fc76b0f3d3f2e3dc8ada9daf3f2c0498ed6a63b062469fc05d20590fd607e85eb0ac90f161e283f49a730ecc82d4d358f0a416a619c0c5023130c669a8c3718661aac6184d359a721ae43598d349a7334fc3578d3894f7139c27f8a7b0be54c6e3d48590a6331bec39453178f7a20d2876c59b21d94c562d584c69d8f013c7634685885a1a12989c60b09fd4c46341930ca61f20943a3530d8d821936439891a822f395408b843b0c9a1272985c3e510714c2630b84fea60f148492853058fa2175a8fcc6e70fa21ca22ddc4ff0b761c2a8f4c52124a540764498f6f92f21c4246fd0770c060f94419425d837a084412e464d813a193243fc8c911bd193671e887f0c9a394a6c3c17903691936265842b08ea19340498da71c5237ec72b8077203a371409191e909fe24b46c3923f1edd47a630586171cb239840bc918ea03b01dc265842b2412241c90e8e5f0dea224c6c3c5a11bc1193632680931b4e37ec044c1510111193602a80430d52132c21584750126369c7148dfb1b8a361c484844308821dcc294901d0c9a378280ec4cb121211042918edd00ee10ac377901d11d2384c2cc823f0bb2175c3e8871104ca47e26c3c4cb122a24b4230845f0cfe15646c38e5d2606398427f861122b239626c3c55900ee132c21586ef1b0e13fc8f4817702f205cc72c8fdf0c221794730891f0f5240dc91d86dca3d336140d98e59083618447304f6fa43a397a6c3c559099610ac09c8f6f1bc2029427f8d851cb217ac2f291e89b0b16ac302496989821c9a326ce5d1b0e36143198077014a21ac0dd81bf1c2619347fc89691cbe21ec2d4923ea607106c3d487f510cd4c0626085d8a5ff016482152fd8f3624041f951838a6e151492945558aaa460a97dc127023e0c9a97cc4b3203e1722928c72d0e4e1efc92852f7847e4bd613e82e2a5e7198480752ef82f2021a08bc11709323942976c28d22154ba620d81b6a5cf1bfc37e854f0a7a1d82972c1bb10d549de20d82e2a453224c4954975814a16848cd489184de133c37786410e1e1e5c437c8c513051a1681f86e9257516fe4378890889b20943044117893a11d472a8117003a00f4026804f089a38f46e28e291c2606ec72d822f00ee394c02a842d0b7e024c6d38a0112e916fe0dd8e5b00ee394c02a842d04ca09bc72e900f1cbe40fc48a886b014a378208bce5b093a045c2a584590c6616fc23a8e551c7a38a472e80770cde384c0dd8685242f02746fd4685845e01047298055085a152c72a812321a6245481f8684a1a722f443581d70146434a08bd2e7022d47ce3fa85d69f1f19bc93b4ec78cde457208bc1171cb5142e337827d08b2479c39341178b7e127423a850b1bf638f46e28e29022e3972342ce5f01261a146d341179ca6015401f8077085a395408b827d1c2606ec11780931b4e1a144bace5f207e245448e88bd10d6220c8f981d08d0b01e4342487f89d63b1a3cbc1bb03a91a1637d8685246e457490b46858df60aa488892348a1716fc24e847504ca37ec71e8dc51c52397408bce5300aa00fc03b8e5509ca10b46c38d851f1e12842668e5722ba150c319866b0cb219bc7e68e1321b6175c0dd822f02721fd43f48de11cc24a74052850b10d621b443f891512ea22a4038845f08c21b1409a811701f21a04342879706a53e3e729805500ee13940498da72452397c37a8f8f207e13fc971c917125d48a637d82a9222248d4393513d9402016c97445bf893a11d472a85bf0a961164319809d227947ae914910ea27b152c72d84cf227a37ec71e8e531c5210b427280770dde01543878979130240044498933207e117c27f8e5f012617946d392f11cb144f626782651bf638f47298e29024610b4272805500ee1bbc1378e130126369c971805b00524ba40758e5f02a240fc72b8de1122a3e4e2d088e88b7f396c97392e51caa38a403b86ef25de44f46e28e551d8e01442678dfb1c7a369c729805b085a3e4c27f892d12563b74800870f207e) (ReplayFast.packedGroup 6 0x241c22154c38c521b2c7f254c193764cd2a05c04b281552fe334907aa97b203400d54bb822a0322a5cc5af253952de272847f27c152d678c84fea96713649e554b187c20ac2a57c66304012a2609d8a88a95b268447854ab88ee406aa54c8bf119d529e27992d8a94b136c28354a381ae00eaa50c56b22b1527e2b584952351527602e92a2a937166c2e6549980ba4a82a4bc4c721e710dc879527f827649fa448c041112140368068796a92b01749e3448b89161412a49c42d0b3613b4449549189021a12448c22f112147d602691f4a91f19849f3520789be481a94bc4dd252d4b46968844288bf11ec22f548d8ad6163aa45c4d72913125c28254878b364a42a42c47d207d520e240903ea90306a49d3547fa8d2425495652d780ea0d4437a92d6a30f10d403091868ceb19e426f8674a8fb15b4302444f889e19cc2708556a8f720dc83883d907751cf639e84c6a8f33bf40b58f248fbf1edc3ef49c1a242270206ec5eb01b951de3c580e320ad34d606f8d34a8eb151c18649b1927a26c2a39c10d031151c62c480e8a8df0d8c1de546d918621c2a35c20b04690bde3b882f6a8d31dac17a5467867251963c2830aa8c7037c0ab54619bee517e1378e08a20701e4881545d8126369a8e0c6ef0376470438753bb8ed64eeaa2dc3e3106d1ed63da878ea8b30f6c1b1545787b61d124bac04512e951568128ff704be096c25880150269514e1f19316a8a31fe42ee50dd803e00bc86e47b98f721e3aa27c33b0f1207c4187544d867e0c32a25c33f0efe0c2a560c4c5097609f43944aa78f16039c84f4a9f954e2b042e38a9ea8931fdc3945447a24a1c42a22c3db06b534d60ab8d3502b9510e40087289a6b037c26184bb067a054c1868d350f16175a553d4430b861714553544393f617045085441a06e247a50dc5e90bda286aa1fc34510b23b9aa1ec4910a1145a6414817b0c0d1ce639c91690be550ee447895c9feb05ac40e8ff526c950e62d08351281a40ec99154378752108a3cec1bb0f3950d62b58602a8671ffc3b05431815203dc098542f8bba176426387ff0fda14fc879542d85f609040fe542b8ade1a7419353eb8b420d44a06801527d54d2e21a934aa18b0fb486253238dea4c8aa14c6f51f85509e3f28760a84b0584885542380ba266423681610ab217d2a10c33d06113cb60508f2ca8070174499940312b612c439953b58ad64ed246bc4cd11ad435e02b903e91ef01d41a886f521ad0e360528897114e23dc064812f03220e32a0fd1270b9950761548d3ea45348a427f541b89e620442cd916a916f007445b5419805619dc237541789de4f827e1c4ef1f864f82a0ac735131b23544c654138c521a7a8e3d1c700e143163ec8390895f103c86244ad895a005c257940d06a25046456940f91a60982a06c351028a04d2a05c30103f9268e02e89a2a813053c20983bea76f1bd49db54078cda196c3b054058f2a264436186bf044e18cc0ff516b810e40b40b0828d22d5500e499892b12b624942fb85f302c215640468473051a19fc39c4969896e25a2a00c4e909964ffe904868d9e324c22312c20d0c4a1a329fec3ab10114fee02e93f98d3211ba9fbc6ef22d9244e26b8912a7eb1ba4379896ca7e71bec2709315222e131a9f8c20103fe070c181c3030ec14fbe03a86ef04e20d4425988e71156234c09a801526654fb62d0813f0261447e0a5860f0b36135488f53eb9fee4094099825b25db058497653e98086121499b53e78932150c9cb53e58c4a18fc376918da31a1a2a9a6c55926994f8e15282a125f641f40da53e180aa11829efc7d10e154f7632c866b27b73f342eb53d9888212942e453d7810e06d402c805b21494f5697d81b4a7a71d5c2ab53d18cc61c929e7c75f0eae4f3c26b8556a79f1d7c3ab862908aa155a9e6c4b70a054f2e2488502a79305e44cc53c7886a123482053c588120b6a9e1c7f70e494f0620491eca77f16ac8f948d991b209829dec48f122547ce27091f298670cbc61940dd81fa03729ddc3310f19496e030925aa7731ea42ca526b80be49aa9dbc8110e654ed62d58602998f124466353b39fc616329d8c035004603ba7c3c04b1f0e08129d7c235275b26943cf4cc78ad616325c3c6b70f3d14d6286853495ff0f5c0c2831f08412bb65c38aed018603046634aed95fe2bb2583c435098d2bfe57f80c7160d4eae02e846ca75317c407e8938a74f0d0c2105271803a49c2524c34314914e9684a82f8a747409412d53a189ba11629cfc04b01de4e7601a8202a73713c422f4b8795da2dac0628b86a733029440e539789ba114276dc8010ffe19ca766c15501d93aee3b4878c9d730f9441b4eb79d9a3adc75c863f1d753b3676686450c923b6a766cecd0c823b2a9cad17b1693013c22c438187020e141ba8cbc86fb0df46318b4506ce2d22631c37d06d60dc4631539384fa4c629c8c4d309963a1a634cddd04e237ba1becb4718c20df4634538f9c7a31ee1388e2698e7324c27e8c8098cf4e3c63d8c6706ce31ca9c7d38f18d20dcc631538f86da0dfc63052c580ee4b129c6c10103114dd607193748e2b05840d940ff820603fc01d470d8e1a128c38a536389124d8a9c5c15327131fe42ed53878456313a9c2c6490c8239aa9c1c8ab12614e06269863f0906110a9bfce65013236a29bec4432027)))) (q (q (ReplayFast.packedGroup 6 0x44446ef92fb23ee01d42d2831f2bce13fc3088e4f214a41540da81b71b86058409c80a5026222a44559037122e21b425993e9088652dc10785290a624f92af3c92d1256242480093e920464cc42918e490ab21ebc2c850af8086132c0bc91590b5615642b5856d0c0e390499889151212406c81184431c22392431992ef29f20074015805b07c64bec1938207215e06d2af2d313125a231c71355e38d061b02af0c15101d5577e09195dd829e0c0407655db8fba05142e655d98ad605e430484730e7e0232aebc5230ab24c6a989c4e72625575642b905890c31f4443055d385f60a1a1a9c55d06a55746a3b830d0f0a176aae7c7f910cd57360a795cb881606daae4c3d5083d571ea3280eca8630f54158496789a6110c81c871291734824486901f101a241c7fb852d09a6050c05285a12a42420406585cb0b9e50c41e587d502e2188445c8966ab8b051c06555c3806a4d62ae0c6e909de224aadfc6e909de23a2804c52b0a4a402244dd2091136484a80ec2770fba4072aa3d59d2a8d56f624a9422ab770f6441b55b58a7656d2766c5471d99558e37782712ac54fae0a293ea8f97159c3b043618f960d82adcc69d08e556de09e835129f956d60589268ab671ea436e5245a48a4f82ad8c1c30c6156be377826b0e214a4603b9290ab5b159c8e1559580ea5652ad5c05d0ad611caad4c6e90e21569e41587ceab4b080c01a80f0ab4718cc21f55a181e2567e01a8204ab3b027c04e8df8aa0b01d4a82559b92124fa2accc4b70c05565e43d899ca5c313bc4bb52cda5c255e23a4c67f101e1d228b7c07522dd48e6966902ca2df169491c954c92ef1a0c31f86e909a6110c8a48977121e0af48b752cd851a4b3471755958b424d3aaaad55509fd4aae19192aaab27243c4c0870cab2301d4790558f8b4a4b5aac6c37f27ed562e3249574ab13012432482752291561e2c385d6ab0b07a419d83af06113f1e27484e51f8d560e4128864ab03012490553ed914e4fb2abfc6ef2a0555f63418d3caaf705542ec55798dde09bc8d552cd8c7e1bbc13592cd000e4522abbd095277555d63749148aae716840a293eeaae31684aa4556f833a3442966d2cd21c24ac2309c4e70c2613faaa0c6f52a8155b601a81fc9d9b0c04766556ba70604d2ab4c2ad1359559e1f183d510c1484e09f8043022a0294909556584ee4452ab1c7d70e2155862438f809ffb09ac7fe51b5827646d2aafc6ef0f2e21bc389501d8dd2407247dc8fb13054b162d292c4aabb01dc37781bb112622ec0ec555b86020ee2aacc47b1ce5551613a86ef2a89447ea498945223d555e17580d2aaab4d3c49542078472081aaa8d0c712555516aa89544aaa71a548295551a1c246aa7b4c11524fe04ec0528f68aa9f2604389554d82d216942fa554b80ea16948f7927e802722fc00981d4aa9304f49f752d58b36183c96a55479c02026c721550380ea540aaa2c64904ea1c3aa58c999296234faaa1c28d1a7d55061488734aa7f121474284791ce554f62438e84aa774da42ec87ff1f994da62ee93690bb554e6152910b07ae0b7a940c1fb250154ce99487852a6554de0ff90b905c5489e0109226aa6b08f417f81feaa674ca445b823d061905f602c817caa630c040a7952f881e0efaa96c4b709821ca28fdd1fb03fe4ca411b823d2a4647da8fdc2ff23f654ae192952980b6262aa93c2a52215549602e899902e6262aa8bc27d2a2d548e15281770119548690491190955547e207841b1cc1545ea8b951d85420a94a8dd1f72a33105412182e2aa2f40b488582dd00b205dc7ef551584fe544e40087249e8318042c84f3d9e82184479e55118c8a543e0dd92d0aa1b09fca21527b837649ea920c4e12481542e27087230982175aa84c4e909fd541e2779330aa0b139ca81c5a511254a462cd86f52521540602a94d4a9ff08f4a784f118b42166c78854fd8b4a05a409951c580aa4712a7dc5690ec153e60bc910aa9ef1a0c7e154f5804a00e40fe54f390020eeaa78c2fb03fd53be3c4830aa9db0d8c1dc54eb8eaa1d6c33c51f7a0fa47da085c2a90df6455c500874505ba0b7c885810b07ca0d047f854e9821a0c9aa73c7f7262d5396a5481d0a9c70b7416f83410495444e270880102a6444a8adc4f322b553860a985dca9bf1a0c4088d70a9bb1e0433c547f8202262aa3dc30103fd4b4602492d091ef051447b528389324a0a8d6c0472359431e03a90c6a87342fca3d53b784d250e2631c4f3276d0e061c08c62a69f133c9a7523f80ee48faa06c4e92611475602491d486bf103c1af445f89e2117a9fbc33128fd477e2d0940c953f04e454f44ad803212b25c3c767170d475e13593f6a39f01048eb517980be477a174c27d239d02b617480ac8a2710bc2894993808e45e2172c2e51325122e26b848aa9030f5ca405469866251a23dcc3cd0f7118963578624a5a7013496952bf89a64afa98fc331263d3f2e1e68fcaa4d316c49345295809a4a52840c14321014526269914908852a9e1d28aa6a8cf0e9ca335375867a4dd269cc7851a7126d638089b494631dec51854db930a1cdaa6cc6f504c1510e270944281e703cc0ff54d788ea1422a6ac479207d534e78c8442a9a311ec22154cf92f21c4aa66c59b0be9532e3069348a993049499a54c78f1219ca820c435208129b65368740a98b) (q (ReplayFast.packedGroup 6 0xfeab42d5b50ec14d2627b85a502d64d22b41c8110be55a0616e82e307aa410c9d3567f87b21d12b3dc2a32cf559f620882e2932f10444cb567b854e0c9ab3cc05907ae59baa3fd47f010d568622184410c66148cad0561b8a46586aad0c04b04f60c040aa95a0acef3f7c16e5675845e1e5a882c04b00560164882567388120b82b38c4d9114559bea9e82029193232411a566d80b23f7ab35c04b205a00ac02d820305fe4a22b34d0432405599e02d9552accb0d449998015025d598e20882da872b1f5c1f78394acc30ed41444fbd890a11ec7de565f8dd24532577cb3100d22bba465c8cb24f559763eb95a8a9ff09eca7f4d87a9f20a94977805b1b0d4ebe19b93aea7c7103cb2c84af024e4f8a6c3d2fb23ee10546c3565b8c92259ab2cc40f2159595e30884fe91bb103c81743f191ba0fc2b2ac4f51125594e3ea95a8aca308fcb14564f921a2034069564d8f12415ab25c4b3203e173ab24c17b0c09591e1469364a34f469c90456438fa2590ab22c1512c21590e26c85dcac831ba4385563f8c9218fc70f55c38602570ab1ec035004603c2ae3c12302a2151cae39610ab87570ca0555938c92564c80d563ba62e1d1292ec49524b958e608984aea8f709eca3d5629881e58a2b1bc86710c61eb4413942ba4d611b4a15846eac6758cc0db5635a4d64102b19c101036558c63e88866ac5f05d428381b5096e0414302553184f654c2b16c351230958ae3d49202ac5309ec17156278cce1e140ff5625854e209c3a35623896a141a511c545144558863ea9134ac3f1ea43724401880258764148864ac3713649425619a6ea0efaa4dc60f2935585e1a89454a71305549c449238b42248ab0ac03522c9584e0578184ac23151c2ed560f87a60e7487b560d82a2176ab05c12302a2176c0d8946701d958263d7834cabc3048c2a395e0a1cb012c872560789da540ab02c439038600ea2d1c6f30b46224ab01c6b9178558062d49006abf713a4afd55ff8f52560aae9c6111a59562633f94b6aab3054c2ed53f58de24fd2a9ec339064d529e2ab8592a58b19149684fd989ce3f62943c7af0b2946b62d091aca47301d42d294a692ef017423788eb9a7e0884a5842fd80d6032a118c2fd01d9083e118820f27223a1c4758e891bce54f4aac805d29323a0c94395d291d7083c118953d293a556245cc4f32a0520562d590fc86a70d449914231841e551c9c88e871c86205445c828d0462551c1078815003a4bbc74142319bce0d4c1188e8886a7007491c8e85293a0d4c73948b9803a40b240cc179011920561078e431d0e4e44aa392c51d1222e44bb828d0462379a3a9d2911c5d08c627986e9008636346c7842b00ea1694a8195d3123e23a496c887d120e39cc48b89850d061a24343844108860154a83914f22b63a1429186470ab2156c2ae8819102a3a2c3a9931b11d6044c118807092ef442c1078e431d0e551c02192c51d124e4445c84f31a7e39cc4bb8e850dd2562470c842b02ee05cc1038de700ea1694a8195bf120e245422193e10c6619fcaff805b20a557fe83e95458f5e1b7245cc6e90086062c215807b1d0605e49e494f91ce60a3427795451d02379c03a88b90b42372c449812312f206bcab295feaba713cc02e86e9085601d42d2950325b2241c33f902323223a12aa2c4ef22b216ac2ac86072a0e203c48d895b229d4b16b00949d041e39ccaa393911d0e390c1a9802b2a8a3a0c276842b1bce574c70c8649258a38baae9c20f2a8e379c73993911d0e390c1a9802b2a8a3a0c2769327222247dcb00804304823a1c9c8842b1c5e1bbca818907088618cc10195d304015516aa39327041e44448fb92fb1c863a1c9c8817929f206d4818828d0816579c717828703fa551470c4353a64e44448fb8329008636346c7842b25de021c8168e831c5e058414684ed00ee1bbc1358de70b4a540c46391951252241c48a8015037e06f44578443266204dc323855b06a558061078e431d0e3a148eb8e2eabff053c72a55fd8e7e1b72afdc6e90e69218643085ccabf3253438655f7920e406aafad07d010d57ce90484a52bd957c60b08998abdf161c0db45bb925e16eaaf6c5a10a5a050c2e555eb85fe03b2af4c6f52451579e8889327067247daaf2c2770fba1c32aecc2910dea06ec8ca550f8c8a099ca87420f890a083aa50c8e913094ce614694f8841f027c7259547041e391499c84e909ca139c7268e411c8e4f9602e95d8a673132c21593390b36579299cc4cb0856391c0bc93391c9a1ba49f2940d1c9e4bbc0be805b214a06d409192fb1b8645a49048e270b3240dc03b891ea7cb10ac49595951bbd4ce67238179099605f49e49327222247dc72092fb2bce06d427f90a5215f185c727420fa15e083a95ec077257942be27284e71c825284723420f9c96132c21590af1c8e083c72686e92672390402e8d3f051a377c03a85a52a064b64483867f2046464472453399c96083c72686e9215e391c265842b26724f944835339a15e391c26586e92bd213fc3088e4f08564fa481185231c921ba46ef80750b4a247c473891712b64cc42ac85e92636453c093828d22164ce481655e9899610ac49593e5aa06377a107ce4b215e391c265842b041e3904a4e8e492046241c6ef957f1c4d083e3978e4b215e391c0218d831b02132c2158055264e) (ReplayFast.packedGroup 6 0x24061b286a9057620ec3d484111a82342c3d0c33512021e82b36cdbd2dde5c342a18dfb02be380c178814d2e3952e62a187f523e6542c2d694b8aabb1ea436d54838fea1c928f0c6612d3102fe05f8e00872b0154a4140bf8082015446884ef08b6372c08a88fb1d0a0e5474097112e1a3a1cb6e970d1d0e13540a480bf1d16594c4bf901f2c4210062d08de6817f5c3474384d5093210443d480bf0a4614e420086552e2d10063d486e50476090c8f08e8308024a24b368086a3c3052421691e10ea6251205fc7a908225c3474384d50dd21264277842d2e4618cc32a80bf1d065c64433858d0a3a1f9a05fce2f0b3613540a484ef085a01dc948955d2336251405f91e0ae47115c372801d0476090c04392892e433a0cb8fd54b1bcd5c466e58e5505e2057c74081491d0a1cbc1848b70872b12646e5872f09ba150c9f396ef08a618cc33286551d0e0084b8f8e8b072a3954b888e83102218546f396d582d249fc2d296d4872b051c17882790fae0e52b8fcfcd0f52175c2cb858d0fca04143b0812924d20c6c1a1920286130c443c48308ae3b19841848b70ae3700849344309a8960c44184833b0dba1d5c18e86a6ae3349a4b8bc7e710cd5c46942926928655c3626f86612dde14e4b5256ef89be1264b47c66108a14aa67e68520a38f256c6315135813a37f2468cdfd013a399244ac0a506a221b446794d88b7f4094a6c451184da5c5a250ce65238e128474385111c5e09fcb678e811c0211ec02484ef085a01dc37a8de70b4204fc4498907128a110c31996990e4a44d474545119caa3a04b6784ef085a38bcb6b80770dea379c2d0835112522354a6c44a1912a39948e38079052e3a1cb5b968e852f380414b84a108f65b5c7178e551bce430c1a894d9119e234448b88ab2a0e04cca7e855902c236147414297816e39546c78d8d00aa11ec02484ef085a38bcb6b80770dea06ecb77844325524b44487890705360a5c11688d3200221a444994d92a0e04b428880fb0b7d5bbe37a8077016e363c6c6847b009213bc216864b0c76379c1a894d9119e234c81b88e712461102b5bc80102aa09fc27095132a1a54b4329865f097e177c29f9240912b399444a8e0108f6372c74094bd9136379a89ac7d12269225673291c71d0e52f4700880104fe015423d8049085a01e471780770376372c08a88fb1d0a544ca86952d0c66194c32f84bf24825adc25096ef1bce029409d8894addf06ec03b8055009210b46f380a510da22a446791b525da49eab5bc05508f610b42218907200221a4a8380a30ab25adaa5ece011caa0154024842d1c5e01dc0dd8dcb022a52f40528de6a97b52f4b7751c7a38e5c34b888e18ae2b316c70f570da38e5c5423d91db2e195c5e1a894d8ae2b471c23d96dd2b15524602a84ef2921594e26a9652ae27316c70351dba046476ca80571180aa316c70f94d523b6408ab87c7d52c815c36ac5826f2e17316c71a5709802a098ab76c41110cd4c363418481045e19049869416a38f4e1473248fb8902015411791c7207d0e561ca88fb0e194e1670a90eb2dda01543748e6709aa5c2462d8e6b270a40fc542870eae13120462d8e6a92eb135403b8974ae0f0cdc11a570584e25972a4dd291128a526ab81c05b25fd5c064788adaadff21cc36156f7adee49fab7ed03b20c945564ad9154a9e7103c13f94f2adf7133c73256f9a842335ab7bd54d12bb22bc4ae56f5a18e2512a0ac6f5282a49eaaf1c47d2bc55bceb768e14ade31d7440256ef808a051c17880c8addb09bc71554d983765362a08c5a502820d440dd86f504da504483256eb85e20762b74c26f0f2d16f62de843eadcf01e4152932cadcb09c4b3256e386a22dfab70c6ef1c715b7e9668e38ab170124ac556dd84de38bab6dcdd51be2548474954dd887212d425f872929ba1c9ab6cce2d04da394ab6bce2f04da3952b6ac8a712a617da954c049255249eab69ce050b36380ab68c6190c163812b67c4cb09a23a0296dc0492a1a5454373863325b5187627484e71d35184e27f96cf0c26187474e56cf9c1a595c70254979cb604f47035013ab02191480947198fd21fec38c9496a02b0bc480a568f84fe5a3ab66c6ff10655a3e0aa968ead9753bca328724acfb09fcb3e56c992b61cca465c8cb2b0150ce3f694329e4b3c9472a56c785120b72b62cb51162e17ac5a756c3829e0c041db56c18a7e02c407556bf9a8234f43598c34a203138488056bd829e2004b0856bb825e04cc00a84b104c1461603e9184875f0ebc07756b9829e40bab5bc5370a415ad62d58a28ad6708f411b8326a713151c9c456b189225232b57c5a10b9d5ab6904890d101a14b4a9080a502c2441c06556ab86a231baa9bc27d2a6d019e996821f064d002e0e8800b00ce0322b54c7f52a1554de11f86632a6e4f42b53c49529193c96730861d0c223c92983d25101624c1ab43c4e104fe055440095152a1a5a3ca9686ff2d0e501a254c4a7095204d609a801504c15a9613f87250ffa4942b51c5ab22015a8624d8ffaad3f053c20781b6ad3b1f64876569b8fea218ab4cc27f27855a5eb3d8742ad2b13042ef4ed989d23b62b49c3d305c15a4629d8520ad1f2004a8a950d2a5a1bf42a9867891bb053c46e530792d24c1ab46c66328f55a2e3f18760ad132004270872aad0f14fc2ef49019202))) (q (ReplayFast.packedGroup 6 0x10c05d84ef085a3954742823f1bce430caa485a51d062bac146910b2cd618ccaba4aeb86a211ec8ed8e8509a61bd402184ef04be51544678979120e245cb2e844327c23a2c31989278cfe56ca464c6332d312256483923a90a7133446b892d2625192e325863b12451a2620b88668d0f09c4b2f4613837601dc44a42d98a86175a0b3c4a11ea1058eb278440817702ec16c8e011b96045402a803f02c63a142408395122a247444b8909110601c411381671d0205249048e650c263a1c3438e2e8c27481c3098f8e8d0f01dc240805509de1354200868482cf0b640b18e850902372c7008115007e01541ca891d110601c411380bb1d0a1204341845b0e5e059ca0986871d0e19bc24e8d3c8d0f3a141c684810d061ba47e1828d05b90e363198395122a3b74132827d1d0e476c732870d09ba458c2a1865d19a9059e742848108b61cbc8ae849d1cca476c743827d18c607fc4c89515160230c20b1c2d91b96380405d845b0e5e1aa496d90d11d0e0c24732939102c618cc0b3847b007e110c48390012a0e156427793e10d0e1a2408a80551222220c038890d101a3fdc6c78d8d038e0aec1c68e831b0a05846f380a5236a032406585a90b4e1ddc464438d89de1ba4216971e82c70b646e58e0102c6059e09d8de682c71cbc22d80bb25b6434416c83091cca4e4423d8e87047e372c01f80551c0204546c78d8d09de10b4575826504f6395471788530b56379c0ab954906a216a42d38163122a4f84a83867f0ab256cc3018d851d160f947f787d720b22e0a0b1c351014a01dc44b88a7071a21acae2812f0eee0bbc0de81bf02ce058c802485385b202ec575827b1caa0994397845b25b643441848e6527223a1c11f8e011d06544c745861510220fbc3eb965d10a6249c4bf55138e5e1ea4a8982e12e0640b2a89c2a505a6480a575c72f08b602ec96d90d105b20c2473293911d0e08fc6e58e01022a07fca898e2f2a663954138815715d6555e19e95d0aa6708fc45b94ff2591544e397845b21a23a1c3748dcb09de10b4b9054bda1720b6a464c32d11914b6e16c8dcb1c023a0496d8e6508f652f296dc2d91d0202eca9b8e871c0212647178669047e544c96d8e8aaa27013c22b852309aa1bd403b84ef085a1f5430d840125f14576027915ca8c3159c46f50d1847e09f433193d109c2544c0ff87270f0a42e418686fd05b60cfc86852db8932587a38cc04f09ba1152309c5232aad0b6605d871905b202740218477099613bc6de8e070d0654048ed8915122e3824484892f04fa4fa422192091bee148c3198e030dea318c2708fc30c265454942828d2a6640b216cc09d0e32010c05d823f08ee132c2778dbd25b654dc70486e928c218cc32b86672aea110c7e68265121e241c81b898112b64004497870b2a0e13fc2ac966d1c1a184c41f87d702fa18148a78dfb02fe0a3481682d900b61024193566d84ca265cb32cdfb2b9f09c46fb5461847e37dc03b8477099613bc21689011c1a518445b81ff2b9e37ec138965d12f225f44c09001269e40dc49995070b324fa430985590a464b2430186050f5e0cf47a055cf916e1ba423b84cb09de10b4a7f92c91c0a184c49588b91bb15186706807709de10b4132827b1bf659744bc89811fee4094800934f1266541c2cc86130ab218140b08dd902825992480c6e909de1ea448086dd1bf619fc13894b7122a246c76e895b0e221ccc982c7d1101e217296dcdbd0e3211dc2168e032412241c96d86d71c114b6ea9b80ba96031a9434f8677063a1d5c0794719813a02ec6fe8dbd0e32381c3418395122a246c76e88a712b6142c70486e9099e57ec1468b011c0646962a1901589ba458c02793a10c6619743858cd59f9a4c12580d10b02c212ac6ec450b809e137c28547199bfa54dc70484cf0cd208fc23f842d09320c24701961f1c1a503449586d7ab2a3762360c27b132d0c2633493e6817f19a424c86e481771b0405f843b0942027405f80bb28c202ec13284cb00aa36f423b8049085a46941848df700ee09b46fd95130c66110c4838869014a3762184c0bb099601548ea8e071b7a11dc70194011c1a1ea4b3687f72dd902ee265805523aa381c6de8477009213bc216845b0e5e562c70491a52e3a380c6fb8077202a1b5c6fd830905e2319466880bb27d233544878587118659f458040bb89c201e429180bb250a16ac38c40bb9c1a36f470286130c2224b4b7c886b01762c0236bc27f2a264b6c640828d0dae0b7280acc632b9e18cc80a8dfaae3b562c70484cb0092500429692091c1a243c48688c3101a573c6fd82f1029a034cb3ec06903a1573eb4c967d0c66089c96851a5837637da631c7f509c2542c8c1872292031044ae740bf817e1b0670c809d1be902fe46880bf08fe027448091a51c0e1a0c117930d072a382448d891709be256c439892f0d8218ccb8e8e0d2e2e380c2a18df704da318c6fd8e0510024a12b8ed6992cdb37ec1368df6a34b0274480845b0e5e59b4a304901813a11fc0208055085a36f44808e07045e23ec1ca8915123a22f46fb80770376469443a5717899a5032480c43309de116c3978079093259b470484cf12023834b6e8e0309ba150c9f384530c66199432a802124ce2604499861324d24a149958760920336f44808dfb06125c461788cd0adbb133ca0691252ca5) (q (ReplayFast.packedGroup 6 0x98e04e82631b951676027929684c702b4739826300ba16749e38e8104c63a0c374848d2be20174237867f2756156430784f3299a25648aa8d3e8b3b04542ce82630e5e3a1402e92970a8612340279397275611bc70c94c30ade40a4117831d02522be22ddc62d0d41167613180ad1ce601749e380ad1ce6098c24793ab1332043469f82a503090a5e334871884c702740568e7304c61ba46e58e651d0a408c4878907121a20342ce82971d0116767fb895b0b76167474145bb80ba15ac2d58a2908e6180c0b0867f101e379c54487328b3b49fc6f34263815a39cc1318dca852f484c6f342639cca10ac11a86e929323a0c279971e846b134cb7d40bb8bc208d2056c29704c602b405d8e011c0e16ec70484cf261a16746fa89970c96524403a8dd88b77381c1ca891b10e6380426f850b23ea37d4319822f2bc516760568dfb052e381c1ca89151dba380405d82630dd2133cb32870f0e2218cc3ee8a9d1c050a5e0568e0108fe098c05d84ef085a37dc03b85411c12133c14b8c9d15c637d4701864b008209bcb6e88c7269e383448a88bb296e19fc7c7454189be4b4a14bcdfb085a133cb3282971c061f74ad486d712f10a5eb328dfb1bee1bd454e86330cd237643878df506a216fc4bc4263815a02ec22d8d8504c6127423f845b0e5e381c6fe868323b6132c4ca8e091bea012c13e85411a79098e6c280ad04c6167414b847f1c1237f470180430c9616ec6fb464b9c0616846ec45bb8dea01dc26584ef085a48fc449892d120e503422188c91c190a5e14b80ad1bf637dc6c280ad1bfa132c2ce8e0304c6382413280bb085a09b46fa804b0cc608fc1009003007248fc32596d2852f02b46fb8263015a02ec05b8d851c12116c2ce8e030b7637d46fe8d7d1afe37ec23f84ef085a0a5a801cdfd099611fc48a892d296e503433f95b31c1916ee397804b04fa198c11f82010386070435395b31c1a185c649459d84c602b405d80790b3a5adc704459d84c6361405680bb00f211fc05b84ef085a116c3978dfb1afe35f47048dfd1bee16746fa8297852e3762131cd85015a02ec13185bb2005248eaca89068b7711fc49184cf0dd213bc2168dfd1bee380c021807704de37d411f947b0c66110c4878907206e26042dd95c0a007599426786e908fe37ec6fe8e030fba010cac596dd2b52259c6fa8e0d12f218cc11f900112035624ad942639b0a11fc05680bb1202248c0aa8df704de098c6fa49238dd237f4021958b229237d4319823f28f524060569665015a36146fe8dfb017602dc6fb8dd900ee11fcac58df5047e1ba402191490c72191c3198d7d1afe133c21689011c1a59744bc897d2b8240dc49193e89b0b02b47004cd5a24a5972545c65f26f51676270804b047e09f4174866327a212fc26086fd0402489cb139241038214fc29086a71515098e2a382628a83093ca098677040102b604e80ac880301342a5849908ad0e3613691aa84c7012c13d823f060236120b3d6c9123502b671780ad04c602ec1c6816709be013403b8055085a386402081bb0802150474291f5045e0e5447d8633122a044c2a590d28a83137c026866108b21504b5244018176098c056838d1c32059c26f96d723ea010431986611d0a0e548019674871b399414dc66f09be47d2056c26301760e3466a81671d0e38649868e8515c63a0426a930d1d0a09bc0dd8041009a01dc02a842d015a11d4036854b08ae18cc32a96e92abe22ec3ea929110d23a2c74180a308221ea4b8c40ad80aa010413784d5080224540dd83650dea01dc05b84ef085a541c81c9025112621a493d94d90b3a167c2d080fb015a0a6cb80503980aa010413784d50802245427784610cfe4c3474289791176594c7458f8f809a152c24c87a908ae1b8c31982272dd110062168401247d335603b8cd49b0b03c401a940a99ab399474389971d02135464e8e850802524264ec23f0cd251ea4cbc1550aa22a7426e865d2a750e36131838d02ce3a1c70c930d1d0a3954277842d132e02ec571c49921250e3613180bb071a2b8a580c23f0cd2587a571ce5509de10b474389979d021354580438d9caa116c3978e651d0e2a74138866928263a141c686831939098e04e826289431f642e642639c5e0274131843b0176265c2508e18932f1bd403b8ae3132e5b3c5758e8109de10b47428395122a10044744aeb847e5a324cbd3911d023a1c13d804308f6476c742823f132e51ec7458633088640e4b874ae384f610ec571880127a25a1a571c04308f64e44ad08907200254040aa830104f6012c742823f281600d4571464b82fa2baa14bc26d09961bd403b80430c95098e04e8e55052e1bd403b84ef085a5b3c740814b1bce0d442d088e709664b5c46988ab002a04cc9768262960355c46f34297813a0a5a325c35129b2233c469903711ce4fa4325844295d7012ca9a8201116e489c0e096e725150a5e57580bb052e3862575ce55160202ec03c8aeb2722379c861835119aa4e44264847b087653f445489172a02541c9b58559047e4f4433196270a8e4c1a575caeb1caa02ec8618e550dea01dc277842d00f23a1c6f383511862335674185ab09c2151cada92850ff643d2575ce5504e22baa580c09d160130c62d291ef29f92c065808e8704fa386421d84a0960309943838289013a2bae8ed84d308f6) (ReplayFast.packedGroup 6 0x3982b9ac8e72452224c4c089070e16170421f5217a42e3952b99c47d09063e12b98c1e91589084e109803aae5f1f1441852158dde503a2ddd3c7091a485403085bb23395a2e21584d125210ade10a82b6a02f01e480b4d5182863542980c7f50bb53fce41483e10c0d076e25c930083a7074c92987ef0cbe1c920e9c7270e52197c329968a800f076c00381d29e9f0d44adb81bb20764cca7a6c6f51fe53d2e14e90d69e0739743208f4d1e063d3c7a584d50b4201d4a484d139ebe0d447854cd999b20d9c68956758ebe1d6c2da50e1808259d2389c6ef03761c4c8708260acb70124b2d572d8eaa1d6c33d54798db2219a627d479189e1aac62854798d721acc6b34f1d8d725cb277fc3210636092c1704eb39d663c7477f909100fa515447a83929d5f51e475746cf8d9e298ab49c35b07b65a4a0e2c21d0c5e0712b96c1cd1c3d5a9e190831b048959ae37a966a930704d44c14ffdadd221bc7fe56498ad6048cada849525425a9c8ce85950a9a1a443d7876124d616ccb24572b8df648da006c04d00195ca6020822f03b55c9e4c88596ae4b0f5c20f495d89562574a665307a21e4c1ab46c26f23155746348934ea8eb151494252c180ae25d2956c4b708664b04941520189725a32662c06b24110ab6156808c997b1e1c2ab875f208d2b1619d946495630cfca3a4aab86760c9a512c3e324010fee42a90be87ef0fec18983f6870b28941b78387070a2e0a512ca2516d20e2c6624a2586ee0dd45b94a1d870e0ddc65e49d58ed627549564a1b94362b1455585f11439286e50d8ab10bd62892ae2c36907060dec662504bab8a412cae88d1cae473974709826f1c515bfeb7f891aaa271374a895721845208cc70f55c5901e57120c8c3330321537621994dcaccf08e4b335607885a581aaf6c4d12bd95c7e2679266ab53133cad455f389a257cab05c5472c15554e11c9552a62713349894f69807e3da29e0c27b278148fe216923ea35b13448d6479d84ce1e72b64c65b2d912dd63bb8b74902b05ec40a519180ba4642b8ec27d27a1264e2688992a85f0554a1751c180ee47028b5c4f322d5487e219921ea33701dc8cd51bb808e46ea8cac07723291ce62798738a80713cca0154058d525012342c4ef0d094b3e02592cea54b130495252bb8dea4aec1ca51c7872a1a0c8e3891aae331f142635305a60a17cab87c497225523ee02088faae0717ac72c5701896e1812b7dc4930a115be6888932723ed5bb620c9222add71ba42798734ab8310b4ae043e7905e100c1f356d78836218ab69c8a70955192e329864a894b110c25285ccad93070cb5bc699269d5a3e3d484990dc55a363819282acef280402c82a92a7259da97fca0122224bfaac5c4852b155a1e31993e6acfb027c72a566da142007400652c38dd24b0c933550f84561344a87566b8d060a447e14fff80e23ffcb3a48a5809a22922dec63f0dd2134c2158edd121223a42de9640accb1f543ee8e609aa3011cb564d0d9a9e34344208d50ac230efc3e18362a1af435c7dd95f0a69b12dc9b2934d273557c634186e909de1cd2aecc3d507c206d2ae2d04b2b8a5746422884b1aed571641e88431a25568616a83412b91563663c8ca11082328aab8c8c303a94dbeab8936eab13190470a55718c7e1914710496d9e8640c2452c4970a96229239dc73b044216ea313c62712d9559682a81512476519cb0852438a46490aaadc2a922fd5536314846ea42b10cc00e8027242954ce9739320aa271544b5155018dd21354ab254fda78e007494b54d98fee4c62a3dc21d0c5e1a8aa06c2672bb10f16425958c832306441e24b75865e031417c438197a62f3c4218bb886fb0df41c08b7516d20da45b54b7586f60dbc5ba537ba6f62dba9f6c04b06020812081c1010206021a9cbce571b8a050c6f04c1ba72e30441608c1aa72f0b0c1648c5ca6f70dbc1c28b7aa69f1bf431853158af6161423653078866137498a52eda05a0f8404352db89c21fd498c528b9a5a2fd42f68d44a4f7147408480b4826b22bc46a8134a4bf0f4c3e7525780ba11ba91dc1510246495a8c2cff7230a5152909c27d047e198c0ff51b5892a46d28f7c8012ab146d634986e2a36708aca8751558df6138498a400d89be1984247845480170034005512585020ee287ac4df0cc21c8a869ca6521a30d9c53a50398e3a19ea801c37f06da330a7c7d25f266536160dd8c9d808a5baa5c7c49500c52a2626f848f2d1d26f63e885cc932f138493648c9937a25042b1475385521bec3a14719971e0dcc5ba46d789c249443fd87248c97197c92045e1a0463a3a06ac09d015a035473942638c6646cc2eb40d584c6178406a45fb80ba08dc11e864a8bc30174374929522c24f1c24684c91d023a0c9d584f30ab2379c307816922de553400b93ed12a503561318e65085608d402e86e90e5e17ec74290230c7e121c4878907130221ccb2087d101aa3a043ee8e550ea63a0c2b584730cfe19dc4ca8e190096178206ace8500ba10d439780790a8e1b5c2b584730bb619fc33b86bf01aa1e542c846d79cca10ac74188b91bcd17ee732842b046a017437492a1232212547418697275613cc2ac856f1bce01d40b485a522de23a430a89531d1617ec3d49043101e2192325d289010d178613d83012816530c10245bf84f6556a14bc48f052d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c74508860917ea09f416e4bf590122fd25c9cb93173e17045ca4bf59d1a381474e87d90c362ef2234c46917e9291e5238f271e0e04fc7ca4a47948e3c040a28f3aa6bb0cf43d893a707b2422482d81c5196e3a8c5c28ded1cb647a61a88e34a1834e9c19e905b06160714a3b82d703e208fcbba8cb71cd62f0c5cd9091887a2e9a5adc33d06161014b59904316b63eae150805b20592d6e19e830d01ae416c0c089c1061603848219187038a51dc7d581f705a641ecb0f85091f362d6c58d807d1b653e6ea9f8f9b08fe3e8a7d5c1c105ba080410f974113f201b44f34b1986a205960b28b189e2f3c2c7d581451f11291e0a5813d1e2d0716a3b833d0d520714523877f1322162c186905b080a106c821885b0bb65acc84889c11736282c59e8a710d6a2f22848c9c114113bf65cf8b7706ee2d2a67cc30d21721e243924c5199f25afc35886bd18a129e65e7935d16792936394952d23d106061eb81809423182458e8e5893e727cc5268a7906ea28425cccb990d621af459d4b9996621acc5cc4bf58a421f3c3b04b7d87b254f2568cb7d16a62d8478182531c5129260d58128948f291c5fa81c515a20b740fb8c4f03c607d4565935314922b34190977694930714354953d20860f5c201846714922ffe06b9605294610d4351446788ce2b5e885806295a32b5c5fa81c5067a0f546b78c4f0f120c3406b8d6915a228e451d928095a31acc5698ad12e812b5e5fa8bff1ade2b5c6274d6f87aa0884a9e4ad7838a2ffc1ea833d0f120c3406b8ad71ad3087ca9e4ad795ae2b649404cf9ad7e35bc35a8c5297ff2fd45ff82dc996f100c4e04bcb973a2cfc35a8bca993701b459f4bff948e07140fb8d6897eb071411b8bf5208652025fac1c5067a2fd409480df211207c416a82d7148e326c5ff8cb719f22f0c09582531bb92fd60e282371df9291e0e28a47046e2fd477ec403155532e6091830c97eb291c16b908905aa07140ef823703de18cca3b833d0252037cbba976317ea160455584911a7e0f5c1ec860919722c8c58e8bb916fe396467fc197212132e6bb890c3180a024c6cf4c05833606345fe4bf58d5a3fc41eb8c050d6e32046768d6b17362fd41ba818d1df9301664f8bcf180a33fc65c818d21815dfe3a284c12466443abb1c33d05ae0b543548eb70d5a3fc41278a6307b21c043a246ad8d5a5d8c69e4eb7867a04a406b849d2c463adc2835775867a04a406b823703be07bc2198b4908ae123475bc4bb0076018ca9c8aaa948f5dd45238633038a5dfc0f182d3189e3f9c75b94a314e2119ca9e978380c65e061eb910a9fcf3f9c56c4eb79d6e5d0abbfceb7038a5dfc0259742aeff0714319820103823adcb40577d9bde04f4704577b9ca209c471557799bee025c6d157758c664d4a860c2531bed3ade523863308063adc25a97772ee936ee8608dbb028a3732860c14121815dde0e2833d03c607d4627953d044629c4b65803aaeeb07140d484030c660cf445b8087189e0b74110967b05715dce41e8c4caee3517472a576f96621ae45ce56cb861a1d6405a4eb7838a18cc62784032a7a088416e81f526a651dc5a48a470d520cf428381232d960c343ac87570d3e02d48c34a478c6607143549477067a12ec2618d35148e2d249a98c4f1d6e0c3485c87550bbe2704201841b0a0e2a7ca9e96cb106628d474a56cb8d3a127275bcd35098612eca3b89e1824617644e041c5867a53bca25976f189e51dca3381c50976508406f84c30bbe0cf4a77917d159601e435482d505ae5b2c75b9771024601e44e0818113c15dc6354904caedf51dca3381c50976508406f84c30bbe0cf4a778acb098a0c2c3ab944b0d525db416a8ff12cfe3f92bb6c0df148e5dae09189c0948f283435c89e4838b291c0e257699a6e359c3588d68aec71adc6b741c5867a1aa41259421067a0c2c3ab944b29de1aa462786a3086a4d4c23381c52945291e19e942101be035c0709467289653bc8449477148e084c5388c4ead8f2f2c3578b3e970b2dec5c0884317093c0e5e38b7d06ee2d4a538c21d2ec5291e190802d096a12f425f85df2d8e0b5416b8ff10e461d0c4c5812303023c0c5388a47140a0dd4b914f03886610d43548f031d6e44844f1807d13dd5b1e6278221097e12d439196c69fcf1ae451d4c4f989e3f9c6b45767867a10d493594a2aecb171c2e28aa0aec7088ca515761811e37f2bafc0971d095d76703975b813a3a124d2d7070eca26925d9c6af0d7634f24d2c9a50f312ca60488e46963b2c745948bad0be22efa594c5ed0bd62eca58ecb1f163a17a4594575980b6021ababc05b05420232baace3f012236a2ba9d37f1c7d5d4602d808cae9f1354733574d8a0640f2ba5ce6d04ee3942ba4c7dd029a14b45d557479c9602446da574596a22d642e08b4cae870cf40945741a50253baa51c0e12945084e10b8212aaab133caaa573f8ab22572ab8d57110e151b60dd946d0f2d5cf64979312ae771c0c26357398faa43b2b9bc645045e4b42b99c6112451496e2b59041145205ec92d56a39022183469955ff8a8e5a8a92dd25b24d64a1e97d9286a5632334463829100324ac29c0c41b2bfd485e7288e551cb65ccc72984e5099e485c0219381120e40dc800892f09fe12740498da7072a4cc472f855925e24c9c88891f71cb2049c30885950f5a) (q (ReplayFast.packedGroup 6 0x29c425f8a05141e08344f3872303960a244f54943934a087ca258dbb03c605940e294810b02048c9d383d907022c743048f3f1fae126c4a149e5963a182474e49b197a220f45e9493990922f4210fc1c71b76078c0b281c5057651dc49c8507043e10d4219820d047e127210fc9b129022694091818100f2087ca5181c1208526c610f89a5024605942c089390f2a071c06b8dbb03c6071415d908928ee27bc10689b10936125408b8a0713ca528c0e08b7d163a1824506cdeb1c660d448218b851d39281e6b786dd250201e464449b1934a048c50383d51b76078c0e290891c0e54f415089b0940f51dc15d81c503c636ec0e38939211205944d28123043e27bc10685810f2a2794a5181c116fa27ee58e86091d2d27be16a823f011a27ba10fc9a5024603846dd81e302ca071484494770056087c16b81f1047e08dc8be8e071d6e01740c089b19632396a10fc02b134a048c49c879501c2087c45b89b107ae060402d966e936326940918dbb03c605940e2908913622df402d82230dba27be72d89ed9632381a4d8c2d3005a009c2c08b1d0c123a5c24a86dd14e22b5a4a1c09d1f9d087e4d28123067a4ad44a1821f2d01250e19e92b505b908364f389fd12861da46b793af041a281a4a1c9ef13ce349c4fe4939934a36ec0f1816521121604091858b12722df4a9e8bbb17622f5c2f48b8107ae2c94508860919fd24e60f190891b7605942c58b81141e2834a3b8ba90b022ec45dd8123016e0c840e093a7294620ec02d8181164a03f406e85eb128626fc3dc8bd710ae2f543b785c1127126966dd81e302ca071415d908928ee0cf4a10830d2172071c3b1877f0f1204a420181a90836160497d96b3041227b44d289fb17aa2c945d88b57178a2eec5c087090f6e03741bb85c113621f824fdd3af165e2d045958b3706ee212473049a597422ea45998bab109226924f6c1c705760b4c5e78b3d1a562d8a4f2c9fb141a279469389ec9b7706aca314d6baebe381a0f1c1e3038a3c1c65bc123196d34d66f68e5b028a3a3a65bc1392aae27ca562c1c10401278625a84bd0bb1078e19e8ac51a6a1e2418694ef0cae079c0f189e1027251dc65b8fcd05ba0f54a9e821f294612d42ec4cb7867a2b1469a87892ed60c32562c13928ee08fc56285db196e3f7a69ac1651a6a162c36e4d359e4e078e09c81e31a6a048caab4d3583c62ae609189f39b764e5a0f1c9c113e612d416982d713c204e40b281c528ee0cf478385db2aae519407081f703c6528c2c584950dba29c4bc1966e93e727044f9813928ee176a4f9c139067a51940f1827d03ee42e43c289e128ee27042ec81db097a1f047e688050c6229c482149e193c2130c25d813928ee0cf42ec89c1083627cca32827d27f927ce26184bb28ee04e42ec89c1153e048c6dd8e5693c3130c25d8139211251dc4f085df13e62a7c72b49e1a8ee130c25d90b9027227820b2c1651a6a28240b28d35097651dc28284c3097617644e0841b157235ac72a8e610c2e395a6b5c9c1024636ea695c20b275d349e1059707066e1da49d64d139c1602b46ff4c898cfa3016049808f1c012c666d98ded163238d25fac0931b452fce5a0806d173d2d6e0d4952903012c6e5ca8b9d10922e7a4fcc4b92d290596a3b8b1b0f0a27e4a1080df0bb605925a6cb4d16f20ddc5d54a9ba1863952524d36f1cd505964fc942102460592523cfdf0dc905964fc942101be038458d87890efe1e140e2908928ee29242028c89148e2c6c3c4877f28ee42240e2878513f2508407080df1492101464490430a12115c5cd8f9b2ece08742848b9b1f36495c0b24a49a74e292416b86e5274e0f6465b83811d4529261ec84570e4a32dc78083811cc23bf48488f0293f32c6c3c2877f0f120c1c19e8a4917e6349ca3b907b038a04a420196b313f2489c13e8e9f1cd63a3c72d97491ba127e619e94772112071458d87850efe1e241838d2717e604a40d484032a7a5acc20d8509149241ec3aa8c051a2627e4169872515360e046958e6a95373c5c7858b5a93f3070428482dd03ea00ec5fa8e8f13f25d9454d4d138a1220cc15182dd03ea344a602c33d21122c6c183877f149251dc0e281290352100ca9e8509003a087c6024d2b9df639847ed97491fa9349e19e8a492aad2c6e19e830d02462c6a689cb7d17ea3a3c6f68e5b028a2e4a602cbf316b654f45fac237230e0b747cd81f708ad2d6e6b58dec96370cf41858b5b17ea344c5f9858316352fce11f86e50dc607dc7934b1ba1120cf4185947720b6176c11f90ff061a16dc05b82eb0b1a1ea4a4093a7100a0c841ec83d50b5e5a04301910b04ca07dc58d8c0517e6066c9458e0497e734ac68f8bf31a4e34cc3b993a8980b3accbb890c32ef2301467a83511bb13ace27e90c31e492c6e3e88a11163a2c6c5dc84fd1d052c6e58d8b95032e3aca689d05b16b60cf487f830d2126422406b80e1038a344c7cd84351e7634fc02e96e69e773c1c0b2c18102ca3c2e2428e849a273c1c5cd41659e163e247958ecb1a260592793cd6f05b92fd619e8b5b20b60c2ca3b827d17e93c1ea4b8dec97eb138490c89690bb12d6e5ad90c1274e0f5419e830b26ba2fd437281f705b93c064048e7117a2242e780890b1cb93c063ec87d71f592fd682d8b5b274e0cf41ec83d5218232dca40830b0b06) (ReplayFast.packedGroup 6 0x94c3558f6a841b2d9c5e68b8317aa072e12986ab05823d6a031c33d28ee422403181cb064210740d481ab08d2085410c97510d72048ca10830d289e08e40f4877f0d762b4410f8cf92e8a2b5c5d8820d169a2e042e086ab1799087e031833d03960c8420e81a9035611a410a97510d72048ca27942103d207bc35d94770bb6087c3ef89a713721cac3da49b9897612d410949a7898a12fc10947df93d227ac10947b59762391413b97468d7751dc2ed89e48d73072c19e806306421aec20e435987960d62234c46900c60cf40e58321196e1072311c5ed07a21ed230fc3790fbd11a619e806303960c8420e81ab28ee2e9c19e806303960c8420e81ab13721f4435c8469083e20ec0d4818b17322ee430f8bcf0b821e644d389630c4613f45918b9b0bd616045d7461f8fa22e6441d818b0b822f3c3cc911b0c3d26e635c8469067a018c0e58321083a06ac0d4841f211251dc5e88857174e2f3c5bf8b2317722f4c3b485ed13711ae619e806303960c8435c841c88d30cf403181cb0642107423486b98efe32e2234c469067a018c0e58321083a06ac0d49477178235bcba886b90d77048c85c46b9941a176c58c86b9167911a619e806303960c8420e87891971119e88d86208397018c8449477067a2df40e5953d07ae281c10f8dbb13f61aa4233877f289626442c1885b0b16284423492b517962d52234c6a9049a11a4695862d038603cc143872309b6317a234cbc317662cf2233c9fb0d5236ec10f8a0703962df4031833d1ad22eac25d84b50972119cba08bc10e8a0cf435086770eae528c1864467867a51dc8448b7d2a7a281c10f8dbb13f62b2c0318d69175612ec25a84b7097211a41eb81cb0d762f042338a708d770cf4a3b8a07043e36ec4fd81cb17fd11a635484750d762cbc3c4974120fe18a423446b98d722f1c5b08b211746170403e8bc496332ea45ea8b6516322cfc2e08bc585863b025e0cbc12d8e2f125e0cbc116721aac59d4bc18d661ae45e04bff8f12349ca774bab940e36ec4fd8a790d5254f41eb81cb00c60cf45d5830d0eae1a8c4d693cb20792eae5658b7d00c621745d54acba8ee072ca9e8a07043e36ec4fd8785067a519485c80631a4e35a49a98a790d520f5c5be8d4d024634ac21181c30fea2ffcbb68aca97ff03842338bfe9ad31aa48224d4da8ee072c503821f1b7627ec3c2833d28ca42e40318d2701c21aa45be8a7920d634acb028d49850e22da695c6a12efe1a8a693c6a916fa07c453c907f0c525dfc35049fb80c636ec503953d07ae072c5be89fb18bd33fe6fc809f1c01317e885903c93f714242c08c5b13f52e865d08849175130e626f917c9373210c4dc4bcb97a20ddc5bf4bb19c7a23e472e4bab8246108a5c0cb8117aa0ddc5ab4b998ed21dbc5ea4b8f95aa1ee25c2c849107e2f5a106cb7b041a2ef2597cb9917952c66592807d16c91aee58c86bb24792c665e286bd16712b5e74f8e4904ee396a04bce5d226e392a04ac09715ae025404c8f3295af3b540508eb4812f3c7c76180971f0126e63cc89b90f7129c6bb78b96941b2eec5da86b9166d1ab63569768940f04e40e58b7d00c651dc65b84231382176c0ed87f50e8a0a1c5038a71141a377409e8df6941b09c456b8df1141a377a56bc271027a37e45068e0a94e338f447c8e291cbe28361488c5e940f5df472e49ef93de170c2e28d4c93df35242e38d5c93cb27bc503809113ca05346cd4a079c7a05346e149ef9c8a02448858dae93db59f471e49e58122442c6d349439c7a05146ef430b9872171c625421b896e181a0fad1411cb1078e7308e590c2239520e5c3d52a79059604382ae80c707d41ea953d1b7607d40e584b702ca16044a181810c0a018c2c584b50976078c19e821b13da106c839838113c907d60e584b702ca16044a181810c0a12d425d833d00c6162c25c89ef064207d4a10830b28ce528c0918755274e217480c883883eb27bc0e5821f00c612d425d81c1046e00ec0fa82dc93df36ec8448943030205942c081e316fa284458e81cb096e18142c58a0c93db0cf4a5181288c5f18bc33b84950d4d250e031902d07aa0a84a9e406382ca162c2c081cb096e36ec0f1908900c6016c5be860309c62c745068a1089c706a40e2c3d70309018e4d281cb096e05942c08dbb0302181425c81e3038a250c03182230e8605940e281e31b7616044f790890302072c25b860528ee138c24d8e5b1d2e2c74add841b13d9138e25b85810c0a281c24c84e32172048c64444e38bb65c742714a079d2e2c74add841b2eb9250e24a806116fa250a4f7c33d061626943aa94210246519c0b2858b0b02072c25c84b713de0c84111805b274e1d0c0c0885d0c0a20e24f7c9a502ca162c2c081cb096e36ec0f181c516fa410c301838129022c748858b8f1fad26961ea8d6892872c7474b421f867a035cb65418183520602106c37716a1072e19e821f0616250c82184050eaa2694a3b94ef22fa519ca2581650b0221740e5820d107227bc4f3c0612b7108364d2833d043e0c2c3ab8943080a410c0e594672896059442e88250b022b7c106947729de45f44f3976713df141c24e49e78056141c239849c841b0874bb3869e8397250c10f94672896059442e8581067a0c2c82184050eaa53bc4d28dbb03c6071415d94771fbe56cc34a883915be))) (q (ReplayFast.packedGroup 6 0x1e2406b83010b060d5c070833d0fbd0fae2088a3105b90f463a18832879f0f6441a4317862e018c1d383a302da1e240c080e301ae0c042c1835702460e942ed80e10b160cf41ea83c909762b7c54f91031d1a29342298a1b2e5a216441a431780c60e9c1cb83a502da1e242c5818101c60c0418b43c987aa26949964357886610e425a8a4d0cf50c665d285c117990c5e2c180b706ca08245cd8ba717722f445bf8baf0ede1edc2868535126e24ec49e89b701ba1f84591870709c645d42f18bc908ba157a0c0c33d030204a2173c3d910b2109215ac047132614b4b274209974e2ee42e08bd08303162c03181a907fe0604a9e41ef8f8e40420c0c509081e5d6481e416f9bc6399c0a18dc682db06042c4818101c6018c19e89fb03024dd407189a713ca018c1d183a5072e0e9c1b2833d0b8e04a42c3857d031606a41ff841302da05bc0f7820917722c6c173806d056a0a3472394f9207a5c0428142e785920b0415ac2b510922e1459f8b65042a2df215acbd516822d9c421821516fa2f62104ce4f1d4e09ac71d41ef874a0e8c3c585e3163a50e441a8b7d22221d7481e89130aad05beb628b5116a62d645a58b5710921adc27e84670e5905b60c5816f0b8a54f410481ef17d231b46468c9502560f2c17387b70f2603f41ac88f111e60c641f5833702da304403e821518b907be2e2878b04260b2415a891303de155c3ae85170c0a20d20f7c2130c1207bc22c42139c9e1f5472541ef94361e2c16482b51226155c21b8519062e07bc109431797be30fc2f88c4c856b40f4ba88215188d05be0b78c971aba34c46b287670d6e54f40e38209056a39249d7820718950ad616482c11896085465a416f856a05bc0a18dc3012254f4bac8d9a856b0c4c15a83cb07a20f3c6788d0519e633ec6838ca7170e2df46b7899d042a33f44b88c2908ba189215ac317062630046048bf717e22fe45c386b7079226745f789711ade0ad4601416f82de30046048bed17ee2fc45fc86b707ea23c47e58adb06ae302c3d9825316fa20cc4778bee87eb1adc4d08941170e1cb418a83370c1a2f942b28ff108ba300a0b7cb2119e234146798cfb01fa17ac0b788b5134225045c383f5066e11746148ff119f92c862b08c911aae355469486b7164223c447989a107d62e1c39683150c1a05ba590c3591f960d5c3d98d5904a620cc5be8cb111df0854afe8dec8ac303f42f58560916717ac09583cb01fa15860b788b51166250447785610ea20d622e3c0630302038c4d3833d1c8a04a40d483ff15ad08365af8b9283974d8c7cd418183022e64590820d01c2072c22b89e507fa171c71f80a11cc9171e64483fd041d06065cc8b21041a038403183a50302072c22b830113ca0e9c6fe8b791c0212145cb8d210b8e34ea5ccc12304192de67048dfd16b719246fa4b218396142222cce990faa3a720c0c1cb041a038403180d7134e0e9419e8b790246380c5cc8b2109c60604944850300b612d422c4b2196422d6a5ccce81170302747014b7983960834070845700c60c044d389e516bb3a4473386491c35083619e820d02512c860cb819b16412d6e5da818d17f508365ae81cb13ca018c1d183a5074e0cf420783ff16f22d6c1064b7b8286377a106ca71041a1c245658b7b1c7e370c31f852d1c9234941038b1896f709ac16482c11b8238ac193830b0a5a08546574acba0d209d45654b7980c60ffc0d4840f134e2d8656b8e4496bb269c4f2806307460e941d39743081e2d6c5ae8a711d212d761ff840f074a0e9c5ae4b5f96be171c2e18d3096bf34942e28d1e96bb3a447368dd31c9654f429682c905820c2c10a8a3d16b92d6e0e5833d08ae114400e80e109ae04a481e8b4d8352021a58cc06d061527ee20781288397162c4f28063074a0e9c19e81cb081e27ec106812906020ff424d849714934dbc52495891cd90ff6031840f067a0ff4644953d16b65d5a4fdc1cb00c60ff420789a7067a54f45ad97571c06023c6d741cb9632269c03183a3074a0e5c1d3833d13f606a41ff841303962b5ea9e821781225d646d741cb94e20b241858ff10582085c1039045042a072c51eca3d196a170c6574a3d8b8e171465642178492091424d8215042e023481e49fb9632269c03183a3074a0e9c19e89fb0252035c1808b3314e20b04164830b048a085451e8ad69667026c7014b19934e27940318b191c8a2ccc19e812906023842599c063074a0e8c1d3906714e127ee19e89fa9633269c4f28063074a0e9c2098e451c9e392c3ea8d6117a2170c6a749ef841e40f2106c9ef04192b5e52b821294e35d1456b8a71192d2b5e2e385c5190d0c2e56b830b0b8a17045994ad7987a312c2e18b4095a3212441f8ca4959709ac707430b86162cda538c5c31915284626184bd00752836a2f8df4937316b405a49a780c60e941d3833d0bb64dd407181290a6e161c0d483ff016a28340ef81ef1fe254f44d389b90c624da2506c3a3116e103c04390ff207927a66f689e91d1d281e93d80b50a3216324fdc0e1025127a609f8e0693cb018c1d383a30e491f7e02d84588f6b39241178e1083975d140e5820c8d77212435cc2c91c9d11a674a81431bad11661908079265a40b210fc4df08b108365e38ba30b822ed20e5c20d043e17045dd8b7b16be072c5db421f96f22ea45d08b5d174a) (q (ReplayFast.packedGroup 6 0x4532327c64f0e9a19425c7c0490f2d2d165c7895e9597012440d428f851e0a4c7b04791959638dc3c88e2092ab0dcc5a244618c16166c27382a908c250942fb446189ce255448b846100a228025dbc4e121e63f3480b4bb58c96405a5d9c08f1bb12ec63fb8301050250225d7c2810e4908264008208975b2a7458c917a8aa716bc99585de8413510c2a98208975705e40d844598246152c22c4ba99abe35844258d10974b150caac4ba3882645c25d0d1f725f6572a5ccc81109e6059e341816707292e5e9b4953b0a6e50ca5c9c4130fee42aa5c4d15f27cd153e26e85ad0b5e457c228854f17112e462d5925a971b19fc8c84b8989823f343488631005611ba5c3c347069216525c2c7170e36131a5becfcd09c25b0491085de96f7200410443af875e03aa325c5ad0986192a5bcd2c72e552dd619c834104052d9e377826f0e1d2d961bf8a6496c30bac0034b5f85024fb24eac33113a92d5e5a7872896a71f8c3f790f2969f1fac3fe90f2969712c43854ad5814a16842969209120e24347fb880d203e46f249ec32106360932252c4d10e521c9c3e88633094923262d39064903719143cb475184221cc4345474f81be50823a5c751133a1e343a5874f1192206a3a8cad5127a206c3a885629687166c27992f896835b249158760967f120c8a64b35928e23a48fc85cc934b166c4d24b3388561334b9a4b31899a2cbe305859b24512cb626a87d52bf25ce2595c05512e92c9e13a8e3c964b21644194b23868208541224b2199fe02747214b1f87521082506ca0d1bed2c76334849920f5095612a90809637420488c8992963302c40258155060214fc0784b178b62131a58ad2ed05612b7e56f8b8d1722210c5c44adf95be2f5c4238bba95bf21144278bbe8aa713042a9928c95b74bb40c24ad789b6403a54fd20f27e529c6030869d08dd2936266912909fd28f637782712229286e37d950c93f706141f287470e8a18b435149e580aa47524ecc2a92cce08fc500910b05c200740159678936f52d481149a7a05a016416e95392d652696039965492a32cf41668b8a928321dc9dd493987c61ef498b9059100e4554402491390aa4c5a479c3450f6123c61ec911691df0c0402595a491db0f848dc48a18ee20dfc17a489f96ea2284619478f8b66180a0d0c1a1078e211c08c878f15aa227a45ac3b3211d22ce0318343023e0b9a3f0c77f28990c3e3bf833f061d1f7e08793768f6f03fc031476f874243da3b2d72f217e1ca235ac7dd2b511ac6354872f1076204485f8d451ae21ac435a8d751546315a396c4eb09d236da35ec41b22e11aee1d688068d731c8c13e86788d6f11ec9f0462580ee1bd427789288bfb169495d45f18df61d022b0c6330ac1159637484f71251158611f81fe8abf09e4ac5450d84de562a234c825204d119e3e890de88b312647c643fd8b0a219a1e5d27d0272436a1e4d6872e3d0d660bc90cc866f0ac4a7c430b8c823ff2160c49124ad0ad62be8452842f10b427892c0841b139cb2b9607125505b62d29228825b18041f2810d106a1d742bb40e3a142007424791a909721c0c22984550a2a457a070c12d2665035e2fe911680c7018c0b6833d01ae04a418080e107fa2294a528c5b084d038603183a3074a0cf406b81290602038c2af83a7041a29c410b82c905820c2c122821501c1085e6fc9069013a5294721420d9666391206bc06307fe06a4207855f02da0e941d38123289e035c2be85812a7a085c1068b19042f085c72240d7866e05b4091944f067a41d403184130352103c2af80d707460e941d3811307920ad41858b37167e0d645a042b585d618cc1e582c91b86391415a8e3f240e084c5e843cb94e22d445ab835916b10f26a2783ff081e0e8c1d283a70792187c1648a7115ad0f261858b60866f05b419e812320ea07eca278063082606a4207818b0abe035c1d183a5072e0e9c1b2858713b21164233833708d204ac1e58a37140e377c1e48c1a88d32f7c5f2850d17c50f2e1e5856118861434620435990923a5219bc4690aca0cdc31286b70d7a0d645f6812b0be10d663db88490eca2fa43cf94ad06b11ade5f38c7f116631f2312c2c90c3f370c2e3cb7b1c8915962b282c91c8a01b469785c51a8d159664a8c8f11662faa234ce4f08d20b242f88565192a323c2e38bea8acb0cdc2b245f1992e32442e38bec8acb1edc3b2878d133a267c476895106b2187c2e28be888cf119c2b282c900da31aa2b2cc23184e30a4286c8490b8a3a52233ce4f08ce01b46118c27109230a2233cceb19de2124678445988b22c9c5928b1f162a1aec58b445988b22d2c5988b1b0d7111665f98c9b08b2119c59a8bad0d762d3a22ccb2f0a1a35bc42484591c9d119e3b2806d166e13f442485eb08ce1e622afc0d702da1e2403183a5074e0cf42ed937501c6079c0fd81290b0e103c1ff8a070aca28441fa855e8b8f0f2c2b04565a1fe54f402d903c8abf177425d92808a332f3c59e86bd173514365dd8b370d7a2e5222ece3f04d638aa22cc45916560b04596445985860b245a143f5886e10cc25a85dd0aad0fae5dc8939179d0d5e3e790f2862f10cc25a87290cf508264fc9442830319e433a845281c328f410440d780c605b42c583a3062e035c1f585092079035e18b80d72f0254f206bc063074e0604071816d0746) (ReplayFast.packedGroup 6 0x392258bc66f0cc639ac336865b00962df474784d10246010c3198b171d462fec63e84431c92241c4868ff7203e2d44291853b280e323c3f59530991f3a3c2688e5b0fb237b469a96ae96a33a3c0258ded0b422d4407580ed01460c0472d91df1c692d4609c814f1cb61f642e6861716a12df6091854702a22df25fdcf0b08f6136c9e58e78962f048c331804b17622c5ca0380b10a7603bc87292b503e249dc5fd8e48962f198c58b8e970cde39ac021842b0c661f8cb228e8f09a231f472494a52dae3c2c40f84431d42241c9488e3498fb198c5fdc09f16a352947424b17976219b4ada9253280e16cc3f188210f9e218c203835a8e2f5a2c71a403d804a007c38b871b007a131a252c0911c990b1e1ca8e76855b0244722403d8c661c7438b866f162e0ab423a82c70fee07ec0258025007a007c38d85990a0e31f44f9815d20a22d44b678443120e24347fb901f094a37346f48e3120ca0d4472b44a5894a49342968dcb0c16373a5a8ce651cd2399c728860b26f62d42163c2ad08ea2c5c025803d0cde198c3e882c71d1e37447358ea30a5a0f1c63e8e96966b3a4ca6f8e74878f13442cd860d27b10b1e163871b0a0d0b1e33782c71ce219bc7328c7d0e3a19bc1568475162e07ec025871b0fa2371c7348e6709ce166c30884cd2626335c55b8abb125a251c59a80c70b910b1e63e82ad08ea2c5c02581f3007a1c743e886332d9e110c81b892f078e312c5fd8617188e08cc1634c4bad9e3a0c7408dcb0b36183429693d8858f0b1c5fdce8d08e3139cb2b42c7a6265c5c0498db11c8e0b1c74d43c7ad9e3a747458dd718963a520a4cef90c223bca0a3cbfb0292052c0a38dcc85eb2f3483f8740855b198c15682f50a123a1217ac2ad162e012c01e801d0cde198c17a8093013a36cc9778e0685eb1f4427c936b1d1e37447358e970a5a121417a42ad83e61c741e38471055a31f42448093013e34b43058e47058e36c2625c52d05eb166c30593d8858f0aa416e42ad878e122423883c709f20ab40fd81f3003a196c33181c70e3a1e0463982f5282631446968c870c2e342c1718cd1186a0b1c1bd8e3d0fee393a17ac2f5265e34fc16e903c88e30f1c58b82ad03f607cc00e865b0cc6071c38e87811896323c24482f5265e024c69f8dae85eb31442388d2d190e15ec17a8d230eee3342647c489282639d469e8c8d8d063a4a625c3c7162e0ab401e866f0e2e18cc3a0867f1896122473384cb0886241c80094b71ce9312e00f87170e36312c58387c1280d0f1e1e38b170a123a021e3c3c70a12012c6e543c7962e012c012801f0cde1c5c38d8781078e155c28b84c6955b13440408992878f142464642f599a2320461a8d451a160cb4163884706f60f1c55682f4991b323429684871a4532363378e64991700742b4846c990f216c4794c7d804a007c38b871b098e4cac636c5b1280d31ae2d9940698bf288c9344c4d812636ca620c47b1cf1309e7bc828f1d9d2c5e3c0871b0e2e007c012865b1f9a131a42acc9f1946210c64943fb8afe1482156c3fb03f6012c0f98025003e007432d86630e2e1c6c38e8781188221542638b17222e23c4536832107ca0f8c15686c905b6124481e4b178fee1fd442b815d13e63fbc1be82e312a238f242ac7bd0096310c85f883923fe1fdc3fa8857184e05744f9837d14f2396a1fdc1fb009607cc32d86630e3a2c5c62687f70fea215c42a83fb240647fc6138c5102ba0df472d43fb8e36141458b87bd03f607cc32d866f0cc61c5c38e8781280e0fec62581ca989b2c5c3de81fb03e6196c33187170e361c743c08835280e31341fd4b178e2e1c6c012801f0f7a2c5ca034c4390aa41e418d9058973b0b8c81e43fb8f7a012c0e38b9d07f642fc41c91ff10761fdc3fa8857184e05744f98c5118bd2e7602581c71ff6310c41d87f70fea209c42b885521ee05744f98b9d06fa2db428c93f698bf2e741be93f716d9310e3de801d18860f3c1f283e3055a0b6c81e4c5d86421a8c5364c4d87c60c84012801f08ea2c5c3b28c4b0d461d0a625c01f003a11b428d926c98874c5c012801f188307bc2634c3f859630aa61ecb7909be11521d7c0ef075e512a619c3b517fd30a633c827d0ce5309e19088270d41308e15390fa98371424283857f2b31302e01f852d09a2121c99d4c098856132c4944c0389de402a600c7bd0ef221544024bff8ba6472217bc0c505ed2fee0a48dbd029a380a405c7c310152fe66fb826b1bf105266fd81491cad2fde1eb83d5221521fe1ea82d508490af63b881c905ea21fc15e4bf3874a427a591c2d516452fc60cb807d1d612fbe274955497db03e444f4beb87625cc21cfc39f1dd10fe616283c307f12fa61a082d7083d2f9e5188724857b0af4a354be58a86176a5f1d26b08e52f7e3be88f297b349e404642f7865e0bda4e4c0c70186272243bcdc71bfa04ec6f14119a63e21dc08c4bd786720e8c20f4bd58236018a5e9c221064d2f46248856b208201845e8963525f60d142ca4bd182f60f643044bcd8e8208843a24bcb9a16350c1b68cec829305240a58dc4979320948e1857f10c92f1ea3d86a3087200ea5e2c3272d66414c10e81fc8f97165c2c787a50f95138e08084e2977f136486c4bbb8fc61c8a3a6c7f509c209f463187292a5a19b4929853723e5194602486ef04de)))) (q (q (ReplayFast.packedGroup 6 0x33c603489d68f4f1e9c67d8d270d521e9c67d8d050cfe0bbc5668ad9150e0d046788429097e12d4219872915ba07b441e94eb048e2b84190821507a133c638e8a4b0f0212fc2198435169e43cc67895a10f860bd45708a5719fa29d2682cd0515b133ee3548cf9068a2a1a3d3c6a90852348c4c88cf91a4a1e9c67d86af159a1c74695cadd1a53213455e46af8d5e28ea693c6ab15b1348e6918ad89a4b0d2467c4d23885234864278abc91431ef4879432b8656228268fc0c51dc9341e7288e3f04e638525b2c433086a3e143418f8a945f1dec33c46b9893a28ba177cb65097e12d417787230d7230a456686ab0d5e2b644e88a3a985310cc73546b996ca1ae421c84350d3e2b4a177c4bf096a10a45b286b918521ca4a6e8b57086e501c6788b6508521ae461494dd05de00e401289910d6728c40fe42ef88522d9435c8c29149612fc25a87290f86537421a84390d3e10cc56c8ad315c229d44228a8719fa295c16a94f5147642e435982ee99fb094c3988f60985310d421c869f086630a438e877b196a33f416b8cb114ae33cc56c8ad31a0b1acc51d4cf39f663d7c14e8eca8d732d9421986b919e639aa67ec4bf096a1ca41698cb48d7312fc25a8439086610d44c88cf9063a0d243d386a321e633ec3a087bd0d7133ee25a8439086610dca7a867924a133e625f84b520f21ec43bd872299e733cc33f8b57097e1d043a184b515b21aac3598acd14760b44678931899e72d945ab84bf085210e421a8ad314c61a8c7f38bcd159a32bc678c4bf096a10e4019894b19731ef48534b6596ae2d9265bcad910862af25b2c4330bfa399425f84b505d210a42198cb71ca232e46788add196a2a1ca258b64997310cc65b8e51097e12d41748e15087200cc4a5871d197133c66588cd1812636a265cc429159a32e45438cd115b2211457087bd1fde423c8694cd1a8961de453290f30f86434265cc2d728ce28ec0e68a64996f12fc25a82e9086e1c9c3948a130f8632dc5258a7506d20dbc543946714c932de2198e50996b2b7456c884b150d32c601682d3205932be55e8add10922b62656c7bd194f2b844228ad899372b844208adc9887229c46696e497a30d44b5d49c5897a181a214d6230851262e10c86a6885310a47458799813a38322fec4b5114510a62198e711316310c265879917a2393cb118433085200b421a8ea31cfe139424e89c5012636e49778a011d3a38ec75485fd1be5262e4c58c431923024c6dc498b805a2f44727808702e63244016902d054210e421a8a010d4e4bb44c58fdf2a8932466488bd11c9e10e42198c9b0cf600b4043823f205a0a840b992ed13161054a8c81f7194b4becb044c9b805a40b4150808702e64bb43c4877b13163f7c20a92fb069932465e88e4f097e12d41748e2517a2393c0168a011d522f44727802d205a0a34b118a01086a4bbc47e808702e6310c26584291c7637cc74e81bb0dea262c2d2951904ca4652621d6231d152d5e25f84b504fe2d5a5e8d6231707027c7454799ac4610cc21a8fbd08fe3e723b4c7690f312c6e374963f22912c5e0a084d1008e2b52548c0790b665cea464c26f2abd1f3618f8a908e674c9c88894f9222e59d489c47199bce372c0a18e808b931c641b3837f1705129e70f82791cb5111626e8543091a1142179c7592de10bbe58b94ea831f198c1798e970cde39ac2158633162e37440c78e8f1326241c26882ef1c6a4a44750852d121a407c25382812632136c742860b0889129e2cd87d10fee17243068ea2831f19bc177865b0cc63b6c3368fcd09c218cc58b818f088f288c2eb42f38cc637b433186330cde19b432d8b1705de063ca0385b105e6058485442f38cc618cc337866d0cb62c5c177818f280e374473591ad1d1e138476d85372509063e1408e6b1ba21bfc3f58e3500ee063c1798e8f1326241c486880d203e111c74b85b30f9e20844158ea31d421bd46f6852d09a2011c21580a50b4257b40a180d11126186c30b82eb09de381c74283b917a239e2223c6ff2d163a8422387cf096e4c62223c81f1d461834222d5ed1bd90bce37f82812885063e3f58dd11cd60d3c3e687c91bda2c6c74784e105e6381c2228e97094e4a140c7878f0af2140a0c7c13b014a39ac023936b088e241c4868ff7101a04bc0c780ca894f148c942444589c2111429193da888b3da470342f382a60bca177c663162e37443378e6b0c66396c1778e8f1bda47a458d42f389c21fa42ee42ef8cc6196c3368fcd1cb62c5c6e8866f0c6637b4052814123d2310c3ae87e9088a241c7fb812f02c20bcc83682ee888b37442708c9109c239ac0238447088a4dac23a850485e73fdc83285a5219a3a5a177cc430fd21bfc3d986631cb637b48f48b171ba20504052865b0cda3f34270866f1cd6011c6cb8d950c661f3c40790eb26d6326c4878907121a256c7fb880d20ca04bc46484a7096216940b08e971056175c750852301960344b5a87330e6e03dc17982ef253239e264dc047088e324629185d69887198c72d8ded23d22c5c6e881410cb619b43378633280e52948798dd1014a32444838ff720ca04bc2d281611d2e138451196b518be159c942802f0c124554621849d0b1932469b58e6b008e3c2c2214c8f8bae039c2ee4b178cc62c5c70394a52eb531f626d93ca97f7027c7244b518122) (q (ReplayFast.packedGroup 6 0x309c3f08139004a00dc68341198fc204640968429086621e45588809076205bc6568301126a29044238a44956321e4613877f0fc204e425e84b5087210dca198ab10bb12b0e64d8ac29a0b04646828d1f994e2a1a683d47101e134166138779114133ee25e84b50bb9329e695842890a3329c4284cad8f0a228421983b1060224d45274c5d887210cca6346b38072009435982048fc31f84613cd23158530064278ad88fc321e409687e118022b0c6aa84288fc31f8421c8437286521e656e887915851f863f08ac382322a1a3f0c7e110f334a421447e1941604b42148039004a21e4561880907660ed43f082050f0232b440147e1825a20241da87e0958721e408c8cb5085119ee21c84330cf521e643c8adc8cf71dec33d4879941604b440483b3076a00e4012877905de08143f0ca4b086624d2177c439086619cc33d86d529e90a3e3bc87bd100504662148ac302323174177828f157a2b842e9883f15b90bbe43c812d085210cc4048c26851f0a3c56181a7097a046462e8607035621e421981510fc22af451089d7154a299457080c50bda3bb208cc28f158606ac0d3887903160bbc354812d085232bc40481510ba642e451089d715b22a9453280f70662031408c4c5d896a0a3c56181a710f204b421484bd0866300462e95bb15ba1814485857b0bad31761478879287e04b4600834507b212d456181ab034e0bbc21484bd086626ac2bd85d7184f242c56e49ab897a00e401680370c0a044483983271fbe26aa561cac310f204b42148025006e2af462e80e901e221dc2c48783100a1ef46134c5d958621e414782ef004a00dc19c8bd5249e06bc4eb83d7083e08fc614c0691475309e570884315b12b0e25e8ac310f204b425a88090bb21e0c40287c3086642e45058a6514ea0dc47284ac390f210a465787e10866282c56e8a6507123942529c4bd0efa0fd222ec45d1cd921e6147840f025a10cc5298a4b184e2b0c1d38935060221e2613c4b5086600b40d38c269587103c6148025006e03a45614c29896a10cc01681a9184f141c6924ac3941610e4219843710f250cc0b74a5387460ea41d5887710f3282c25e84b5086617740b748778852009401b80e901e21624657428f85de04b425a828f10f221dc6588ac290ef292c2198877047e24d243bca4b0866294c525843300720e945058935281621da43cc12d086621e41478cb105de2d9625a8ac3914632223cfc79f0e8929866588c8894a724d411f94f493b712fc4cfc3d52cfd1e7e1548c88851f10cc01280370846267ca1b83a3051e10941a1879e851f12fc219802d051d267e25f8433005a267c212828f87aa0f641eb8745011a0a3a4cfc42305de04b401c8025285a25be3c88a4a8d5f291451b8a5314c20af45614399a05a3222177c2ef025a10e421984370d5e0e641d68a4b141639b46f1943308ba399c207813f1bf90e662148399195d24d6b798e6c8d5f0e641778429075632ba1ccc2ef097a12d42198025006e2644479834520f21df41cc83a90bbe03c40b78a0a873323cc3bd834520f204b45258add159a10cc3848e6c85df10cc728839912de0b4c16b812d085210cc61482ef126a2b72177c4bf087210d43578ad30d3e1d143de8c01100a1e04177496f825a10cc43cc7a714950e66096843310f20e645254879825a10cc21c843519fa1a8c569842910f225bc56e880921d65d4c69395a10d5e39aa4b7c433126b1f5c7364879886610e421a8cfd0d462b4c7c486af16ca31745f446af8d5e3414566877b11e51e9ebbd8e6c87335d2c71f42f9959a1c2456e42ef9fce2b32096c7a7086639ac25f84b505f21c8c32f88791a6a0d14369872919f60bbc25e8433005a43cc4b783a307520e643e782e71ff604b40d48934825b12f40128037086a03a41fa858f025a06ba4b7c345097e12f4a1f925f083d24d6043937e90f30be4327479f81d221dc505464f995e10a217ccc27044e0bbc21982f91a9a2d3c6838a4a85f334d417784bf08660eac17c8345287e57246938745051f0a3c52b42f985de34d41d58cfd184e089c38e87a70e0e12fc25a8439006610d436e8d1f0d4e4b7c1ea95c917ae0ca41a1894b14ca2b342198437039a1dd4327896f126a21e44cf82f9016e1e7c55287830aad1e7e062879f13b5347e61382270e3a34d41d582ef097e12d421c8433004a00cc01b83d90f7a2f5c20f8d310686252c8e480ef159a29944eb8aa5039a347a6a6c039004a52ba69aca870f4e0bbc214843307d234d46ab8f751a9a356421984751aba3fec7b94d5d886610d423f8f709ab332d43698a989a9b34d46a64d57859a309a69ac42905de309c2198b4f1a6a0b347b64d3587da38fa698c039004a198c1014c278852309c6988d350ef243cc3de8d5595c2211c55e4d359a4634c2690cd2115b134c669a8a86984f34d46988429147632d425f84b50daa1c8a147cc271aaa0a3c14e8f569aab3af41488ebe9a9f349c81e4d4d897e12d43914d47a05a40f269acd31147634d421484bf096a1c8c36a8cae9a6b28ec1a082ef1a6a0bbc01683d507ae023469dd623207934d65a7841e9a631e9c6144d27805a40b2050c0a11e553496043975299fb0c748194c5d897e10e421a8c5c99f710cc1778e3e8f4f10a435487a705de10e421a8ad30d460c741908cf91a462a1c20f8b4f195d) (ReplayFast.packedGroup 6 0xcd43cd89a912060fe41f9819506ca44fc51043d1844a0b941e8823b0bfa0be416b8a3f023210e421a86a728f2557251fd623147d29f6037883b150e295c56c8a7507860cd41b692fc947f0b942fe82f907a2089411f82d7005a0b44816905f0c922b3c855806e8bfb08941e884bf096a0b94391802d147e0b5481685fd14f92a3e2198e6c947f28fc1e882e5151e1b6c54387a9194d2a3e11283d10db22a3665a8867085128fe11283d105ce32d4855842887a312fc25a82e50e463a7c11283d105ca2b7456682d114ae10d421c8a63097e1d0c016902d086633cc16b8a872c7e07a413d8a6506fe396a1e8c2e5097e12d43918e9f05f30be452542e5844a12fc25a8439086610d4172883b194e01bc3458a8d15ce0b5c16a83d90e520f4453186730e861d5441943d1897e10cc11f86cb2e5a0f42172cadd085212fc25a8439086628fc54787291496109c3398c5d038e1e8c5328ad9070e0b9251fc429005a228c51f902d16c92a3e11281ed05ae28bc4334a3f844a0b5436a88669147106c8554225896a2b740378aaf16ae104420b841b080a1ea44518225147e00b4644902d010e0a84a748157213a056a51fc2bb00de106c20884b5005a10d4644902d010e0aa41508cb11dd22a3c51f8116844b2abc25a88a316ae2b740378225163d2d5e56e806f10ce2c9656e806f0f522aba58fc41b19111ae6b118433086a072c35c4ac9ac461272557d623155d2ace72887dd1ccd2abe21984350396127454c4a7d9b6a024c7434a2f887210cc517467b8b5a19ea46fc4c111bd296e37f8bba86a709a41a94a5382a65142328c4830ca128f626a8a3c949f09fca244625885a189247cc27711f12876240966a93931354b9c438387062872227c5ab089d188e41f86228caf195c91649ab8cd24ef2317c21d0c5d24ee269974e91c3137c97948b38ef2321a43fc3d92ba901be3e8806e90ef050cb56477d84de47023b8c0772575002e000800a8c2709b430946df80ea30c2369c4d1234d1b3e279958e8d9b3fdc9f546b384de46ea357c077281919ee3ae946082c7011c0b1464f8092404a2d1c4d1267514d602d91048a0312e4952444f89b255ea21ec03f297503560c580d487eb13cc2d143a589aa58821abc42d2b7d0c3e09195cc85ef1e1c22742ef812636d2173c439086a1b3a037c42900de32ba15ec27b1cb50896016834328fd05260478e0880df347c1a28149096a00b4112850100de21fc1cc406f9a3e0bdc3be88f30d5216241128149068a10a43458ae105ce0f642108b5706ca10e421a806f14ca0c3c5298b1f14960bbc36f8feb13ae28ec52b832f05790c3e21481491a3e1a2c570834507b210841738b57044a0bdc2c4877d11e601bc53286a9087212d41b284bf097a00940198037086a50bc0748b1f14961acc1778a0d0dbe0c3c7f589d3065e1aba037c77d096a2a6425e83a5074617741fa8a4b0602283433d830f00de274a187c4330c362d7456642f7844a2a640a48d1f068a1a2c57082e707b210845ab84bd096a00e42eb82f70cf609ec518940b0d661dec5f98abf14150bde21e8118844b162c68f83450b0a05243458ae107b2108401c8025006e08945328991074a0e8c36c86d301d6080418742258292347c1a2868b15c20f642108365157a1dc455289d70b820bdc06288e1127615fc29a8aae8293329c543864f0d1612f421b843502920c8c1ec83d707a60d5c1ff8ac914fa289c303877f0aee29a455983732e050526112864f068a107c0a48a4b097e12d4394868b15c21e443598301074a22cc67d8a5314162a944eb80c313910526112864f068a107c25e84b507522f5c2ee887714a605241a2811911e633e43bd8a0b025a2b34bb28ef50c7e3bda0a4c4b50a0e08943278345083e0ea45eb887714a612f425a85dd0d162b8436687a521e620ac55e8a0b025a5d940a48eee8d9b1a2c5708225005a20dc977903c844b1a2c570840f0806193c1a284b514b62c9441b875511e6228c5618fdf064e26ac61388f3068a046421484bd096a00e4012802d086a0b4c1448225210a1b341018a99061a323c5274c27897e12d401c802d086a1ca439182d3210a0892561c4bd156305d4a3e4a5b8c9e12fc25a843514b60b4c3a190850e46193c21a84bf14b60b4c3a1908500720b5c2078345097a12d4012828904061dfc1868c8f1561296e207864f068a26ae52d89aa9563046421484bf0072009421a82d305ae1d0cb118289210a293c1018a990d9a264252dc4bf096a1ca43278119085212f401c84350d6626443bf830d047e316c0798c8f0da62a64527ca4f0fb21f5c23d8fc0949f121472a49ab897e12d4394840f0806193c1a2868b097a512c5278a5b0356069c558877d0af623cc30289ab2b752ac625e84b5004a00dc5584a5b881e1a2c25f84b50e52193ca258a4f1fde12f42ee887714b52ac607785d702b9293e5278a69070e5c8a52dca3f2e4627cc4f54a3f94b627ac1bc8a3e94b70e2c1bb89f4948307a41224a37825601f46ce49cf9852275a1abc4bf097a0f4c1ab468b88522b7441f8abc80df01bc51b421184221a2a21ecacd087a2a924e4d7651b991f864e48a5b0182273a096caa5018e299208cc4291a0a2b0c08c87e1087210cc21b812d28660ec243ccd55150d0ec66e38e510282378a096c1190fc210cc0b741198232))) (q (q (ReplayFast.packedGroup 6 0x16242c280f713ad04b601c80950f062284570406f80de00e41d680950ba6056a081c087191102560318aa480df2af40d381ab00c601bc55280950852210c4eb8ad90b0a03de0358a98812b00b40439623083640f2037c063007201bc553878511422aa2037c039034e06ac0c58063012a20ec42b885b14d201bc4a08ae4812b00e403183ad154a2b843de8bfe80df2aa451389df0f0601bc07b832f210d01be21984370ba6155a031c06f012a00e40318d3919e1018e01c80952172148c012803701d6018c5ea8103044902560128523006e025407889e1141604b455e85c31b99025603780390392094c04a8a65018a275c0d58039075a055a129c06f04a633c20e4c03900de02dc1598095887210cc41d885b14ca2b643bb8965038e07240e6809515990ace01280370a4603bc129c1ab068600e41d6948108420f644e283d907aa0c840168087087210d452b8a2113b62b8455e9623032e1a9c1598f3d17e1072653281c9149502563c0903880df00e425f84b5087200b421a806f107628ec1a0809513b6094c16a8a010e8a1d0c7f8931714c61b442828ac31911094e4ed8341005a1094129821514aa059497781730ef5094e01c89db0682107c1d584bf087210d43a287430f7a086453186cb0606091204ac095135200e443f82d705aa292cb078a57056e38e41298a74848f091c72f42b795c20ace3988ad2848f388c1368e38812b28bc1ea926080df01bc51d80390852216c42b84bf087210dc1a08095048e08644d486d113b61d1415987e708390ace01682af010e4bbc0d489030b29091e21480952c46148c123903d005a021c97781a912064c6a123c0390852215c25f8741012a089401683f8844b588c6444095ac4600b420d809480df10a4b11802d00de106c51d809585aa0e62037c0390852216c42b806f0832101c35c843508720b9c34f8429012a29f45708ad915a62b343b4899d12e21d4452b82b7042a47da050cb530071025601c843908661e045a9867280df10d421c803910ae0b9c34f885b086610dc0378a7d0f0219cc33c87e3280d01be01c9623086600b404a92ed00de083c3fb841d06821ae2037cf7501423e8a01ccb572c4612d425f806f00720e8c3948247044a104c3454247844a091c590403980de0ce41238039044a10e421b8e3d056628ec56e806d15320b943d4885d05861e2495a906d14960ddc53a42c3807201bc11283390566588c51d806d15320b9421a87a910ba10e401686dd1fd6351a159cee707a1091e01c8a3b00de00e41238339044a12fc25a82c914960e8c95a8723050d01be01c8225097e00b418b824715ba2994037836507120dcc505839f05860e1c53a82b314ad0e7e01c8a3a85670f4c159406f80720c5c56e8aaf0d522c9456c8247044a01bc41d8a6527ee071c1cf8a3b05920a0c525439f80de20ec9fb81c7082612fc25a839f07521ca44b7439f941612f4037883b096a275405b85dd157d0ace7f7839f010e05945e682b2862f00e418b8a3a865713e481e431780d22c94657842910ce275cb118225005a40f45a68b2085f31dac4b242e7897e0094019802d006e10d45e68bc70e81091e51d82cd150d00e611284bf07e6085456e806f062e091c0e3832b07aa00e40f683c305f20b9c42c874105610f0e0168a6507120dcc5058a75073e059217cc06f107610e421a8a6515b24fdc3548a630da900e6123831700722b7417c83c305f2071c1e2838794960e1c53243c580de20ec1e28a6527ee2b621e2c70700de20ec21c84330d52411c5328ad9154a0cc4a3490951d750cae12381c7062e00e456e806f10760f1417c83c3150e299456c957706550f16123803915ba0fcc10a8225097e07b41e282e70bfa1d041f9803907c61c1cb118215044a10cc157820f148228fc7324a4187e62b7401c8247078a085411286d920dd17f601685fc878b01bc21c843510be3fac541424787e62c8c56e806f07e608541128a8d06921ea4123431780720fcc10a82250676290425f843905f207c43c4831680730fcc56e806f007212fc25a83c50e460f0c42f83e30e520894930881f086e284c4bd403980722c8c1f94a8f9cba4dc47254039896a12fc01c81ed0e520f16b11822526e6083c547403995ba2b3c25f84b50e46071cb1183f3042a0894573803903d20f14173834914da2b2415743c580de10e421a885f1fd60f12573c439086a3fa40e38215007207a41598ac906920f1201cc039004a08149b9833b15912b3e1a084bf096a1c8cb1183f3042a089452a8ac9886600b4043820f20fa3ddc7968fa49507071c17c81e9078929f656c86d595a61aac5664303887200e40128437060608121e2cad3150e2b6456683c514c90f0e36a83c2947f2af427e8a98945f588c6a749a9887210d44c543f3805a40b4b1183f28f370c7c3cd496586624e949dd4903886e10d408685768f370c9412643c58d560f123bdc02d064e06243b6c215205906763b6819d033e2a0a3b6c9cd0346274a345c9ef023117f658a82b287f340b4976926087e7089481e43d180de1a2c57343c3897e12d421c8433145e1dec0f683c2844b10d411286a9096a10cc172850503962a621e1c7290ce50b9621984351591089611282bb097e0b942fe82f905ae0b4451f811910762b3456e8a8714ae1db41e183d10e8625941738ad914fa) (ReplayFast.packedGroup 6 0x1b4425c845485cb090cb394253845a13e467f8c891a26280401482a92216444403c836b099e37fc272847f085a37dc37782531c0613748b18543169219747e69321221e14842ac933104bb2a1480a42538dde01dc2678b311c0a4a2411e8dd92ae637ec13d93c4845b13e467f8c891a26094c6be8d7f06d61c1c049809f1bfe0154272847f085a37f417283991bea52ac324890f120e230c4699001296e4cc46fb8a0d00ee1bbc0dd96e904ba21a411680fb05cd0e661728dfd09f233fc64482a9073237ec13d89a6873337dc37782a904e22cfc703823f13b20b8431992ff12ce1f5c3cc436b804a37fc23f84f9073233fc6448e091c0e344c03c875322220aa437d867f20fe442c96f94b707ca2454484839d1bea2a7c15492df101e1d4c33f86fb00f20dac701958108c237f470285ff246d0e7613e89a6873337fc27c8cff1912382468982c30ea60aa4b3b8e030cfe442c13f94b702c237dc6fd8915114e3764890962c87131bd42d08351026a1892161c7530d1e0b0a1c3c26d1b090dae2668e0286730f6442b931686670a6ca9b432f904a0bd218bd28917b1089613e92132e3a08fc11282a929790c0e2d591c285cf06ec13786ef11b255e2172c0431bf90b0e01286fb00f213845da921a857f1d642da42b796be074ca0542b38fc64842070c59701c21652129c72f09f2344a112c6fb24260aa413e823f0e8a0b6c3de8aeb10ae423a111c20103fe070c3c58760843b1cfc51241d384321b2c83f40e18f0e3c8a069c4d30dde06ec80d890f120e234c44980e110d103362ad8512800b034c00280cc83930a0c0e941a3867607c4a7741a187aa0c7419c834124e205920cec025043a088c01d419b804a0f8c0334199a07a47dc590419798a240ac9a9418d804a445cb8c8834825b4d4c83f8c50823311d49d54103830a2f6207bc4912755031e2098866818b03c42c380e8818709e459340a19042284a04ac2150e8501be18f912280c7126c45940399ba637041358dc2806f0afc1f88fe0804b02540128039087210dc21487f1284d00ce3de877923f900b624e8596804b00cc5438025012a10a401980a1086e00e421c87e7204e1f0c53a8063004a10ccb118095085200cc0508437007210e43f38865086a00b472e87a9242d00b601c836b06ce0da450580c3149500960378025086e588c04a8429007210e401987e7005a44c40da402d805a040a012c03911421e1421b8095085210e401987e701421ef48278025006e03c40d98147141501be01c88a10f0a10dc04a842908721f9c05087bd209e01bc0ad8025006e06948a1406f804a00dc07889f31415018e0378095085200e45a980628187299469c8beb139d018e01c806301860ed414340c3812a10a401c8439086e030c3f38b53018a1e144058a4b1c7a0da453a40c5812a030c21b8429007210e43f38e3d14960dec5324095806602546908a86812b00e43bc80330129030e1658a4a80df00cc5434063806600e42198025006e018c0ce81b700de20ec06187630f061fcc3c087790f0a49643f78147138e27f45028a0f13e2031476f8ee30c922592061c0c70066018c0ce81b700722284037883b087210dc06189f7138e28543f38b530ec2202c3d989f51bb2046407b85e30f7226fc4b1862109f233fa07bcdd9006627dc1998433086e00b421a89030aee021c4f180f51d5e17b407b81a082330ccc50a84bd0866180c4ff80f90bd2068472c80f79e5201ac58b8f38818701bc0198063036e00e421c84370185031e037803300c606dc01c8439086e280c061c11901ee1d82037cabd085200cc03181b70072009401b806f018603ac06387791801031e423803911422afc50a40c380de10a40198063036e067425a80c7180101be214803300c606dc0ce8039096a01bc06188a110a2031e2c2850319fd030e4e689f7004a00dc0758a7f0b86030c770406f806627dc01c8025006e1e0c3c2925915da29fc2e18ee080c700cc01c8025006e018c03787830fe61de43c2842901e22af460089f714fe29642e180c71b9901be019803900de10a404ac8a110f101be08c80638066018c4e089f71406068cb118cfe80c72ae45054033805a025401992ed1a7500ce04a806f007210e421b80330756018c0c68425033204b4a198abf13d506360198119807210e421b87e680c700e401983ab073a02540378063005a04640d48087031a27f450c8a6b148628dc0958a511bbe29541648a32823300e4031806f004a02541d383ab032e1e0c219803701d210dc2ab88010826046487589ee832f00dc01280e913fa290c3f08dc11b8609ac5a78dd28067018c5528033032e00e404a806f0332107c5a980952c4610cc107845d050e292a0cbd623032d0666012803721f100ce04a8d3b086610dc01c87830aae588c01c8783012a12d425f84390066066408c894b041d066621c8437284d065e04a903c831b025425a802d0352161c043974c825b0eac1d38341169e53d43c840f78fca270204ac0952c46106c5308039012a104420d885700de018c25e80f714062a845228783025a06640c689d30336287a096c439086e37ec1ba87610f8629ba07bc039012a104420d812d01ee018c03789fd012a00e442b84bd033e065c4e389e3033715f430184e2825b066c07bcdfb16a63824ae78a4a812b10a40968cb7012a)) (q (ReplayFast.packedGroup 6 0x2c861368e2e962b01ec644956516292c7e8968de6962b01ec46cce5511b2379a112c2c30449236603a842d1c32372c7178dad008a02941a881bb04da2362564c2a925be13842e980790df62b243cc8723031a17441f2821f003a0232580c07905521d4c888932725be41fc576c79909792a967fb902520022a94b0b4ae7ad3a4d0c8624ae5914e23345e84ae1a44a0fe256ec4e10ba616bc3cc865b0cda2eda56cc4e102a22b5c2a3849d030e487c8be4ad7ac8a48ec09185470fea5c9a56ac28114a200d49f6453182f643f2294c5290a6225aa569c21904891cf6368873c959f183474544298b4200fc268852d08f62b549048e55121a10a480f91f0959b137c8fa86fb05ea20acada929c95930aa496f86fb09be174c3a9807916f229bc0e9907f222e0c9418e955b02052b0e0198c4e856f51ec15b4abf829e532255ec75d0eaa155a534ca692392481a4bdc1cf142e25ec98c45b5816216d255cc74314da0aba557ca6f222d0afe25a82bf100d2aa6b598534954f41bc4324aa189a24b12155c0b12539035e03c84b5211e472440387570ef22a8449e8a630e861d0415580d7208a1642552c4a9051a4912550c20328f6313a54fc03b1533147c05a46318a5a11e42688081241110ce03c86fb246e481c28b804f0cde137c3958433096a1e6c49e863123c52a4613482731e892a36b908f81045e3d1a543cf6304d23df2541d7210f6929fe2e9802518d929f621c812c94eb1bec26f807904ca29d456b931905ea29bc53e827304ce38a45bc94e694fb383c5bc826929ce384a53ace1904ce38ba34dc26500f2013c7218e871c5e19bc90384df0df6472c91b82690e56145c72a84b527e21d843cd893d0c63070c318869b15560812537c32120fe29b2535ce8727863a2a2a8c1510246013c26e85512d8243742a9939494d31bec14091cc943f048c50f4a6589322c02530c6ff14452966132913c80cf019c5ec4a57a8660efa528c301029e4d62525c15307fe06c23f2c7e50bad29164008bae8a6f14dc9df4a438aa23f348f59320948315442a98bac947f196c289802f1477317ca034a3785025a223edc82b227518f63ed863d0e150c0e40a841b0606432cac181750f5659eca748695261d28ce6d192f11c6528be88889af2ab608f483e478fa3c620ac3c74a27a4ca09f40858da88f3313843cc48ef829e23ba510c82b25d5287e2a595dc94330c040a7935901da00d429195a316bd2856291858e942728941704a0f8b42576a29ec53d240d189e26584cd1ccd16e6010939c8b3f01dc02184cd1212167c9f486270b7223a23dbc6ff0f6d282e102879b1555281624c9152940704fc2d083a493ff0504709419d833a2f1a3b4c4cb239d167e2cf876893fb4a7422849f784ca206a4fac633043d1fc627087f093e31fe45f2474f8cc2137c24c84550046007cb7785490df61d3c3b190f493d75a6472b49e3909e332a35cc6b91259278630b8d2c93bf16ac03c92f129f20d6491b82a52d99274e4e98da893b7133c2668e9093b312642cb49d78b5e10da4ead0bf2a15274e90e8e6e939f487474d49cda43a3aa24e3d04f0b1927160a98b96937f09fc9a249638c16166c4b149a9880a58724cec41b2c5525c633096a925ce483a4b7c6e7086d25960a790b292c7137c33090f5248611424a0d1e32ddd1f2e8f187ca8f1b565c3c649398aee4ee2061cedd0185240e0a093ee819f148c06748eda21e10da46cc05711b111a6368846891b32164450c8710962503a43fd2fb27ad186630c822c90f30114972485b837621d431248598282029403a81bb06a221b4454906490a32c5ca8f8d5090170d44ab547f3a70641923f8d5ff0fc3582c7a195c68c9b0e5432695e28fbf57ac96e47b9828a585a3dbc5b3086d0e260a283888eb30f9496f46d18b661c0c21b467b85024f0a2a2c7590a8a4eca1fcc4e10df60b0c2e983f915161b42050c4e10ee6028433d47b3914e2334b5d47998df648323c5cc63151647ca3c4c5770b1d1e1e2d584368ef7460c2eb4613808a184a3b9c7fb28e919ee33d925281431fd49df87a910ba14dc0508c628ed70ed443346b584f21ad2061c0c30d6a38f23b4c6f911d11d8e25a873c8ea30bc4002474f8d1e4d3a39ed011086d189e2658443266e1dcc2928626827b04f4878473180ea3e4a36ac48324151b464008722883b015c20e46cb84fe1fac98c46b9919a55e2353c9d9191100960128a908d3f00945c24553804a154a345c025236d19e601288ec80cf00940334673804a1eda325c0250fbd17f6012893881ff009407f45e9804a5d022e9c025202d144e01291548a0b009494044c7804a490225fc0250e7912f601293f2896b00949954461804a4b3a21cc0251fd910de01284c6886b00947ee403b804a00ea219c0250e564cac111442985024f42210c0b3280d107614e86f51805101e136918a87f3009427090170c960a0c4b443f380b20f940c240d38092034a1f8c081087d0f462cd8a4c878b04d460443c3a6d24db43f28a230bb10eb6188944b0e9e15142cb43a388ee57ca1cfc5a1095a00548ca439d8b36182c2e6439992624c4a1b5c4ad2ae50b9e4c2954084a722ec8128260845b13e41b5870719fe3224689911105522804885801d00b208b41298df51bee2244703967705120b9419383d707ca0b843a387450d96) (ReplayFast.packedGroup 6 0x27c27d868d02c602f49939111003647dc29a85fd1c7e011470845358816053c4dd81b6808b01142168ddf1c4e392403a80a5037647143b440c18c9e1ed47088e491c4e38fc3138534803702f488893270d1a006c0a791f71376572a00dc0bd0d1a1bec03c92370b3213ec888932702c610b422d8877151a47dc2058e431b96379c7178e190d4e29d403a80a500aa00fc0dd887110d2006c461887d1156074403880c1022604c40b081b490ef13ec34680bd0bfa027c27286fb00f248dc2cc842d08fe015401f8ddf1c22389c03a80a5037621a400d892b115621dc450c801174921de6ef80a50b8e391409884cd02c24c240458e4e8d1b13ec05e932702c60a0c1ad868d1caa09245468e4315222c7c606468d89f6193c05e932706b613ec14181630492027c5418e111c4e377c13683511819193e04f8e3c89f702f4888932702c6116c154875302164bc458092df0d4647dc3ad9675082a20d42e982e10e420d2443340bda07a058c27d80bd04fe103c4df814f173a0a9c151824b06760efc1db87eb06c502f627d80bd02c6193c72a905f08b6072c7328e851c5e1914117826d03764b44ab296ce8c9f058c05e84fb2aca116c0e5809320be36a46d98da31b4e189c117853489f7058c05e86fb09f6543413f840f137e2e7415382a304960cec2cf845b0396417c3278dcb08523a12327c4e50c4e024c0208da91b6636bc6dc868d0da9167e207827f2d321fdca7594ec89f723640b1845b017a12740e5859f09f634b22cfd05f012636a46d38d9b1b66368c178822f04da193a05ec16309be02f48fa86590b3e09fc20789bf029e1b2c5ce82a304964d1c19d855501d9167e0b184df017a47d4319859f1caa559437bd05f1d0a38bc6d68e811bce0104117826d03760d440a281d5230a22ea2cfc16309be116c05e91f505762b3493a8475022e048c026854b2aca1394319842d20be024c02a80411b66368c6d78db11b3a08bc03b826d0376166c305814503aa51b41d188bb014636e4b0b80ef08360a340d182e0817b137c37d859f2a1a09fc20789bf149e1b2c5ce900f26320a9c11380bd02c6116c37d8e8b039e2de441a82f4817b11fc82f84e50fa218cc21680931b36368c6d78db900aa010403b81bb099a073c9848b79125a36c44a388bd10d60e7405e81d68b3f167c46c46a789023a122cfc42d20be024c6d38d9b1b460154250c077094236721d7c3af0b2114d613695108853379c7328e8108f235421e2c07d2d750e8e26687d9283e4c22199c7f717450846a878e2e82c7084433181630d4e551a0b1c2110cc6058ca8b9327222247dc5708241140a0b0c199847f013e38fc7228e3d23ee090418f8ddf162e370c02582ff0a6a32941018087034e5852199c211140a3994108816315c24c9c888866323ee090416183330096048417f85350406021c01a9359034e3292199ce8113e6379c2148dca85870a04a7841638422071c0b186a9085a1bec383903d05d254dc97b971d242613242708aeb08361f4484787bd0be219fc6d684e508fe4f8448a8a271af235ec6d38da31b5e36744a3859f028a4aca108c2110666116c3a78c890552442c96f83e52222280402c83271fbe0b841a292ff2cee09fc1618e8b1536056c57f85ff07d61c842e94211866648740b1887720be08440208d9d137e09fca8c86fb243a59eca868daf0e5e23844e9840f071e366c0a79632842321dc37d8333243a058c21688a10422015482f8da31b4e367403b84a10a82366a108d21d0e5e11fc82f8da30c4e369c6ce89d31b5e01041368351028a16841088db127022a946dc8945074508461a8814500ee13942d083c50dee1be46bd8d790d52182c2d1852b0a4a25ac4b982110b9a5a74462c7d1114636e2108c94512924004b0b9037296e084422148a1866648740b1842d00aa417c6d18da71b3a01dc25095651b3521de199921d02c636b2199c3332a8d1d3e04e822c86670ccc81e9327222226ec8fb95cd207a4c9c1ad82830e9e027c71e8ddf1c22389c13696aa8e9f0a0c72a8e431522379cb558e2e8bfb027c6e1439380ee1282199d03d0df610b45708333013e370c2fe8e111bbe389c722804500aa01d405281bb099a0e4c4348e3f128a12643a789631c8d17f66e18e3d0506238471f8ddf1c8a11fc58b438f88ee21da199ce43207a444499391f715c210b4199840b1b96379c70c8e2f1d0201540208075014a06ec43688a9095605849ea433382ba27cc72a828315222d520b1c16300f61bec81e8c8904fa0ba4b8e823f2c5249dc16e84bb09c2589c2fe85f10cfe024c03d903d24260bacb8e87d125ee0fa419984f11cca39546f38e81225a11ec0a2838f27c2400447a41638126058a250c04503760d441368859014a22821d1c61709410e4e23b8d510746104c8574163980a058c37d90612a1a09fc20789bf11c2546473283931b96053cb19967a8727379c740847b1aa10e46462894e82c701ec644807b02c639942a088d882c72c547408e5520c25b3c0b18e1908f6012472a807b1bce38bc0a2835104da461447a8907128a1104221852302462c949c08e8b0fb20e4c1c881cd07d206d4774817502f63f7c6124b259bce0514741969d1d16106c86a931b036a209ca3941639c3201246e5814d0a5a0bc423d920902c6243c486806911862034068801503a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc26581d500820304a0e8a8317f61da44879037118624bc238809f1c9e389c4fb92da83ab17cc060903d0082286c626822f012636c46d38d9d1b460e8c2aa81bb04da0d44319828d0e6607522ffd03d0082286c626822f0ed2243c04988c31b4e368c136881a8be7030403c941d0a26167e04f8e46897b1bec2708437097a2a2c3cc45558a2600bc37d84e125be1d0c41586990ee60cca1d1c513006200bc37d84e10e461fec3f496b70667317c3b040c18182417c060801b1c2e5074155c09f1c2108c615485d3135a17fc96f419982c2441a060c0c1217a030446c941d013e39120c0c5590be5030646c818100ba444450080c1293a2fea060c09f013a33fc4cc8ddf00ba4bb40cc81610d5212241188e3f0182548418785fc8463027c9e48e470c16139c4cc8ddf02c2137c246929527565cfc6e141d9829e08c20c0d03d03b223640498db10302527c6d9418183b2024c6d88c890302334424284cd0df61aa411787690c8a243c46188731b3a0aac6dc8617132a356caf9867f0d8a311ca758d9b0e861e540918b232d3e429c5d442ab8666368c6d3826d171d076646c818119a21bec644809303b236cc12dd0c9054e087e951805f04b507662f180410d5208bc3b486450852243c48688c311a6407c6d181bb159607640eb82651b4e0bac1c7859e830323640c0809306e236c20c0c8d92cda06042448c4c8303322427388d909be1334049821f1b724c244968947091a4a540c08d9b1b4e0534b4e421facda024c6d9822f0c16137c37d8a4f1b4e368c136821f1b360bc40a6848d18e630bc66795851729087e6d184df0df6293c6d3826d2cda36cc10f828d055618cc8708d9d0f7222ea1b8d3c7091a00740138c3c85a316840a283a284b749ac7ef87af236907660dd84cd04da1e5c0ec822722fe0a3412d837306e20e720c0d66d09be09fc365900f253a1964335853919160602155c4df0df6293c807872318720b443f185550d322b0c2f8421f809a59b437d87430e8a45fc34e8699103e092c9a3833b0aaa03bc155821e91b3006c46c88db11c3027c72048db803639d446d8e7725e21d3a46dc59b0c16139c37d82a90e8a203c04e910b045a058408589bf0bee38b46f282651ca6254c0a28ae491b3006c45ec0931b5521f656d80868fe75cf47194733a74622ea366c01b01311af6b6c8e168d3714b455644299b6636846d48db11b72012432284cb0906534c23842cf82ea45e20cec9e7064d058e35e8db8822b41fc3a340999ce636ac04c8e40817b139c2758ed28037006c0ce80bd0342551a05ec01b2a8e02f40ce911100f2058c22d82a90ea6280488592df20fe01641f28327022a072c2148aed059d10a613f840905bd0b3e72a81479c323a147178e811cca08bc0dd826d154104560b1819d2222116c3a986a30ebe280400e907f05524b7c88586fb017a01e400d84df246e47d422a821f0e465a942ff85d10b0e051c0af8e011b963a0c74081150c1e2bc205ec01b0179067600d8c88817b116c3a7401b82c6116c37d801b017a06749939111034247dc16784e115ba3b1c2e981cb093a16bc2d68363280e28dc72a8e431d0a379c7458233225a0fb4610834119c50b3e0ce801b22224c9c8fb80bd02c63a14167869b0502102c17d842910fa372a34dc0bd00360b3c732816308b61274742819d0342390c1198e2f1d021a9c888932723ee071c72a82690d3602dc17f8de706b644b40a286cd184232fc47a906f218a0be4677469b9caa3a046e58b171bcd0b3e0b180bd00363a140ce81a11c8608cc7178e8100f2116c37d8707053648dc34d84330502395427d8e8b0e660fb414682cf11b61b346f3419d803640f437d819d2a1a09f41c784e12726058c22d9265093a072c05e90f71caa1fcc6f3419d82c6006c81e9265017a3a140ce93c1081e26fcb3d84291b96046e0258301029e046c9ab4871881e5a640f88876833b02f400d926504fa0e3c0b1845b093a072c72a819d1bcd1fce8968cec871f0a9c20182de833b44b41ad8cec817b0e3c00d81a100f2058c22d86fb17f602f423e84e115ba3b1c28985d30f6a16642d785ad0996501c51b864f033a2b642fe419d813e389c7278ddf1c8e0d440a087f308e102f60b1801b071e0684888932723ee139422d819d0396127431387b510e20a0420582fb10ee02f42fe887d829e5844b61487785021bec33d87f705ea0ee440f836290e30684993835b0c9e027c7138ddf06a233b205ec09f017a39123dac09f1c7d068613e810a833b0e3c8889327003601e40b1845b0df64994903804f0cde454c14d92370a2e47dc21992fb0b0a0c7c14084fb0e660684042815d13e602d40ce843517822fea0d0c1a1036913ee888932723ee0574b76438f871e006c81e84e127261fa47fc863304fa4b6c0b1845b24ca072c0498da91b72132c0218443147e40dc6d8892f08e10e3e00d903d24ca13ec9e0840f137e0a9c15180931b5236bcb3d838f0f6a366a1c7c043071e36723dac04b0602053c4dd935689f7006c81e926502c6116c24e81cb09ca024c6d48daf1b46369c3da8d9b1b3a0d442d08145024621c427d8db890e3106c0da8ee919d91ed658b8d9c8d1b18342cd80448a6b3c6423844fb8c2e0e8a05ed3ff1c9d011629680470b45006e0b1845b09f6006c12481cb093a01145468c34808b) (q (ReplayFast.packedGroup 6 0xb3c13e833183e20b8a07ac0ab05da09f41c782ed006e0b3c4f980ab0cda062ca0e827d24ca071c1ad83310f7223cc40d81e103e65accad080f525be4c5c1e78ac10eba03fc8d88b7115ea227c5d3481b84fa206c46cc71b007a429c25a803103f9206e40d8385870a2d644aa8b469037398472d8a7905ba2f3c39f89b08f7327cc5ce81e103e65acc504868b01fe06b2198c0ab05da507420d833107cf09f45ce42cf815609f41c781f58096196407480c514e226ea01bc2ed015609f47fc87250976414401b81f502ba012ca9a83e70cb2461c167832687cf0a9c0bd83e68f0b08dcb5982cf93760b3a0fac037015609f43928ff909760bb40fa87850ed21ee484f91ed216d1ee602595350cb2461c321817522c907d601b80ab04fa1c94828896905da07fc11e81f513e60dd483c83c108065acc3d9c57502ea18121e0c37d1cc22f3c5c5884f17710dd637d8c230663106cb1996b283eb4ca40258205006a03148204037815609f4392905105da062ca0e81f502ba27cc3cb837507820a9c20192df06fa00cc5aa8b63179e2dc45e18b8b066200da3cbc785213e42dc11e8b9c86eb07d40ae80ab04fa1c9482882ed283a1bec932932903fe5acc1ba93170e8a0b541be856f08da024c23a8ec91d8a3aac6a88eac86eb106cb1941f5815609f4176838f03ea02ac13e953500963fe425d82ed283a1964935918708c20c9c4dd91d9137649ac13e81a728e60a5417182df08e6077c39f93b10b0a21941ba8c910df3184430b8e8c86eb219464882239ac6357c4228d1083eb02ac13e953500961c948288ff9097650742f987690cb249ac37c8643230e00ec0fa938d052a077c3ef85850a76088c3de87e328ba0dd4308860b1d290dd63cb885506ea33d23cbced7028a37ca3b4c2a725be209c84646f9815609f42f9953500961c947fc84bb283a196493586430076461c9c6829503be1f7c2c2853b04461f8c37c86f70eb33a8c3088e968def1bdc59e46f9966e01a457846f7ac062f3a2f9c04b2b3e17ca32cc04b005200d405796b303fa0bfc193967b22cd190e02591870c6d0a66055827d053118de193926b0ade49bc08845f380964d6499480f10aab15f4062846c897b375c0a68e94873b0fe41714383873a319c1c18ccd06de33a2233c27d06360aac85b843983e21c921fcc23d24d610e21d1c27d0cda07c484f82e285570a9c155439d87d2571463342eda83a3222155d2df07b20b6a14cc2a725be0f6416f429585060a9c3ac4283a9d249ac2364273834202aa133c907090e4822130c57908e5096e2bf847284a71bec899911c849705ec41786088017230c44c800a83af053402241d5899a0e72060c2a9046226b496f80b987ca4c5a055c0c11c3202ac060801b1ce502ae05c903d01561bec12d41d194da087a05cd49d0157030405c80ab1cca074450d81d7207907460608e55164203041258dad00a63954742822f008202ac6f380b91cca138481e8c8903aa52e47178e8306a216940b584f503a24134129814124e6372a129c6fb0f6604cc44388ad0106230c146879725be18cc98b87228497030405580b91cca075e27083f883a31bec270969322a228ac1d1818d0d321d02055c0ab207a02ac0608a8d049202e473281d109be390c37d85d32a8e4444717805d25da47dc205899902c234fc1468de70b323a040eb92730e31075e133804112a2053c6e584ab115a3fdc46188d3128a1e5c8d586330946075a0e8c0c11c863954139903d2a8e4c9c71781d11bcd08460a794c083a30d44141835b181902ae05c80c11cca02ac13283710182137c8078de70c663a04741941d1b5a014c27a816b19120e3c37b8e550d9626fc2078363051a0a8c5ce808304960cec44383b7114e053c2558dca815702e40608e6506e202e40608e6509be3a1411780411d023a0c2cd941d1b5a014c27a8c891bce05ac055827f137e403c14686331c5e403404140ab8182379c6d6805300e63a1411780411b1a363c7408e55028a38bc37b81bb06a212b43218637230a04cc3d988bb115a22a444381d111a621b404182ed04c202a4055829505321be480241d7891a137c391846708a102e606080b91d0a379c24381d71c8640f471791b304ce128c32290e111764094aa191aa83af08bc50d8e551c5e09b40a384a30555051e02481bb10360d4412940b981823a0474284870172084472140b9ad9e030474291cf1222220c483890f1186121c1178645009210ec215941d1b5a01cc02980711912044c7178147037639540eb886901725a7c6e542aba39e243c461864521c238ba060c01b0182385c06082ab0182507482f43f98ba616bc2d685f28747138437d926d243619ac7e641d594361bec28985ab07461554017866b0cb2511419987e92b4d0306060801b03aa12f41fc88bc897b075400d88bd03aa006c0608e79097a398c03c85131592238225ec22f091201042658769121e40dc04988c3125e36ac03c85131cee11c473f92db04ca206c71641d58182075434985f10df629b425e802725451cce0498db083ab03040ea8475090a12247358445252e17fe3358659003e322c26341d58bfe40f42ff81d50182286c0498db31b4e36746d48da3045e0d44222866b0cb23f344cb8a3914e641341ad45ff83aa030427085d3283a16bc2d687b50be74a7422241d58182) (ReplayFast.packedGroup 6 0x4d6219dc93d0682025215fc06f006e1bec4f6879706f901be37d80ab006600dc0f681e503ee07e438f871d0f2e0afc4f9906324da206c037864f007501be37d851f24f602d4a0389e7063e0c8c03787c72df20f3215fc03720c60cec05580330cda0db4479803703ee1c74b6486fb0e3e1e5c936873d11e20afc1bf838107821be46b08cd706e633d21b6c037205e551a19dc0372a8e40f4b7696f8857f39840f187831abe037e41e8d6280670afc01b80df127a13ec81a879b015600cc37d8095067640f44f6805d21ee057421a837c83df07bc72a42bf806e037c49e84fb206a00cc37d8095067627b40ae89f30f2e0db2080cbcd064d037e01b80df057e00dcaa386fb0202049c46d42bf806e551c44f87b9113e00dc019954701560fac85c88b303fe1c8415f903c87d7227c01b803309f61bec06f83e7083e0d1425e89f307d5236e1f38327050616044f3489f8066057407a484b97f63e0240dc95106da38f227dc037207a00cc01b84fb2a8d1f8e5e6824c81eb06dc07a47bd94aa1d123dcc1a701bd0dee1bd903c850729c414146f797162dfc1b38b70886b01e439086f708690afe03c84b50df62c1c05596c90f724f9415f47b98fde1d8428d85170b21172693d803a86f317249aa8cbf06f2334a3d9c3e72ad11e5e7f7945706b51bde54c85d2897b398425e86f71d451e1666e89e319ad1e0e0f18d608ed312242428fb48b932e7c5bb837316d90db62e48b6916e60db45b5474badf240f2355c1af2e4a06da327c05d2079190e64b8c95109631da2f4cc592ee63122230c3e5031910e637c80d886ff2e0c72743758a9a03b2157c2af19b233da157c2af06fe0dcc67242af99820db466440338df600dc01982ab87ce10e20e0c31d0382025410140e786de339a019c0370066037e4cc903c806702ac01b83750df60aac18382ff01ce037c0ad837b08c2279c2c882af13224b7c40f803326be2d02230d4e928e618045e6437ba22247da155c0f5024600dc05582ab06f615ec4f3846086f703d401b837b0aeb05e481e4555979a0f36157874486f70dd415580db015600dc07a81a706b61becb64801b0e5e15543cd809503124c741948f4900ba10d439281df10ca0dec72a8e431d1621541f68a8704d234443068f6486f70dec2bc864f0aea343c5848d1d1a32344467380f9079a210c3a5457586d231941b38c6e86f731cc32783691a1613f4688436986f60da466141df8e7e077c28a84728aab02ac0258203069a070483e903c855702ac01b837501ea012c37d80ef273e02bc0588095063a0d2415582af03123d0496f42ab834e4f2415593510b210aae1ad86fb006e02acb64874108ce4c5c1558e551c863a147458cdb07da1552155c2ab17f6336c2aa900319be0d9c68045559a321aac68b42ab85563962233c867103e4842230d06f24e24c521bac6fb06ea0f9c01b8439aad240f21e0d0ef1ca90dd601b837501560bfc07a903d0df602ac1e080af064e4a3c34e8742878301e4025918720fa190a04ac79b012a09321bac37506360c84055803707810f9e1f283e10e890f06025824d24e2080c01a963d0aaa03a21bac0ab006e012c1ba8205006a070407489bb2a8d0dd607a80ab0df6012c0919359006a02bc10181b717d2106485280959fe20252155c8671cc218445d441df8f062ad207ad547006f02ac13e80f503be00dc15587690871077e07a80ab04fa042c1d181de83df3a040a68dca83bf09f43cb8724806f03d405582ed04fa196409182ff24d600dc0ef81f1052a07bc16e41df81560bfc935812304fa19640258ff9097611848c381df064e476414ac1a705c500de05580f505fe49ac176812304fa196402580371caa03ac98a90ef052a2824282429581560bfc935827d0cb2012c7fc84bb0076077c37b8e8481eb0bb4055827d071e0bb401b80f5052a0574055827d021639541ba90f707820df452a841b19724b7a1bac9f306e90f0613e90f711b2106c1be437584fa0d6c1c2429581ea02ac176827d021600dc72a872512d207fc87b815d2d660df420d8a5525be1ecc98b40f581560bb413e8037009619640fa80f5024603bc14a823d07f249ac5609315059e1f8c3de8a351d150a5602581fd05c60b740158415034e07ba07ac2ed0156499413e81f50cb2042c01b87252a6a4ca40ff87d1046e5acc3c289bb1f0e148c98a91d9034e51cc14a82df08e611d439f88651cca3a047418e8b00860f1a06cce81159e3a0a01bc6fb015609f401b866d01ea0574025837501b2039c0f381f120b60bfc155926b0bd228445608b410fc61ef44c88bcd064e15bc2c8437581560bb413e838f015603d40ae804b05da09f432c8375082a069c0d5926b23b259ec5e24375815609f407a815d0cb2012c01b82ed283a0b8c11b83f913762b0407782cf0fc6073c64842cf8a76501a0f7d1d92cf503d617680ab059e03d4153840308ce4b7c7f7837481eb0b3c05580370cda507413e87b901560d6c07a82cf13e600dc33682ed2d920dd420d88f310365accad0857502ea4b7c0f7860486eb03d416789f3015600dc33682ed283a09f41f3823d06ea1ec41e043e787ce02aa07ac2cf015600dc336941d04fa03d43dcc1f1213e2e72167c0ab009600dc17682cf03ce09f40f882ab0cb20bfc935803b283a1ee420d8a1719211ee6055803705da))) (q (ReplayFast.packedGroup 6 0x59605586fb146e5b247e68997003e00c45be8203061a415c7a481b481bf00cc37d84e10e4d030601980c1015619b4b648fcd20c6265a060c0ab0cda1384b6486fb27261fa44a58fcd280e01be511802f246500de6af80df1ac100ce055803305021bec06087270156030401b806f14fe40f2082c5b118d5030601b9547015600cc060803700de12dc14096c90e4a1ff43f587610ae20412060c0372a8e02ac0378037018220aca038571096e04162ba8604818312dc37d8bcd04361d149758a76806f00cc03786fb01565b2406086cb1ff24e4c11894070cda00dc2b885b10e7a0f9c301802f004e14840ef8c89081e05d4b5990ac818302ac037803305da12dc14096c901821c94a7f87fd0fd61d842b889e70c0a092c4ee40c18df60a04b64866d0e3612dc0608bcd0436180c1f393c129d10306207882f1056060c1b1876103e20eec2b882950c0901be0558033018201bc082828129b2059402e81f70f9a21f20fbc40b2df1059681e80c1820a02ac019828100de53649c980c1081e3222082c0ab00660a04037810502ca53641bf4165815600cc140806f0df61c9c08280ab00660a0403794d90df607e43f5803d12f6501c936851f0a36145c8c3903d00ba1ecc2828363076e059493781f682cb071c0ac818b25f605946a98d4b19ae2fb458541f980de02ac01982812631079e0fc81f4820b02ac0378ff900661b2ca039393050253640609265020a07e40fa80b101560a0414c82e303ce5acc26185732d2107d66448c911dae39947788d511e29041608280ab00de3fe401986cb280e299c936851f03cf02ac140829907390416055806f1ff200cc14094d9016b28c4171406f815600cc14086fb00de1fac38d87f7016a0e9c1e781ff179a1d141a082d5049902d6019806f0fee1bec05a93170f660a6481e40b5816a0414aa3419d93222a8c0ff4105806601bc3fe86fb0fd602acb6480b50ec21c6c25b8281020a1f8c0ff9227116e0ecc2b4846d2bde1482082c03300de02ac05a87f70e360b0c4e8816504460dfa05ac6fb00de1d1401987f70e3602aca7f9079055202ac1408707016a10e411140b5992229aa059c60b1d3901be03784b7097602ac01982812d921bec392866d020a0bec0f381fb016a0e5c4cf867324d600ec0ce81f501660dec21241f5882223cc1e7875d05ee164408493512d2d067637d8bcd0f9e108419340b5815600cc1408725020a07ec0f382fb097607d413980b50167207c413940724d600ec059851d033902d637d803301560a040378725020a0bec0f381fb03ea09ccb648991055612ec935883500761d7493d82f7016a03fc2c8427390c6264413941f5815600cc140872506620416055803305021bec08281f5067624f404a83b9069209cc433907084e7217c825837e83eb0414aa38033020a07d41ff840b06f507d6055803305020afc392866d096e5b241dc81f504e60ff4431886707f641b2139c1f5006602ac14083b9020a1c9433686fb20e22f343a2874108ca0dfc82587b105020ee41ed92fb20e2071c1a6858502ca0dfc0c58d0d19ae2c2c5f68d5283eb00cc0558281077207d4471886283eb00cc055810509be0a041dc907103ea059469641f583f207d427e958d04e60b2461f4273aac23dca0fcc7691d1507d60368c4683cb358c6b088411a210416055803305021c9437d806f0976041411e81e505320fe4b59926b0166041c0ac9407010e0ef41df87c90f7907960558105046e08f401982810e4a07840f986fb0976103c0c187452cf619e407f81b48307103c1dc83df0f92044620794ec820b02ac01982810df601bc08282e3082205641de90710f3d04160559629006503d693592b9064d01be01980ab096e0a04b64806f0ffa1fac38d93ed006a1d842b4969080df00cc037814f2a8e03d4055803305021c9437d806f029e12ec25b830100960a6432c918707f249bca0582e3276200ac1cd8409059e15e419387cf17c6044439f89a7030503d6019806f029e02ac14087252a8e29c405584bb05020a6432c83f9281600ac23682e308120a0c193810523b101be055803305020c0407a83bd0976012cb6486fb0e4a01bc3368bcd230e02c483640f5806602ac18082810e3617ca037c6fb006602ac1808281077e03d419d806e81eb00cc055828106020efc1de83d303ea19642048273030618da01bc66d2d921bec39e84c3006e501a062c07900ba2a7c2e9406f857e012c07880c526b229c482281fd0056467a01bc5710c0900ce037803700661ee40ad403380de057403780ab006e00cc17f874b02b500ce01b806f006603d40ad903d20c6017404381a503ed03d60f286fb01ea1e5c1c141f78156012c37d866d2d921c6c34f8763096a16d416780ee83cb01bc01b815b0f721bec05580330e3e1e5c037815d02b61c740fc81f703ca00dc07a903d20c601749e485d300760abc2da87c710c6059621c837e81eb00dc4f6406f8df602ac019866d006e5b24037836d20c603d484f833b133e0afc1be871b007a22cc34f876311b212d40fe918710ae501c01587450a2e146c0b284e30b210df6055806f06da00cc33680f5213e1bec01b879713e60e144f642bf804255b207ac36d00660afcb2680f486db02ac1b682ff006e1d2caa3436d80de00dc055804b0df60afc19d81fd006a00acb1e80c5233e) (q (ReplayFast.packedGroup 6 0x42e055801b0066025408580790342043c0b241a18066006c04a810b022b0454055816581ae068445986fb093a059419d9352822b1c6c0e0410b803600cc0858098821f1bec32d866d0e361cf2085c109003600cc04a80d7116602ac0ee849d1cf2042c9a986ad05aa08dc53187db0eae3224207880682171bec32d866d0e362a5439e4109803600cc04c80ab04fa035c00d8033012a1bec24e8e790212077c4cf82d52c75042606b8033012a045498b810903a60b543a341098066006c04a80d7015639e424e827d1166043c09640d781ae0254055810909be042c03c80250a2629a2085c1090156499414a410981ae006c01980950212144c0e78e7e8213042c00d8033093a02640b280ab0066025408480d703d64d4c356879b127a08645318aab0eae1d6c403828112d24ca4aa388190e7e4baa0f5c99120f227443bc82c303fe201c3908024821700cc00d8e7f006602ac084827d093a006c0ee8e7903be02544e886ad02161cfc16f41df83fe26449a940d78156035c76380ab01ae481c93284df003600cc04a81df050247243e082ae83bf02ac06b9265003600cc04c80ab24ca10ca06bc01b006602540f681090156035c2708ff91cfe27440ee849d127a4c5c08540d7803600cc04a81ed021202ac37d825303be0a0439081eb1cf2026406b85d283bf094c00d8033012a07b40558e7f03be0a0c4e881dd093a24f46418c75262e211464241df812a094c0f686fb0f3624f498b87e3068e00cc24e80ab012a1ff44e886fb0e82298c15b875f03bd094e01981ed01561274084827d003602544e88e790d5a298c3af87570eb6201c15b8557276507b612981ed003600cc04a80ab09be481c04c82bf80f2174c25a85d114d1094e084801b0066094c24e93531cf1094e0f68109003600cc04a80ab132241e43bc81ff063e0b0c1a587211cfe073c14a85d3096a127440385ad0ba21e220f6d2f501550426019809501561bec32d866f0cda1c6c084873d03ba127454a410b9a8a042c11141098066006c04a81090e3602640e0c6fb0ba62abc17a410b908e342a084c03302120afc92a80948213025438e8109071e4c5a084c033040d025601980ab0df6042404a810b104a267c17a935f0cf607042aa910d04a5070613e8724821f0a8c16e410b82121bec085810f0e4629fc055410f8156042c9c9903c8217025401980ab0382043c01984df093a138405581dd012a042400d86fb133e042c392827d0502107c176834526a5042e37d8033096e02ac17a871f1056501c2b3810b212e551a087c0330156025408781c18df60cec13e82d5046e48d4392410f806602ac00d82cf02121bec01984df093a13840558095003619b417a88f310560264a038c891cf256d42b3840f021e27cc28c4095821245c4084803301561bec0f680790a26025424e84df24ca481c337829b0e56161c140815d1756551a0d6c22d1e5d025605586fb035a04240f680790a2600cc0ee801b0e4a09f414082ed05ee24f40f4809503d607041a486ad0d461d6c1ae8bcb1ca50bde00d80330156077403c85130e4a09f414082ed2a8e4d4c4c8927125dd0bb67e28f911f7e1f646a141ad815619b432d810903da01e437d873d0e3e0bb4aa381ed0df602ac32d8079021219b439e871f00660bd44158a6f0a26006c0bc82f72df20bfc19e82fb02ba06b217bc363224a0bda176c0330ea6074c17141ed815600cc00d82cf0df60bb40558033003607b40f882f501320c340c18c88861b3fbc17bc3831ca50b3e167872485db02ac019801b059e2e7208ac32107b20f5408a42cf84fa0262084c109003600cc055827d03ed0abe2e9809882130abc01986fb0156473400d81dd093a04241418c8082130abc08482cf0826551a167c2af2a8e0424055801b00660abc16782fb2df20262167c0ab00661c9437d8a6f10ed0b261dd85bf02b10abe0848725055e0b2417192ff19110b2601982bf83a61d4c64442af815600cc0848725040e006c0d0841b055e3fbc5ce8e5303e20e0a157c0330df602ac08481a108361c94537887117390aae2dc9358853339d46e481431bc90a0e1418e52852b00cc36642839c8209a471642738f8e1d8428d85170b2508c628e806e840f1bec17a42039cee18447394109821200cc0fcc01b03ef238473941df8aee529a0eec47522a6072a0b2cfb9013e3dea084c0ab24ca00cc13e86fb0e4a0bd4537866d1582006c08581cb093a20d43ae90711cf203140b28c89081e042408781dd03e204b4628822105b907761bc8e52821f06ac2ca41098aee043c084832514f905960e5849d17960b8c0f883b91ca5031647980b480df192c2bb4033815600cc037949f0df61a4c53685f10cc648c4b6493171226215cafe84670482081c2b98be280df00cc37d80ab0cc65c74349949d157208e492e4033806601bc28980c520c5037e5ba8423102a107a062c03300de144c01784e101565b247fc93930cda1fa4199406f818a01bcaa340c580de0bb2060c99f0aa901be05580330df61384b6480c10ff61fa44a58fcd00de1d82060c033018213840558ff9018a5b243dc9368818b00cc27080ab01823fe4062831b0e95031605580c101be00cc2708ff90f321bec0b281e90f3607ac0ee923b018a25b40c487e3285606d498b91172b0d059601980c10df613840b287fb0e45) (ReplayFast.packedGroup 6 0x9fca8e89be86c3549413f95188303017430884f3102224cc495940312b6249433f915b08e612c40c0435d925611c21a5c03301561844408883b0036358c41b945b26490cf63b28ca281570afc04f801b01563a2215fc01b1d1102ae00d80ab057e0cf473781c70036397c1a595651ba90d2e71c8049085637c4005c2f104da169442c835102824194456800b11510cf605582bf003639bc72684cb0856138400d8e2304fa010c2428471125a24ac48484430c661c9c37395051be10afe00d8e6f090a139c3088e931cbe0b446f840ab803602ac0fa8e4c815700cc00d8037015639bc02481e71c9a006c13f89bf05420a94a8d8ea0815700cc01b801b057e393400d833d090611c449689091d26388c02192090886375431980aa867b388ca8b8ea0857f006c7374295997656ec65441f38dea07cc3ce41fb9ac656ec6884033806640f20eec6f51c4d00ce41d803303ba07d43f8883b006607740fa81fb1b5a014c70c8dcb1cca10ac72a8e2f0726379a0fdc1dd03f63344399801b044a20443088049099620ec2428471125a242499b84430a4618cc4ea8d62844b024c6db41fb907600cc82f41f589c220040a9827f2a5a17720f9c98d0e6d079e2418535057d077601b883b03ba03647408e830b36399400d842b03cd07c627b816b269250ec04141e79d1236b427b80731c5e1bd447489532692379a0eeccd1217a1ccc00d81dc83c3235ca6d41dd812612146db971712565a2c5fa411189be09fc20787250eca1ca4335904b0dfe1ec44c8831b0221068e41e8ca0833b481c8e687bf239103c664f884518f1039e11180e7109e211c6ba40e7844634744218d18806700cc81e40b182a248ec09182ff0d55026624a80f4807b15a42354033803600cc85f81fb03e600f440097710096054400d81fb04fa078404c86d702465b0204cc04b0ff61fa413e80c50346501c04c81512d8202c429f8bd501e1026617181f101cd00f6019801b03f607cc40097711d8e1fec3f484e104fa42fc0f0803d0e4e067426286fd0346079c85c81ff2652568411b8fe503ba02643568cab1c6a3a8414e8db28133026424e41e785c6039c11e90b6807b006c01981fb03e63b1c0f088012ee21fec3f4827d217e00f432d80c50746068c073841503ea08940c78e8903ce3a0a112c6331d8e063c66884830996010c2219037125e11c439941e783ce0a520fdc27d0cc608fca8c92f72c4e58a416e91d101e507ce13e803303e6481c8e687bf23c907ce01981f303c200dc00d90bf067a103cbb8960f044a1be40fd433d84fa006c17182df046e0bee09195d9057108967178e891d06379c1a888111a0507ee30e8cd103f624ac24284fe83f718740498da31b6e36bc47b8d9c83e700cc00d87d103c207cc6688093090a36dc6d794011b3507d633b8fe5249107ce7328e850086121c62541e7a80e196c24e8a23243215a40d5859083bb11d40ee846b0ad2131a073c0e710a9068e400905081cf1e141b480e68157048c56a40998d4253ec239403380665c7481e4037ad9e189c7324033a07a00cc270827d0e521bfc392865b2a5a111a019d03d03c200cc01b827d0e4a006c33688f32b7609f4392866f093a07746a08d45107a350a01bc1a3207a00dc00d82df28b6412c0f040378e4a19b4062903c806700cc00d8099015656ec01b81e199223a2a01bc439006d02ae4c888f30eae19b4392827d19fa40d43509271015500ce01981a384fa40f20c1c83710620c6c3aa87b0806740f4392866d0cb6026400d8ac105c608f455181a300660c8c0c1904b20e60b7a0c1ce6107060f6c16f40ab88e615fc237409985021c9432d80992886054c53089f8813302ac81e82810e4a006c336866f2a62103c0e58099106e060c551904b03e9060e2078b9c81570a04a9680ab09c25382055d03d01561bfc14087250cda494c262865b0cde006ca98840f013200cc08890ad03f60bec99782b924d611cc28e9186815740f4140872909761c94336865b0cde006ca98840f013200cc5ce4099881e1c9418d87b101560b6ca278183013102ae18d8323081e41cc04cd04b03cd00ce0f0823d1fca5acc0f9864b17c5007e2b39096803702ac00f80990066006c11281f686770d843cb4333899a4c22198c4d50c790c3603b8878825b1aa409641978d52065a17bc4d506d50bb626a957282cf13bc0b341ed899607b20f5c4ef03d5077e03a81de8463008411842d58b662882167c4d5141d0b0e2d787e4857f132c36a40bd89ca02f215bc4e10ee50abe270894a852b178c358428386e216ea129c79320110826024937c840f055410441f9892a2e420f6c487136d07ae216877083bf10ac36941d39076242a0e0c26f0e250686247854e831301cc2b24165890e5cda08ac4f71e99043e1378f4e821702f47db84f51da104263d2968481bf1a2c0c440d781ae394a00fc033003e07e206bc1451bc9025626883f0803f02ac13e8033012a007c3f787f70df6035c42b841701be1d0496f947b05aa03ca06fc01f01ae00cc04a8857040d035e055827d01320aa416f4099803600cc018c8bd1ce5007e04a80ab003e137c90382bf003600cc055801f24ca026200fc0330036025400f810b00f2144c08a401f812a042c40084e101ae02ac0848513003e00c40878ff901bd043e289802f012a1fa4055865b1475)))) (q (q (ReplayFast.packedGroup 6 0x40f402e9257262a0cf49a9437d80262a34124954706be3054145837d0a864e2c5c1437d80260924546835f182a0a2c74282bf1ce63a0470c86a706f6023461a844b18750dee2e185c1167a0ed462a40c78ff2031a1b6c4d51d010afe1248a8d188d073602e93ab24ae4c542be8629039a0382046c641270d004e046801284731d841b680f4811b123c81e899b12ed004eaa3801308b22e0a009c4992a8e004c3348b1d0a7240f45c187a906f202fc36d823920fa47dc8858bf72ace087486a40138932551c0fd903d17061ea400984dd0a864f9c2a284531f1a195400e81271f9a0f0cb7c85d7034a06ac0468a2521a9004e5c187a91b96126400985230a720de4740859b057e1b6c56986e486f30c7c093893880271ea481e835f1f1a16340938fe32df21d7c47e8e81007e166c26a8e191ce63a24114842d002618cc36d898b0dc9004e93392c3002625f215fc6330caa0afa1b7d1e31f190afe26a835f1c323a2c6e582bf045239540f787dd05e2173c1c8800686db42941b5c82310c908c601a823086bf09d470c434bac6e4fec3f3433d8c52468a196c48d1a7e1114815925683f707ec72342db891e25da15fc413057d0b6624a91be85af125408f856f27710afe3f390aa84e74aac5ec41fb813e3a0a0e6c4b510ba1f141398436833b18fcaf2818392fa40dc81141118dfa1bfc4a040d983020444a47883b0176036405d81110302006c41d81fb057e20446b141118176060441d801b02220cb40ce8811030642fc7638249151a315a0c1c01b107603140c084df030620c43e382d8833b0cb400d883b022202ec0c08f831fa2067430a8f350a86481c8f7833d0466092472a90bf18ae0fb44218c2b1166314a0cec01b1fa23e0c41d8181033a200472a83ed1a2240d41198c46822302ec0c0883b00360cb41a5881106d642fc40087fb0222185416d827d0e3a2a741888e8519c235b41af81cd18ae274416b80e686bf3d1422291c71ea50b6e0c088011caa006c41d90bf05b622cc42a8ec728ce33841b78d0306be38021b5c32d0302150c19e432d817620ec06c832d069702ec15f42db90760b6c0734183907635dc42688491a3a060c6ba433d89be4f74a8542bb834254cc54440bb8176060441d801b057607ec3088d6310220a7a15dc61105760cb64088110857702ec00d829f813e3932105d75923ed067641d8d61018a067441e81831abd02ee30881811076006c05d820b03f6358c40881f28417184400d820b10220312111cd3f0e9d082e05d834a83072f7c479866b2a1502ee30881811076006c05d8811030607ec6b141838176204430881118036031641d8d632b7642fc0c140bb8302044441d801b018a07ec05d41a38082002a05dc2252a2e091c03d86610d5218446498d631ab6204c0d180bb067a088a05dc2bb05a60b5ca338cb3188e335c105829f065a073405d433d8c225bbc24c85891a5a01ac58541a383ca10542018366818b0444308883b003603140d190bf0e3a09f441d8d5b067a274483c8c47024e01a4585433d9abe039c16b9467188e3c7466b41a38c22006c0ce841508060d9c112419d90760daa062c83b0302006c062819d048e324a0cecec70339031626f883b0e4a19bc33580c5048e327c0d1833c86d707940c1c18317510d9ea9591f683f75cbc85f90f48223184400d827f03f604441a5c01b03e50b6e4e882e28223006c13f8611022207ee40881fa8223060400d81110d520b6a088c40f04fe0b8c0c0801b09be20ec3b2811113a2039a16dd70d1d410a56270880104fe5434a96877a83030604741809d006606047024195ab6e40ec288418183020a5441d801b057e204430a819483f720ec0fd8d6307d242fca2d8ba917ce0b6a14ac033030238020fac2bb2a8d060601981f5052a0274265801b0302382a14ac033191107d60199134832b358c0fd883707ca06545fe41f3813a382a0c0c22d0156121423840ab80ba2044273861112560604a018925051a19fc4d685f908e500ce0558e83013e02ac723801b015607cc74d8e69085600cc0fa8e591c6637ac1a88485052a39dc02a834b2a2e38741c995651b9d0d2e73b8e591bd638cc1a88e97093a1a0c69e8ced049e5a4a14ac83b2a4a34fc4cc841528b63ba46818ce7108e33d20fac1f50b3d07ce0558e830156006c01b8e8d1bd618747348e9b0c2e01d42d0842b1c661bd42429228815720ec00d80ab102213cc1a5836706da07cc72a83ed052a38ba0f9c1531c5e0a440f98e1905022914a218b7b0cb6298214ac2bb05220a54a2d8d1d19fa0daa1b8c29103e50db61b3834b015600dc7408e650b3610ac717836980ee0da21b5c2bb052250c465d436989e61bd4148836c86cf0d2c721836b069602ac40880331076006c0fa8e5506ce0de435483691cc90d9e41d805d2a4a34fca91841528b60d9a1b5c34b1c860dac1a580ab102200cc41d801b1cca10ac1b88e5506f238bca8b8e5508560f041be96cf06f50df678885a51e1d0dee37a807709e6239c25988d3203e5a7478785111ea90de624e81cb1a8a47fcadd90bf17950dc627989bf006e38bc740828d00ee1bd42cd836da942456a1b5c34b015600cc02e8811107603647178e810dea166c8b543679a3a39541ad8d0301ce0d9c19f8ce086d339542158e851c5e379c02195171c32002cab28dca86c7) (q (ReplayFast.packedGroup 6 0x6c73d8def1d321394b7c92fb0c1610541998ea70f5a5bb416f966110cd0cce19982d1125a397445389650956374a0e8c09303a1095627c8e6101763962013d3c70ad628a400e802720ee4ab2070c41b09321ea486a8827103e095432a80e1023e4bec7ef86952d1d095620d90d5103e209c3d48499148e1b6c08f868f06dd07461a681d1044a09541af8db301c612646d5847f085a36c42cd860b079a13e400d8db5099a2a4c91486ef1b450d7e27c801b1b6a12242668255079a36c42cd9313125a0ffc6d5842d06bd0ffe244848d07fd100e82f88911b450ffe6d893131256166c1e684f9003636d42668da3152e4af212ac4f9003636d42f183f91b5613946ce82551b36048cb4f8da705ee28ca12acd9d00aa139421684f9003636d40b185e3099a02dc01f93791466168403a86ef257a24a44bc88af10ea095438843fb84f6570a0b1c7d10faa058a1fcc48d14e215ac8ce824b0d324bec3c7948c83a313e464440e38d26038c0e843eb84e2368a1bfc60b13320584255895d11561564498837f27550f6e2d086f500ee144413688d3095a239a032c4cd123e21b4032885287a701742b7856b10f90e16453927c85ef09c417b434d87b60d34668809d1bfa0fe4266859b070a398c23f83d3099a0e421ecc39525c654221c2c59b0c1602746fe84e91c2a133469f9525051a38ac37a81bb07b20fac73686b907090fae6f18e2b1a7e0a34a9283612a32394413284ad23290e1671584e91c2a24d4a0a838509fd0f6671586f50c1613a4735848907b20fac09c96ed1ce10d367378cd1013a37f41a68e2a87e31f4445143dfaa4626721edc3f119a202746fe8e2b00ee0d3473786f507f6545c73583db07be096c73143fb9c560d3473784e91ca239b43d382f71bc50fe66c38e68869b01dc26684f900365074978921d1cda398c73481cb0dde10b42728b2e84b709f402e952523f634fc20a823d02420bfc815834d04b6495a1fbca1321a90fc62db827b07e23344715809d00ee37f4a98840f227a5b0c73787c307ee1bd473183db1cd608fc57586c12c4e200a1fbd4591a7d0fc604e827b099a33447158dfd227a01dc73784e90dea0f7c73586c11ce2185c1f58e63085a11fc91483ed8b42378a1f5d3c900ba506c73443df89d216dc24483db1cc605bc1ec43db891210b402a868310a6300c99c8e6887b313349e489991cd2378c0b0955126250e6e2688649257e0e6c48784b12a9d0e6e2688081257d0d4e0a083530b4a0e6a1e8c60b07a10f5625b91688587139c16143d3925a48fc71540b38c2e02ca104c64904110c2e4088370845708ac18543cd89d6139c6d843c9901235821e1c6ef1c4d0ef626784e508ee52d4a5540b1816255921dbd2bd12f256ba1d9c63f0d350e9e31f86e916650e8e9088722873f102c1ff832686eb11b4a0c85c884c7137413193a0860b0c141ba439d8dea0a441cf93b687370d44b7e43978b42166c78643918c165422161c4eb1db108e67478ded2a4237420fdcdc91ca6379405281410d9e38b2045c88f26c9004e009808b1c9502fe95e89068117551c11c81fb017e139c04580131c9e0874722860b13de38fc24682c31b8640f44cc93ab02c215644ae8dde858712340a7804d0246287c2a590b508ae165c014917708dd08e605f81fb0116004c720847f13de38fc727841306ca5ae46e1821d1c9e36046c1818b1c8a182c2e382391c9212643d48d090f4234ba11cc60b156e182c2cd842d09ce11f46888853149a0fdc37686eb0a5e149c8b940bf8026390a045c0131c9e07ec4f795471c8602fc71e8e3f207a137404581f7072209e411c8e108117377c2d28e3d18f6377c03a84dd099e150c161808b053e5704a48897907923922045cddf1c7a022c89f82872d56389a1c8c48d22560a2c63940bf817e551a061d2bd1c4d02fe72184e70722391471f859b0c1640f41cb81f7091e508c4cd80bf12a60a7c0618e10872f3914305847f093234b21c8ce431c7a39147248489262624b476e8a3d1c4d0e3e2409330870b11d41c1c67f24ad0dfe23a931280df165c037859486fb219c1ec885c80df1454037435f918e368a009c35f002627bc3da435f802627bc732434b8a8613741618b88867b123469642bf885a231a009c09f002509de0a790b484834c4c89381d4847301e4246804f08aa114c33881cc843b054c20980c7245e4e2a0c9c48d252a152c0918a710972165c89987ad01e9004e0098e86817f26ac25c86570cd2123c83d805d24ae4c5416b85490a721a5c05f82410471004e15f9547002607ec0c9821d067a39547428e8b1ce615446e5827709ba013c2a182c32742379c9ca8633028202942d685d70fa21c344bc8ff72002024493e83951b5a05840458e88843b064c2ce82be832707ec009954703260d2c7428e8b207a08cc24693ab24ae15bc02e8e551d021f7413b8287182a328410c902d043a4294553434b86da1234740903d0b364eac92b85690cfe3a2c717841305ce0d2c74442e789e64ac4173419383f6004caa3835f1caa3a0413b81931bce0bdc717437b950a54021afce8506da3a0481e859b1d1639cc2098e2f00ee1bbc0f594931d1225e4b7c95af0f5a58c215fc013151a0924aa3835f182a0a2c15f833d8a864e2c74542bf80260df45468249091a3a141af8c1505160afc740837b1876) (ReplayFast.packedGroup 6 0x369c6d182f71b39003602f80090e5e00340498db3091204ac6d8860b067900360498db51b4601dc37a800d1b36369c24791531b420bc45448523099a009c08885491b6243d4188860b0fa2297c5a1405f89f23224032815f0012017c5fa412b891a4f1c2b5919d003a018481486a108aa1d6c25b8a290c0605ec419963525f642ea02fc48d0dd21cbc03b80931b6612244488da1009e09ec4f08db9032236c49e3919d2832018402f9029040a080455583d508a901960af800917ea01dc37484e90e5e13e401380931b62182c032905f047e2994b2c8db9051a516c4088ac703c101960498db100ee1ba42748041037604ac6d8859b0c162aec9bc8064825711646dc812b1b39057e0af800917ea123403b86f505de137c0498db3050612246d88191952e214a013c48f278e15ac030802702f64a1c07a415fae1a0bba004c23b09f2088c0af80d5045a00240c88d87057e0eba198ce97261a387215fc47f085a1ba403b88531d2e39641ca8a851479064627c80d5045a39e472984890322361c73b4191a62624b476e8a3d1c59002611184f902be0354116823b0dd2002421684e9099a361c0c88e971bd60a661ca87311229064623f842d099a182c42983d900ea37b2004c4f90446057c06a822d04761ba42748e79091213346c38e771bca0e5c305931300ea48a449689471dba225c45383311c5a10bc00b84310012379403a860b1b1636242078365099a16dc210827b143e372414c84ab210217344e4834f06aa1f441dc896b05d623fc5408191019108ee11d847f044613e4056842d02be0afc1f086e90932361c54983de87c313e4056842d0dd201dc42984e91b0e396417b8dea857f08ec23f822309f202b4216815f0dd20afc6c38ddd00ea0f7e4298e32857f015423f84f9015a10b4374807710a6103c2748d871bd616845f780b32d7229946e789751c3908ee111815f1c5a13a411d8e53048f0bdc6f2423b89f20354116823b1c2e013c334823f04f622dca7f8ac52be908ee27c80d5045a37942078d871cee1cbc0958e7f11464354512823a825706ec137859b0c1613a43ea9653102225e44bf9025124a407c99985f70256075211dc40f05c20b9411d907d2215057e123815f09f202b46c383af08fe10b426680770dea0afc0f588530b4237aa15fc6f500ee11fc21682be875f11fc2668e351c66182c1ec42bf90a63a5a15cc47f09f202b42668e9f07b2182c6c38e98848f057c3a78e790912361c7168e77262624ac30584cd15764a420afc15f09320ae423f85b7048e15040ae89f31735091e27c80ad1b0e091a15cc4f9015a361cb8682479d3238dc23f842d00ee1bd4429415f8b6e0ae41168619048e0afc73d8e530a825bbc5028dc902be152470b82f106222dba15cc4990e5e13e46c38e7b1cee137c3308455017600741ef8e7e848f5c3473d422384461d3c27c8247006210b404986e909d213346d98395122a1cc46ce424789f200c423f82470572024c27c8da720be29941f596dd19210ae624c847f01261c1c27485b71b4e09e435a96dd12f2260464890011266106c45187a926624c4c86a85591b6220844e34247893213e4049803108fe10b4374872f048e417c0278669047e596413d8da308aa2b1403b84b70572214c1f083e30c0e36c2123c09309f200c402a847f085a368c274826f2dba324422c8d9d12ea366a111c74f044613342db84f9117a11fc0498db509be36cc1ec86171922142c82f88fb045e044c32692e90c6647d4b4c815c8447126427c88bd08fe024c6da85412dde2814b86905f1b3615246d383112e2107461a681d1048e07cc1a6822303a10afe0a58e5284470aa41118247857e091c21993c92a4a3a6c273899902c238e46f883af05ee375472f81212d3d10ce19984331cf910d603b8852886711fc2168e39082f01dc3778852848f091c9e48e9b133205847528df1075e49cc6ea43af8c16139c4ae855906df12349d54247848e142c7524247848e0cce6c38e9a848f166c30584e71cfa015423f842d099a3a9426f8e231be238e4020807503760ccc750822f06de397c123814505a20e4c7548dd5083601348fa863321c255c445d88c11186028c8009617203e2204998828d0b9601c42ac82df0a46044c1d7436f9c4606ec020859b0c16139c02a847f085a13341b78161082e24b44a984710bee3aa440784238fee5b5a20bc075114e21ac25580a304ee37521b7c40f2eae26fc15293d48667178c02a842d09f2198405d89cd2d32397c1c985411ba90b3e273860b29990afea0e92f106660dbc15e8489057e39dc7198deb09ca44f417b827b1cb10afea0e84cd09ce182c2cd9313125a251c76e913d04f6105c1678e29057e394a20bcddd147a378215ed21d283a39e46f68e3509ca0bdc15e913c86df0ccc4d78161140200a49789327222250741b783ff082e38744488e32882f01d4244860b262624b44a388a7059e12ac21084171c51108624493131256133437788912926385a20bcdc1137625921ffcddb112237721b7c333243a2804028801d0052507470f835f9cf237b471a842d09ca0bdcb7c89751cb62afc6e84333940201649789327283a13e400d83331cf637bc74c84e508fe44f4b59860b04f6556c72e82d11d4d0cce90e84f900363a7c24489af02c2280401492f1264e4444a0e82a909f2))) (q (ReplayFast.packedGroup 6 0x25c44ef8e7f017639da010c74f00ca008412e8ea51cfa133c14196e11b0e150c74d9015065a37c2141cea11d4a388c4488e3884bb008403284dd0506458c2a88d870a8644ac5a484750cba097471b8e9f1cf6374c74c8def00ee1bd41ca8683085a01547e6803f0b4a029448a891d1f86436c435813904a2096409a425d8a8613e46c384cf0dd20b6c188825d1bda4054196d60712f10c463748e9704bb09741ca42db89ba150c5a4865d2256361c2a891631cee37246f28fcd202a169486d89790272054c7fb811721d24192141cd872aca0a0c74f8e7b1c42374c6f78395085a01540528915061a38da141d56509d2133c141842d00aa0cc416d8e1f1ba237b402085a5014a466c71a42db80aa11fc37484cf261a0f640b38ddb0bce01d434242839c2e39e44488e2c816b22e44bc402180ca008405a83091c4502d673e805509ca10b475284cf00ca01046c38ae31d3637546f880a50b4a466c71c40218612008473d8e21085a01549f38ae30caa19946e98def1f9a436c0a98e5d0c2638da010c4e909ba133c374854327ce126457186330caa19942298fcd0042436c2eb81530fa20a24385897912fa400445f828308fe4cc42ac858f0a4216340d5834b01690a0e70b8e2d1b920e1c729406580ca39d47498e8f05060b6c2858e1a85b739d47478395122a233427c80ad045e19343198d871d1a38c48e382bb13d63a52141c3951236256c27c80ad08fe276c74883d90dd257c40b3828d29f23a342f381eb1c610196141866109f239d47498e31015a545c70d80651d1a02ec74a91e11cae0aec4678917296e19fc24c955c857714446f4428393b63a440328e7508fe3a4c27c80ad1d1a0a0c2388e950836228c86a899d144a4c92141c6e91256581c6f4406589f239d47498d870159017e11d800900be0a0c032415f89d23f62032c32d00f20aec032815e8507017c141832c858737d46fb88911c0d0a5e70e95791c650a0e3838065091e0a5c0f992570cfe1c1c27c84e901aa37d45068df72a865052032c48f24ae1a4434b807903424c844e1829709ba0174a929523082a090c38284b5174a17741d68ca480bf017c7488b810506549420a9273091a488c92b806502b90a0e9e48b8080bf017403c84f91d26035470195251a7e38c414682c31c36013c02f848d05060dd202fc4151a7e123c3349257275652fca7f857d00bd0b0e274889104de3a3ca0a848f070508ee004823b058642f404982db09f236ac6db8db5085a01547638c891b42544c8898d9b1b4e368c3098d9c85b7133c04984f91b5636dc3748da305b6417c1848db3072a245476e91a485b713e46d58c892a26366c01f8055085a133c9868db327ce18cc9bc877c8587002411d809329fa36ba11dc009047642f426e82c305b6133c0498db71b6236ac216847f00aa150c6ce80750b4a1a145f783571b66184448a849927ce324499884530caa19941a5855900424aa216dd0bd012636dc6d88db51b5611fca4794b91b663244308881107b2128c0b3423b8586002427c823b217a322404982251b621ba4246912b1b4245846cd84450c664a5c00e84dd099e066c6ce8da704f25c7c4bc897d2a0622fc00c8c9c8477024c85e8db5040b4a5c24685ff0889066e0a9954d172d064e8ff94390fee0eea004c009032608140cd84f90036238421684e52a8e4c9c88896f91c960c7c6ef823b02f2389c1768e3d073e4f5211dcddf00ea13e400d8e4b08fe10b472383c310a5088e027939522f615e422a41d98932457c228419b801238fc1028193001201e426684f92a8e07dc14f842d08fe377c03a85a10446392c3748bef29220d5c0ec86171c9224547238e4f0932541ca7c817d25de05e4bac87a908b2438c2ac8a07003a049c0cd86088447377c2d084f92a8e01e426684df0446391c97787b7003a4a0c5fd81eb1c4d088e23f84e5099a182c1ec8e492dde150429182bf07a1076623f842d099a182c42983d91c92126454941938326002471f4193801208141118193292a17f46ef8e4709ce0dfa0c9c48d275615bca4a805d10fa017481681230a9612349d5856f292a13e400d928f0026064c30b81d91c7a1f6411d422385b6088a167ce4d0156391a15fc5b70c3d088eace805d04464bbc27c87070b6e004c41d86170faa34fc2469257265e1d5c3ad88031ac10a0e026848d0a96495c8158456847716dc1e442239c960174977805d00f216dc2469257275615a411192372cea4cbc816422389be1bfc8f389fc840b002419541d18fa216fa0c8c3e701bd04ae14e915a81eb0fe4095400d949e5a64335925280130d340e8800d001203d41028191091a4eac2b7949500ba21f20c8c48d2756156492b867f292a1cbc2db8d3f13320a340b08065032257ec4c28987114e255c1678dcf095637aa0c8c99902c213a40c8860b1d31019669f807906c24cbc39d8064840b12349d5856f292a01742a5887d2a4a049c0ec41e1899a542207ac4e90e5e027469f828d091a525492b867f01ea37ec6fb96d11c0a1bd42cd942312a62564466895b071a57ec6fa91531c1103d624692571a7e0a8402e92ed01ea16dc97d841500bf017c0ae81b683233a646f7895d1ba5057e04e8e0880cb59d491b405f891a01342a5927308ae40ac33482892a31003627c8c8900be0194006412b804e04aa032c4e90126) (q (ReplayFast.packedGroup 6 0x10ac45c85a5120e24ac1ab844308e2245431989011d29068627c90bd0e5a024c33e82250062367402191db1b661ba424284cb085601d42d095950e62077c5f78907122a366c30b84412662048caeb8db8816b002c004842b016a02740d08e9303e638e49e495250c3a37c411e82ed2c52397a0d0cd3f051a121421586e90342081415782b79bd610d46ee42af8dd213a4265842b00ea168442992d9074e2e3474b420588564f240fb8dd91246408a0d0c6e9099610ac70181a12792241c7468de9204648e45c68e8e83ef4f24a4c8e068343380c9e48e8d117237a205ac009090a10ac27c872d012619f411290bd0dd202d46d8885300ee368a05ac6e91b3a01d42d081df074e366cb248db28017002405a800b013a08b40d08e931c4639f4199860b07790686242842b0dd2068470d8d8704090686242842b2b16406c1378907206e24bc71895952626361c6f540b58012121405a809d1a7e0a340d096df1c45068669f828d090a10ac37481a103ee386c102ce0f086a38720fbd01b259a40dc3f98e3083434f24a4c82c2816b0024005c4f920be024c112958b04de368a004c00b1c7e0adc00584f90012137405a801b03420abc8b1954703ee0814725842d09ca377c723915d099e169432e8fcd21b6389c09c815327de38f2157c00b056e002405a84f90036392c7089547264e4444b7c854325f609cc72488911c4d09ce3d789d8840b01e42d594f9097e0d620d0c4f90036266c5fd8e4b1c4e22442ce8e10820f137452040b580120adc00584f9040a041caa3829f03ee02d47638e4a816b11fc21684e9099e1ba41678e470a86405405a8dde820f081400482b70016041c0d08e4a820f01748b1804f00f2498c903853d25ce131c990960513720c7c191810704e5081600482b7001613e416d82052a8e0a7c0fb8e111c9610b402a82af0bfa0bbc723854323de377c71e94111c4d0bbe8898e3d1c4e184c6ef420585b6081472542db89ba13e42679547053e384427486e90342390423f930d1c920b3c723854327ce18cc32a86651bbe3f34b0385d712f24f7a167c35922b253e44078559051a453c7dd933083430a7c27c9547099e1c1c9e48e4703422fec0098489059e11c20d0c4f92a8e4f247238ddf1332058469f828d091e270c0d092570bfa19fc05295fb130a229c1e540098016002472242b780160caa131c153093d07363c5865f039904ae37a812a81c314442d2919280cb150c26e92832e362e22005c00b00120194070913509f2006c73684cf283a48749788de31cc639ac0e58e6900ea169421684e51c561bbc44892291c2a18445178e7081c3002c0048cd100cb0194070941d0e9e13e400d8a01003a444490e84dd0a864e8483f915709821c0c38081db0bae054c9498781145e2012070cb81017b13e400d8e9113b6507490e92f11cea3a3c746842d09ca11fc6f48e31112201d42d286ef1c3648a43088a2f1d29019627c8065191213e400d82ef099e42f42a18263017a024c6d88dab1b3a10b423f85a501c20adc6d186ef257a25e480a42b79b6613e420140e181c21264ae98c90855f1544ab242638a8613e400d82ef099e13742f185ab2a264a1424f813902a6024c6d58d9d1b3628cc6d3842d00aa1bbc138839320be013c8b18263214625e40b0825d9fee4094b72406589f2322427c80e3217a137400d80931b661224a7e9161252e123422285431b3600740278c8b14e211b40cd846f20be15bcbb8917726a208bc1789421268e3072010cdc11b8a558c6eb400b8012002c01080648477054c5d0420789c201e42d582b72d6a4ed43db843724a605fc29b88328043399c89a8e6f09f20084735823b1cda13841038e691bc60abc7318ad9085a01541ca8dc7122a029471591c7061a0972157cde30b4a549469f8999082a049c715828d02c2415425786f51b8e39440528351026e22b44ad88d322b60e3412ece710e9a3852103c0790b5625bc103423b9cd613a426786e9040e39a46f180750b4a52447319525133210540938e2b20aa12bc44883b11dd2394470a93ef06a208f44e580691459081e9e483591cc6203c0b3402189f200846c39303006639c208bc40f04fe054ca8a88012a320efc1039074804300842078153095e06cc093817706cd00867378e6d1ca2361c7348de30b4a008423a847f1cc634fc05d919127560a34738867f0ab2204430887388043361c73485a500ea39bc37484cf022e398c216960717de25e430880211ce2385420d88a321aa08fc50941179b0e39a47378d3f01761254a2d8e711022351205dc41b00ba4f24a9295230f56480a032c00b19a1017e2a38ad702a2591491d8a5d2d7a048c0ed930113221fc42c882af24321194ad84021899e09e4b2e95a907e239c2005c0090476017c03280210e9e3b1c05d8e7d1c4610b40208d870a86559474d91ef1baa37c472f800b1c7102ee76380bb085a01546c38543291e55948f7825d0506045c70794b9238e389208bc3951232255c48d8873122a2334341854308fe137427c88fb045e044c32686c30c661e54a5c84510b22045c2ac82db1bba471c6f942db89d216942888e3b0c225a0a141ce1f1ba238d46f686131cb5097672c8dcf1c3a38cc3098dea81773b1c70b8041017639e411785432aca47bc6e48de51ca60bc471686bd0376539428840bb89f2) (ReplayFast.packedGroup 6 0x13846d186f51b3a042482f93b52d6a1d340bd8175192204be41996b3142e1eda084c22f04da051a07ccdb52226369c27c801b08561aa40fc8dab00aa03e46d095651b3612846d140cf89f2322409780090016010c26584f9012608940848db30c7e408c487890d130220340f08da30dde45b4385826504e21f44bb8953102a612bcaac8d9b2a5e044c9bc80ce83c3024c6d985e309f2417c3288a328213089404985ab0bc6010c24284cb085613e41818c9103c2417c11f89b51b4658a403b86ef2ee20fac3eb91490e2218cc323863912f240040fc8dab09ca4cc4a5b88930ab219fc30186dd1056042411e41e1890a132c324901b121e26045b38a32825f13e464480090016024c0fb82051b56476c6d9823f2c520024005809309f208146d591db1b6607842748043090a132c21597711b460facaba86470c7204bc4bc92bd047b12144bc90012662143c6cd8d7b1af236749bc814106a216a480380dc825f56a4b2e88c481bb010c24284cb12f225f44c08ff7200240dc499812f2662110406e84fe840b024c0f08d9b0dd2010c24284cb09f207e46d9863f2046597c102890f121a0994bb88981101a054c20784af0e16044c3e89379077e5564067c2eb019d081637480430c7e408cb2f890f120e26047fb870b07160ddcb5a81611b3a4de409741f78dd2121426584f920be192480d958b0abe243c13297711302054c20784af0e161f44b0c85da83c3024c0f08dab23b636ccab2823f03ee103c13d95312d8659643f6945883ef024c6d18dab23b636cc11f8d9d09f25dc41a896450246414458280691849078604986e9099659246d9863f2046243c4c0870b0fa259120d0c1bb02c9058e48a9330817b09b446540b39b0e08b2028c05d13320f4c43e846d08e618bc34540318b424af2005c00909f2002c00d8043090a132c01882a9013a2804a0e910b045a05840bb8179017a48740288e7b1d3237bc272860b0b3654846e980b30886241c80089252c0e52dc2fb86e70e9102ce02c863315524dba028c2a9221605e4a0e848500a2408c31f9037125e4c4c73b8e331bd6139403b86ef0b422cca028d21d1402014400e8029283a0d7c15e8e1e806313e464484f90016006c00484850856024c85e8db5006236c420b8da2806313e400d80931b6a42f426585e302c600c46d990230c7e243c4c0870b0dde28ca018d0bd09f2006c6da8163293e4e046d58c910c2e0ef46b08da12ca22022005c009087613e40058031013a0ae405981f31d26361c30e8e9b03c23a840d0849d1be2182c24295f31baa048cb4f8e391cbe0b441a88ea9083606d47748cea83433a4c0f08d871d36010c24284cb00ba54944cc952302c20684b6d8ea904b6079c71141e19b0e3a6c2cd860b090a10ec27c81811d522e4c0f08e5f03ae37520f0c41b055d02ce04e8485099610ac27482bb03ee02cc1168d3f1bee0a3403b86f510a63814ad5867f1bb2168496c40b39b0e132c05981e1040a37ac6f28ded0b3607aa102c6f500ee13e421d849d09d2010c24284cb0856168439881df1126245449689070882148c10281eb266237442ac81230b1d08161c88e7683c30ebc71640b389d21214265842b00ba5494a9181a101660784496892b1212081490491cf047a1bd439882b6847b383c12d8dc083ef027415d84e9085608f41168df700ee1bd40fb96d11c0a166c46b89532b7907de11686a903ed08f66c3951706c613a424284cb085608f46f58ddd0c16166c03b95e8847b13e421d818109d21214265842b00ea08f437a885305850b6e1a8970925ad0b0e70e83db1cb108f62d08e291c6638ec0a2860b047a26f445142bb890a132c2158e0305763a3c1618e311bd21bd474688b90b4a24ac0f584711cea3a5402e82cfaa4a548c0d042c3a79253e473a828d0d0650a471842bb89d2010c24284cb087613e4a8b8e1b1c62361c74681811d2a37a437a8077085622e42d289071252110c46a8633057627aa15cc485099610ac7528e911c1213a416182b91cf64f2474c8def1c6e182c2cd80752bd10b0e6f78ea51c6e1bd42748485099610ac0ef87311ba624b4b8b8ea70836361c157c123133a05dc0da423da03e0e62102c7171d2d068618e831f031f1eb4b3440318016002424284cb09f2024c33e8225217a1cb46da8031031e324430b94012e2e366c496812312122864bb882d11b39063e04984f90cfa09f4242883b083649dc16f823705f6081207cc27d1b66063c11f953725ee0b7402591d2806342f411284f9012619f424284cb20be03e46d989e50c8a08bc8e789950062243c48690370cfe21cc80f892f0d8a4c4cb8b87951b6236e44d4856b08362f8c6ce8867024e5bb42d087d10b2204e486f40f9a17a13e482f80931af21cb4112867d00861214265843b08560684648861728025c5c0c08d9b125a24ac2f19649024624248008d9d1b562c2c220844326621cc431d80f90de6094a0d0c72d044a132c27c81a0840b366c4288d9c83432e4cbb88d9d07b6368a05ac27d047e4a8433188b68017002400580b503420274116820508663a4a102c22d0012121421586e9040a361c15b86e909d21214265842b00ea1684398885317de2ccc1d389151cee3a5c0598633296e08fc4934205845a002473a91db1c623a3c03b823f1b0e3a346f491db1d1e1ba402184850996))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0678bcb1cbd033e3fa84f90036218c40780bd03f601543a68c630506504cabe40bd9c663a5c73b86f502cd02ee0a8960d0b124ba2059c01b2a2e06049818e9d1d5238ec71280770dea045c73080e11be502ae15293248113014427c801b090a132c21d842b011202cc05e80bb1332058469f82a100ba4bb427c801b2a4a4bec11d8415036e04e40558e9b1cbe375471c8ea91be211c42d280a5101502ae27c801b0c3a02ac0c08e9c815702ac71d8dd7019e37ca05ec4f90036132c0798e0b1bee381c69f874d052a0a346fa80bd1bf503ce02e801b059d02ce27c801b099602cc0fc80bb9c0a382c70680ab815611c2059c05d09c213e400d87f51a7e0a8405984732c8a0f4a059d0290e761c8a044c05109f2132c21d842b030202242708079092a0734631408989f2006c30e8e0d1d3a3aa471d952506c21bd469f8df32a32095414682650211014604e80b309f2006c103402180be002c00480f9013a10ec27c8051045a022401080bb093a02ec03c848509963a6473d8e9f1bde169406e8ea51402444499396f9003a00ac71b92fb095e01bc72e835b06920d445818069184103760f58e36817748747e38485099610ac74c8e7b1ba63a946f780750b4a02ec11f80f31c6e3a9c37a9732817737bc0528e990b4a01d402a8ea50086132c2158e2110b638da010c08900a208b424284cb0856008405d84e701ba057c0f08a2f03c6408c0f689070c2237ccabf8e3a83c7139c6f68e350eb201d42d286ef245107862158ea12dc2408c48395031be1057e37484e700861214265843b085613e40af91db1ba237b403a85a52c0e02945f783571252241c3ac8915115e110499885230bd64e2c93e8141242d057e265842b1bca39e4a828121920e408a06ec4f908761274242936f084e34da05dc0431d2e39dc8ed8e9b1c661bbc3288b3f14b23872010c4850996487405d823f01ba008473e96e101e627341068df08043037405d823f09f2487447e8485099610ac07993e303f600846ee8de11be609c466a847080431ba427c80750b4a581c5f789790c22078c01089031c75037605d823f09f2487447e8d911b26273c6e78e771c6603cc74e8deb01ba4f8c72c40dd814a1ba40218485099610ac138814106a24524b2e93ef0c8e18e406e85a72c0102ee27c921d11fa1214265842b01760484711901b03c237c2090c6e9090a04840af8ddb0a1a37720afc6e900861214265842b00ea1694b038bef06ae241c30889150882406c99885231b7e38942f5938b13fe5642090c4cb0856379470b95052bed02ee70e89cf0a1a38ca044c051011208b2028c0510176382402e84cb08565074a9295231332057c18e841525f605840db81391d32374c6f78e371d4a033e37a95908177014405d81211c1102ee02880bb1c120174a0e95252a460c7411d8e5d1d3238846e98def1c6e504475240bb80a255947044051899610ac06780bb00a207dc7028e0709ce408c0f6941d1a7e243c48381f31bee0a344ad92bd0bce453a0fbc05d099610aca0e95252a46266430e831d082a4bec0b081b7095e04e40fb8dd52dc237c4ac88e9a83ef010c24286e903ee07f46ee8ded0d0e37820fec4cb085601d4a828f21120e408c6e841f79c663a5c3438e58817734fc150828d00ba4bb4a0e8485099610ac05d86e903ee21f418f809883ef1874a929191092a4bec3d7867f0b2e1cd4291959b130901460258121283a01e402841218a8e048205dce0b2dc237c474d80bb2a0a0d744e6412180ba5494a91815102420c743ef40cf80861214265842b03fa033ca0e8d3f2a4a07dc14686e9040a4dbc58d8443024e243c48384af11a6129c14b88b907fd0816a928415133205cc69f82a100ba4bb47ef8495024e329425783ad036d07f606781f9aa4a054499e41f7899610ac30e8e231be23a6c80d81e18b4a02fe05f8e3881f3027407c415786a209c425440f980be002c0048043090a132c07c8d87045a382402e85fb283a34fc4cc92c903e637dc6ec86e903c236f49e08dfb1dd2055c0a096e283c337641468df705fe0784132827b05a637ec774835104be339c81290031edd078617f804b03fa54d40e18633229209c46fd81551632102452b40f980be00246c380cf808612141168e09283a2d6c7058a0d2ae9017e067800b001213e40498c891b6235ec6bc83cd00861214265843b085613e407c8db5003636dc0f08db303ee1d346dc847110221844496892b07b224244928dab0882110c02f86351b36367403a85a507ea29ec2fb8529127e24120fbc43b03c236cc2658da108525604322841b052a243c82a8da71186366c1c38da283c313e40c093031b7103e66d883cd008603e46d981ed0c2236e410e8da71b460fac3778b3e828f08bc13c814681f336c41e680f8828f0bc410440f9890a132c21584f91b461bbc07c905f047e58a46d38271028e324423887d7288d051e6d38da322fe0a346ce810980ee169499f40f98dde010c242864904de4522079c41b07ee228a067c0cf0016002427c8093191213e46da801b1b6e13842d58043090a132c21d842b222603e46d981091b56127402a89e5072a1a0c82f89151236247413e890910e6220c22084430a4618cc9df91010bae50149bc8d9d0ff601d443585970372044c0938071044e03ca084c4f9003636cc8898da71b6e) (q (ReplayFast.packedGroup 6 0x100e1fc890687ff4af41964019865a11ec17d808f066613c4269842b00a60cc40698019041659441ae43f9897213c4269842b110a400495e86b708be19fc2f796470e8508f64128745179a59ec82187ad2b0500c611e80311bb10fde37783cc85eb0bd4537818c81830ce4060407f84e201fc17b43f59076004a108c01d0052084493543f18c8208bc1378ffe80330d442d2827109ea02940a0881d27de22b400c9214854f103c13d811b054d0dfe25c84f106fd0fae25c84c900862d7473a844309e2241c484900106ff0dfc1f3d2470d6d0f86137965a87bf103c13d962f054d0f6e7138e451c82377c71e84f105ed0f660a7933487af1f5438542a785be0b8c15396b287ab09ac19643d1a526177a1e6c2710fae259a1e5c641079309bc87043c5a03e280a1e1c041007e36fa1e0c13f06610efe2db800906790ef63208041045e2322069c26f01a50eee23c92e081b3178c06c42318ca6574200fc5b1003d00be017823086eb0dd42e943b9a94a006a1d8cffb00350ebe24c87ca81a701d406943ad89aa40721d3c0771f1d0e7637496e08733135488f4397ae160cb2176ce2b1ca20bb46f1439185ee0d72123c2471cf50e3685f88310f8e175a123ce53048e38b21c5c4d503110e1e34196fe87072194512886686ff221c48a934c86ef13448ea400d89be00320f7c1ef0ea20d721bac4db003509b631f84d31dba2424b20843f0fa2586a08ac26d02290a4e149829d1c4d04560dd811486db024471f400980120db21b4c009078107be00481ee86cf0024546436580123c421b1c0090e310d860048a9a86bf00247e8435d801239521abc0091b190d360048e88869700246c7433d80123a1a199c0091c010cc60048de6865b0024717432b80123a2a191c0090c410c760048f8286230024740430d80123f2217dc0091d050bbe0048fa485d700247cb42dd80123e7a168c0091f410b3e0048eea858f00246e542c380123e9a15ec0091efd0aee0048f128573002479b42b780123c22157c0091e1d0a7e0048f04852f0024799428380123f4a12dc0091eb1095e0048f6284ab00247ae424180123d9a11ec0091e3508b60048e72844b00247a8420d80123d52105c0091c3108260048e64840f0024721420580123a12101c0091b5907f62ee90bf1a6507de31f81f683f7024472041f788561ba426981f7204507e60488e4a83ef243c4838981112659042cc9642828f134c0a341378b4a05ac8d08009014a04c409b8141069e53cc72a41f3801204e46f380a502d6468440e41ed801204e44908de683cf198c33d405189c201420f1c16d083612dc234400b8b4a002a0f0c16b2b2107761f1821a83af377c1358ddc83ab4d849ad41cd84e240820b6c41b1791041e0aa810681e7086c079415f90de2d9a08bcff7204a0f14a2a407d86a209c437788cd188601f412f4109880e52a41c340f9a7da530ca0540f38c0e18242d885b3044503ae2d895ac81c30d4409a40df803a2062067c269073902f62cd836881772084a1a40b382a241542a381232aca012c52e80eb035e00d41eb80de813f09a437a81088013027c004409d842a2f62049c82527690226446914e80bf241c4c940338dde4af4a67400b82d61aca004c089013a002c004843b09f237e44f7805f0066393a02fc00b09f200244f7801b1c9a022472384e700be132c21587f51bbe01d42d280930bb6148c9f480a9920e0774449409380160224723805f013a37e427c800913de377c00d8e4d099610ac09c815102a617f471e80a50d9e389a044c093013a017c005800909f237e46d289ef02f20d64a7c801b2eb2439a02fc00b09f2551c005800909f2017c0448e4513de002c7238e4f0012121427c801b1c9a5c5c495968b1c4d0226005805f1c9e00240218485099613e472289ef207a53e400d81792792393472084e92e2e5004496892b0bfa2424800812308824cc4aec81b50a46156410583450b21017e00580090112391402f8e470c16166c054841317265ae45fd85fd0b8e302a054c00b09f2006c14f859b0c1613a40048485099638f40eb85fd024602a472083d917f6250c3d4859b0c16010c24285a30a464c6c2ac9331122a24644a38957260a0752054c00b001212142cd860b1c7a0a7c2748d831b0213e481e8043099610ac22d899902c2250c6ef85a300ea14ac2929509048248a4496892b0fa61bc4453892512d649f42fa893f0152158a02fc00b09f240f4004848502f205f49eb9759214a048c02f40898016002427c89ee80bf39146ef8d511b8501463fa94830e5254b42eb862b14c10086b1f870c8017017c00580090042027427c80510036022447e822d00861214265843b085602cc24e80bb017a39f474d8ea11d520154238861103ce24ac7118e3915b209f403b8dd518fe37c4052950504ae21a205ec4f900360144215843b0996022411688fd0166121424e80bb01e602f406780e100aa0f64a428611122a37cc71d85a5247d038627c8e2d1cfe080c6f280770dea05b2067ce350eb201dc37a816d1bd902f60218485099610ac7198e9d1d2e373c73b80bd019e038403b86f500aa0f64341884304fa246c48e8fc31bd621cc052940510ea094464140f389f2006c215843b099623f40598ad681c30b1c74b40cf9d2e39dc4f28e1c817713e400d87f508360874433886323fe) (ReplayFast.packedGroup 6 0x704196423780360cf4105835d04f2048c91d85472c8a512c3e8859708ea564a09ac03d11ba002a016c00b007a0a0c198801b067a0824091832d0dde00b418885a1015e0d741b4827106a20bdc09a84f1122208b4a4f821e815f053c207811b07f606c40bd96b2805b012c0918151247620542a395e103b61f7c01480af054608dcaa99053047a264434e802c85074184104842b003600f400582fb27220cf427a83310b4a0a0c1ae807b01660da49f7832c85070cc417d84f500360cf49c8800b007a048c0a7805305060c449a0832b0faa0a9c105832d0c92010c21580d300da232214bc6ef06590a0e03d80b284b7151c227403daec20ee401e415782ae0bda0e0c351038100f601e8c0504b650f40478e091c0e37fc811848702eb241c484900102e9096e62d8c0484af18fc1fb42518972141a01ec3b9011e38241998e0504a2381c01e9023120e13d4269842b0b36095a128cc5b0665087e10f833c841b10ac2689188835b1784748407d9c96408c72440198ab22852005c3b9001639b4005801900635d8403d82092eaa316c2838e6b096e1424a1e816d1cc638ac10490eb1cce39c43ea84f1085a24ec1de8e1507be0bb200cc00b1cd20064005836c8033006403e8031001643ac284943d0a0e11d426484b91cd6024e731842d1cce166c27a80531c56231c4438915071e4f8433f8a6d0e861d0414682a301064bec0b085eb036a103c16983390f4e2acc64b407d80160822018c00b18b6082200cd7610017002c6e9803100fa0064005809321d63a44904890712124004283837f029350f473d4093890e3a7a03ec00b1ba600c400c800b02923a7c74c81f909ea121c02990eb1d2250f4283859b241239ec25c8907110a400422f86b70cfe1d0c536828d05464bec04181610bd606bc09c8c0a8063316c00cc33d001700c4005801900fa141ca1e85091ba2372423a805f80be408a03ecc5b00630b1c00cc0310032002c03e8093035a12442b5919d208229c4125867f041a408c31f8487121e4bec43985950f2a1afa106c5b71bda16840a1926b25f62e1c2c78595197a1eb419f8ea324e21f549b7869a835b06b481189072002121c048820d1c82117c2ac8ddf057e1684a90863102c21134109420da046241c800890f13022424243863f09a6141c25b850906fe05b473f83d70dde38b20d6cc412412241c800890902ea39e2049d43d0126408c48390011212121c875850706fe39d2049d0eb1d1d01f60058031003201f4a1e80932412241c8008909011e37fc0bac37f0a0d024e243847b011e3cc203ec08f007b43ac70140318032002c04980310ad6279c01e824b00fa06b40488175053e16840a19521076605843ea844d1c9d06b6904890d203e14b426982bb0b42050ca9085cf02c21f54226828280fb15ac2db8475090e410415d92fb24d616840a1858f0b2a2e1c65e87ad067e0a0c93887d52c7e1a6a01ec56b085e023c14b8dd90b42050ca9083b302c21f5422682b88063002c00c8093039600c41168091007a01f40bac5b706620d8c2d0820c807b4824486901f0a5a134c15d884b0b4200f2018d209120e023c269842b035a13c4018409384a23014188856b0496279c26980932d6a05840ba82050122408c31f890f120e4bec19389811fee0cac1988207082a029425781b706ba04e43eb8b4b02610946116831109a6010c215805300e616ac10290230c7e243c483832d1302221480086ef0662117c052855910d218140b0936504a21c3a10fd0230409006662d801913dd01f6269842b09e211ec904890701220a7c2d092bd04b5006662d801880bf241c484900106fd006600c800b180a14b42db84d3293e4e04116832b08f61f54904890d203e0cc41b196ae8033316c188800b0e5e301440a8303043e0cac116847b09e20d5c1a586a909a6010c2158053065a1bbc19880a501a6082c11f962906ba050413883cd00fa0d449f783a70c8e18e448a85a90b4e06f48c686b68017002c6e7800b00320ffc6e6859b09ea134c2158dd12046241c95e8dc08017017c59480190016017c1ff8e8d0842134c2848507287a11d425c8e7724123a5c278890f120e18fc4c0888520021adc33f874314da38cc14682a325f61bbc9b283d702c2463c74e43c7808639247278213090e0f1a02fc00b07fe006402f83f8818702442cd84f509a610ac72490230186241a02fc59b09ea134c215850908ea482402f8907257a37721fcce8f2046241c283943d1cea0fe471843ff98b6002a12bd2bd1bed002e163800b05f5083642887d5076500f60a1918110a1002e0488019001613d4269842b040a408c48383110b360ffa005c01909ea134c2158073001639141fa852d0b36393c3ea860d25f21bbc12d400b89ea002c01e405f82d6548201ec4d308560c442cd920907fe241a005c4d3085611d423d822d0d26087c01e8a6d0dce443c3d286db0c66199c00589a500bd002e27a82af04ae002c1064019812243ac00c4429a966390200cc2c70032081c21482fa885f121c6b5442989a610ac1168429040a0cb4811890709ea134c21586ef2a060cc2214c4f50d26125410f803d065a0cc453686ef02d61c04ac881390a01006687580188843023c7024019858e11ec22d820705f60064102849d2046241c800845f065a13c4269842b257a17946964417a046))) (q (ReplayFast.packedGroup 6 0x12ac0cc803f072a245444b80cb11f6148c903820a81270d7419684070a16082a030c0610411022627b80890105018662d80b109b639b4061800b1cde12dc2db8e6b0192398c2b58a290126180c0bd875b00c202b2064c4c900e60fb4a4840c3801639bc23a849b092239ac7318f4b1c5502c60058073041239bc02994a51cda13540588475093612447358e6307da1a12058c50304110186248904100c215ac514860307ca20ccb1a926f2175022e14e808b0c4902be2cd94ca815b1244820801d233a15ac0499635279e26246634093a53e11b2033c49721fd01963748b9880bf0ccc19e80d5069900ce1a680ad0459008603c80668017002ca45801b00420cf2018c54b0246013424c82732402163c2b695b525a6100425b915f0a6220ac0804021a0c2002c02f802101ea0cc4116842d09e2015c01983110012168405883310016017c01080f5045a015c019831109e2030c19882c70016017c01080f5045a015c0198311015e017c2078331058e0294005802101ea08b402b803306c60c442d0800909e210b4018820500e6013c13d832d0dde231c4948915115e04c40b0838f0ab2092c30281b50b6216cc08f917b2d664fc2019c0f5045a10b400d84dd2a2616ac2a19285058e098c196835d0726082c895916302da2014019832a8063002c02f802101ea12649c0822d06560194049804d0a964b4c2008123240212dc2cb8ab10061024e18884f106620b1c061840f012602be10582170659024e03d823f04f62e72032c4dd0a864a140328033839e1b42010c00b004202bc019805f06220cc417d84f50126030c2a5848d009a115c0919295029e287c13b830500524fe433a40938016017c010805305f613d4198816b006602bc188848d14e20b1c1b184ab11563fdc445894501062724146832b083645fcb1b82df01860ed413d9347036d008602f809300160084057831100120cc41168365085a015c058c0b101870d7417b832c8163287c13b820b01460cb4020919a812702bc0108092815f00cc005805f00f613742a180af009a48ec94a81230aa20544af087e113e200bc95b40af80be002c17d833102d600cc102854309ba006c16380af091a29c494b844522560074105846f033608bc34c917706ba492c949859705e2176c0d2934717b502be02f800b06620bec019832d040a08b4240842d007e014c2a184dd015e0d740a081a306a209c4105811722c645744bc86330cba3f342eb87d10e1902be2a184dd174a054c3f684af21b6044c2d683f1272a082a019c00b00be038c0108007015e152c2008459163a0c44004822d0c660cac1058365085a1f54196826f006502be005805f01c60084003809386221354163833105f608b41b1816b085a0a5cac8400795c60c249f382c706620bec10583c30c66199432a80a502d63f3486d813903da054c45688a906ba230c44c827905e203240348006811b082c532820480ff1bbc95e8f6e80bf3014a45800a807b0e9425883d6806b48ecab28301016100c63d790852d2d00b65a28322804301ec278810a801700b4a1e83b900fe017c005828b026a0924541842700422924609402183aa2a3a005c07f00be002c01e802d006a024c2838c5b0a1212ec23a81e3004200c4736402189924dbc02183eb0886243c4838909130240041bf8e171cfe39ec72987d504f2008203fc00b007a048cb4f805f026a0924213807f1cda38fc735808d1c2901fe11b81f880bf017c09a800b006a00f4016812300fe12442b5948d14e246741d89041049616542a6908b042258d41a48d4880ff0ee402f800b007a00b401a807b2eaa024c03f81f901220f6a02fc02d287a017a049c1510ba901fe12d95df055a148c26881fb008611ec0ba844080bf00d401e802d026a002c09190eb0a0e529428480af097611d40f1833b00fe017c018407f901237bc7488e371d4e39741a887d91a01017e021809300be394c7168de501ae01fa02fc4f100be030672d8ded05ee38d2049ce8f1cae38c412b8e94806b00d404983b903f100d601a809306d900d608d8707012600d414581d5026a109c124936f038100d6049803d001601ec09a80351652030c15640358096048c0a885472c8a57840ed8187006a03040c881b08237024c1b6803d0016053c3838093005a048c08d8135084e06b4156870726de09245948a83167231142e1809126820f1a11bc70726de09243c8828503832a0c60941ad829e048c91d8547177e582c9c489910b5a16442cb810d092215da09acc5b0059046e01e800b0e0e024c016812300f6577c766852318b60ab409a812314a200a408d8301029e0c14248846f14e2422c1cf82ab03623d0c126413589a610ac0218b2903f613d42cd847b0882241c95e80911c4d024e01e802d0016048c87594a5287a5a7c28384b9012638dc7368e991d2239ec72e8def0b3613d40a2835102d604cc45488ab122e222c11e4093807a00b428384b90992316ca1e850908ea002c091969f294a43ac09a8e6b012639a209ac4b9099204d40d681c1046e13c417b8e331c6a05ac8118907110a400411ec3e726c908de73b84f5048d07063ee842b1bd637b46ee8c6909ea166c31f8032835b396472d8e53082e38a209ace8d035a39d42018e30805b418401e800b003608249c8833d066200b41058649026a0d7411b83110fba) (q (ReplayFast.packedGroup 6 0x408c4888883090e00fc029800b045e051c03896391cbd01ce051808f18b6042c40880510dd213642f1800b00a600fca45812f08ea124408b811b1cd639e421584d30202148c03980c482030144374811f0bb216640808e3480e70144269842b09ea01cc095412f8216522ca59803f00a6204402886e909b213d42f1800b00e6045c9e6811b1cd639e421584d308f6047c2ec81fd0a4604ae8ee92a70bca510208fc4f5027207846f6411b89ea014403980651cc6134c07a81f70fae054c729411780a237f47038115a3b637fa085c03f18b652cc085948b1ce1042e02884d31cfe3a8c02b94d50c7e11e496540a38146042c6e340a3858e028c0078dcc81475c3c0518dbe821701440058dd5058e003c6e68c5b296637448ed8dc881470144005800f1b9a0b1c6ea8c5b1ba252cc9868dc880a3028c0078e9121d60142084d48b1cd902fe6208e6a81475294028c051067a4184051832b017e036606c82fa817f02fc0b0800f06225ad4116842d011e0ccc0e3960b058e444c1ae8053015a0cc205fc0a3001e0c44047833300160d34050911306ba014c08a832c8147023c199800b069a003c18887f518c60a5419696450c660d7408482c681430bec06c832a80a3028c085833d00f640f4196800f06223b1c10484e100160d3413e8051065602841028c05017e08b402981170b5628a49da8ab102f604ba08bc00f0622002c1a6832d053a13dc03d82fb01660b1c0f981370661028676384e105d202840c0410ba94a003c8758e908183003c15640bf8d0611e420e40a3a0ba529471040618dd2059a023c8df0c06009e2d987c5086d006623c806129a9003e005808f017e003c70580191d35003e0138047011e02fc08580a3022e476c007943d0181045e70380191d2d03d60c180f4821737f400c8e68817f028c01384d5008e002c00780730b3602fc7378e6b292250f473140bf8b3613d4051802709aa002c215810b1d4202fc811410b8856166c27a80a300a6009c26a80730dd20e2c449888f120e408c085808302d637b2085c0a3004e10ac26a84f500e6166c3748893120e408c14e8e3481bb39bc3418e6a804f011c0138e6d001e009c0a484d1004e002c752800f011e382400c8c5b1d323a7c2cd80dc81f713542d0929b1405038e36d853904320de412240a398b6003a045c08f1c15011ea45800e804f5294007c5b701c6009c17d8331001e08b402382c706c6029407e8ff4808f011c6029061001e08b402b8331004e0bec071800b0b6e022c09c8369081e09fc0c984230656183407e81f081173014007822d00ae009c17d833102d6166c07184f70b6e042c17d816b026204cc051832d01160d4401b827706b902d644780fa808f003c116802705f60cc40b5859b01c60efc023400f801e418200bc35d143e082a007c0e3004e0bec198816b002e0b1c27b80b5067a1ba41df85b706c6564400784ab021722ac44580fa802f038c05a802705f60cc40b584f700f632240298123002e03ee07e8082802f038c19e86e9077e009c17d833102d613dc443888b114e1cc44ab8017015e2074195813925d102d6196802705f60cc40b580e309ee01cc14e86f501f60b1c9398209041a223c05a40fb81c60a7401382fb066205ac27b80fa820313dc03986f5294204aa07ec29d065903ee25588ab111602d207ac63f2c81038e005834c816b014c04140a989a25342049d6530655011e045832c804f301400cc019004e10ac005834d01520cf437484f7016a16841c5889d012616dc19682f706ba103cb5c82c706c614b402380a505fa077a05ac019066102a600c83310126006401384d10b4202a419685a100160d3427b84d1085616dc039829d0dea077c49482c711aa048cb4f835d06d20b6a054c04300a6002c1a684f7085601cc23d8487045a0814b2480b5058e082c052832d0dea4662049d0610033009c021809301c613dc05496a10936024472586e901ea390423d8ddf09a210ac03985a10e62077c48f89151b8640dc9cd81230032110207ace4b0dd2009c27b84d1085601cc2b596491bbe0afc6e185a10a5a02941c58893113a251406585cf02264ee410940a981262d4404980911bbe168404980270086038c243809109ee1344215807301ea02a422040f58126009c071809109a2148c2968dc30246389c0f596b11c81038e049809580161292049c02709a210ac00585e300e6529462d943d0126366473e8ea11d4a13c423d90230c7e241c7fb900108be1adc3408df10b42224c37680951cbe23742078d511ba902562d087dd028a025412980fd01f604c2049d43d18b6529401384d1012639ec74f80d79bde168406e4093a87a316c013809301831ba427b84d1085601cc73c9023120e224c2d08de481271ba427b802718b6476c23d8ded03be374446e80c080c316f448a402780c2522c030807b207a03d4116842d004e002c1a686e909ee13542db80730126082c19885a12922224c1028945163a2994291854b06560d8c8c040d5840a1204064cf4b0659024e07a822d00160d34013842d0dd213dc26a80730662168447388d32d1a0cb2013c00b069a024c19e8205004e08b4216805300f60cc481e80b1940a082c2a082c72e1a0d74056c3930659024e19e80f5045a0e5448a88cd0122081c0498331072a245445385b7081e5ae41638363014a) (ReplayFast.packedGroup 6 0x49c0d781b52bce102c8a1412fa5e204b61078208825705e4302857b0af24bbc02d853100b214241ba92f1041e0c9c975805d02f253e4818873f025a1b8c73540dfa5e201e428990eb041e037c104411b9416080208bc2850f22042a06fc179003e01e42d590cd09ba045c25f80de822f01e42d58543260e44243c093a08043016400e802902f2049c010882f0496086c2c082b482170d9c1248c14820300ac00e915f240226cc1d740fd82fe549a060c83302fe0302075c669009e4812071c7a909325bbc33080e30dc903a61a8812e81ab50c40d940d19cb6397472f8e5323b63942064c3e30319030e985883901830f8c8854047816a01a40238b12816b315c629883d18a902ceada87b7280e494418381fe815b10b42778b2a800f05040bd8101000e03f40b880c1015a125c24d80c323b603a2024c7d1076d001e00381750185001e0568c5b02f604040b68043028e04ac059811b02e2030426a804901d218fc8118141121e241c4c0809b01a2032403b86ef07ae524c06a80b5104a03ac0c1896704ca09c4085841110c62f2408b87e7098216640b581c3065e4fb4003418382e20304059811b0fa21f744318411021505ee0568491028105b6a6b80ac828f02b40a3849b0281051e059811b02e2030426a80ad01d205d40619023120e05ec0a084910202051c06880c9228a01dc377816d292602d20a3c171028e03020bdc0e902e203040ba80c32046243c4c0863f0166046c26a80d507ae1bbc0644175a91602b20b8d4a5015905ae0a1869a82cf1d7c9e940bd89a210ac05e4147a3ae0322024c0ad0092522c06140b3a1d602b2024c0ad009252940604049809203f40a38101016602b462d930d01d101260598049028e040405690eb02360ee4060864918b603a4054890f118605aa0a3c0ad18b602b463e80b3028e030c0b3811b09a203a48e7890f11861914060816b879203220b3d4b30159051e24580ac82831424056413b8f5a1a2209bc59b0d5e0cb209ac20704d20cb2099c0790f0d04c6019954680230044053877527ea521a097c6ef147a16844c14007800e366a095c0071b3d047e00381708237001c6d74117800e3672085c0071b4d04060038daa81fb001c6db40e9800e36ca06ac0071b7103460038da48193001c6d140c3800e36a2060c0071b6902d60038db08167001c6d040ad800e080a051c4f306150246338844911d9023e10383d50679022e199860f05f502260cb86e306be212c73c8e1f048213bc1b840838d06345a00ac333066204ec163400f89de0a4437a826900ee1894b259195113a235400a800f01a101ee40884f30c2a5b52038c127036a06bc205815c80cf00a400e80e880af11d40e592572056530cb314053929a56ba028d11105524c3ca0e92ff221643ec31682e12512090c3514047962220f4587400f86e64c8a003c091000d002e0238436800f003c02982070852014c0078207000e391c0338e3f00a2002c02b807b2ce23922029c071180a01c4045822d085a002c00780510106082406a800705f616ac86d815306ba0cc482482c700a60c24056820a81070144038832d01060d74138800b0116023c116847b053a4b34105823f0086134c3748fc3229219fc31995b3065659744bc902504be0d441984083801601c4196829d011608b4007800705f6014c0a9840f0e2a11ec028800f0b56002c27b80830112222440789172a0e1564301408f80a208b4102953f0191022e007800700e20bec029805100164ed4b5a880f02c2030203dc479207e09b448a4071a1d6003a005c00f001643ac1a6400f8016003c749800f00a238c414e80711d1e01ec0618e7480f7003ca1e831080e3003c0384007800e0144007808b011e01ec188820922c22b8c602822d0aa20256102930d041501ee003808b0bc6003c03d88a51cce02ccbb0408f80160d344528e6e8117001c2f1800b001e01ec0478e930166022a047c05109a610ac03d86e9012a028c45c89071912023c811971281472ecc04ac095000e178c007807b016637a204ac0510dd2134c21580070bc6003c03d88b9120e408c0598e8f00e3316c188400780e20254051800f0622002c1a685e300f60cc40b580b50412150c26e800706ba054c4f88ba5210627142a9832b071a1ffc3af81d910224184603840f1e861ec40734007816a0824198800f06220144005834d0bc605040039399040a22b445488c3122e0e541169297088a013c319820b05e209e4b9440b58662014c2d2816b00a2002c1a684f50856134c05a8188818303f40444095980a01c60608071012a0a4c04880511c82316c72480c38902435a060c07129660302039c8f9271d01c6028800b001e01c4749943d1cea316c74791db2916399a038c0a300e652cc0388c5b02021424a45821d00a21ba427a80c30856134c085816b1172564448381412046396a085cded00a2476c6f2410180e6316c05180712966142424b808f022d01c6005807118b63a82038c051001652cc73e8481011e382ca458e6f2046040448389111c4622147fb888300e24ba409c93991be101ce0518051001601cc62d8ea1291639bc2439023011e243c48389111c1626044428ff7110652cc73e81011c4601c42578e5f039a38e2038c00b007e023c7058053022601c41138df102d64e649b28141051a596472f410180a2)))) (q (q (ReplayFast.packedGroup 6 0x4f0420482e504160814020848107e2067cab7402786c20d741f787d704e204f412e88f480330144003400d800e507402e92ed1f562664003800b00be4bec00f82fb20fa10540b9834d022e0cac75c881101ce2c4c1a480fa8017001c00d800b003e009c195841b001a08b4a928d3f0f5a0e0a006c01b001a002c013832b08360d3419686f506220cc400f82fb0b4a13cc02b8209006e11ec0ef81eb058e0814091801880af001c02a842d0036002c013832b08360cb400f8331069a142c058820b028e081490188fb072a1eb40898915036a233483e8511054226fc1ae40278016007c06c400d800e009c11684e10016007c00d832d00ae0cac20d969b0186208c006405785f6006c1a691c70302523c1024027800e002ca9284150036007c270805d2a460034b4d80a0801b01e441c87c513ad002e03c8007003600cc005832b001a009c2708133277e1edc37e8a22804f001c02e801b02d500361968007004e0c4404582fb00160cac00d803306660cc41a6807b06ba5a64319805704160104056836f0ad20032056c0070dea0c442798209006e10acb45916f120e156408c844280af001cb4c863304fe1fdc188801b069a079c0568057041200dc021968b298901ee00d834d0dea009c18882fb09e60ccc1988075032a56dc10588af0a160834104402785f6002c19583330662006c1a682950e9a0cb41ae81950415002e00d8033066201ec00380791076006c019805d254215ac1028027062213842d5800a82d74a841888027040901ee199801b069a0bec0c0807b09be4a54163416386220024a49415f9332001a0aecd3f000d05665d48159109a212468c41599a36213c6b94081800e0c8489980812c4900ce0198006828f001c15284051dfd04c674a813102833a4c8ed8e74826304c47cc40ef800e3eac35290eb1d2a03bc746412d9cd639a40968e7082633ea40328fae825f2bbc035806d15d104b673180651cdd037606e8e62825739c473f91db1d51047e1a383490b21046e3d380d101ea09c471c4117831e0c9a085c2e105be5acc1444105890253da080cb0b00d2311a07dc06918ad03e660c806915f903ce73b80551d2e3a3473b8e691d360ddc70e40ef966a3a3a06fc00705520b8206ac0071f560aa450080c105c2007401585090d922dd2060d157000d02ee57980691675025e58482cd15f101ce039809681672fe4704407980f2001a057c64102be0f2a056c4df050219bc90391e70e5500663d490d524060dac98581b480070c3cb7c400189de0eec00080030031027603a80fa8113094487d40818e021a8a03fcc9905963452038c4f3015d018652d83a2804f001c00f94a5004e0ccc00f83c12a8e4d2c02e856b08e618bc00f949511a2134433f806104fa01c4195861b0b6e4d2c02e856b08e618bc00f8bb902b203e40ad40718bf609f49a58475003e525446880790662226c16395b5009602cc10084b70176501a030c9950415009e00394a5003e04c2012c0430102465a00fc0071b0e007ca7c8179004e07742834021869a08b419e80610409007e6c3801f004220b401340218042007c01280c0805b1f5403f401f803e361c103401f803e00b4114820a803f0d6497585b302f2182400f821b044613046c38025025a041403887230e4e22d41da8c3302ba012c09180ef00524bba038c02102f2361cbac80d529f100b61ac802d00e2048c1b14071827205e40d7402d86b205e4304856d25d616cc6c380250316178c01696a7206201c2016cbe1188e2cf462b808918aa22d460f809d064600b44b08c2513421dbc1d093bb0636201c62987a520f10276421884718a630ac3bc86ba811320fc31193670645009e01081792eb20cda012c02502f203cc0134071813a0c9a013cd87004a15ac0858071107605e40c585e3022e009c0448367049212740e58c3717ba30bc616832312c2257c4d088b11d760c4c18a811e811300940bc80df004e361c012856b003e042c0388021237e02242d584b7015a2e4c0e440ad841e0bbc16182eb05ba0b3c11282b7015a0952044c1170202165a013c117003e01e404484990b2e046c0ec85b3004e4baa08dc1270932007c0bc84b7043645a441092fb17b2457c10a82210dc1022608b8d87004a15ac085807102f20084124811b096e086c8b4880f01be165c09392fb17b20884044411b821601c46c38117004a15ac0bc802101be0924228941318a2081208bc02502f2160c9eb410b82f253e49eb81171fe60f8c0858608822f05e4bac887e80e305e4012807127ae042c080d1690201042e2c093cc820305e4bac92fa80e30094038817901e715f49eb4071804a05e4038801f01e620848bd907b01bf16049eb40719b0e04b49df803725de0174012855900420824188834d066208b419684ef0b4211ec91f816280634bec84c40259b0e4bbc0bc860910520084a7c805b056100860bc812b2916037c01292ef00b2016c01080f3105e01c41934021806220ac978801b011e0a14085812b25de007c0108100806305e409592ef25e24bac10d85b30b6204bc00d80210202045a012c025096e04ac26f84d725de016c015801d00524bc400f82d5006209dc2988117050e45ec08d402582564bc4012812f0036007c2a592d3272a045a097d489025704ac00d812e8257451406f92ef003a00a40bc812b2df2) (q (ReplayFast.packedGroup 6 0x39c471d81a11c490066003808d00ae1f44005807b291600643838fab00ca022c9b784270d4a43ac079817d01fa0c9c09d805502561f546b38c8d1ce90156003800b011a522c03d808b21d6006407980570fa23eac07e817d064e04ec01680651d42015473c408d800e015c3e8800b00f6522c00c8fab01020e74045802d21d624ec03a808d1d4239e474b805502fa03f484d408d8016522c03d8081073a022c875893b00ea0504003800b00f6522c040808b21d6015c3e887070faa1f7409580d1082209ec431953921620b2203ace6f1cc6378c7358e67085a13bc14c4057800e002c03d948b00321c1c7d5807501020e7404586a521d624ec046817d01fa142423a83272d664f040ad89c101a2025453c8093183616143d6828f01ba399c18c8056812b3a8471a8ded1d1e39e413883888127010c383863f0236259a046ce691d3603d474b408198b6001c5008059055201ec7d580270a0e03f418b84b92d66035203ac007001601eca4587071f5601d41548a010052007404590eb29c6009c283808104ca0a2407e8051062e1f6c25c84090182037c3518349023e1d5c2918167100653240ac81391d2a39c41cd8e248117316c0054081800e0aa488580270a0e180425c802e80f7001c1e980f680eb002c03284d300860e7403a80f52e2a192403d896704de0e5a03dd48b18b602fa03ac39d1cfa38e4711847b07c10196a458e6f270a398a02fce671c624b3470d40578e0e056c4e088092cca2ef2017c02f000d015621586e923b613bc6f68ea3013a3a3a00cc0070016178c00c805d133221f408680f6805f0aa43a240198016316c00585e3004e522c00c8de51be237b48ed8de28033001c00585e3291643ac013870700320a34816910b00b206140e2953907ba0b8482681e904f603440ad89c10ded00662d280750016522c875893b0bc6009c01986e909e6006473c8e630856510481140198016178c013948b21d624ec2d28033005a006401740339d4239f471c8e6f085a13b495e8120805f13cc37485a500ea002ca45893b085a0414ae08e6b072e3a3c4f489070086526c9578709015100b67038e0b022a37f200cc0070bc6009c00c8fab02c2442c043828d054a01640168169022e3832016cde51be237b43748104804f001c7d582a91402442c02c89fa8033002ca45883b0bc6002c09690eb0032009c098902300ca24346f883c51c15009e74b8e071d423a8c6f68e8f13d21ba4279816909aa5bd44e440199bca37fc73a8e7d02d204fc26a86e909e6431c4a289c91cfd00360a2800c802b1354016400d84e203a2005c00d045a0154216800b067a0cc400c82fb0b4a13b400a8027058e00bc104823508f60cb406992bd0416241c10f823f2c52240c1ae402f800e0cc4006801905f6005401382c7014a00fc11684ed0b4a0154216807500160cf419686ef005e0c44004836305ee25d439884b3125256441ae820b130a22ac43a81612c5242044d7823f04b20d34af88204805f001c006822d00320bec00a8027065a0b1c19885a500160cf4017834d0552280499396f92222016411d8415021500be03c854309ba00bc86d85530b5a2e249ca8094805f150c3778055085a04e40a9835d04e20e4c070820b123a2c741ca8204804f0cb411683310b4a13b4013807500160cf4377802f041655941888163000e002c19e826f12f222ec1e5820508b24874049834c805f154450f83910621009e216800b067a082411a804308f60cb495e8895000e082423d804300160cf411a8055085a0cc406992bd118e082c4bc8907122a087c8cb86b7047e4874291867f11de0d34ad9835d2e0a0caa00ac00d045a006417d84ed0662169402a842d00160cf4199832d0dde00541048235008611ec06996072a92552c105890706ba0b1c180821f088609ec2b0401580f2002c19e832d0dde0034199822d00320bec27683310b4a0154216807506960d5c21d8057005e009c1638015007e49fc7b480a52a9601ec45488af10da132400483bf0ab6157444c81b9037606fc0de843d04161ddc0278b4922c6197429980ff1f9a24dc09485d710f60ca43e883550f76205c4724027800e00bc198801905f60ccc02b800b067a0cb4377800d00660aa40b4822d09da10b40268125023a022c040832b013a009c1888ae309ba017c54e4081800e020490091328117040c003405f80f205549c481db05e900be005833d065a1bbc00c82fb06620ccc0b4800d045a13b42d2842d00ea017c2ac802f00f60b1c859808b2b6e0d740aa831100124b52045c42d115222ac48b84b3071e1324969820480f713b402a842d066201d401f927f014a5bdc454886d0c2a245c0dd832b071e023202fc007001a00cc1548333045a006417d84ed0662017c23a807b058e49fc454891727c219fc500910b07e61d1a03dc0790662002c19e800d003200cc196805f0932081417d833300ae05a4116807b09ba2a74045832b05ea009c2608701020e05541e8408b80f22a749c4835d0b22043c3d1820b0cba290a03dc00b067a1bbc19982fb09da0cc42d2842d00ea0c440048163027e022c1cc809d1176251436f835d06560f2c2e6834f08220744105405f85f60ccc2c780578a46152c7b482c680330cb4003800d003e00cc00c832b05520ccc116805500160cf4198911101fa442c18b8161004e) (ReplayFast.packedGroup 6 0x26004836280f728740254065a3ae012a02ec009058d0146119804b807a50f403a40418922040a01ec04b0772017402080c9003201ec01e808b0b3613b4268842b01aa01f40288906809701d462d80810082032401e808b0b360064268807b0096017a01ec01900820324268807b00ba017c01e808101821684025c1eb010900f6060805d00be007c032810d0032010406484d100ea04fc1dc80d500fa18fc487890d0096260480f803d02320224412810718361034ac1405d98b601d2028d2bd0109012e06a805102360324487890711a63fdc060815701090106875807480773ae4a2d809c806b007c009401981a2522c03a4017831604aa006c49301cd0026071812b001203ec1a68009092a03f400b80190216156433f807300ba166c0064019806a0c4200bc019001200d401d8b83002d006600c803a802f1254085856f0ad2156407e86910d2e032402080170231010600f80c30b36034c33f805d001b1834408800d0e7100ee004803b01fe125407e8123041210043638596807703fc01a800901fa19fc00f854b026a034416882c305ba13542cd82e704a9006600480fd05b20b5c29d86970d22005e85282b32155003614680948013006407f8041040a0cf41888209001204ac1968331015e003400b40198082006401d822d00ea0814939803711a2012c243809e80970174025803b0036057c089813101ea04b4b0980e88077006401d9273045900ee0208037041201d410284870076027e10591b3065900ee00f82fb00820c4400d834d09e600ec03a80372bbe0d7419880cf065900ee00f801b0076027c09b403b8032039406d822d00ba04f433b803a827b01741308114813f01d409193410082007c1ae803700360064116833104120d3417d815d085613cc146809f0659010603a809b0082038e00c822c80830ccc01ad1610a8e082407f8151260200d200cc12b01c6010400c829b0411006600f8013065a0cf40a083110faa135409e801904d6034209ec01f085a13543ea801905a213b42cd801480330504020801f085a116c50f80750032118c1db40e3887603fc09e8141087603fc01b801b00822ec41ae80e306220cc41a683890659050602081510aa2082407f81410a8e4c020a0c43b01fe04f600f813783020caa039c01f05f50106ab280750082007c216845b00e604d400d88fd069a00dc17d820b026e0c4209ac0ff05dd01ce0208707009b03fc1044041803e01d417d820b062208a40208541067a09d42a5840108b2048c319832b235e2cb44be8139117e2d84076404184160c44102804100ea01342a58073069a006c1df833d04560cb2039c48100ea4c3419e89f500b1015e11980568017002c03940b3801602ca003c2c1000d000e001800681c7002c09a40918016038a047c00b011d01e603c8090806b002c01a407d801601f209dc00b07e904ce00581d68263002c475800680df01e403740138016004a096d5ab000d04ae005954681ef03dc00341298016117201cc00b007104960058bd682432e84003411f97ee001a08ed759000d046e0058e3c8233002c7274117adf2001a08ad257000d044e9768006821f4d2c003410d82fa001a085d3ab000d041e94780068207002c4bb800681ff001c005820e81fb464400340fba93a001a07ac00b2962001a079d1f7000d03be4d6800681d301e48c340e79346001a070c0790969037e993800681b3444400340d780f2442202dc05b000d03560058e4a81a7002c18e40d1801638fa064c00b1c89030e00582bc8183002c6ef40b180161092056c00b083d02ae00582868153002c12640a18016092201dc079007502768858006810f021c0034095a05a001a049c173000d02360bb80068117002c72340858016389a040c00b1c9901ee0058e4080eb002c1034065801637e202fc00b1c91017602e800680b308cc988839480af0e1c1ca4055800e016c3b640518016391471e814b1bf100a603c800708c20324885402780160a1200cc365061a1694157400b800e002c7d5801900520ee415480271c6e0204a458e211cda06ec62d85071d3e538c264826502c900a600c800b00520524a52800a805300640058029005f529475240298016316c00c800b0052529474f40298032002c01484c909b2136c06b8e908053141c00540198016522c00c80290156001a014c00b0a0e001c00c8fab23ee00bc003800b010e006418f8707004e007c7d580510052045c75c40298016316c003800b0a1211d43838019004e0e74014831f099243ac00f8fab00ea034408b809501de1f740494051a87a002a014c00b0a12124400c841500161c1c013801f00a20b8ca8c8349240600a2028c00700160064875802f205a0a349e0850908ea017c04381610e0e009c1ce8fab061e0c7c264801f04ca316c5d0811701e601d409c936f04722cb4095402f803210540178127000e0b8404281b4805f001c02e80190e0e002c7d58415063e009c00f82430692045c014c83701ce04ac7514027800e0aa450093272df200a400e8059082a037c1a3850709ae009c1ec810a804f001c50080592df24c9c90e941d21d6007c7d585070972030401786a30ebe1d6c0b38577006220d200cc0070e0e002c7d5948b00f6015c3e8808d00320aa404590eb004e538c49d80fd00a20c5c13282890812037c1a481591d46))) (q (q (ReplayFast.packedGroup 6 0xe40128003003e00bc41d96b9007500360128077005e009441d801f00060104006803b80a600a4023400d804201040128003003e00bca45883b02de003402683b5036e2b7c2c58508801b01040ac8021004a522c00180410032007c41d80470076017c06f8127069220d455e800d0202025c0348e670b823152023c021004a522c7338e690c1a0792020c021004a000ca45811f008e018c205816f0242045c02d832500aa047404a8bd303520104097849b01ba02ea02fc01f00bd018e0108047005e20ec012811f0006522c0568345005205bc1c04029803e00a426d80aa808f008401280032916399c012801f034e021c01581ab1076047c01783a9015a0d140af801d00de126c0298be90006522c023860d1cb23ec43ec805118a9011e0108025003e069c043802b035620ec08f802f075202b41a2815f003a01bc24d831f00a62fa4001948b008e164455e83cf0bd201440348f890fb22c32023c83b0aee1d741e7804680bf045c01d405380425294404404da8a602e404e402f804a01dc026801f005e20ec02980df0076328a029c0250006006400f802f1076014c03f8c7700764c5c16681170c860d24608405380a6213463c4053803e00bc41d8ca3262e3282026c01f005e20ec08f804d08160d141a083431926014c02f931701f1017e60b806915f5014e01080250006007ca45883b15a2074c26d8028809b00840128003003e00bca45883b1cce39a408b860d00763262022c0211cce378c0a28e50807301dc012402f805e203c42a402f8042009401c811f101e522c41d8345005e007c00180f3022e015408e81a9009a018c022806d1cde399cb518e68809b009441d8345005e047c05680f3023a069c026804f98b623ca026c7550efe51ba01cc039182a31e4166804a807303c41a4804d0db200e2026c5090049011657b806b181d0096012801b0256007c013805d05f60d34027804502c201c41988953014a0e12022c04f004e04ac00f802500360bec2cd860d00ba013441d815f045a014c0228209140a017a022c47b0089014e00d801f0189013e0108008809b0bec408834c804b0084188833d025600843ea801f00120092013c021062100961df8075067a0bec196805321d90086875804d01fe01cc013802510760bec1a6805f0412204402784dd01d64a5c0104073809a007c03990eb01a101ce00f8080804f0224875804d00e60824025808b004e150c26e8b490cba44ac8b18025107601347e689c501ae0bcc03c4027809a0004b9080a1004e3052045c4dd004a20ec02693e70caa19944e28fcd01ae03848974025804a0224026948b006902260128081a91604aa03bc02d00950096026802480e7000c07f402d813600b2032c07b06590136270850700ea01340fa405f80ea0cac17d834d065a028c105404d80be0cac00f804d1142060202fc01b009a2004270805f0256007c063938b14a616242d78863015e20e202fc04d082604aa026c04d294a005a026c04d21d601cc0448e04809b1384283807500360d741a6805d06620d4c196402da91600b46fe4043809600ce001809b005900be08f80b0802b00e41a3914a8007062c047804b291600b462d80030e5e005402f94a51c6a1bd4397804300023a7c0269148802b00540018043090e5294000965f1cf601ec71b401580061cbc0204003802a000c62d90eb07723a3c74880651c61005600190eb1d25000ea1e8c5b011611ec2688015005e037c1dc8e991d3e045c02880011c6e543c71080031cba02ac01980b705fe37bc1ad814506a231845738c0d05f20d2463840339cba374c58b8dee80070ee408b831f01b2000c1cf80811ba5005662d808b09a2522c00a8e9b0b3600ca00ac0d901be1c1c23d84d118b6010c21581170002027c03b80650dde3a5ca4984ed0b36241c48f8015254e245c751852326621564018409f822e0c7c06c8e35018238a4001839f1b8235446ee408b9cf239f41dc8e7b00ca38b2016c02d294a3822016c08b2916027c62d802c813f37dcb7d8e0700ca31f4704408f803e022c62d801f1c1650f46ff8e0700f637da045c3b918b6382470380651bed021608f841901e5013631f843b009a017e23a8103017d013602587070c7e10ec215809b1c0e3a8471a801f004a01dc74b8e8f017a13cc2cd83ad1d46451c383843b004a18fc20996b91ba23a3c6a88dec807301540544025a1d60132006c04b012e01a461d400b8a5a0092000c00101aa002c00f80d28017023ca4581290002003474f848701b63a4471b80d500163a6402f8ea7017a3a9404280b301be000c06c8121007204e434640858002039202fc001011e522c094800d1d3e121c71b80d500be124473d807b1d4a034c06d80011d22023ca4581290016104c0018039010335446f7405f8a12023a006cc5b011d0006047805f2e160034059808f291604a406d805f010a38c40058487013e19fc0038e2d000238e408b8003081600e46a8813280bf09ac025400d81c609ac06d80c90dde023ca45812909a610ac02f803d0936043c07b800d0116156404084f30c1e45bc09940e581360352071c09b0109017e135806500bd036e875808e81a7026c05940d181fe2342007c14d001d033e05b81ee804b134401240c38136012a060c19d009502be0468a4a813f01444c74089803e04aa03ec01b0275) (ReplayFast.packedGroup 5 0x5a002c005001100060108000800b52940024025a87a0012011c02d000900860218004800f001c06e401f800e04a200ec0070f4d006e62d80048007000c63c4019800630aa00bc021000e399a009c0071c5500460038e62801f001c737400d800e39aa005c0071ca1000600380011ce1002600380051cda00cc06a4007a916001600b8005003e0cca002c0c30002002400580050932198426f845500465bbc29c832b06660444030823100190016013805d0412001c4a48005206e3312003c02100020024005801b065604ac5c9835d0f52017401382090a5a10ac17d859b007e0d3401b86a900ea0074855837d0832001c116800f072d001600080210012002c00d832b02562e4c1b4805d004e0824296842b007e0d3417d8357069600dc35489451292226481b80050196033c00889928017000c0058009003608141a6812b00a2004c6158029049e020c11640138002081400d834d0656004c032822c802712340ae808504420452005c0090036009c102805d05f608241a6832d2d16099a004c0010025001e07e86970131000e0618009287a0024a4580070006398c1f4800b00020084001801f291639a4276842d1cce39c4a52810909aa166c00c8c5b1cd60e541c78e6f0ab2142406c80df022e00c4715804907f9002e01080070012000c00f948b1cd2398c276842d1cce529408484d50b3624544638e2a801300840008007003e0fa403a80090016006c1a583570622017417d834d040a0b140128209005208b41ca810512321bcc015848100ae01643788767066a1e32015c59b0a4e029c0664029891a040a012c02100ba0c442438d510661007601087d10fee0da42e7400b800200d2004c01f05f6008400e80250f52007c1f4800917260c4402e836924060e0c855859b011a1f44077822d001a002c104400987d200741a684f3067a1ba4014822d085a0024198802106220efc02e81432b22058404e400980420074012833d005208b4216834d09e61ba4188859b077e01743d4828d00120cc4ac896070e6225144c2914f101e17b44304029804200741a6805d062203f40ae815f0cfe0a340b096eb06625b4c4c2402580020caa00ec001003e01f4195400d940a0242003c04b005a0cca000c025000e52940004007804a20ec01780390076003400383ab00a50036014840b00bd001e01d802f1076009408f812500720034091801f003a053c20581af01da0c1403380930a7602545e980070aee013c001948b219e0054020401d807600bc41d8025023e00e400681230006007ca4580ad17d201141a28381034e057c043801d005601bc24d8041816a0144735403b801a)) (q (ReplayFast.packedGroup 2 0x9401e80050042006c006805100121c1c00f800b002e000c0118117002a1eb43b54017804a00f400384130045002e6238c1500320eac1d48c550b8a2cf2003c0210016005c01280210022006c0068481007a00240028007001e0deca0b4017800a1c1c010801d004a00f40118117083202ac00140098042) (ReplayFast.packedGroup 0 0x401280210022006c0068003001e01ec0094003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43391 : (runProg 6 (evenMask 217) (s43391,get4 s43391 0) p43391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h56 h68 h70 h77 h85 h89 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3204,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z4162 u112 112),Z932,Z932⟩,⟨Z1636,Z5301,Z1636,Z1636⟩,⟨Z2427,(R (R Z6938 u6 6) u70 70),Z2427,Z2427⟩⟩,⟨⟨(R u8 Z310 8),Z3357,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1139,(R Z4527 u112 112),Z1139,Z1139⟩,⟨(R u4 Z1828 4),(R (R Z5469 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2597,(R (R Z7010 u6 6) u70 70),Z2597,Z2597⟩⟩,⟨⟨(R u91 Z544 91),Z3616,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1350,(R (R Z4987 u56 56) u120 120),Z1350,Z1350⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z5703 u56 56) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,⟨(R u101 Z2738 101),(R Z7303 u77 77),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z771 u77 77),Z3816,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1514,Z5135,Z1514,Z1514⟩,⟨(R u108 Z2258 108),(R (R Z6053 u6 6) u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),Z7663,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4240 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z5353,Z1655,Z1655⟩,⟨(R Z2460 u44 44),(R (R Z6956 u6 6) u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u8 Z373 8),Z3433,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1180,(R Z4596 u112 112),Z1180,Z1180⟩,⟨(R u37 Z1875 37),(R (R Z5504 u56 56) u120 120),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2642 u123 123),(R (R Z7032 u6 6) u70 70),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z603,Z3663,Z603,Z603⟩,⟨(R u91 Z1387 91),Z5067,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2112,Z5755,Z2112,Z2112⟩,⟨Z2799,Z7435,Z2799,Z2799⟩⟩,⟨⟨Z796,Z3860,Z796,Z796⟩,⟨Z1536,(R Z5158 u112 112),Z1536,Z1536⟩,⟨(R u37 Z2285 37),(R (R Z6887 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3077 u44 44),Z7743,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3268,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1030,Z4328,Z1030,Z1030⟩,⟨Z1734,Z5394,Z1734,Z1734⟩,⟨Z2554,(R (R Z6973 u6 6) u70 70),Z2554,Z2554⟩⟩,⟨⟨Z471,Z3493,Z471,Z471⟩,⟨(R u8 Z1204 8),(R Z4666 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1901 101),(R Z5591 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2670 u56 56),Z7112,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z677,Z3719,Z677,Z677⟩,⟨(R u91 Z1425 91),Z5086,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2152,(R (R Z5783 u56 56) u120 120),Z2152,Z2152⟩,⟨(R (R Z2853 u103 103) u120 120),Z7488,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z859 65),Z3888,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1553,Z5178,Z1553,Z1553⟩,⟨Z2341,(R (R (R Z6904 u6 6) u70 70) u85 85),Z2341,Z2341⟩,⟨(R u121 Z3137 121),Z7784,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3313 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1067,(R Z4444 u112 112),Z1067,Z1067⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨Z2579,(R (R Z6991 u6 6) u70 70),Z2579,Z2579⟩⟩,⟨⟨Z499,Z3569,Z499,Z499⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4720 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z1939 101),(R (R Z5649 u56 56) u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2697,Z7196,Z2697,Z2697⟩⟩,⟨⟨Z724,Z3760,Z724,Z724⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z5109,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R Z2193 u44 44),(R (R (R Z5848 u56 56) u112 112) u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z7595 u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z913,Z4122,Z913,Z913⟩,⟨(R u91 Z1596 91),(R (R Z5204 u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2381 u112 112),(R (R (R Z6921 u6 6) u70 70) u77 77),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3208,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,(R (R Z4174 u56 56) u120 120),Z936,Z936⟩,⟨Z1643,Z5310,Z1643,Z1643⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6943 u6 6) u70 70),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3385,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4542,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u4 Z1837 4),(R (R Z5477 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R (R Z7014 u6 6) u70 70),Z2613,Z2613⟩⟩,⟨⟨(R u91 Z554 91),Z3633,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1354 u89 89),(R (R Z5008 u56 56) u120 120),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R Z5710 u112 112),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2771,(R Z7354 u77 77),Z2771,Z2771⟩⟩,⟨⟨(R Z776 u77 77),Z3823,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1519,(R Z5141 u112 112),Z1519,Z1519⟩,⟨(R u108 Z2265 108),(R (R Z6065 u6 6) u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2981 121),Z7693,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z1001 4),Z4262,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u121 Z2516 121),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z417 1),Z3445,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1184,Z4620,Z1184,Z1184⟩,⟨(R u37 Z1880 37),(R (R Z5538 u56 56) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2647,(R (R Z7036 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨(R Z612 u68 68),Z3670,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2126,Z5766,Z2126,Z2126⟩,⟨(R Z2803 u120 120),Z7448,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z809,Z3864,Z809,Z809⟩,⟨Z1540,Z5162,Z1540,Z1540⟩,⟨(R u37 Z2296 37),(R (R Z6891 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3095 108),Z7754,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u68 68),(R (R Z4354 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1750,(R Z5400 u112 112),Z1750,Z1750⟩,⟨Z2560,(R (R Z6978 u6 6) u70 70),Z2560,Z2560⟩⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨(R u8 Z1213 8),(R Z4672 u112 112),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1905,(R Z5601 u112 112),Z1905,Z1905⟩,⟨Z2676,Z7122,Z2676,Z2676⟩⟩,⟨⟨Z684,Z3745,Z684,Z684⟩,⟨(R u91 Z1429 91),Z5091,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2157 108),(R Z5796 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2858 u103 103),Z7512,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z894,Z4072,Z894,Z894⟩,⟨(R u27 Z1564 27),(R (R Z5183 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2350,(R (R Z6908 u6 6) u70 70),Z2350,Z2350⟩,⟨(R u121 Z3144 121),Z7803,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3317,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1097,Z4468,Z1097,Z1097⟩,⟨Z1811,Z5443,Z1811,Z1811⟩,⟨Z2583,(R (R Z6996 u6 6) u70 70),Z2583,Z2583⟩⟩,⟨⟨Z506,Z3575,Z506,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4905,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1961 37),Z5661,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z7243,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z728,Z3775,Z728,Z728⟩,⟨Z1502,Z5115,Z1502,Z1502⟩,⟨(R u108 Z2198 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2949 57),(R Z7609 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z920,Z4130,Z920,Z920⟩,⟨Z1606,(R Z5215 u112 112),Z1606,Z1606⟩,⟨Z2388,(R (R (R Z6926 u6 6) u70 70) u77 77),Z2388,Z2388⟩,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3219,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z954 27),Z4182,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,(R Z5320 u112 112),Z1647,Z1647⟩,⟨Z2443,(R (R Z6947 u6 6) u70 70),Z2443,Z2443⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3403,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1152,(R Z4562 u112 112),Z1152,Z1152⟩,⟨(R u108 Z1849 108),Z5486,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2623,(R (R Z7024 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R Z1358 u89 89),(R (R Z5052 u56 56) u120 120),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u57 Z2083 57),(R (R (R Z5734 u56 56) u112 112) u120 120),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2777 u56 56),(R Z7372 u77 77),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z783,Z3833,Z783,Z783⟩,⟨Z1524,Z5147,Z1524,Z1524⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6081 u6 6) u70 70),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7701,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u123 123),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z1006 4),Z4278,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5376,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2537,(R (R (R Z6965 u6 6) u70 70) u85 85),Z2537,Z2537⟩⟩,⟨⟨(R u65 Z441 65),Z3460,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),Z4646,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1885 37),Z5564,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2655,Z7074,Z2655,Z2655⟩⟩,⟨⟨Z640,Z3692,Z640,Z640⟩,⟨(R u27 Z1398 27),Z5078,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2137,(R Z5772 u112 112),Z2137,Z2137⟩,⟨Z2824,Z7457,Z2824,Z2824⟩⟩,⟨⟨(R Z826 u112 112),Z3873,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1544,Z5169,Z1544,Z1544⟩,⟨(R u101 Z2313 101),(R (R Z6896 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3100 u123 123),Z7759,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R Z3286 u56 56),Z88,Z88⟩,⟨Z1043,Z4388,Z1043,Z1043⟩,⟨Z1759,(R (R Z5408 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2567,(R (R Z6982 u6 6) u70 70),Z2567,Z2567⟩⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨Z1228,(R (R Z4694 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u37 Z1910 37),(R (R Z5613 u56 56) u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2683,Z7137,Z2683,Z2683⟩⟩,⟨⟨Z710,Z3750,Z710,Z710⟩,⟨Z1455,(R Z5095 u112 112),Z1455,Z1455⟩,⟨Z2161,(R (R Z5813 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u57 Z2924 57),Z7523,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z904,(R Z4094 u112 112),Z904,Z904⟩,⟨(R u27 Z1572 27),(R (R Z5188 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2361,(R (R Z6913 u6 6) u70 70),Z2361,Z2361⟩,⟨Z3158,Z7813,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3325,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1104,Z4492,Z1104,Z1104⟩,⟨Z1815,Z5451,Z1815,Z1815⟩,⟨Z2587,(R (R Z7000 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨Z510,Z3593,Z510,Z510⟩,⟨Z1324,(R Z4914 u112 112),Z1324,Z1324⟩,⟨(R u37 Z1971 37),Z5670,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2712 37),Z7271,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,⟨Z1506,(R (R Z5123 u56 56) u120 120),Z1506,Z1506⟩,⟨Z2207,(R (R Z5865 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7643,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z924,Z4140,Z924,Z924⟩,⟨Z1627,Z5256,Z1627,Z1627⟩,⟨Z2401,(R (R (R Z6930 u6 6) u70 70) u77 77),Z2401,Z2401⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4220,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5326,Z1651,Z1651⟩,⟨Z2450,(R (R Z6951 u6 6) u70 70),Z2450,Z2450⟩⟩,⟨⟨(R u8 Z363 8),Z3415,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1162,(R (R Z4576 u56 56) u120 120),Z1162,Z1162⟩,⟨(R u108 Z1858 108),(R Z5493 u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2632,(R (R Z7028 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨(R Z588 u44 44),Z3647,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z5061,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2100 121),(R (R Z5747 u56 56) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2788,(R Z7398 u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u8 Z788 8),Z3841,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1528,Z5152,Z1528,Z1528⟩,⟨Z2276,(R (R Z6093 u6 6) u70 70),Z2276,Z2276⟩,⟨(R Z3073 u44 44),Z7735,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3263 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,(R (R Z4298 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5383 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2547,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2547,Z2547⟩⟩,⟨⟨Z462,Z3467,Z462,Z462⟩,⟨(R Z1200 u85 85),(R (R (R Z4658 u56 56) u112 112) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z5581 u56 56) u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2662,Z7091,Z2662,Z2662⟩⟩,⟨⟨Z671,Z3708,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5082,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2145 108),Z5776,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2831 u56 56),Z7474,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z830,Z3880,Z830,Z830⟩,⟨Z1548,(R (R (R Z5174 u56 56) u112 112) u120 120),Z1548,Z1548⟩,⟨Z2330,(R (R Z6900 u6 6) u70 70),Z2330,Z2330⟩,⟨(R u57 Z3118 57),Z7772,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3297,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1053,Z4428,Z1053,Z1053⟩,⟨Z1763,Z5415,Z1763,Z1763⟩,⟨Z2573,(R (R Z6987 u6 6) u70 70),Z2573,Z2573⟩⟩,⟨⟨Z491,Z3539,Z491,Z491⟩,⟨(R Z1248 u72 72),(R (R Z4712 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1933 101),(R Z5636 u112 112),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2693,Z7165,Z2693,Z2693⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z3755,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨Z1470,Z5100,Z1470,Z1470⟩,⟨Z2170,Z5837,Z2170,Z2170⟩,⟨(R u121 Z2933 121),(R Z7570 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z908,Z4110,Z908,Z908⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2377 u112 112),(R (R (R Z6917 u6 6) u70 70) u77 77),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3174,Z7846,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3339,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1113,Z4506,Z1113,Z1113⟩,⟨Z1821,(R (R Z5460 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2591,(R (R Z7005 u6 6) u70 70),Z2591,Z2591⟩⟩,⟨⟨(R u27 Z522 27),Z3602,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1331,(R (R Z4948 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2011,(R (R Z5694 u56 56) u120 120),Z2011,Z2011⟩,⟨(R u37 Z2720 37),Z7282,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z759,Z3810,Z759,Z759⟩,⟨Z1510,Z5129,Z1510,Z1510⟩,⟨(R u108 Z2251 108),(R (R Z6029 u6 6) u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),Z7650,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z928,Z4152,Z928,Z928⟩,⟨Z1631,Z5290,Z1631,Z1631⟩,⟨Z2407,(R (R Z6934 u6 6) u70 70),Z2407,Z2407⟩,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3205,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,(R Z4164 u112 112),Z933,Z933⟩,⟨Z1640,Z5305,Z1640,Z1640⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6940 u6 6) u70 70),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩⟩,⟨⟨Z326,Z3359,Z326,Z326⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4528 u112 112),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1830,Z5470,Z1830,Z1830⟩,⟨Z2600,(R (R Z7011 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z546 91),Z3619,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,Z4992,Z1351,Z1351⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z5704 u56 56) u120 120),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨(R u101 Z2740 101),(R Z7309 u77 77),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z772 u77 77),Z3817,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1515,Z5136,Z1515,Z1515⟩,⟨(R u108 Z2259 108),(R (R Z6055 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),Z7665,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3241,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4242,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R Z5356 u112 112),Z1656,Z1656⟩,⟨(R Z2461 u44 44),(R (R Z6957 u6 6) u70 70),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z406,Z3437,Z406,Z406⟩,⟨Z1181,(R (R Z4606 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u37 Z1876 37),(R (R Z5505 u56 56) u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2644 u123 123),(R (R Z7033 u6 6) u70 70),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u108 Z604 108),Z3665,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1388 91),(R (R Z5069 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2117,(R (R Z5757 u56 56) u120 120),Z2117,Z2117⟩,⟨(R Z2800 u120 120),Z7436,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u8 Z797 8),Z3861,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1537,Z5159,Z1537,Z1537⟩,⟨(R u37 Z2290 37),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u108 Z3090 108),Z7744,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3270,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1033,Z4336,Z1033,Z1033⟩,⟨Z1735,Z5395,Z1735,Z1735⟩,⟨Z2556,(R (R Z6974 u6 6) u70 70),Z2556,Z2556⟩⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨(R u8 Z1207 8),(R Z4668 u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1902 101),(R (R Z5594 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2672 u56 56),Z7114,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z678,Z3722,Z678,Z678⟩,⟨(R u91 Z1426 91),Z5088,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2154 108),(R (R Z5784 u56 56) u120 120),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7490 u85 85),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z866 65),Z3890,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R (R Z5179 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2342,(R (R Z6905 u6 6) u70 70),Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7789,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z3314 u112 112) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1068,(R (R Z4454 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨Z2580,(R (R Z6992 u6 6) u70 70),Z2580,Z2580⟩⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,⟨(R (R Z1253 u72 72) u120 120),Z4726,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z1957 u70 70),Z5653,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R Z2698 u120 120),Z7199,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z725,Z3762,Z725,Z725⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z5111 u56 56) u120 120),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R Z2194 u44 44),(R (R (R Z5849 u56 56) u112 112) u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2946,(R Z7606 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z914,Z4124,Z914,Z914⟩,⟨(R u91 Z1597 91),Z5205,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2382,(R (R (R Z6922 u6 6) u70 70) u77 77),Z2382,Z2382⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3209,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R (R Z4176 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z5312,Z1644,Z1644⟩,⟨Z2437,(R (R Z6944 u6 6) u70 70),Z2437,Z2437⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3386,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1147 u70 70),Z4544,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1845,Z5479,Z1845,Z1845⟩,⟨Z2616,(R (R Z7015 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z555 91),Z3635,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1355 u89 89),(R (R (R Z5038 u56 56) u112 112) u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2064,(R (R Z5713 u56 56) u120 120),Z2064,Z2064⟩,⟨(R Z2774 u56 56),(R Z7358 u77 77),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z777,Z3824,Z777,Z777⟩,⟨Z1520,(R (R Z5144 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u108 Z2269 108),(R (R Z6067 u6 6) u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2982 121),Z7695,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3251,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4266,Z1002,Z1002⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5369 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2519 121),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u1 Z424 1),Z3446,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1193,(R Z4622 u112 112),Z1193,Z1193⟩,⟨(R u37 Z1881 37),(R (R Z5547 u56 56) u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2649,Z7042,Z2649,Z2649⟩⟩,⟨⟨Z621,Z3689,Z621,Z621⟩,⟨(R u27 Z1395 27),Z5073,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2134,(R Z5768 u112 112),Z2134,Z2134⟩,⟨Z2804,Z7449,Z2804,Z2804⟩⟩,⟨⟨Z815,Z3866,Z815,Z815⟩,⟨Z1541,Z5163,Z1541,Z1541⟩,⟨(R u101 Z2304 101),(R (R Z6892 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3096,Z7755,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3277,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u68 68),(R (R Z4356 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1752,(R Z5401 u112 112),Z1752,Z1752⟩,⟨Z2561,(R (R Z6979 u6 6) u70 70),Z2561,Z2561⟩⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨(R u8 Z1215 8),(R (R Z4678 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1906 37),(R (R Z5604 u56 56) u120 120),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2677,Z7133,Z2677,Z2677⟩⟩,⟨⟨Z687,Z3746,Z687,Z687⟩,⟨(R u91 Z1430 91),Z5092,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2158 108),(R (R (R Z5798 u56 56) u112 112) u120 120),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2915 57),Z7513,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z896,Z4075,Z896,Z896⟩,⟨(R u27 Z1565 27),Z5184,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2351,(R (R Z6909 u6 6) u70 70),Z2351,Z2351⟩,⟨(R u121 Z3149 121),Z7807,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3319,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1099,Z4480,Z1099,Z1099⟩,⟨(R Z1812 u103 103),Z5444,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2584,(R (R Z6997 u6 6) u70 70),Z2584,Z2584⟩⟩,⟨⟨Z507,Z3579,Z507,Z507⟩,⟨Z1307,Z4906,Z1307,Z1307⟩,⟨(R u37 Z1962 37),(R Z5665 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2706 37),Z7249,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z739,Z3776,Z739,Z739⟩,⟨Z1503,Z5116,Z1503,Z1503⟩,⟨(R u108 Z2201 108),(R (R Z5858 u56 56) u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2950 57),(R Z7629 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z921,Z4132,Z921,Z921⟩,⟨Z1620,Z5219,Z1620,Z1620⟩,⟨Z2389,(R (R (R Z6927 u6 6) u70 70) u77 77),Z2389,Z2389⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3221,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z964 91),Z4186,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,Z5321,Z1648,Z1648⟩,⟨Z2444,(R (R Z6948 u6 6) u70 70),Z2444,Z2444⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3405,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1158,(R (R Z4573 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1850,(R (R (R Z5490 u56 56) u112 112) u120 120),Z1850,Z1850⟩,⟨Z2626,(R (R Z7025 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,⟨(R u27 Z1363 27),(R (R Z5053 u56 56) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2086,(R Z5736 u112 112),Z2086,Z2086⟩,⟨Z2778,(R Z7373 u77 77),Z2778,Z2778⟩⟩,⟨⟨Z784,Z3835,Z784,Z784⟩,⟨Z1525,Z5148,Z1525,Z1525⟩,⟨(R u108 Z2273 108),(R (R Z6083 u6 6) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7703,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3259 u123 123),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z1008 4),Z4280,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5377,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2541,(R (R (R Z6966 u6 6) u70 70) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z447 65),Z3462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),Z4648,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1888 37),(R (R (R Z5568 u56 56) u112 112) u120 120),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2656,Z7077,Z2656,Z2656⟩⟩,⟨⟨Z642,Z3694,Z642,Z642⟩,⟨(R u27 Z1400 27),Z5079,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2138 u44 44),(R Z5773 u112 112),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2827 u56 56),Z7464,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z3874,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1545,Z5171,Z1545,Z1545⟩,⟨(R u101 Z2316 101),(R (R Z6897 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z7764,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3288 u56 56),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1044,(R Z4396 u112 112),Z1044,Z1044⟩,⟨Z1760,(R (R Z5412 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2568,(R (R Z6983 u6 6) u70 70),Z2568,Z2568⟩⟩,⟨⟨Z485,Z3524,Z485,Z485⟩,⟨Z1229,(R (R Z4696 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u37 Z1911 37),Z5615,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2687,Z7140,Z2687,Z2687⟩⟩,⟨⟨Z713,Z3752,Z713,Z713⟩,⟨Z1461,Z5096,Z1461,Z1461⟩,⟨Z2162,(R (R (R Z5819 u56 56) u112 112) u120 120),Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z7531,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z905,(R Z4096 u112 112),Z905,Z905⟩,⟨(R u91 Z1580 91),(R (R Z5189 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2374,(R (R Z6914 u6 6) u70 70),Z2374,Z2374⟩,⟨Z3168,Z7814,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3326,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,(R (R Z4498 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z1817 u103 103),Z5452,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2588,(R (R Z7001 u6 6) u70 70),Z2588,Z2588⟩⟩,⟨⟨Z511,Z3595,Z511,Z511⟩,⟨Z1326,Z4916,Z1326,Z1326⟩,⟨(R u37 Z1972 37),Z5685,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2714 37),Z7278,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,⟨Z1507,Z5125,Z1507,Z1507⟩,⟨Z2211,(R (R Z5869 u56 56) u120 120),Z2211,Z2211⟩,⟨(R u57 Z2954 57),Z7644,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z925,Z4142,Z925,Z925⟩,⟨Z1628,(R Z5270 u112 112),Z1628,Z1628⟩,⟨Z2403,(R (R (R Z6931 u6 6) u70 70) u77 77),Z2403,Z2403⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),Z4222,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5333 u112 112),Z1652,Z1652⟩,⟨Z2451,(R (R Z6953 u6 6) u70 70),Z2451,Z2451⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3417,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1163,Z4584,Z1163,Z1163⟩,⟨(R u108 Z1861 108),(R (R Z5495 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2633,(R (R Z7029 u6 6) u70 70),Z2633,Z2633⟩⟩,⟨⟨Z592,Z3649,Z592,Z592⟩,⟨(R u91 Z1379 91),Z5063,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2102 121),(R (R Z5748 u56 56) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2796,(R Z7415 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z792 8),Z3854,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1529,(R (R Z5153 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u37 Z2278 37),(R (R Z6884 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3074,Z7737,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3264,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1022,(R (R Z4300 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1712,(R (R Z5386 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2551,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2551,Z2551⟩⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨Z1201,(R (R (R Z4659 u56 56) u112 112) u120 120),Z1201,Z1201⟩,⟨(R u101 Z1893 101),(R (R Z5583 u56 56) u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2663,Z7092,Z2663,Z2663⟩⟩,⟨⟨Z672,Z3713,Z672,Z672⟩,⟨(R u91 Z1422 91),Z5083,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2147 108),Z5777,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2845,Z7475,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z836 1),Z3881,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1550,(R Z5175 u112 112),Z1550,Z1550⟩,⟨Z2332,(R (R (R Z6901 u6 6) u70 70) u77 77),Z2332,Z2332⟩,⟨Z3129,Z7774,Z3129,Z3129⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3303,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z4436,Z1063,Z1063⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨Z2574,(R (R Z6988 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z492,Z3545,Z492,Z492⟩,⟨(R Z1249 u120 120),(R (R Z4714 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1934 101),(R (R Z5639 u56 56) u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2694 u120 120),Z7167,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3756,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z5105,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨Z2181,(R (R (R Z5839 u56 56) u112 112) u120 120),Z2181,Z2181⟩,⟨(R u121 Z2939 121),(R Z7574 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z909,Z4112,Z909,Z909⟩,⟨(R u91 Z1590 91),Z5195,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2378 u112 112),(R (R (R Z6918 u6 6) u70 70) u77 77),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3175,Z7850,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z300,Z3341,Z300,Z300⟩,⟨Z1132,Z4510,Z1132,Z1132⟩,⟨(R u4 Z1822 4),Z5462,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2592,(R (R Z7006 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨(R u27 Z528 27),Z3604,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1344,Z4964,Z1344,Z1344⟩,⟨(R u8 Z2026 8),Z5696,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u101 Z2729 101),Z7289,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z760,Z3811,Z760,Z760⟩,⟨Z1511,(R Z5131 u112 112),Z1511,Z1511⟩,⟨(R u108 Z2252 108),(R (R Z6031 u6 6) u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z7656,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z929,Z4154,Z929,Z929⟩,⟨Z1632,(R Z5292 u112 112),Z1632,Z1632⟩,⟨Z2408,(R (R Z6935 u6 6) u70 70),Z2408,Z2408⟩,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z4168,Z934,Z934⟩,⟨Z1641,(R (R Z5307 u56 56) u120 120),Z1641,Z1641⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6941 u6 6) u70 70),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩⟩,⟨⟨Z343,Z3382,Z343,Z343⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4538 u56 56) u120 120),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u4 Z1831 4),Z5472,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2604,(R (R Z7012 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨(R u91 Z548 91),Z3620,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1352,(R (R Z4998 u56 56) u120 120),Z1352,Z1352⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5705,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R Z2748 u85 85),(R Z7335 u77 77),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z773 u77 77),Z3820,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1517,Z5137,Z1517,Z1517⟩,⟨(R u108 Z2263 108),(R (R Z6057 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),Z7688,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4250,Z985,Z985⟩,⟨Z1657,(R (R Z5359 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u57 Z2490 57),(R (R Z6958 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u1 Z411 1),Z3441,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,(R (R Z4608 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u37 Z1878 37),Z5507,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2645 u123 123),(R (R Z7034 u6 6) u70 70),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u108 Z607 108),Z3666,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),Z5070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2122,Z5759,Z2122,Z2122⟩,⟨(R Z2801 u120 120),Z7439,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z804,Z3862,Z804,Z804⟩,⟨Z1538,Z5160,Z1538,Z1538⟩,⟨(R u37 Z2291 37),(R (R Z6889 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3092 108),Z7745,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u68 68),(R Z4344 u112 112),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1736,(R Z5397 u112 112),Z1736,Z1736⟩,⟨Z2557,(R (R Z6976 u6 6) u70 70),Z2557,Z2557⟩⟩,⟨⟨Z475,Z3496,Z475,Z475⟩,⟨(R u8 Z1209 8),(R Z4670 u112 112),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1903 101),Z5596,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2673 u56 56),Z7118,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z681,Z3742,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5089,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2155 108),(R (R Z5785 u56 56) u120 120),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7493 u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z3934,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1559 27),Z5180,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2345,(R (R Z6906 u6 6) u70 70),Z2345,Z2345⟩,⟨(R u121 Z3142 121),Z7793,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),(R (R Z3315 u112 112) u120 120),(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1095,(R (R Z4456 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1799,(R (R Z5439 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2581,(R (R Z6993 u6 6) u70 70),Z2581,Z2581⟩⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1959 37),(R Z5656 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2699 u120 120),Z7205,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z726,Z3763,Z726,Z726⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨(R Z2195 u44 44),(R Z5850 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7607 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,⟨(R u91 Z1598 91),Z5206,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2383,(R (R (R Z6923 u6 6) u70 70) u77 77),Z2383,Z2383⟩,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3210,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z4178,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1645,Z5315,Z1645,Z1645⟩,⟨Z2438,(R (R Z6945 u6 6) u70 70),Z2438,Z2438⟩⟩,⟨⟨(R Z352 u103 103),Z3388,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u108 Z1846 108),(R Z5481 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2618,(R (R Z7022 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z557 91),Z3637,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1356 u89 89),(R Z5040 u112 112),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u57 Z2067 57),(R (R Z5721 u56 56) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2775 u56 56),(R Z7365 u77 77),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u8 Z779 8),Z3825,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1521,Z5145,Z1521,Z1521⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6069 u6 6) u70 70),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7696,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3253,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z1003 4),Z4267,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5373,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z429,Z3447,Z429,Z429⟩,⟨Z1194,(R (R Z4634 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u37 Z1882 37),(R Z5552 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2650,(R Z7057 u77 77),Z2650,Z2650⟩⟩,⟨⟨Z637,Z3690,Z637,Z637⟩,⟨(R u27 Z1396 27),Z5074,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2135,(R (R (R Z5770 u56 56) u112 112) u120 120),Z2135,Z2135⟩,⟨(R Z2805 u120 120),Z7450,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z824 u72 72),Z3868,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1542,(R Z5165 u112 112),Z1542,Z1542⟩,⟨(R u101 Z2307 101),(R (R Z6893 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3097 108),Z7756,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3280,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u68 68),Z4362,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1754,(R Z5402 u112 112),Z1754,Z1754⟩,⟨Z2563,(R (R Z6980 u6 6) u70 70),Z2563,Z2563⟩⟩,⟨⟨Z482,Z3519,Z482,Z482⟩,⟨(R u8 Z1218 8),(R (R Z4680 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1907 37),Z5606,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2681,Z7134,Z2681,Z2681⟩⟩,⟨⟨Z690,Z3747,Z690,Z690⟩,⟨Z1446,Z5093,Z1446,Z1446⟩,⟨(R u108 Z2159 108),Z5805,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2916 57),Z7516,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z898,Z4080,Z898,Z898⟩,⟨(R u27 Z1566 27),Z5185,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2353,(R (R Z6911 u6 6) u70 70),Z2353,Z2353⟩,⟨(R u121 Z3150 121),Z7810,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3321,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1100,(R Z4486 u112 112),Z1100,Z1100⟩,⟨(R Z1813 u103 103),(R Z5447 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2585,(R (R Z6998 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨Z508,Z3589,Z508,Z508⟩,⟨Z1318,Z4910,Z1318,Z1318⟩,⟨(R u37 Z1969 37),(R (R Z5668 u56 56) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2708 37),Z7252,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,⟨Z1504,Z5117,Z1504,Z1504⟩,⟨(R u108 Z2203 108),(R (R Z5859 u56 56) u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2951 57),Z7633,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z922,Z4134,Z922,Z922⟩,⟨Z1621,Z5220,Z1621,Z1621⟩,⟨Z2392,(R (R (R Z6928 u6 6) u70 70) u77 77),Z2392,Z2392⟩,Z3194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3225,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4188,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R (R Z5323 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2445,(R (R Z6949 u6 6) u70 70),Z2445,Z2445⟩⟩,⟨⟨(R u8 Z361 8),Z3412,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1160,(R (R Z4574 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u108 Z1852 108),(R Z5491 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2627,(R (R Z7026 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨(R u4 Z576 4),Z3644,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u27 Z1365 27),Z5057,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2093 121),(R Z5737 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2779 u56 56),(R Z7376 u77 77),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u8 Z785 8),Z3839,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1526,(R Z5150 u112 112),Z1526,Z1526⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6085 u6 6) u70 70),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3052,Z7719,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,(R Z4286 u112 112),Z1011,Z1011⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5378 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2544,(R (R (R Z6967 u6 6) u70 70) u85 85),Z2544,Z2544⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3463,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1198 u85 85),(R Z4654 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1890 101),(R Z5570 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2657,Z7078,Z2657,Z2657⟩⟩,⟨⟨Z643,Z3703,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5080,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2140 u44 44),Z5774,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2829 u56 56),Z7466,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z3875,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1546,(R Z5172 u112 112),Z1546,Z1546⟩,⟨(R Z2325 u77 77),(R (R Z6898 u6 6) u70 70),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 Z3106 57),Z7765,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3291,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1047,(R (R Z4406 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1761,(R (R Z5413 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2570,(R (R Z6984 u6 6) u70 70),Z2570,Z2570⟩⟩,⟨⟨Z486,Z3525,Z486,Z486⟩,⟨Z1232,Z4706,Z1232,Z1232⟩,⟨(R u37 Z1913 37),(R (R Z5621 u56 56) u120 120),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2688,Z7148,Z2688,Z2688⟩⟩,⟨⟨Z716,Z3753,Z716,Z716⟩,⟨Z1467,(R (R Z5098 u56 56) u120 120),Z1467,Z1467⟩,⟨Z2163,Z5826,Z2163,Z2163⟩,⟨(R u121 Z2931 121),Z7540,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z906,(R (R Z4106 u56 56) u120 120),Z906,Z906⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2375,(R (R Z6915 u6 6) u70 70),Z2375,Z2375⟩,⟨Z3172,Z7839,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3327,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,(R (R Z4500 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨Z2589,(R (R Z7003 u6 6) u70 70),Z2589,Z2589⟩⟩,⟨⟨Z512,Z3598,Z512,Z512⟩,⟨Z1329,(R (R Z4917 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u37 Z1973 37),(R (R (R Z5689 u56 56) u112 112) u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2716 37),Z7279,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z757,Z3794,Z757,Z757⟩,⟨Z1508,Z5127,Z1508,Z1508⟩,⟨Z2214,(R (R Z5870 u56 56) u120 120),Z2214,Z2214⟩,⟨(R u57 Z2955 57),Z7648,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z926,Z4144,Z926,Z926⟩,⟨Z1629,(R (R Z5273 u56 56) u120 120),Z1629,Z1629⟩,⟨Z2404,(R (R Z6932 u6 6) u70 70),Z2404,Z2404⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R Z4226 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z5342,Z1653,Z1653⟩,⟨Z2455,(R (R Z6954 u6 6) u70 70),Z2455,Z2455⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3420,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1164,Z4586,Z1164,Z1164⟩,⟨(R Z1867 u68 68),(R (R Z5499 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2639,(R (R Z7030 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u108 Z595 108),Z3651,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2106 121),(R (R Z5749 u56 56) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2797,(R Z7418 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z794 8),Z3858,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1530,Z5154,Z1530,Z1530⟩,⟨(R u37 Z2281 37),(R (R (R Z6885 u6 6) u70 70) u77 77),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3075 u44 44),Z7740,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨Z35,Z3265,Z35,Z35⟩,⟨Z1026,Z4322,Z1026,Z1026⟩,⟨Z1726,Z5388,Z1726,Z1726⟩,⟨Z2552,(R (R Z6971 u6 6) u70 70),Z2552,Z2552⟩⟩,⟨⟨Z465,Z3489,Z465,Z465⟩,⟨Z1202,(R (R (R Z4660 u56 56) u112 112) u120 120),Z1202,Z1202⟩,⟨(R u101 Z1898 101),Z5587,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2667,(R Z7097 u85 85),Z2667,Z2667⟩⟩,⟨⟨Z674,Z3716,Z674,Z674⟩,⟨(R u91 Z1423 91),(R (R Z5084 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2148,(R (R Z5779 u56 56) u120 120),Z2148,Z2148⟩,⟨Z2847,Z7481,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z842 1),Z3883,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1551,(R Z5176 u112 112),Z1551,Z1551⟩,⟨Z2335,(R (R Z6902 u6 6) u70 70),Z2335,Z2335⟩,⟨(R u121 Z3132 121),Z7775,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3311 u112 112) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R Z4442 u112 112),Z1065,Z1065⟩,⟨Z1773,(R Z5424 u112 112),Z1773,Z1773⟩,⟨Z2577,(R (R Z6989 u6 6) u70 70),Z2577,Z2577⟩⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4716 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z1936 101),(R (R Z5647 u56 56) u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2695 u120 120),(R Z7182 u77 77),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z722 u70 70) u77 77),Z3757,(R (R Z722 u70 70) u77 77),(R (R Z722 u70 70) u77 77)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5106,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2188,(R Z5841 u112 112),Z2188,Z2188⟩,⟨(R u121 Z2940 121),(R Z7589 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z910,Z4118,Z910,Z910⟩,⟨(R u91 Z1591 91),Z5198,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2379 u112 112),(R (R (R (R Z6919 u6 6) u70 70) u77 77) u85 85),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3178⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3351,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1134,Z4512,Z1134,Z1134⟩,⟨Z1824,Z5465,Z1824,Z1824⟩,⟨Z2593,(R (R Z7007 u6 6) u70 70),Z2593,Z2593⟩⟩,⟨⟨(R u27 Z531 27),Z3613,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1345,Z4965,Z1345,Z1345⟩,⟨(R u8 Z2029 8),Z5700,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2732 101),(R Z7296 u77 77),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z768,Z3813,Z768,Z768⟩,⟨Z1512,Z5132,Z1512,Z1512⟩,⟨(R u108 Z2253 108),(R (R Z6041 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),Z7661,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z930,Z4156,Z930,Z930⟩,⟨Z1634,(R (R (R Z5294 u56 56) u112 112) u120 120),Z1634,Z1634⟩,⟨Z2420,(R (R Z6936 u6 6) u70 70),Z2420,Z2420⟩,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3207,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4172,Z935,Z935⟩,⟨Z1642,(R (R Z5309 u56 56) u120 120),Z1642,Z1642⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6942 u6 6) u70 70),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3384,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4540 u56 56) u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u4 Z1834 4),(R Z5474 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2606,(R (R Z7013 u6 6) u70 70),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z550 91),Z3632,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1353,Z5003,Z1353,Z1353⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z5707,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2753,(R Z7349 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R Z774 u77 77),Z3822,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1518,Z5139,Z1518,Z1518⟩,⟨(R u108 Z2264 108),(R (R Z6059 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2980 121),Z7691,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z4252,Z989,Z989⟩,⟨Z1658,Z5360,Z1658,Z1658⟩,⟨(R u57 Z2493 57),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u1 Z415 1),Z3443,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1183,Z4614,Z1183,Z1183⟩,⟨(R u37 Z1879 37),Z5530,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2646 u123 123),(R (R Z7035 u6 6) u70 70),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u108 Z610 108),Z3668,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5071,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2124,(R Z5761 u112 112),Z2124,Z2124⟩,⟨(R Z2802 u120 120),Z7440,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z806,Z3863,Z806,Z806⟩,⟨Z1539,(R (R Z5161 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u37 Z2294 37),(R (R Z6890 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u108 Z3094 108),Z7746,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3274,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z4348,Z1037,Z1037⟩,⟨Z1737,(R (R (R Z5399 u56 56) u112 112) u120 120),Z1737,Z1737⟩,⟨Z2558,(R (R Z6977 u6 6) u70 70),Z2558,Z2558⟩⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨Z1212,(R Z4671 u112 112),Z1212,Z1212⟩,⟨(R (R u101 Z1904 101) u103 103),Z5599,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2675,Z7119,Z2675,Z2675⟩⟩,⟨⟨Z683,Z3743,Z683,Z683⟩,⟨(R u91 Z1428 91),Z5090,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2156 108),Z5786,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7504,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z883,Z4052,Z883,Z883⟩,⟨(R u27 Z1560 27),Z5181,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2348,(R (R Z6907 u6 6) u70 70),Z2348,Z2348⟩,⟨(R u121 Z3143 121),Z7794,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3316 u112 112) u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1096,Z4466,Z1096,Z1096⟩,⟨Z1801,Z5441,Z1801,Z1801⟩,⟨Z2582,(R (R Z6995 u6 6) u70 70),Z2582,Z2582⟩⟩,⟨⟨Z504,Z3574,Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1960 37),(R (R Z5659 u56 56) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z7239,Z2700,Z2700⟩⟩,⟨⟨Z727,Z3764,Z727,Z727⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨(R u108 Z2197 108),(R (R Z5853 u56 56) u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),(R Z7608 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z918,Z4128,Z918,Z918⟩,⟨Z1603,Z5212,Z1603,Z1603⟩,⟨Z2385,(R (R (R Z6924 u6 6) u70 70) u77 77),Z2385,Z2385⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z951 27),Z4180,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1646,Z5317,Z1646,Z1646⟩,⟨Z2439,(R (R (R Z6946 u6 6) u70 70) u85 85),Z2439,Z2439⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3390,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1151,Z4552,Z1151,Z1151⟩,⟨Z1847,Z5485,Z1847,Z1847⟩,⟨Z2621,(R (R Z7023 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z558 91),Z3639,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1357 u89 89),(R (R Z5051 u56 56) u120 120),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u57 Z2076 57),(R (R Z5728 u56 56) u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2776 u56 56),(R Z7371 u77 77),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z782 8),Z3830,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1523,Z5146,Z1523,Z1523⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6071 u6 6) u70 70),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7700,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z1005 4),Z4276,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5375 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2529 121),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3449,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),(R (R Z4636 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1883 37),Z5557,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2651,Z7071,Z2651,Z2651⟩⟩,⟨⟨Z639,Z3691,Z639,Z639⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2136,(R Z5771 u112 112),Z2136,Z2136⟩,⟨Z2806,Z7453,Z2806,Z2806⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z3872,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1543,(R (R Z5168 u56 56) u120 120),Z1543,Z1543⟩,⟨(R u101 Z2310 101),(R (R Z6895 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3098 108),Z7757,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3283,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u68 68),Z4368,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1755,(R (R Z5404 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2564,(R (R Z6981 u6 6) u70 70),Z2564,Z2564⟩⟩,⟨⟨Z483,Z3521,Z483,Z483⟩,⟨(R Z1223 u56 56),Z4688,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1908 37),(R Z5610 u112 112),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2682,Z7135,Z2682,Z2682⟩⟩,⟨⟨Z709,Z3749,Z709,Z709⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨Z2160,(R (R Z5812 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2917 57),Z7520,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z901,Z4088,Z901,Z901⟩,⟨(R u27 Z1570 27),(R (R Z5187 u56 56) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2354,(R (R Z6912 u6 6) u70 70),Z2354,Z2354⟩,⟨Z3155,Z7811,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3323,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1102,(R Z4488 u112 112),Z1102,Z1102⟩,⟨(R Z1814 u103 103),(R (R Z5450 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2586,(R (R Z6999 u6 6) u70 70),Z2586,Z2586⟩⟩,⟨⟨Z509,Z3591,Z509,Z509⟩,⟨Z1319,Z4911,Z1319,Z1319⟩,⟨(R u37 Z1970 37),Z5669,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2710 37),Z7266,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z747,Z3783,Z747,Z747⟩,⟨Z1505,(R Z5120 u112 112),Z1505,Z1505⟩,⟨(R u108 Z2205 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2952 57),Z7634,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z923,Z4136,Z923,Z923⟩,⟨Z1622,Z5233,Z1622,Z1622⟩,⟨Z2395,(R (R (R Z6929 u6 6) u70 70) u77 77),Z2395,Z2395⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3227,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z4190,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5325,Z1650,Z1650⟩,⟨Z2449,(R (R Z6950 u6 6) u70 70),Z2449,Z2449⟩⟩,⟨⟨(R u8 Z362 8),Z3413,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1161,(R (R Z4575 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u108 Z1855 108),(R Z5492 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2630,(R (R Z7027 u6 6) u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u4 Z579 4),Z3645,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u27 Z1371 27),Z5058,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2096 121),(R (R Z5743 u56 56) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2784,(R Z7384 u77 77),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z786 8),Z3840,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1527,Z5151,Z1527,Z1527⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6087 u6 6) u70 70),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3063,Z7733,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3262 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,(R Z4288 u112 112),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5379,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2545,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2545,Z2545⟩⟩,⟨⟨Z459,Z3465,Z459,Z459⟩,⟨Z1199,(R (R (R Z4657 u56 56) u112 112) u120 120),Z1199,Z1199⟩,⟨(R u101 Z1891 101),(R (R Z5573 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2661,Z7085,Z2661,Z2661⟩⟩,⟨⟨Z644,Z3707,Z644,Z644⟩,⟨(R u27 Z1403 27),(R Z5081 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2144 108),(R (R Z5775 u56 56) u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2830 u56 56),Z7467,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z3878,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1547,(R Z5173 u112 112),Z1547,Z1547⟩,⟨Z2329,(R (R Z6899 u6 6) u70 70),Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7771,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3294,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1049,(R (R Z4408 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1762,(R (R Z5414 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2571,(R (R Z6986 u6 6) u70 70),Z2571,Z2571⟩⟩,⟨⟨Z488,Z3536,Z488,Z488⟩,⟨Z1238,(R (R Z4710 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u101 Z1932 101),(R (R (R Z5634 u56 56) u112 112) u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2689,Z7162,Z2689,Z2689⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z3754,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨Z1468,Z5099,Z1468,Z1468⟩,⟨Z2168,Z5835,Z2168,Z2168⟩,⟨(R u121 Z2932 121),(R Z7568 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z907,(R (R Z4108 u56 56) u120 120),Z907,Z907⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2376 u112 112),(R (R Z6916 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3173,Z7845,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3337,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1110,Z4502,Z1110,Z1110⟩,⟨Z1819,(R Z5457 u112 112),Z1819,Z1819⟩,⟨Z2590,(R (R Z7004 u6 6) u70 70),Z2590,Z2590⟩⟩,⟨⟨(R u27 Z518 27),Z3599,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1330,Z4937,Z1330,Z1330⟩,⟨(R u37 Z1974 37),(R Z5691 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2719 37),Z7280,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z758,Z3799,Z758,Z758⟩,⟨Z1509,Z5128,Z1509,Z1509⟩,⟨(R Z2222 u123 123),(R (R Z5871 u56 56) u120 120),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2956 57),Z7649,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z927,Z4148,Z927,Z927⟩,⟨Z1630,Z5275,Z1630,Z1630⟩,⟨Z2406,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2406,Z2406⟩,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3239,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z4228 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R (R Z5348 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2458 u44 44),(R (R Z6955 u6 6) u70 70),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3432,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1173,(R Z4594 u112 112),Z1173,Z1173⟩,⟨(R u37 Z1873 37),(R (R Z5503 u56 56) u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2641 u123 123),(R (R Z7031 u6 6) u70 70),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u108 Z598 108),Z3661,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1381 91),(R Z5066 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2109 121),(R Z5754 u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2798,Z7430,Z2798,Z2798⟩⟩,⟨⟨(R u8 Z795 8),Z3859,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1534,Z5155,Z1534,Z1534⟩,⟨(R u37 Z2284 37),(R (R Z6886 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3076 u44 44),Z7742,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3267,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1028,Z4324,Z1028,Z1028⟩,⟨Z1733,(R Z5390 u112 112),Z1733,Z1733⟩,⟨Z2553,(R (R Z6972 u6 6) u70 70),Z2553,Z2553⟩⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨Z1203,(R Z4662 u112 112),Z1203,Z1203⟩,⟨(R u101 Z1899 101),Z5588,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2668 u56 56),Z7108,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z675,Z3718,Z675,Z675⟩,⟨(R u91 Z1424 91),Z5085,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2150,Z5780,Z2150,Z2150⟩,⟨Z2850,Z7482,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z849 1),Z3885,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1552,(R Z5177 u112 112),Z1552,Z1552⟩,⟨Z2339,(R (R Z6903 u6 6) u70 70),Z2339,Z2339⟩,⟨(R u121 Z3136 121),Z7783,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3312 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1066,(R Z4443 u112 112),Z1066,Z1066⟩,⟨Z1787,(R (R Z5427 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2578,(R (R Z6990 u6 6) u70 70),Z2578,Z2578⟩⟩,⟨⟨Z497,Z3568,Z497,Z497⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4718 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1937 101),(R (R Z5648 u56 56) u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2696 u120 120),Z7192,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z723 u70 70),Z3758,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1496 u77 77) u89 89),(R Z5108 u112 112),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R Z2191 u44 44),(R (R (R Z5847 u56 56) u112 112) u120 120),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2942 121),(R Z7593 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z911,Z4120,Z911,Z911⟩,⟨(R u91 Z1592 91),(R Z5201 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2380,(R (R (R Z6920 u6 6) u70 70) u77 77),Z2380,Z2380⟩,Z3181⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3352,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1136,Z4520,Z1136,Z1136⟩,⟨(R u4 Z1825 4),(R Z5466 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2594,(R (R Z7008 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z541 91),Z3615,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨(R Z2032 u56 56),(R (R Z5702 u56 56) u120 120),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u101 Z2734 101),(R Z7302 u77 77),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z770,Z3814,Z770,Z770⟩,⟨Z1513,(R (R Z5134 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u108 Z2257 108),(R (R Z6043 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),Z7662,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z931,Z4160,Z931,Z931⟩,⟨Z1635,(R (R Z5299 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2424,(R (R Z6937 u6 6) u70 70),Z2424,Z2424⟩,Z3203⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43391 ok43391)
