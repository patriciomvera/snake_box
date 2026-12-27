import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999921246863400) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 8781713106670514438158) (lf 828759099802173576) (lf 828759099802173576)) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 10268778631) (lf 1117015865977405536) (lf 10268778631) (lf 10268778631)) (node (lf 11879686313) (lf 8781713113267584204826) (lf 11879686313) (lf 11879686313)) (lf 12839492374438441861204) (lf 141304358969537)) (node (node (lf 14429708439) (lf 1144052859924365436) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 8781650085962545086532) (lf 12819226783) (lf 12819226783)) (lf 130307497681093) (lf 3391797)) (node (node (lf 532505) (lf 8781388846397831544844) (lf 532505) (lf 532505)) (lf 1925339) (lf 13503584176538449985582) (lf 3244397))) (node (node (node (lf 1597579) (lf 1008913530995081268) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 108861583835156) (lf 59926403915789) (lf 59926403915789)) (lf 16711950551) (lf 9372081034554964132026)) (node (node (lf 1216014783430770703) (lf 1144050657881211000) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134152768102564) (lf 8117459195324550135844) (lf 134152768102564) (lf 134152768102564)) (lf 69825364451359) (lf 9482770504547611443392)) (node (node (lf 1269787) (lf 8191020976244990836744) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 9445732885811436437596) (lf 680003) (lf 680003)) (lf 1612349146651181094) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 8707754992490189996044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5302181903) (lf 141303419347121) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1035935129564659776) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 129752305074196) (lf 3154436111) (lf 3154436111)) (lf 1008923978503880856) (lf 1153060609606975724)) (node (node (lf 10134659219) (lf 1080987067146305576) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 108863462883376) (lf 4362543129) (lf 4362543129)) (lf 6510338141) (lf 3244301)) (node (node (lf 172045) (lf 8191237149027105013768) (lf 172045) (lf 172045)) (lf 1630279) (lf 16040960235) (lf 3260753)) (node (node (lf 8412490009117514285188) (lf 81373390077966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6107603027) (lf 2056403) (lf 3408255))) (node (node (node (lf 4764852231) (lf 1008922877850550356) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1261594) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846135515) (lf 1153061709118423230)) (node (node (lf 117110136316053) (lf 1117024661869101120) (lf 117110136316053) (lf 117110136316053)) (node (lf 16778772667) (lf 129755526299716) (lf 16778772667) (lf 16778772667)) (lf 15504023779) (lf 3309861)) (node (node (lf 105014032031887) (lf 5682263784414951669772) (lf 105014032031887) (lf 105014032031887)) (lf 13490495625) (lf 132507057823949) (lf 3162463)) (node (node (lf 1384489) (lf 107761669537806) (lf 1384489) (lf 1384489)) (lf 12544308438262509879316) (lf 16712114389) (lf 878307491057238046)))) (node (node (node (node (lf 548871) (lf 900827139401121836) (lf 548871) (lf 548871)) (node (lf 1342130966965370924) (lf 8117261028144852451348) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1540282755446259734) (lf 8389615675)) (node (node (lf 13490266249) (lf 131956697751652) (lf 13490266249) (lf 13490266249)) (node (lf 12953460905) (lf 8191147092427720228900) (lf 12953460905) (lf 12953460905)) (lf 139103322218709) (lf 141304224751857)) (node (node (lf 1677910025) (lf 76974940848136) (lf 1677910025) (lf 1677910025)) (node (lf 8657575985) (lf 120959567364166) (lf 8657575985) (lf 8657575985)) (lf 134706081079461) (lf 3408183)) (node (node (lf 1297089473536049176) (lf 8707655913298387664908) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 14832738501) (lf 132507192058031) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 1135014320561684532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 107762072190996) (lf 130303739076749) (lf 130303739076749)) (lf 16711868569) (lf 68727329366109)) (node (node (lf 11879440525) (lf 1080973871932833816) (lf 11879440525) (lf 11879440525)) (node (lf 1564857) (lf 8191345250811324891172) (lf 1564857) (lf 1564857)) (lf 105785658228184424664121374) (lf 3252619)) (node (node (lf 102815008776339) (lf 84671522357256) (lf 102815008776339) (lf 102815008776339)) (node (lf 1859779) (lf 129757271130206) (lf 1859779) (lf 1859779)) (lf 127008828350631) (lf 3293509)) (node (node (lf 125905424130211) (lf 8781641047976964751372) (lf 125905424130211) (lf 125905424130211)) (lf 14966972615) (lf 140753663541424) (lf 3473785))) (node (node (node (lf 10000375941) (lf 1144021520621748288) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 90170288537626) (lf 61026049777679) (lf 61026049777679)) (lf 1117015867118911640) (lf 70927023726687)) (node (node (lf 945840594210685075) (lf 7379508371979579588652) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8120639513) (lf 120958090969136) (lf 8120639513) (lf 8120639513)) (lf 8657838173) (lf 3211535)) (node (node (lf 1302559) (lf 8781641045777941495816) (lf 1302559) (lf 1302559)) (lf 7896134315035445444742) (lf 16846282987) (lf 3391829)) (node (node (lf 1368103) (lf 84671925010446) (lf 1368103) (lf 1368103)) (lf 14430150867) (lf 8389599349) (lf 878300893584719896))) (node (node (node (lf 13355786375) (lf 1117009268907638868) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 108861986488346) (lf 35737416605737) (lf 35737416605737)) (lf 14967070875) (lf 70927023841377)) (node (node (lf 7822230218758660702340) (lf 9371909869724328706120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523358271) (lf 122060555403356) (lf 8523358271) (lf 8523358271)) (lf 15772442787) (lf 3457321)) (node (node (lf 122608365592719) (lf 9445399575458545303564) (lf 122608365592719) (lf 122608365592719)) (lf 876635) (lf 139104127590573) (lf 3342687)) (node (node (lf 31338833158153) (lf 107761669537806) (lf 31338833158153) (lf 31338833158153)) (lf 14295916693) (lf 16980549813) (lf 1008913529518686238)))) (node (node (node (node (lf 1106053) (lf 878307492130979886) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 8191093040436098662420) (lf 3288702989) (lf 3288702989)) (lf 14967038103) (lf 16980599019)) (node (node (lf 1269899) (lf 131956831969382) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320616) (lf 108862657576996) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1135030266232520908) (lf 141304224555201)) (node (node (lf 84122774184073) (lf 78074452492296) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624272048) (lf 9445732873716808532038) (lf 106115624272048) (lf 106115624272048)) (lf 1099008066820260004) (lf 3522871)) (node (node (lf 15235063971) (lf 120955675049996) (lf 15235063971) (lf 15235063971)) (lf 14832738445) (lf 9372026984762366017742) (lf 3482023))) (node (node (node (lf 2483101701) (lf 131954483085370) (lf 2483101701) (lf 2483101701)) (node (lf 129754184654988) (lf 108861583835156) (lf 129754184654988) (lf 129754184654988)) (lf 16711852233) (lf 141304224768237)) (node (node (lf 9530605704) (lf 7822284265248361283614) (lf 9530605704) (lf 9530605704)) (node (lf 1564823) (lf 8707863092075386617892) (lf 1564823) (lf 1564823)) (lf 140202699579551) (lf 3547567)) (node (node (lf 981886983952621706) (lf 8117360100739585015816) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11953868501719538221060) (lf 9445804944504986124382) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 127008761233574) (lf 3227975)) (node (node (lf 99517413531813) (lf 9445732841830971326476) (lf 99517413531813) (lf 99517413531813)) (lf 14966972559) (lf 1007715) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1026930679290298440) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155279) (lf 8191093043734633545754) (lf 105015240155279) (lf 105015240155279)) (lf 8255152219) (lf 14093889002893577404478)) (node (node (lf 46732801122323) (lf 1080987067414741036) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526441) (lf 8781650074967428808752) (lf 12953526441) (lf 12953526441)) (lf 15101321437) (lf 3326223)) (node (node (lf 4228112399) (lf 129751499767816) (lf 4228112399) (lf 4228112399)) (lf 1646665) (lf 1639378441399517284) (lf 3408215)) (node (node (lf 6912598055) (lf 90169483231246) (lf 6912598055) (lf 6912598055)) (lf 14430134419) (lf 8389566565) (lf 963877532842246168))) (node (node (node (lf 13355901063) (lf 1026938375871692886) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 8707854079378573721626) (lf 106114751783085) (lf 106114751783085)) (lf 1810525) (lf 70927023611969)) (node (node (lf 2080579607) (lf 9371981927318366765128) (lf 2080579607) (lf 2080579607)) (node (lf 8523341871) (lf 1933420) (lf 8523341871) (lf 8523341871)) (lf 59930162520101) (lf 3244331)) (node (node (lf 999903581552459918) (lf 8191048000041778364428) (lf 999903581552459918) (lf 999903581552459918)) (lf 1794253) (lf 9298240007368015970476) (lf 3457381)) (node (node (lf 10920724719606218145800) (lf 8781541969884674048014) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16443482325) (lf 9298276040562678857908) (lf 878296496611885096)))) (node (node (node (node (lf 1204359) (lf 1135014320159031342) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 8117360107336654782484) (lf 7315234829) (lf 7315234829)) (lf 14430150857) (lf 17114816731)) (node (node (lf 918828891447050372) (lf 136355549569144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741415444) (lf 7305793448880598712356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 69825498701911) (lf 141303419248833)) (node (node (lf 10268876937) (lf 81372987424776) (lf 10268876937) (lf 10268876937)) (node (lf 1153027620231119024) (lf 8781713137456840015942) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1099008066820014244) (lf 3522875)) (node (node (lf 29140078370853) (lf 107761535320076) (lf 29140078370853) (lf 29140078370853)) (lf 909391) (lf 9372022478413690945710) (lf 3473779))) (node (node (node (lf 4630618117) (lf 954870336271843392) (lf 4630618117) (lf 4630618117)) (node (lf 3288719375) (lf 120956211920916) (lf 3288719375) (lf 3288719375)) (lf 15101141145) (lf 141304224719069)) (node (node (lf 11812307080) (lf 1080987066475216926) (lf 11812307080) (lf 11812307080)) (node (lf 3825639465) (lf 1441840) (lf 3825639465) (lf 3825639465)) (lf 9371950412022486253726) (lf 3227913)) (node (node (lf 761883) (lf 1114120) (lf 761883) (lf 761883)) (lf 7822338331541218279556) (lf 893035) (lf 3342667)) (node (node (lf 125906229502117) (lf 8781713105571002810380) (lf 125906229502117) (lf 125906229502117)) (lf 22549217352) (lf 2056437) (lf 3441021))) (node (node (node (lf 1543577607) (lf 1135017070347386952) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 8707655920994969059354) (lf 131404458745999) (lf 131404458745999)) (lf 6376087579) (lf 141304358887615)) (node (node (lf 5704687637) (lf 9371846811632964010042) (lf 5704687637) (lf 5704687637)) (node (lf 16711622825) (lf 8781713125362212110384) (lf 16711622825) (lf 16711622825)) (lf 140752589668572) (lf 3277089)) (node (node (lf 52228882882575) (lf 6051171644292049518604) (lf 52228882882575) (lf 52228882882575)) (lf 4899512329) (lf 1639378441399468076) (lf 3539287)) (node (node (lf 11745419399) (lf 8117360104038119899150) (lf 11745419399) (lf 11745419399)) (lf 51132995625029) (lf 7852564533) (lf 131954482806808))) (node (node (node (lf 9740205143286557491204) (lf 1144031966183538774) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460911) (lf 9445732849527552720922) (lf 12953460911) (lf 12953460911)) (lf 68725987057749) (lf 70926620958785)) (node (node (lf 14429659287) (lf 1135039062526099552) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 8781541999571487998020) (lf 12953575583) (lf 12953575583)) (lf 59930162274341) (lf 3178801)) (node (node (lf 794655) (lf 90169349013516) (lf 794655) (lf 794655)) (lf 1794255) (lf 69826438324271) (lf 3506535)) (node (node (lf 97318121808009) (lf 8781650056275731136526) (lf 97318121808009) (lf 97318121808009)) (lf 16443416725) (lf 206716776947768) (lf 954870334661230632))))) (node (node (node (node (node (lf 286725) (lf 1135014319756378152) (lf 286725) (lf 286725)) (node (lf 828759099802157192) (lf 6493947549655459119124) (lf 828759099802157192) (lf 828759099802157192)) (lf 1761367) (lf 8523849851)) (node (node (lf 110511187370119) (lf 1135030264486920288) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953460909) (lf 96768029491236) (lf 12953460909) (lf 12953460909)) (lf 123709890978005) (lf 141304358904033)) (node (node (lf 14429642887) (lf 7305541231908302716936) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 9445732872617296904260) (lf 17114325167) (lf 17114325167)) (lf 130307497681061) (lf 3506485)) (node (node (lf 794649) (lf 7305703363693911605260) (lf 794649) (lf 794649)) (lf 1794187) (lf 13503584176538181550126) (lf 3309933))) (node (node (node (lf 1335443) (lf 1026927929504596020) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 120956211920916) (lf 97318390243469) (lf 97318390243469)) (lf 15101255833) (lf 2072701)) (node (node (lf 11745353871) (lf 1144052856904466556) (lf 11745353871) (lf 11745353871)) (node (lf 134152768102548) (lf 108862657576996) (lf 134152768102548) (lf 134152768102548)) (lf 69825364418591) (lf 9482761497348356702400)) (node (node (lf 3959676955) (lf 81372987424776) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 129757136912476) (lf 1614019) (lf 1614019)) (lf 1612345298024710182) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 8781541968785162420236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7449862223) (lf 140753663541484) (lf 3408249))) (node (node (node (lf 10000343173) (lf 131954483134528) (lf 10000343173) (lf 10000343173)) (node (lf 4228243471) (lf 130851816718356) (lf 4228243471) (lf 4228243471)) (lf 1117015867253227672) (lf 1153060609606975708)) (node (node (lf 10403094675) (lf 1080989266169593896) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 8707755012281399296048) (lf 8120705081) (lf 8120705081)) (lf 8657838175) (lf 3293453)) (node (node (lf 761877) (lf 107761266884616) (lf 761877) (lf 761877)) (lf 56630687899719) (lf 15906726115) (lf 3293521)) (node (node (lf 8412526037914533249156) (lf 8191020979543525720078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6107619411) (lf 1859795) (lf 3441023))) (node (node (node (lf 9597689991) (lf 1026937276360065108) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 130852219371546) (lf 1450033) (lf 1450033)) (lf 14832853147) (lf 1153061708313116862)) (node (node (lf 810731505810817156) (lf 1135039060378615872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 137451705688218) (lf 130855037943876) (lf 137451705688218) (lf 137451705688218)) (lf 15772459235) (lf 3375401)) (node (node (lf 122606218076303) (lf 8117234002149041668108) (lf 122606218076303) (lf 122606218076303)) (lf 110514207752328) (lf 132507057823917) (lf 3211615)) (node (node (lf 22542605918217) (lf 120955809267726) (lf 22542605918217) (lf 22542605918217)) (lf 12544308434414017740820) (lf 16712114357) (lf 900827138461597726)))) (node (node (node (node (lf 286739) (lf 1026927928967725100) (lf 286739) (lf 286739)) (node (lf 1342130966965354530) (lf 90169885884436) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14967038163) (lf 8523833435)) (node (node (lf 7379454317793297612932) (lf 1117018065000661092) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 96768029491236) (lf 132504104607913) (lf 132504104607913)) (lf 9298167940976811344076) (lf 141304224751809)) (node (node (lf 1677893641) (lf 8781280757807751200776) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705568816) (lf 122059079008326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 130307497435301) (lf 3424567)) (node (node (lf 303139) (lf 8781442889593360089100) (lf 303139) (lf 303139)) (lf 15906480325) (lf 140203907735727) (lf 3285391))) (node (node (node (lf 1089541) (lf 1144021519816441908) (lf 1089541) (lf 1089541)) (node (lf 96768634421388) (lf 8781532965983954173972) (lf 96768634421388) (lf 96768634421388)) (lf 15101239497) (lf 14020102025499227619436)) (node (node (lf 11879440521) (lf 9371846792941266337816) (lf 11879440521) (lf 11879440521)) (node (lf 1515687) (lf 120957285662756) (lf 1515687) (lf 1515687)) (lf 105785658228184424395685918) (lf 3318163)) (node (node (lf 120409073901723) (lf 90169080578056) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 130856782774366) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3342661)) (node (node (lf 99517413499043) (lf 122055186694156) (lf 99517413499043) (lf 99517413499043)) (lf 16040714439) (lf 140753663525040) (lf 3506553))) (node (node (node (lf 11074117765) (lf 954873085252239432) (lf 11074117765) (lf 11074117765)) (node (lf 61027123585039) (lf 7231862351899992031258) (lf 61027123585039) (lf 61027123585039)) (lf 1794139) (lf 70927023726655)) (node (node (lf 1220629) (lf 8412616112101741101100) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 8707854091473201627184) (lf 12953526453) (lf 12953526453)) (lf 794717) (lf 3244303)) (node (node (lf 2080595983) (lf 9445723832432693313544) (lf 2080595983) (lf 2080595983)) (lf 8486430125394151096454) (lf 1126030764565946594) (lf 3473749)) (node (node (lf 2751782947) (lf 84671925010446) (lf 2751782947) (lf 2751782947)) (lf 14698586323) (lf 8121131109) (lf 878307490654584856))) (node (node (node (lf 10134610055) (lf 1135023667417153620) (lf 10134610055) (lf 10134610055)) (node (lf 1369121227842879528) (lf 8707755000186771390490) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14698569883) (lf 70927023841345)) (node (node (lf 954862087049461892) (lf 1080987069293789256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341807) (lf 1802332) (lf 4228341807) (lf 4228341807)) (lf 8634112179769926238370) (lf 3522857)) (node (node (lf 855771350710796430) (lf 6051225687487578062860) (lf 855771350710796430) (lf 855771350710796430)) (lf 1486246157188972610) (lf 9298240007368016167116) (lf 3514795)) (node (node (lf 31339370061833) (lf 8781532962685419290638) (lf 31339370061833) (lf 31339370061833)) (lf 121510330785989) (lf 16443547861) (lf 131954482855966)))) (node (node (node (node (lf 1204357) (lf 900827139535339566) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 90169885884436) (lf 7315267629) (lf 7315267629)) (lf 14430036119) (lf 16980599003)) (node (node (lf 1155085) (lf 1117019164512288870) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 120957285662756) (lf 1482805) (lf 1482805)) (lf 1135028616763703500) (lf 141303956250849)) (node (node (lf 10268893333) (lf 78074452492296) (lf 10268893333) (lf 10268893333)) (node (lf 1153027620231119024) (lf 129755660517446) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1062975421309026468) (lf 3359035)) (node (node (lf 124255955353763) (lf 1146892) (lf 124255955353763) (lf 124255955353763)) (lf 15906480269) (lf 8855513644349823500462) (lf 3359091))) (node (node (node (lf 4630585349) (lf 1116999922454822970) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8707754996888236507156) (lf 1433647) (lf 1433647)) (lf 14295834777) (lf 141304224768221)) (node (node (lf 96766553849992) (lf 8412580075608140677150) (lf 96766553849992) (lf 96766553849992)) (node (lf 1368215) (lf 129753378816036) (lf 1368215) (lf 1368215)) (lf 9371954918371161194702) (lf 3383707)) (node (node (lf 981886983751221386) (lf 96766150443016) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953940559313576148996) (lf 130857722298476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1071983720075411622) (lf 3162443)) (node (node (lf 125906229469349) (lf 129751768203276) (lf 125906229469349) (lf 125906229469349)) (lf 16040714383) (lf 1007699) (lf 3375485))) (node (node (node (lf 13221798021) (lf 1035937878545055816) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 8707601877799440515098) (lf 131404458762415) (lf 131404458762415)) (lf 6241869851) (lf 14093889002893577273406)) (node (node (lf 3556974613) (lf 9371846805035894243374) (lf 3556974613) (lf 3556974613)) (node (lf 12953526425) (lf 129754184122416) (lf 12953526425) (lf 12953526425)) (lf 141302345490653) (lf 3391763)) (node (node (lf 6375596047) (lf 130851011411976) (lf 6375596047) (lf 6375596047)) (lf 4899528773) (lf 1639370194860933164) (lf 3424599)) (node (node (lf 11745435815) (lf 8191093037137563779086) (lf 11745435815) (lf 11745435815)) (lf 14698569875) (lf 8389566549) (lf 1008913529116033048))) (node (node (node (lf 13356032135) (lf 131955758227542) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783081) (lf 122056126218266) (lf 106114751783081) (lf 106114751783081)) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 5838675991) (lf 1144046260170244168) (lf 5838675991) (lf 5838675991)) (node (lf 8523341855) (lf 1949806) (lf 8523341855) (lf 8523341855)) (lf 55531981545509) (lf 3309867)) (node (node (lf 999903581552427150) (lf 84671790792716) (lf 999903581552427150) (lf 999903581552427150)) (lf 1925325) (lf 9298226494919463764140) (lf 3359079)) (node (node (lf 97318121824421) (lf 120955809267726) (lf 97318121824421) (lf 97318121824421)) (lf 14832803989) (lf 206716776947828) (lf 878300894658461736)))) (node (node (node (node (lf 1335431) (lf 878307492533633076) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 96766955749396) (lf 26941055082509) (lf 26941055082509)) (lf 16711868629) (lf 17114816699)) (node (node (lf 1171471) (lf 138554572824700) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 8117450188125295378468) (lf 101716973625493) (lf 101716973625493)) (lf 53332690001951) (lf 9482770506747171700960)) (node (node (lf 12416393365) (lf 7231790284410349322248) (lf 12416393365) (lf 12416393365)) (node (lf 140750441873584) (lf 9445795924111591833670) (lf 140750441873584) (lf 140750441873584)) (lf 1892455) (lf 3350935)) (node (node (lf 55528357437477) (lf 8781532961585907662860) (lf 55528357437477) (lf 55528357437477)) (lf 647183) (lf 141303419363565) (lf 3506547))) (node (node (node (lf 2483200005) (lf 963877535526600768) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 8781641052375011262484) (lf 7449485359) (lf 7449485359)) (lf 16711950489) (lf 141304224653533)) (node (node (lf 1204243) (lf 9371846801737359360040) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 7305793455477668479024) (lf 3825639449) (lf 3825639449)) (lf 1843297) (lf 3326217)) (node (node (lf 1812111373) (lf 130851011411976) (lf 1812111373) (lf 1812111373)) (lf 8412634141899923931268) (lf 7449960547) (lf 3178833)) (node (node (lf 125906229436549) (lf 5682263785514463297550) (lf 125906229436549) (lf 125906229436549)) (lf 22549364814) (lf 2007267) (lf 3539325))) (node (node (node (lf 4764803079) (lf 1144024264971190339) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410598) (lf 107762474844186) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 104576584825608357357961242) (lf 141304358756543)) (node (node (lf 99516071190675) (lf 1080973874617188416) (lf 99516071190675) (lf 99516071190675)) (node (lf 9150449853405299277976) (lf 108864805060676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6913040483) (lf 3326241)) (node (node (lf 52231030431759) (lf 8190993956846249820172) (lf 52231030431759) (lf 52231030431759)) (lf 13490512069) (lf 139104396091627) (lf 3359067)) (node (node (lf 15503581351) (lf 96766553096206) (lf 15503581351) (lf 15503581351)) (lf 46734814781461) (lf 7852433461) (lf 1116999920173121560))) (node (node (node (lf 9740205152082650513412) (lf 1026943873429831776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607919) (lf 129752707727386) (lf 132504104607919) (lf 132504104607919)) (lf 6510321749) (lf 141304359002353)) (node (node (lf 10671546515) (lf 1144046261780856928) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 120959433146436) (lf 17114341567) (lf 17114341567)) (lf 64328208785445) (lf 3309873)) (node (node (lf 4362330137) (lf 7305649320498383061004) (lf 4362330137) (lf 4362330137)) (lf 1925327) (lf 69826438291503) (lf 3539303)) (node (node (lf 101716168319113) (lf 9445732842930482954254) (lf 101716168319113) (lf 101716168319113)) (lf 134705007206597) (lf 17249018101) (lf 1026927928699289640))))) (node (node (node (node (node (lf 548869) (lf 1144021519011135528) (lf 548869) (lf 548869)) (node (lf 3959808045) (lf 7231817312605183361044) (lf 3959808045) (lf 3959808045)) (lf 1540282755446358038) (lf 8389615723)) (node (node (lf 11342651529) (lf 1144037463741677664) (lf 11342651529) (lf 11342651529)) (node (lf 132504104607917) (lf 7305703376888051138596) (lf 132504104607917) (lf 132504104607917)) (lf 139103322218715) (lf 141304358904001)) (node (node (lf 7895918115861830975622) (lf 8117197971152999383048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325151) (lf 129755526299716) (lf 17114325151) (lf 17114325151)) (lf 125909316706469) (lf 3522869)) (node (node (lf 794689) (lf 8191147079233580695564) (lf 794689) (lf 794689)) (lf 1925259) (lf 132507192090855) (lf 3342701))) (node (node (node (lf 1597587) (lf 131954483036212) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1212436) (lf 130304007577765) (lf 130304007577765)) (lf 16711868617) (lf 68727732019293)) (node (node (lf 7600842271574514024582) (lf 1080956279746527256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134152566636692) (lf 8707755005684329529380) (lf 134152566636692) (lf 134152566636692)) (lf 105785658228184424664186958) (lf 3162371)) (node (node (lf 6107389979) (lf 84671522357256) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 130856648556636) (lf 1630403) (lf 1630403)) (lf 1612349146650951718) (lf 3227973)) (node (node (lf 88255274414894044026257412) (lf 8191345237617185357836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6375989263) (lf 132507124990128) (lf 3424633))) (node (node (node (lf 11074084997) (lf 1116999922857476160) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 140747421515796) (lf 7449600047) (lf 7449600047)) (lf 1117010369560772760) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 8264925065921484406828) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 8781541988576371720240) (lf 3825541145) (lf 3825541145)) (lf 794719) (lf 3326221)) (node (node (lf 761869) (lf 108860778528776) (lf 761869) (lf 761869)) (lf 98530627489893313900199942) (lf 16846266603) (lf 3342673)) (node (node (lf 8412526040113556504708) (lf 81373390077966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839151123) (lf 137455329886418) (lf 878288798956634136))) (node (node (node (lf 10134560903) (lf 1035944475614822484) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 107762474844186) (lf 26941189365801) (lf 26941189365801)) (lf 14967070931) (lf 2105473)) (node (node (lf 954846693886673028) (lf 1144046259633373248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592315) (lf 1622086) (lf 4362592315) (lf 4362592315)) (lf 15772475619) (lf 3408169)) (node (node (lf 122608365592731) (lf 8191020978444014092300) (lf 122608365592731) (lf 122608365592731)) (lf 745551) (lf 139104396091565) (lf 3277151)) (node (node (lf 26940786663433) (lf 1163278) (lf 26940786663433) (lf 26940786663433)) (lf 14832804051) (lf 16980549861) (lf 954870333990141982)))) (node (node (node (node (lf 548899) (lf 131954482970668) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 7305649324896429572116) (lf 1417261) (lf 1417261)) (lf 14430134471) (lf 8255135803)) (node (node (lf 1155211) (lf 1135032463510175844) (lf 1155211) (lf 1155211)) (node (lf 16174686377) (lf 8707655926492527198244) (lf 16174686377) (lf 16174686377)) (lf 1008927827197329612) (lf 141304224686305)) (node (node (lf 3825410057) (lf 5460875831733246869512) (lf 3825410057) (lf 3825410057)) (node (lf 141300197744817) (lf 8707863110767084290118) (lf 141300197744817) (lf 141300197744817)) (lf 134705543946405) (lf 3473719)) (node (node (lf 319523) (lf 107761535320076) (lf 319523) (lf 319523)) (lf 13758931085) (lf 140203773485287) (lf 3309935))) (node (node (node (lf 872488965) (lf 878307492936286266) (lf 872488965) (lf 872488965)) (node (lf 129754184655012) (lf 8117459186528457113620) (lf 129754184655012) (lf 129754184655012)) (lf 16711950549) (lf 14020102025499227619420)) (node (node (lf 11879424137) (lf 1080987066072563736) (lf 11879424137) (lf 11879424137)) (node (lf 1515671) (lf 8781641061171104284708) (lf 1515671) (lf 1515671)) (lf 140202833862871) (lf 3416479)) (node (node (lf 837756402512576650) (lf 8117306057544056471560) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042054213) (lf 140752387571806) (lf 55531042054213) (lf 55531042054213)) (lf 130857387704518) (lf 3162439)) (node (node (lf 125905692565667) (lf 8707863078881247084556) (lf 125905692565667) (lf 125905692565667)) (lf 13893165199) (lf 1007733) (lf 3539321))) (node (node (node (lf 13221601413) (lf 963880284506996808) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 7305649328194964455450) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6376104027) (lf 69826438225983)) (node (node (lf 1677893651) (lf 9371846803936382615596) (lf 1677893651) (lf 1677893651)) (node (lf 12416622745) (lf 8781641067768174051376) (lf 12416622745) (lf 12416622745)) (lf 8657838173) (lf 3260687)) (node (node (lf 6375596059) (lf 122054918258696) (lf 6375596059) (lf 6375596059)) (lf 8486466154191170060422) (lf 1941613) (lf 3490133)) (node (node (lf 3154452519) (lf 8707556835206096961550) (lf 3154452519) (lf 3154452519)) (lf 14295916691) (lf 8121131093) (lf 900827138058944536))) (node (node (node (lf 11208351879) (lf 1144030866671910996) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430828) (lf 8191345245313766752282) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16846119067) (lf 70927023808609)) (node (node (lf 954862087250813060) (lf 9371954905720602493000) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341791) (lf 1818718) (lf 4228341791) (lf 4228341791)) (lf 1876069) (lf 3162411)) (node (node (lf 999886538786652302) (lf 84671790792716) (lf 999886538786652302) (lf 999886538786652302)) (lf 1695949) (lf 9298240007368016167084) (lf 3375461)) (node (node (lf 10920724719606218145828) (lf 108861181181966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 121510330785941) (lf 16443547829) (lf 1135014319085289502)))) (node (node (node (node (lf 1335429) (lf 131954482987054) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 8707601874500905631764) (lf 3020201997) (lf 3020201997)) (lf 999917328870719638) (lf 16980598971)) (node (node (lf 147337511018500) (lf 1135033563021803622) (lf 147337511018500) (lf 147337511018500)) (node (lf 1387172460663054372) (lf 1343524) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1135030266232471756) (lf 141303956250817)) (node (node (lf 10268893321) (lf 8781289765007005958152) (lf 10268893321) (lf 10268893321)) (node (lf 140750441922744) (lf 130855172161606) (lf 140750441922744) (lf 140750441922744)) (lf 1099004218327990436) (lf 3391803)) (node (node (lf 1351717) (lf 130851279847436) (lf 1351717) (lf 1351717)) (lf 647239) (lf 9372026984762365821102) (lf 3391859))) (node (node (node (lf 1409392645) (lf 1135014320964337722) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 9445624759837960749076) (lf 3288719399) (lf 3288719399)) (lf 16711852185) (lf 139105067180253)) (node (node (lf 11812323468) (lf 1080973872335487006) (lf 11812323468) (lf 11812323468)) (node (lf 104465954029718) (lf 130852890460196) (lf 104465954029718) (lf 104465954029718)) (lf 8265145767599913156766) (lf 3178761)) (node (node (lf 221205) (lf 107761266884616) (lf 221205) (lf 221205)) (node (lf 11953940565910645915652) (lf 140753327095916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925227) (lf 3195211)) (node (node (lf 125905424130181) (lf 130851279847436) (lf 125905424130181) (lf 125905424130181)) (lf 184724396556360) (lf 811091) (lf 3391869))) (node (node (node (lf 1105927) (lf 131954818703432) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 8117360110635189665818) (lf 131403519221903) (lf 131403519221903)) (lf 6376087635) (lf 141304358985951)) (node (node (lf 5704458261) (lf 1080987067548958766) (lf 5704458261) (lf 5704458261)) (node (lf 16711688377) (lf 130853695766576) (lf 16711688377) (lf 16711688377)) (lf 17248821471) (lf 3375385)) (node (node (lf 6375858207) (lf 140746616209416) (lf 6375858207) (lf 6375858207)) (lf 40136939708425) (lf 1639378441399517228) (lf 3473751)) (node (node (lf 15503532199) (lf 90169483231246) (lf 15503532199) (lf 15503532199)) (lf 8043744303020015894674) (lf 8389566517) (lf 1026927927625547800))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 8707863086577828479002) (lf 11879702697) (lf 11879702697)) (lf 68725718605909) (lf 70926889590849)) (node (node (lf 5838725143) (lf 9372081006510169096264) (lf 5838725143) (lf 5838725143)) (node (lf 12953575611) (lf 2097280) (lf 12953575611) (lf 12953575611)) (lf 64328745918533) (lf 3326251)) (node (node (lf 253977) (lf 8707556834106585333772) (lf 253977) (lf 253977)) (lf 1679499) (lf 9298240007367613317292) (lf 3408231)) (node (node (lf 92919941079177) (lf 122055320911886) (lf 92919941079177) (lf 92919941079177)) (lf 16443416773) (lf 1693423836756607032) (lf 878307491728326696)))) (node (node (node (node (lf 1597575) (lf 900827139937992756) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 8707655917696434176020) (lf 59926672416805) (lf 59926672416805)) (lf 14430150809) (lf 16846250171)) (node (node (lf 1216014782356905990) (lf 139654084452478) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702322458773) (lf 8191237164420267802660) (lf 134702322458773) (lf 134702322458773)) (lf 69825498701855) (lf 9482770506747171569856)) (node (node (lf 12416393353) (lf 7305577260705321746440) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 122060555403356) (lf 565315) (lf 565315)) (lf 61029808365639) (lf 3522881)) (node (node (lf 55528894308389) (lf 8191246158425383026700) (lf 55528894308389) (lf 55528894308389)) (lf 6375989319) (lf 132507192107185) (lf 3539315))) (node (node (node (lf 4630683653) (lf 1008913531800387648) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 8707863083279293595668) (lf 26941189316623) (lf 26941189316623)) (lf 16711753881) (lf 139104664527069)) (node (node (lf 1812111379) (lf 1080980470076440616) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 107763951239216) (lf 8120639541) (lf 8120639541)) (lf 6510338141) (lf 3178765)) (node (node (lf 6241345557) (lf 7305793433487435923464) (lf 6241345557) (lf 6241345557)) (lf 8412670170696942895236) (lf 8255299691) (lf 3211601)) (node (node (lf 6641602578041397330052) (lf 6051198666989325418510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 22549364808) (lf 2007251) (lf 3359103))) (node (node (node (lf 1543626759) (lf 1144024269602144328) (lf 1543626759) (lf 1543626759)) (node (lf 1071953480082833550) (lf 108861986488346) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14967087323) (lf 1153061709118554334)) (node (node (lf 117110136283283) (lf 9371846814931498893376) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414197357364863002) (lf 120959433146436) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 7181475939) (lf 3195173)) (node (node (lf 87421577519247) (lf 78074720927756) (lf 87421577519247) (lf 87421577519247)) (lf 110514274869385) (lf 139104127639781) (lf 3195229)) (node (node (lf 15503515783) (lf 8707655914397899292686) (lf 15503515783) (lf 15503515783)) (lf 64327672045637) (lf 16980582645) (lf 1135014318682636312))) (node (node (node (lf 9740205152083657170950) (lf 131956428505155) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174686383) (lf 130852219371546) (lf 16174686383) (lf 16174686383)) (lf 8389402717) (lf 141304359002305)) (node (node (lf 14429642899) (lf 1135043461646352504) (lf 14429642899) (lf 14429642899)) (node (lf 12819325087) (lf 8707854102468317904964) (lf 12819325087) (lf 12819325087)) (lf 13134604257418382426148) (lf 3326257)) (node (node (lf 6509813785) (lf 90169349013516) (lf 6509813785) (lf 6509813785)) (lf 1794243) (lf 13503584176538450182222) (lf 3178861)) (node (node (lf 828759099802173604) (lf 129751902421006) (lf 828759099802173604) (lf 828759099802173604)) (lf 121510330671253) (lf 17249018041) (lf 131952670171176))))) (node (node (node (node (node (lf 286727) (lf 878300894926897196) (lf 286727) (lf 286727)) (node (lf 1342130966160048162) (lf 7305604288900155785236) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1540278906820018198) (lf 8389615707)) (node (node (lf 13490135177) (lf 1035953271707844708) (lf 13490135177) (lf 13490135177)) (node (lf 16174686381) (lf 8117360116132747804708) (lf 16174686381) (lf 16174686381)) (lf 123709890928845) (lf 141304358772929)) (node (node (lf 1253401) (lf 8190984947447971807240) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 130855037943876) (lf 1581121) (lf 1581121)) (lf 134706081079493) (lf 3359031)) (node (node (lf 6510092313) (lf 96766418878476) (lf 6510092313) (lf 6510092313)) (lf 8634058124478226382986) (lf 140203907735783) (lf 3162479))) (node (node (node (lf 1597603) (lf 1116999922052169780) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 130851816718356) (lf 130304007577741) (lf 130304007577741)) (lf 14430052505) (lf 70926889492573)) (node (node (lf 9597722761) (lf 9150395792063801491480) (lf 9597722761) (lf 9597722761)) (node (lf 1396149973103722518) (lf 8781541981979301953572) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 105784551419033653416149022) (lf 3195139)) (node (node (lf 50031738707987) (lf 7231817306008113594376) (lf 50031738707987) (lf 50031738707987)) (node (lf 1728707) (lf 140752253354076) (lf 1728707) (lf 1728707)) (lf 131407143526599) (lf 3260741)) (node (node (lf 99517145063587) (lf 120955675049996) (lf 99517145063587) (lf 99517145063587)) (lf 7449731087) (lf 1153054011731837104) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1135014321366990912) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 8781713109969049321492) (lf 7449468943) (lf 7449468943)) (lf 1117015867253129368) (lf 2089087)) (node (node (lf 14161240211) (lf 1080959579623637036) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 8191345257408394657840) (lf 8120639529) (lf 8120639529)) (lf 8657838175) (lf 3162383)) (node (node (lf 6241296397) (lf 120955406614536) (lf 6241296397) (lf 6241296397)) (lf 98531217785703672605851654) (lf 16040943843) (lf 3375445)) (node (node (lf 8412526040113757855876) (lf 8707529813608332689422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6107586579) (lf 2007157) (lf 878294296514854936))) (node (node (node (lf 11208302727) (lf 131955624009812) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 8781532969282489057306) (lf 35737416622121) (lf 35737416622121)) (lf 16846151899) (lf 70927023841401)) (node (node (lf 954862087250813074) (lf 9371900862525073948744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592287) (lf 130855172161606) (lf 4362592287) (lf 4362592287)) (lf 15504007331) (lf 3424553)) (node (node (lf 122606218043535) (lf 81373255860236) (lf 122606218043535) (lf 122606218043535)) (lf 876623) (lf 139104127590605) (lf 3318163)) (node (node (lf 26940786647049) (lf 130851414065166) (lf 26940786647049) (lf 26940786647049)) (lf 14295916741) (lf 16980549845) (lf 963877533244899358)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135014320024813612) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 8117306064141126238228) (lf 3288703013) (lf 3288703013)) (lf 14967038151) (lf 17114833147)) (node (node (lf 1171595) (lf 1144039662764933220) (lf 1171595) (lf 1171595)) (node (lf 16174817457) (lf 8781442902787499622436) (lf 16174817457) (lf 16174817457)) (lf 1135030266232520916) (lf 141304224686273)) (node (node (lf 10330428896601853558792) (lf 6493893499862860808200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197695665) (lf 8781650087062056714310) (lf 141300197695665) (lf 141300197695665)) (lf 1099008066820260036) (lf 3506487)) (node (node (lf 11208532131) (lf 108861046964236) (lf 11208532131) (lf 11208532131)) (lf 15906611405) (lf 140203773452463) (lf 3342703))) (node (node (node (lf 1409359877) (lf 900827140340645946) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 8191246162823429537812) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101239449) (lf 14020088513050675347548)) (node (node (lf 96766553849992) (lf 7379562407478526738462) (lf 96766553849992) (lf 96766553849992)) (node (lf 1564839) (lf 122056797306916) (lf 1564839) (lf 1564839)) (lf 140202833862815) (lf 3514795)) (node (node (lf 981871590588432522) (lf 90169080578056) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940565910847266882) (lf 8781713150650979549278) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 130857387704486) (lf 3211591)) (node (node (lf 125906229436579) (lf 8781650055176219508748) (lf 125906229436579) (lf 125906229436579)) (lf 16040845519) (lf 958563) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1008916280780783688) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 8117306067439661121562) (lf 97318524477583) (lf 97318524477583)) (lf 6241869907) (lf 14093889002893577404510)) (node (node (lf 46730922074131) (lf 1080980470344876076) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622837) (lf 122057602613296) (lf 16711622837) (lf 16711622837)) (lf 1056865) (lf 3293455)) (node (node (lf 2080563215) (lf 9445732839631948070920) (lf 2080563215) (lf 2080563215)) (lf 8486466157489704943750) (lf 68726792429613) (lf 3359063)) (node (node (lf 6912548903) (lf 6493992582353198022670) (lf 6912548903) (lf 6912548903)) (lf 14698602707) (lf 8121131061) (lf 954870333587488792))) (node (node (node (lf 13355835527) (lf 1008923977362178134) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381414440) (lf 120956614574106) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9224371956933029675162) (lf 70927023808577)) (node (node (lf 1237015) (lf 9371972920119112007752) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 130856782774366) (lf 4228243487) (lf 4228243487)) (lf 59930162520133) (lf 3195179)) (node (node (lf 999903581552459926) (lf 8117261023746805940236) (lf 999903581552459926) (lf 999903581552459926)) (lf 1679555) (lf 8855504637150434525356) (lf 3391845)) (node (node (lf 10920724715757726105608) (lf 8707754993589701623822) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14832804037) (lf 16443416757) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 1116999921649516590) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 7305703368091958116372) (lf 7315234853) (lf 7315234853)) (lf 15101255893) (lf 17114816747)) (node (node (lf 13758734477) (lf 1144040762276560998) (lf 13758734477) (lf 13758734477)) (node (lf 1387172460663054356) (lf 129753378816036) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 1826911) (lf 141303956119745)) (node (node (lf 101715094446217) (lf 5682263782215928414216) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922736) (lf 140750776959046) (lf 140750441922736) (lf 140750441922736)) (lf 9003074083391570215076) (lf 3440955)) (node (node (lf 55528088969251) (lf 7305793435686459179020) (lf 55528088969251) (lf 55528088969251)) (lf 778319) (lf 9372026984762097385646) (lf 3424627))) (node (node (node (lf 2483134469) (lf 900827140743299136) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 8191345242015231868948) (lf 4228259887) (lf 4228259887)) (lf 16711950537) (lf 141304224719085)) (node (node (lf 11812323464) (lf 9371846796239801221150) (lf 11812323464) (lf 11812323464)) (node (lf 4362543157) (lf 140748495257636) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161129118) (lf 3211529)) (node (node (lf 221197) (lf 120955406614536) (lf 221197) (lf 221197)) (node (lf 8412670172896167502018) (lf 140753461313646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 3293515)) (node (node (lf 99517413499013) (lf 140746884644876) (lf 99517413499013) (lf 99517413499013)) (lf 184724396556360) (lf 1666398940121808978) (lf 3416479))) (node (node (node (lf 1006706695) (lf 1117002671837872200) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 96767358402586) (lf 131403384938639) (lf 131403384938639)) (lf 8255168603) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 9371846808334429126708) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 140749300564016) (lf 12416524441) (lf 12416524441)) (lf 17248821469) (lf 3490073)) (node (node (lf 52228882915343) (lf 5460875833932270125068) (lf 52228882915343) (lf 52228882915343)) (lf 4899528713) (lf 13429788191944845590572) (lf 3490135)) (node (node (lf 15503515811) (lf 7231916388498450808846) (lf 15503515811) (lf 15503515811)) (lf 1744981) (lf 7852564565) (lf 1035935126880305176))) (node (node (node (lf 40134926082057) (lf 1135024766928781398) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030849705) (lf 8781650062872800903194) (lf 132503030849705) (lf 132503030849705)) (lf 6241869909) (lf 70926889394241)) (node (node (lf 10671562903) (lf 1117024664016584800) (lf 10671562903) (lf 10671562903)) (node (lf 12953575599) (lf 108864805060676) (lf 12953575599) (lf 12953575599)) (lf 64328745918501) (lf 3440943)) (node (node (lf 532511) (lf 6493992581253686394892) (lf 532511) (lf 532511)) (lf 1695939) (lf 1957999) (lf 3457383)) (node (node (lf 101716705222821) (lf 8707863079980758712334) (lf 101716705222821) (lf 101716705222821)) (lf 14295802005) (lf 206716307144760) (lf 900827139132686376)))) (node (node (node (node (lf 1204363) (lf 954870335466537012) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 107762072190996) (lf 59926672416781) (lf 59926672416781)) (lf 15101255881) (lf 16846119099)) (node (node (lf 1216014783430647814) (lf 1135043458626453624) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101167217803412) (lf 8707745998485074772004) (lf 101167217803412) (lf 101167217803412)) (lf 69825364451415) (lf 9482770506746634698944)) (node (node (lf 828746454143238280) (lf 8117233999950018412552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 8781650099156684619868) (lf 581699) (lf 581699)) (lf 61029808136231) (lf 3547567)) (node (node (lf 55528894341157) (lf 108861046964236) (lf 55528894341157) (lf 55528894341157)) (lf 7449731143) (lf 141303419363505) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1026927930309902400) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 8781650059574266019860) (lf 61026184060943) (lf 61026184060943)) (lf 1117015867253227720) (lf 9445872513900345131228)) (node (node (lf 10109185061857406386195) (lf 1080981569588084776) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 4362543145) (lf 8707746005082144538672) (lf 4362543145) (lf 4362543145)) (lf 70925010329693) (lf 3195149)) (node (node (lf 6241345549) (lf 8117450172732132589576) (lf 6241345549) (lf 6241345549)) (lf 8412670172895966150788) (lf 909419) (lf 3244369)) (node (node (lf 8412526040113757855906) (lf 6493920524759159963662) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5839167571) (lf 2056419) (lf 3383707))) (node (node (node (lf 2617368583) (lf 963886881576763476) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731410574) (lf 120956614574106) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14832853203) (lf 1153061709118554302)) (node (node (lf 99516071190661) (lf 1080987068756918336) (lf 99516071190661) (lf 99516071190661)) (node (lf 12752216218) (lf 1605700) (lf 12752216218) (lf 12752216218)) (lf 6778806307) (lf 3227941)) (node (node (lf 122606218076311) (lf 8707502790911056789516) (lf 122606218076311) (lf 122606218076311)) (lf 13490512009) (lf 139104396091621) (lf 3277149)) (node (node (lf 8486285992611741450374) (lf 8781442890692871716878) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51132995510293) (lf 16712114405) (lf 1144021517937393688))) (node (node (node (lf 9740205152083657170948) (lf 131956429316192) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751766697) (lf 140747824168986) (lf 106114751766697) (lf 106114751766697)) (lf 8389369941) (lf 141304358969585)) (node (node (lf 10671546503) (lf 1144050660901109880) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 122058944790596) (lf 17114325179) (lf 17114325179)) (lf 13134604253569890156580) (lf 3375413)) (node (node (lf 6510092319) (lf 8707601870102859120652) (lf 6510092319) (lf 6510092319)) (lf 1925315) (lf 13503516619794991923246) (lf 3195245)) (node (node (lf 792726454291169416) (lf 130851414065166) (lf 792726454291169416) (lf 792726454291169416)) (lf 134705007206549) (lf 140754200461496) (lf 131954482937896))))))
set_option maxRecDepth 524288 in
private def p22311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcda19fc323067d0cf6191833c86770c8c19d4bf7864631ba5c4c32317ed1e2e3448b8886970c8c1a547658f161d92638c7230d6d31be029838907f6143419f4c6d87560e1a62bc46118ad31ae192835b17ed30761c48c1c978b0ea45e24b7986da0de4246478d849e2de23b3c7670f1931a61c48c6786460fbc19f4c658c921602631c04707120c8c1f783610671318602781c080cf00e411084f90d51019603280670569317e162896e96ff2dfc0f647818f02154a35dc71b0d7531761ab83b88c83179432041c786460e241f78053067106fe02d8c08802b071c00a81be98b70b2c16980e298b3057415a4c5788be1712388c2a70e3e1c42322c69f0c8a1a8262ac7c30f4a17ca629cc5112db25b409c899098a304dc0a28a5e989f1adc35fc7b10d7d3136193838698970c8c029833a98930c2457a4c0f8122303a623c83d109219b44224c338c321982376cc330dd9310e17c8c4302e50b8e17e82e2988b16fc2a485310b31310e15683109883041c14980e88dfb1c6c37e4c3f879217125e0c4d1178130f61ca8ae48f2b1e542db4c3b8092030c0754c39803607023bfc45d092101fe3bf87b10e7901f603f800100f930de1588310986b0c143304c338f5e1c823a9c7a70ea5096e0e9825a9837195c60d4c3189ae124236dc71b0db530be1c38c2d8a92151c2e24c19811e3062615c2cb062130a614d82b4961f0e641cb8b0e984f041c07246458bba1912612c61505c1308e19485c498430b4c1884c1f853603a260ec3ef09191b663c586d88df31bb43d786f88ebb1ec43ae4c1b89aa12da60cc0a500c602e260ac45d0cae305260bc45d182b134c25b4c138122030c5bb4c1184c602e2607c0c308d204ba606c02d0129302e1de826f0df61d0a5a6c36716993026016807a980f167c2ca4c05808e022a601c06906ba080a5a6cb4d012930061fb80e497ff0fdc5fec0c300a203925a6cb4d0aa92fee31185548df71d9c37d4bf9803e004c1c9809897ef01441c483fd06712fd60e78b3897e7132c1de47838ece1e0a5f8c38d01312fbe029833c97db0dec1c084b4971f0bfc5c74beb8c2a19025f4c2a305420b7c02781ab018600a25f3c04706c20cf236fc18b0dbd2f9603c86c78d8e1ebc35a47398e720daa5f1c7230e792f8601c8bdf812a0edc362c6c50e361d125eec0950d8201ec35cc79f0d712f6e1eb848a97b31b245ebc7b10efd2f5617d86850631048e09182dc97a70ab4154816a8f7b1efc3de4bd185620c625e7cbcf01291c8e3d88722979f1b1438d872a979b1d843d7873a9797035c14b47138f7e1c4a5e4cac106a62af20eac1d50a612f1e07a83bf080d2ea62e78ba8978b103c25a42d785ae021408f4bc387ca17125d4c2bd17512f061f9848c97130b645c447018606164a189c5e50e01080615782a904010a2e16882fb05160c4a5dfc28b062d2ef616c85fe975f17345a5874f8bee2ebc3a74b57859a0a824b7c1ed054e2d5c371470585a60c5236bc96f0dad1ac635887048e931edc3a4496f812202344b746af8d5e043a5ddc28f062d25be0a08135028625ba5dcc5cd0bed2ede1658ba0975f1efc3d04707858e2eba374c7910dd11ace15387070d662ed63d085f697670b2c1894a0981b211ec0918a088f4b1e9c3d24bb1851e0c622d7c5f70b5e1482357c6af0f552e7e0488b9e975f07c42fb86e90f221ea25d6c2cb05451c062af86408d5b1c0435687a30bed2eae16385cf03322ea62fb8295174f2e443d14171860a05aa0b6c16d056205c24b0c2870b551b5e048808d0dae25825d2c2fb06292e8e03a80b08e3b1ac438e4961812202345d146d78dae25825d1c6d714112e862f482a2973f0bd416f4b9d96722e6e3aa87778f221dda5c9c5df17260aac2ff4b998bc60b3c2ff4b97850a0c625cac6b317291e4e35987930b6d2e563a78b4a8dab2dec36a4b9389c214c25c8c7b70e012e3e30d8660971b1acc38382a68dcf1e9c37347738f7e1dca5c5c07712452e262ee85fe92c305144b046d7826e04e44b146af8d5e1b5a5c3c61b0b892a3608c808a9313085410b898892ef2a3410c8976970b023c5c1c08d01692e060cd81ec96ff1dcc3df86e296fb086429c855496f71efc3a7425f8c1e197a12ec25d055e097a5bcc18f03bd2dde231812e96eb16fc28845198bce1912289c1d709ce14ba18dc5130b76146218bc31b05520c5a47ec8e111fa19ac47f4b738bd6143a5b8c30f061a0ad25a2c40f06911e063c087258f3e1c9237bc2af06250d2e0268b44849b093415386f70f4e1c2a101c325069507fe0ff82ab04052dbe0ed8b6d89c214ba354c0950d821aa439283328ebf1e2c3af4b6b863a13e419946f3863a13e401f83328d571aac3794b698a820e1a370c7670dc11bbe3d886ee96cf08fc04f4b4f969e1bba5b2c469070d1b7e01b86df01292d8e01f81e706aa2d8602d807a96bf14fc11d820696bb0b4c18c4b5b880a16dc3a887b70f291cb63d7872c96b314e42a94b578f7e1c1a5aac6ed0f5e1af25a9c061013d2d463d786c6969f1ec43644b4d8f061d9c36146df83461b043cf86de96970efc2024597875e165a5a4c1d505692d1e1d980a4836b06a40da8028968b0e3419d458f8b1e2d0e0ed8532968307542974b3f882a03e42244b3d89b613f259dc2b7033e0a5259cc4db0a41229e15b82c1114d) (ReplayFast.packedGroup 6 0x1af436086e10d4a1ae40d280bb188201e236fc2150dbd35ee4c98d79828228926b8c63b0915068e0c581a28e631cc439f4d6b86c60d446b883f7067e13b44c98ae5127235ac18f8395005a14e404a86c30d7a1afc3c1870b0e7a155c22583b70c4612ec265848b15d535de3a183b89aeb1b1404a4d7388a60daa6b8cd6b13262b9449c8a25006a35b402d8d6f8d821ae46664d6d806a02526b5c219132535a60038d409a8b0c946a246ed807e1bb45b54d678032022a6b2c46902e5358e39183309ac315042ca47398da21ce26afc163181d2d5e0268b569a9717b46a547b788723072386c7b70e19357619987290e561b8435d81a3000e01ea6adc38d0092324a6acc2e10c3a0e1a6abc2eb049932ce1cf8cb29aab13842e24d5388ce11946934d518a721c2a6a7c061074202726a6c4130691309e0198331184e01e261dc451089e00cc1aa834500f203cc61d4c2787ae309a61dc33106660d141a383dd09b62d6a5e0c45d17812d5e0618c3b16ae2fc26a5c1b90541352629c836a9a3f0fdc68f4d47894e100c1a44d45875630ba6a1c23f0141350629c8213040d34fe29c82069a7b04cc669812e9a7701a4192835f0ed52d9e1d38b669a730af42fa4d37848e2d4a373c6e703e134ce22e840f1a660e1c69ac4e5069d34ce207852f069d34c6248848d0bce18442e2458d88ba103c268834f0b1a12ca17fc61b05fe197a697c2fd0265327601e8c9c9a5b1dbc3154d2b88da11ac6934d298a92151c6474d278a02141c2e24d2598ea2d3c5a94d2382961eba690c3ef1a3f0d6c19c4beb89ae2faa643c31f00c2052c0078c869a3b075c27381929a3713e46894d1980860ff43d880e501d617b408b82a09a2f13442454d1587e2124a689c5370aa5045608e8115056934462f285109a1f0e8c3854d0d859a0a8a685c25704b20ad2684c45d09a21232683c16702d20ad2682c0c30265340e1c381330c3a0b82005c0bb001603ac14981a4835f06bc0144d0185ba1c642db4cff831e0ad267ec4d70915307e08d8c1e99f7096460c4cf98a7e081a62cc16118b1335e0618cd70f6933de1f087358e9a1cd266bc13302c2335a67ac3bf09b60f8427e87710e9533ce0e78b7f17e933c61df840507c21d263a4875099df0144676c38b07ee0ce2675c11b02260ad2664c32519912a360218a8c99d3011404581f90169339e08882b499cb01cc15a4ce3874a054c04e4ce18186010c66fc3f30232039266ec2fd05c1336e20583d487ff0e3c31e83ff092533662a08b6581222d9266bcc2509253356249813319a70bf46124c6198c21712668c50b0f61333e02b8078999b042c03c44bf897e1202665c3930452012c04c4cc98a8231b2663c21b0129331620183d70889330e07185ef01c933063648cbf8d7e02522a2c545197b150c2e24cbb837a070428482a2997305245bb4cb7868e08cc28d859298eb14fc0c58c74996b315c2e28545070d32ce29f836a99630dac3b14caf86460e2c1c34cad881a0f52653c1e100f530060288c0098970e2c6254c61818a0f52627c0230381312e2858c4a837f086c0f38ca7037d03b663082a281cf03b400980e6981330346278c08995711ac2e24ca9871e15ac626c63d0c6a315c62685c4992315041128c90994f313c6064ca580a6142c6344ca38c7615aa3cac6c30d7a1aac5a887949943001c04f4c9f87160d742858c6e993b0f7c1984c9b80a6142c19f4c99991e0cda64bc4fd0ee21c3a64ac23916a52d565aa820699270fdc19f4c918b3a15ba647c3e707ea1712646c19b066531fe02383f718fd322e1ad834a8c3f195c25942e38c3e0b8a644cb510139321e364809c98cf01341c88c668ab3189c2ac4c858316081a5b2c3af16c9320e19c8c818bd6144263fc361067131f6313855498f710741a44c7198e20cca5abc0e50bda06e45ab4c79840e1bd439c4c778f0e1dd263ac247040d31ce1d6806f0466029260ac18f00512d16028833e961f141428685c48f7f177c27085108f6f1d9c2bf47b5818604ba3d8c38900a20ff419f47af80ae02723d3c3ab06911e7e1d6806f01491e7606180e48f37186c17f82e08f3308fc5a947978a6e08fc2c04795813e001c10346a980721aa23c8c39518b9019e18e80668ed70ea45a24331863a0cc219ac31d06690cbe18e832e86670c741994347863e0d1a1a2c31f06891cce1ca8b0e8e3f0ebc60a47198e3e1c62375c71f0dd51c6e3d387328da71e9c36946f58e361bd2368c71b0da10dae3d8836a801f1ec400746dd8f621b723abc76b0ead1d363b5874c8ee31e443b847878f6e1e5205fc7b7017d1dbe3db87b48ec31edc3b747158f6e1c5222dc7bf08b51cc63cf87308e171ebc38546a58f5e1a923adc7af0f0d1cde3d787608b6f1e742db47358f3616da399c7970b6d1c3e3cc85b688b71d6c22d436b8e6a0daa386c73706d51c2e399836a854f1c3c15347098e1a0a9a369c70b054d1a9e38482a6817f1b4c05f400f8d4e003a352c6a5001d2d4e1d08b5298df011c19d4be786462f9a5f8c08d17e12fbe1918bee85171a141454b7781222dda098c091026104b6048812c82670244099434f864a0d3a5a3c08f168d029604780a4914f0b0c453412f812204ba1eac32707a90266046809886730c8c19c4b3b8bb22cea1a6c32506990d26192834889d70ca427543378646)) (q (ReplayFast.packedGroup 6 0x120e19183eb090630ba74ac06f0ed53a4e2578660992701446494d47874a351a64dc38b19353616023835d067134861c48d2097d70e6c5f58d7a85c70e446c2412b82560b8a748c4c5076d3a3e02683ef1c35393e0a983a5098211347274e7d873635ea5d3ce7d174e34e2746c39301313a2e061812c982b0c940398c149d13182431645d98bb20a5a743c49b1c393a1606c847b1c1903862f780e11a193a0e16385f49d0310d407147138e261bfa73fc5d5052d39f62e782949cf717a41504e7983f2070273bc60905b939d618186629bd719ac369c6030ca5017e2ce8dea80bb017402f86d29ce70be418a42cf859e0a8a738c2cf0bc60a8265bc3a1196d39be03f85549cdb1ef43714e4f9c9e129a66fc0431ace337a735c4bb096d0afe13582bf04d939a60c58b5e998f00dc6634e5b8c72396a733c4130a560ad2732c5c5185a0ca46c94e6389960eea730c37f0b31397e0b080c31a0539766b783bc9cb718cc2e24e4b80b60d5c7258790853f0b3414f458380de1d0c2c1876706d215f272cc40f1c2d31a663483b49caf01740a7809c990f321c03c4c39802230e200dc01b0a26080a72ac57f0dea1e3a729c06904053946270852c9c9f1da4368809c9c9b0e6c02b83b91c9735bc03d4e4983ea063c0de4e478472027a722c5090a0617122c1c3ad0e861cec3b38737095212940a48403014a0d3c119851b0b05390e32385829c8312f471fc39707752f961238be49b170e546c54d8786e2361a71ec04706790a6615e82989c770bb4388452389b6148a0a8c1510f5d38e61d9806f0a4e080a71bc399077512d61d084b49c6b084404a4e338a6e14f464b47c38f86194a65bc06116a21cb465b809e9c63084c29c83bb1c5f01fc2a94e2d80660d641984db580720cc26a3c44d0e6e2d442608ce302a601546a344b58e5a2d440308db5013a100c25a4e2b99e62ce2714c38f0702156c2494e2780b60d1a712c6230aa1388e10f8094969b087c5a6476b864a0d6c3b54e21864a1daa70fc45d1ae30e3c6b84d579aae082a70ec0f51695193e301864e99cb01c46724e1b871a0ce270cc7ad0bed385e22e83a909653856026833e9c27015c1cd8c89991201e2708c1190891383e1cf83449c1b0efc1f04e0b85f21c12636c32518d91b1e02b839b0f5e1b1c6f14e0980de0eb41a44e0786b60cda702c359076d380e1cc83b89c030d4431f4dff87120cfa6fec283062d33760998cdd025d37ee02780e90046070a6fcc3a11b6937de1cd83b68c7f0e2419b44898912179c31f4df5895e37ce18286629be327544f484f913f937be1c880989bdb2c3c029833e9bd708945b54de984322bc26f3c49b19e131c60198c711bc5379631c85109bc70d6401980789bc300e404a4ddf8736027a5f2c39b00ae2f9404f4ddd8e7a0ee26edc59b16d5376607e80289baf149c1a74a8384422a0a6eac97d09f226ca6e9c39b014137461cd83b89b9f2f8c1dc4dcd877200f46d54d398b9e34e26e5c039179e0cc26e4c3950771371e02b807a9b8b013c0714d7784da30f437d8d76815f0c9469d876b00de02ba6e1c53707321c2a603c657180d12ae0a48403095512d60a484b49b8336c41a9873d0e4632726dbc4d51b6d36fe226839706d5284e0a08a129b7b106c1a44dbb8d821afc392873d06620edc1eb8db98976123a24ac061068d123e2478371092936de207861e9b6b01841a24db38d8a0eea6d8c3531af51b3e36186cf012a000404e4daf8a72082a6d6c05b068936ae5f1833099a70064231813316ee334c248470f8dd21c3a6d4c1cf03dd15d65cc81bc8adb15b41b985749b4f16240ed852e9b4b01dc38341fd83a607f2309c469026118463088613070d33b6028835b19d9368e05181729b430bc43284d9f86a60eda6cec32307120e1a354c31d06b21aa26cdc5cf0bed19ee30186508583174c1608bca84bf19ec181858b04bd36662c386629b2f0d9c39f83b89b2b0e6c1dc8d7f013d2dae2a085708e5f1b0435f872516d61cbc1994d9388ba0ebc1c34d918c6a349a6c7c037044202522cbc6570b2d1ee639887908dcf1b9c3dc40bd87aa02f26b8c4d71ae1363624684950896188c385877d0aa92fb65f684b3060a197a679c18d03a2081a397c05b0d6e1cbc03c807b068e0b146794d2f8d72309a61dc05b089a30ea372cd2f0f6907b60f686e509f9362e02d80330d6e1cf403c8183076d362666a812e9b0f0e042b74d8588c61232372c7610dc9360e1c0848c9ab7012404c4ccd805e333265ec3e507e21512644cd6f076d187e1d7861e990f322435a41258dde1afc29c821906d602540928003041502f62ba856f0c2232f2015c18b001d002e1b1802b009a02f46ad83f709da2b9455c8939072a02a44f28bf116ae08341118a61152a052c018818b0f5e321c36486dd00153606644873a9aff1b443a24c698e161cea5f5c73b16a21eba05ec363005601341a88ae5157224e4512831f072a016c0178ccd0d6e1ae439f8d7b15d631a41f78d7d152a062c00780bb017a29842318bf10926307409982270bca2faa6bec223013135ee26583b69adf1aec3a24d6b801e310605f86a680570d8c1a88c4100560144029899312722b945128a9500b608546b7809498830d8c1a88d6b1af60fdc19f84ed15e2264c57289390a160c7c02d802d152a08540c580950d86) (q (ReplayFast.packedGroup 6 0xdac311844b19e53bfe1cb8aec9dfb1cf43918e2d07ae2f5c1c8845d09a2122c3118efb8a72084c2aa4db9829236e40c44dfb87ae37ea77cc1431645378e5e08a408e6b0efc39a8e0c99e70e4424942e58b1a364a067c0cf0d49082629b87231c5a1bbc5eb831d042608ec6a082090b0a0dac2aa82bf04da33cc003860905ca0f046f1878702121a9a77bc0af01713bce6668966976b1dcc5da4eef8e623a4276dc74d0ef12cf62eb86ed967a2ce43b9876c893f1bb44ba4117822e127a76cc4531b85053627c814c9b8b00fc27c821d0f012a2e27c8a8a9b2f132c5634c7789962c72057c0a7015d31ce021811101820392057c0af13652d260fd81f5056908d611a82370d4d127e14d8dc4815f261c057849f012e25f44cf87c18de60e5439287938e7e3b4a07dc0fb0f81127e057899f072a3b4c39d872d0e861cf404b8213032a01d43b387230dde2f5c18e853916b20dac2aa8793047639b45af8581000e127c1a247938c0e084c27784f50f260cc40008345068e0f0c63b8e2a8f27181c109847507821e1c38d87930eea1c5c3a38e2b07c20d1c0038d411b5e08dc09a82dc815f029c05749758a72085c64241ef8de600fc27c821d0e4a365c3c0414d8a6e1e02057c14d015e25f20a6c0a7130e07bc1d68063012e0d7c69d8349040626b4201851b072e131474887430e761d9c39b814d12ea04744dc85858a7e161208ec3ad00c60d7c101852b0692104c022811d011607ec5a48c590f6530a60a48c7282d305a43d9c2590f3d09be0478c13018603ac0ae8161185107be0f787431db507be137835f075a018c101851b1a7601d40f7445586060bdc34e41ef935607bc4da426f875a018c1af82030a561bec3c180451a760c7429c821316b215544d58edb09ea13bc1cb873d0e763b643858dbf12e6115422b811d0f26022c3d981e104de0c243164ee58f062d661098b589cdb14dc3b386fb0f06084c11d85550b0215fc135826d057e12547368da89dc701bc1ac83511c7e3b9276dcd3b1cd738fc4d5425784b2095c08a4e2f88a6398c68dcdc30e7533ee268839108ba12323c7c5370e7a1e2471b85810c8e39aa08ec11d022a316467d414d829a1164253471585ba1c54353470f81863712386c4d71ddd07be11d82130a6e0c741d1870d0afe115422b87890f1e2f5c37786fd1a36154c5af82bf04d613d4277818d0e1e07ba68acd31070d161611d857e812f025c1d68584812f025c2c248c585f20c423e0c2fd025205ba2c2c35906a62514053899e815f065405389b31baa34ec10b8e2e812f025c1a8806f04060d2404780af01720d4418e835912a23b9449982130a720e5c2628e3107760cb439e873b119e36fc76d85a50b0a251c68a8928815f025c1a8806f0406146c1a4831d014e261c4d980af042614e44d58e3f1de60e5c262873d0e7615dc293870b1c6236fc39b845508ae0cb427a84ef134e1e1c3e088cf1b4e16ac771866509ae368446248cf91a2105c4674ef5861209ba75bc4c51c6138be29c89ab1c5e38fa68ac3911d6d025e1a8806f0406146c04b8ef3014e0d644a9895112663b941cc823b0a6e3452779c351136a261c0578399047614fc4d58d158afe3b0471f40978462029c04b83591a293bc6777863918ad3bbe248848f07e2315a68ac951041a01bc1a88349011e0d4418e840d0a723b941cb8e3f0e7a2f5c6df836b0aaa251c22586231a2a351272fc4631cbd06ee2318d04835f06ec0d74c4f8026313a776c1f705360052653c055194e30e2714c371070215c2628c38f0ada38a42b94ae9828231445748d5f14453bae1cc8397163d3ba61a98b089dcf00e40b3cd750771044e25784b1088501ae035816708220304089810499f3062c67c4cb5871e32d2772ce2112993b8e037834909561e7a770c38f0ad60e042454edf873e36b276eceb51d213b6e1cb8ed988b21c2a687c44d0a7e343a76bc39914853b5607d80f71b892c8626284cf16413b4e1a983b89da30d4c6e44bdb89762f6a655c46d195538fe2628e3e9d9f0e647314ecd86622f8e5f183bc9d971cf47204e5f811e397c60946f58dea1d12764c017004e06f2763c36d06f615ca762c5ed05413b0e08082b49d831d6c39d4c658746319275fc5e50a293a1601c83531d6a37222bcc3670af139262ed8e8499a70e446694db1872a36c2638c35918e12d5e5ab8e148b1b0ea42c64ba7857a2e9a541c5cb0bed0b6610f8a8283fb0b640fe4da38602368a6f5c0451c9112561748dea87430e8424a42998b9e0a626ebc3ab1bad366e15e8d9a99b7119466d4bc187222f0268fc0511a3d1e063c083329ab70e446ad4e1b809a386a70ac38d1c293af62ef8bbc841714fc1054ebb9d6a0ee275cc3511c0503b607680149d6f118c6364eb597c60cca759c62309253ac622684a68af3113425e85791c822f342544eaf8bda143a380c7010b2139e60228e78968313845a04ead86be2a325f8c04d17e13aae1ae8c6e9d53016c6f14ea7872a0d5c7134d1b843a346a68bc45d1a2d3a9623184929d4704540454cdf8232337a3d2c7a50e2d3a861d483869ad31cec5a8873d0dde08e46b48e469d3f0e3c2464e9d81b600a274dc397097a0eda748c3971d2130a660a8c289d330e1c611c32718453a5e1c88cd58186118c66a87b4984f030c6134c2f845215ca1b2c365076d) (ReplayFast.packedGroup 6 0x14e41038e91000e2cac0a08bdd1486078403549d58072025435f873d04c6236c3978067156a2a8c5f98e9107562adc557859f0cae27542ca83811b6d36ae3d7817d1bed2756033823304aa30f44ea406b823601ac15a4d758e5a1af25adc7bd0ca5046e14d811b16b52b2e0618aca9ac705d46674d1b88de0e1a67bc4f9152933ce2f68d0c869b01a41a64cdb8a9a37a266bc5370aa1321e02b8c868d3f346c701465986a62a8a2fec3ab0d461a7c2fe865919ca0d247338202997f305415a4cb98a6e1552650c3a7048e1e563ca809498fb025436186bd0d562d446508d3e98f336ac1dc4c3d80ae365261dc3d71ac51cbe01c872e986b0c9463685951b26118461a4c1f8c46122c5e1c3f117852fee037834896ff118c66b4b5b80720ccc6da84ed1bf52d361cc8dce96370e640b341eb818207aa577c2f51849033e06780789597013c60f4a8f98b21e7a16cc6c30ece161208ec53d08ae1c2a03ec2d906b20474499811d00fa2b4c54782191a762b3c01c809515671afc555c73d1c7d2a3e08e82d906a62b0252cc5e50a2d1e3e0a28b22823b01f416c803914b2388c35f873d023a3b8c3c74a8b87322aaa3c7c11d05b2095e1a983591289047603e8a5904ae047469d80391c461afc39e86c31c7e1e3c557411d80fa00e452c8e230d7e1cf471f8257032a0b6469d86c306b2047459583991cd9047603e803914b2388c35f873d1c7e095c69d8093023a04dc539425780fa00e452c8e230d860b641a9825715461e3e27c8ee484af0d4c01c8e230d7e1cf471f8b0b0762018c36186fb043e0d44049804515163064119878f04d60e640f08b1504ae022a3c7c73d06a60eec73184cf1dd22c5c22e871f0f1e2c52545c163151304dc5344a5985b20d4c1ac807d0072254410880950d7e1cf45898d3b1c7e2ca246dc3991dcd22d66ba8dc88e5f0e54397413b948204ec53d42d980fa0b6404980b891530b2c15a44ef884e0d3a16cc07d159622d469d8a5909de019c4548a8f15120e6426282d917c122a603e8acb116a34ec52c84ef075a0d7c03183490826169400d88a90e7a0ee4748839915a113be69d84ef00ce00e45458edd151113be69d8093023a13bc18e83b914ae049439e48b5959601f401c8ab3043e388c6e586bf07ae1cf41dc83bd169a0e5c23c8623097634ec2478b1c9153011401c86bf0e460254199820d09da07045a48085115206040ba88db05f222d2559cacb1a7601f4594839715652b2e03e8aef026e05040a28a57143633845644a59826e05040a28a59143a33845654aef80fa00e4577821f1c46372c35f83d70e7a37241dc83bd169a188c23c84bb091e2c22577c07d00722bbc5bf8b1916b6380a577c07d00722bbc5bf8a6b16b60ecc7488b0d02c611a460d8b1b17e7133c1de4b7f80fa00e46e48b5b8e7a084465f4aef826e01f2559cb29042213145f04aab8a6e15fa3c0c40302923ac20d8c1b101cd1d1611d853f031631e2395ce0d1db62fd229dc53b1c651b7607082a30bd2123a36dc0bb19711aee18e872d18761c2a1f4c537073e1c2a0d0c537073e0daa057c3dd07b22d6a04bc3e9034101f6057809700fa3bda35ac3d707b70e4423183db013117c66a4873c89df0e5c567423597ea073c0868b7e841318cc31c8e6480fb01f455c41ef8916106c34d41eb818605ba0d0c0c519b501f649c81eb00fa2bc40f781a117e62aaa0d0c73d0e4638b40d08bd708fe3bea0d0c1ef1555034671d875880fb07ac03e81ef01a2380c74883b9187a2abc0f7806f0722023c0d041e59ab633cc1068bfa81a307ac03e89390e7a1c8c71683d717ae07bc18e8efb0c46034477f8aae83430b9455a40d18722345a03ec1eb12720e4404782351c063a4403e806f01a22ca41728bc1148d03460d08e2d07ae03420d0c10b0e561aec10440d19d2233ec594407d846a01f4748822d1ab6378c51e407d9d22380c019831d021601f435b86b50dba1c8c3968e2d0666175c0f283d70be2062c10781a101a21a9402d84ee8be333ec55844ef99f62c320f2c1e703ca2a9437683951c4d01f6754807d03ce2a9211ac235148208b46ad42358e7e1ae4085820980fa079c55941eb92722bc40f582350412380c5f98b24841300cc29c82130f0213bc27a873d0e861cfc37d87670d722bcc1cc8208846b07ac11a8e0315e508d60f58af1046a24e21edc20d1d66155211ac73d17ae3bec31180330e460ccc2778e2d0bae0f5c3a286db0e7e1ae43a187670df61bbc18e823507b617c45e08f010c0f0e641cb8aee8be33b5c1048a2687b7042c666807d000e350411982671b721e7a11ac73d17ae3bec31185390e4638b41eb8391063a30f41b5844b092507ae57889391dfa07ac5f98aea82ab055425441eb80661cf4391833309da38b41eb8bd71dfa0c7429c82131df608d40f583db15d636fc57643db80de188c1d9840f02d20d3c6eb852b15d631f457a8a2509aa187c035846508ce0ad42e2829b0bfa17c211ac73d17ae3bec29c80330e460ccc2778e2d0bae0c7461e81eb06d611d430383c119ed07ae39e8bd71df6084c0198723066613bc71685d70e7e1ae4377810b199a0f6c03e800700b207ac6a08daf046a18243c34eff872e3c0277ec391011e3bf41dc8c3d00de3bfc172c32505c93bf618e873d0e4638b41eb8efd1dfe3c065eb85391df6)))) (q (q (ReplayFast.packedGroup 6 0x241e1ab8ccc920b0fdc70d47b781262e8a326c22717e115f60268d208aa30e3c664426f84aa0ecc2a0859d0b2507ae2ea8e88800f02fc00381eb133e15440a2826f16111546055855109ca2bda2a8c93d04ae2752137c3990a6e2e241fe87b107120d4427683b90e7a2f5c2a881370c463a9452e41eb8afa07ac003826f1abe25b22bec1eb00de001c3b5857d04de357c03780ab1c420d444ea8927027224fa2bec14509ca2bec137c06f075a14dc1cc8e21081e13441a8834f1c2e0ee428d86470af907ae00389930aee07ac05587b7120a1cf439d86bf1b1e24bc326804f01560fcc137879289df13bc10149059c7e25323dbc4e5005a1edc2628afe920700246e14793826e2492326c45b000a00e46e18941089a24fa272c35913a907ae028806f075a0c9404783f706b60cf4101801b16da2dbc01482af03d61e7a003c0bf01561394003891d0282240a003c4e5017e001c4cf81450c9a0504516877188ba134460e464d828200b451787931c7d1396003806f0ed6139400380ab06b6241449084c51c7e1dc4226864d123d24161ad80ab0282241c262864d120a113471b877180de0eb4101851b17f6100c1cc87430e761d9c39b874b951630a425344e580de001c3b5874b000e01bc1d683990a9a023c1ad8bfb0406100c28d877112ca131471f85830c921d0c39d89690ece1cdc54582330f3e05242538eb10896258c6ce838907de071c26b84e50c7e37942454771805a19343b887b79c6e1e4e39e86bf08b51dc626584c5146d1d2e03780070ed6001c0a0864d0286269a326c06f075a0d6c1018bfb082615342bb838907de071c31f8b6d16de138428882af0f3e1794297cea502dd147e26289a4878b13942974007878a001c514800702822662003c0ab06b2001c4c9450b881a1e4a1ffc50b19250d5676c873a817f02fc0558938817f02a43268355017e051457580ab07fe0e2c1a0826300162e221ffc14515d601441ab831f17120ff43d8838909da04dc1ff8a7b08c61edc3ce43ff8a6e380c34f873d08962f5c7128492873f088458d40bf86aa0d5c02d864d01960e7c3a5838b1926142c1ff897d0062269c6bd873d0e761cfc39687370d723a9c76f807b00f2147c0f48109017d0ffe1c58c930a0e14041ab83fd18ae380c39d872d1dbe100c1ff474b86aa0d5c326831f0e96380c39d89b3134e3b644b98d5f1a1e26aa3a5c0ab06822e241c4826300150d561aa8ade8e8f041c3ce41278212049c62046bb8a160e2c649445b843202521aac0a908b60d542d8c14515d50d5629f8355073e264435d8e0288b7193422d8993194e2a5c1c783f316fe04dc524445b88e214fc019835501960e7c18f80ab032a264c0038d8b0e460dac7168333026e175c1e083e10e8e1d2c3b884fd0b62136c22d8eef1d4d378e39e873f0e461ae46134ca780660d5404a86bf1b1502fe1cf831f031632cc0078453017d1aee39e873b0e7e1c8c35c86ba97db016c3c88d6f19991936054864c8f27031c65346dd859a1b721bdc37b09a2102c5f6464d815619346bc890906a60e7c02d8967199a1ae43c9445788ae1012260c5a10981326e2d08cbc94271cf439f87230d7238b406a8ea88c9b02ac3268de91211193650980ab0d5205140a0802d145228e432683ef193608645204cbd89ae18ec1c78ee1197a15aa509cde3142625f26f1c3c506ae00c402d8dfb042a378a713cccd0d721cfc7014dfb8c9a37a61ab805b1bc7380c39f86b91de519361ab839f02cd130631d856c878b02ac48480ab0d5105560a08a28817f0f1405f87510d4e101432684c1089a055266bc62719ad374626783ba901714fc72a8cf8900f201c0ce880a8417062c105407f80fe344a5a6cb4d0de5053601f814c9b970ca41b7837f0ae23afc2b74db987320e5c4d74db78ae215b42a185149b6b00e43918c509a130e3c6844d9f8c762cb2574c14515d115f63a187670af9361e31d8490954b08645524b2189962c826b2cdb301292a5e10c8a9687db0fb406280e49a470fcc66a4d0780ae333266dcd650265329e1f283d4994311745e241f383ee07cc15a424f849e35e2628c333066213b41eb8c5098c30e546cf4c3d871e27e671484908397065c0e5472f80d20d7c0458bbd08910ffe1c783ff092618d463044df873227e20f6c53f0e5d072e0e584df03d92fce691815118812f761d28c8694e304dc5384a97842a2a5a05ecd870179093e1278bdd17c704dc5304bdd828a33845754a49842a2922552c21515492ade5f18332956b054c6a749d5800e02ac66d89d4955f07e4551c0691d59275601c80950d7e1cf46e889e492330e846fc8d4f16a6074459c8b9b1d0d236e0a089c08e5f00e465046a9828224622c6c44b0921046e0798cf0800f24e4131803919b6236c04a86bf0e5e1cf4003824f17e63a44551811b07662bd45728aed144a167c32b806f028616542c68aea8237098c46d8039012a1cbc354811b0f3e2b9208dc9d50072025435f873d1d221b04392826311b61cbc5768aaf0502046a354c039012a1afc39e8e9113aa1b0435c826311b61cbc35484ed194e05045a38a251dda2bb4557cae504a2341a551c8db15e51e360a08a4284a301bc0f9852b0f19093e04980b080d7135430f400799b6275401c80950d7e1cf436087250d861aac46d8233187a2794127825504a2) (q (ReplayFast.packedGroup 6 0xb3408f829f064a011436b80db037606ac04c836d115204f4465caed1c82351c39d48a9944604d452f461d8dba0a7c309861d01b62c6c04c81ab00520ddc1be84b6827b270409e89c88c3b0db41b884b683e70b34036831083b301b416682f7062106ee1668c3100520a7c022811e81b70b3406d81d882530c94191836281bf037c4b689ab1852267a06fc0ab12da2572036c0df115201b430e8b1a80db07cc0dd80df00ca038416680db1d1604cc13d837906fa0dc40558c59084e04a40368e67069e2d141b148a983e6037c03282cd010e02a408f80db04f63a2a0f9c0df059a0c340438b9f03e6047a30ec4390db9144e1b7837d09190b7e09c89c88377038406f838306ea02440468439091a314a06fc0df011a024418640df851e019416f829f0376037a0f9c2831ab5037e0f985ed01c20b7c14f80df067a036c2f48065050615b45cf8e8b0266382c17c827b06fa2dc430e80a90252292407d8513115232cc3c748a99baa2662289c97911950b7e0f985ed053a0b7c166811f015a2c6a16fc2cd05ae0a0c08f8c4f05be02b45bb830c83e707cc16682a300ca06ee0dd82831ab60c321a6c34d06920eac289430d97c6264a0f9c1f3059a01941518e0b05433a2c5cf41f3859a0a8418681f3115103ee12b80fb06ae2bda454c2cd05422dc40c7830d0546036c06f80650506070430e88a90152075c5cfca6102722baa30ec0ab015a1872454c0b118a601b4099837d1ccd18760eb8c5284f70be413d45bf8646157c28742e185f622a216fce0b16e2063c734427b83ae05aa0ecc2a30b7a03220ebccdb025904a60eb812880cb0b3417a80651cda0a82095c47f08fa2182094c1dd186103ee12b894280cb0bd45cf82cd0e0a0c44671812b184a1e6c15a8129003a019403681d901f5077e4d387b7128d076626a828f0d3610a4259836d0f7202c2094c1d9173e0b3417a82e1056a0c4467182df025216e415180df182a07cc30e85bf0f361c1467f8c3103be09ec142859f1ca203b213dc3770b2a14b20ecc2cd05ea0b8415a85b905460c440f9861d0b7e309467f8b9f04e2076413d80ed18620c8c1b785710a1d338e74c82f519c61ed416f4ce386f20df46714e9d85ea0b8274cc2cd05ea0a8c736c5b905c139a616682a3023e17b473c40fb85ea33fc0b980fb062201b40558029009e047a733c1af1d8930c606f8e9c83a7074c0518c309a0715241c34ce386e2340a5eec15317b9330601c8cc119c539961cd8d69077539562a0839108c6089c2ce8bf91a7a15c2006c00d1a8138ce0a98c409c4b2b7c5728b691325386630b865c9b0f11746c34e1187ee3842687c31d1a1d2da61a989d482e3023c1d98b6880e301c40b8465b8cb60c0425b4d8386e6360a70bc5cf1a7234b669687a29bf72a546f4cac903ce251a68dc4f915f5273653a815313992dd62dc8b748b87170c2df846e89d3009c0c985c30b7e13a468d4de581ee376e257816e9b97054c0a58a729b87067454a4d0385be0b84061846d1a05356623487b51a0a05946ac4dc19a9e35fc630455b8c6a156c31e8e989b7b15041d78cae9a5f1c8c6974c7d87163612614c0611b392e0673880e6968f01fc71b4a9780b631f24c4c3f11a2d096612c8b4692ef06742a14265839a09945c0490183a630a247ec98912ed238e47188fd120223924bccaf1152e085c4bc4dbb96820d326d1c06119c62d4439d83511d2136767488d7f19c5362e1918501196936066718d7f1c7d2d8601881e716c135f6023835d00d2022a6aac1e7152932ce67b8ade91c7191c47147978646372a372c31f19650e9e1d387968a07083c73441918a060642285c0c30dc911ae235850a890f03dc6d14483890e120a681c0911a0534ce1d48d328b070e8c2c14d31870234c2104c39504121e621e8c46902c60f4248ccb510e5a24626a1c14b197934660618469029204ba65ec39b00ae360470243a5874a2d44385800919c50fa618f83e8980f0ebc6034ca780720d4c45a4c7b9d5638f41b68c7a89d700c40f3807a87ff0e4c1ff41918322149c2754c93877235bc6674c8d80661ae43928c8d1b8d05361ac814c9913079c7254c7d872a0d5c6444c338b221c046194c41874e350a32fc58b0606197a12dc27704b5238e47e890111c530c61808260920319bc48048e38cce238a480c675120130a61808ec29837030c68c4bfb8c7630c2067ce1517e215a4249402f805e033a30fcd27069516661f78cbd0a0e140462b8d7089c7011c63783390bd6138c2884593875e16642c986570b55134e10f823918f9102e2348091064a3a82104cb510e76398a0f7c4d308ba187c32b840b041207ba3b5c76b00223482232c46508ce0e041d786570b36376c2b785910c6e35525f6c0a900f9139e0eb84e70a612e9e0a58d4e8e8b083c3a24ba381e238ec70c45438cea2e9a275c54309d52dfe2188dbc83db08640f64b1b9636269c5afc14114712c6e0a1814512cd2a2e1c7863b1bb50f461d78c1a81fb0f4407e80c88f73012c6be41258f723a9a002c6bf08b600140924a4980de0eb41014a2f969e33e24c8ce030e7a059c377897d80062d7a4b6c0ab049d25a66bf8d3692cb15041c78d92928302ac03e46f98df209aa49fc09b016924f601c8dbb012924be1ca8dc0924f2d4439d8ed292432d3c4ba491f86ae2fb248ec263016d) (ReplayFast.packedGroup 6 0x226433a88428d6321fc44d867311311abe44e866b113505f60be87e9030e1f8234bc5e9038505f60be817b107906de1d8808f08ce340a0d5c1ab036e00a2345c0f305921abc2fa462d855a2f422ecc2471ba5138e1b984e28b770e241f78e0689bb355472544858122118c2a8447d826a25ca21ac0251a7910a603483e186be33a2151c2ab054637aa1eac14312cd0e76484814712450c660088013081a0f541bc834885f3121469e42f7957e0e2c19d41dd80d2077429842d789b61c6a130c2a90556028c2b38261092e15dc32742b781ae30c2139c8190cea205a138c2c90d5e2ee2068c27101a216b2100c2f704e5034634b88ed01a2060c45540d1887623b406888d7003203dc0bc88b681a310ec47682011176034434588f50cca0ae421a847d11cd034606882d50629034610088bb057210ec47682f705f20bd446988b711b2073421a84290632239c47480d11d0d080616a80850512080418842958d1616b2138c5e111ce17742fd8295056e09c446e42c185ea0c5215bc5e311ae0a5445582bb0bc2239c06b85df11de177447a817b05821bfc38186b116f61d341ce842111da11e433b862c852b178447385e311ae0a5445b85dd11ea10ec4768479085223a42e3831901b2379a14ac5fb052a382c46e42958bc2239c1f080f70bba23d42f188d70bbe23bc15b82950bb2067406582d711750f8621488e9087623b42f188d70e061d34724427184e2234c2f188d70bbe23bc47a85d305aa22ac06b82bb052e1bfc38186b116f61d343dd85bb116e0be41ce842111da11e41f0862f0a9e23cc5cb88cc873b22ac2e983d710b623a422083bf01e62d2c2038e0d097613741ce844d196212a22ddcb7b0bc6235c15d85bb17c605f447888ed084223a45e388fd06820724298431981e203d4455842911d109c65cc82f705aa16b42ef8271117609ce139831884e323bc17b88d703c2067454a801504e20c6213fc2d104fe0c42646cce5069d32162f085ac989f0a9c3ab840898630aec73f4c2981b203543e44c17851e0b545ea4be383a223f25ecc6851bf92f3e0788e3a979b00fc63c48c597a623125d8c59103b61652273c4e70a620ca40144b4f8c760e3c2d08225193615c471485090a8a0f946b844d3843e08e42698539000600041038b4f1c8d2de61cd8d6496ef0d7c2938e5296d736cc6634b678b0e1a725a2cdb31c450fae1f58c571a292cfe39e820d1b692bf62ce8b6a8acf0ab415481728abb15742b38386957f354c6de4a2f8a72085c2a946378876022a318c6310c6e308a25fc44d0c4e12fa3afc39b1ad20ee2393c359006635721d3c20f074d1816024897d016d16de1ca83571af513762e8860509ba16da240c39b013a35fc73e43658e4e1c943af873f06ca12024bec2271d19202e25e844d18d11e161b0832309c62d923bec247042e349237ec537073608641238795000600045368d3e837f0d5c0df452b848e377c2958a2e8df3030c0248d2e8dab315c67e452b86b2015c64686cb1bbd01ce039852b0405120e0b8846108be349c63343a78476202a16cc2d91c6909b637c850280bb08fc3be87850f0601743ad86fd0e860e9c13686711c6d0fee1fd84828b6708444be8e3488fb11f406c862c8b5b0b542ff42958baa0a521f0c5ad0b660f82167c5e3059d040e0818dd8821f03cc1df80d7080e1b54087462d8ba60a5c38186b10e9a1eec1f085b30c59053610b814c956f091c01b82150f291f0e1eb8be6894310c421586a2857f0d64726405d87321df43ad87850dfa2d4411f83a716ce028413682bf05d2240c250805d0c161f0a3b0c4db09ff1dd43b084fe95372d645ec8e4694db2d3c6ef4a5f8dde3212511c39709860eec5e684a6934b00b40b346618472248464a44b189620c1408086610b8210524bcc3590066015c1cd83b91b2a08c4726873b039a0b145a88265013a1b8c47ec2ef01e22e32463c35904611e9602b8c708dbb1e942fb45f98ce617e219ac039179e0cd236bc03d156d1a06193832306de124420046218c42308a30ecdb7063509e617b82790631184e1478bd4887f0be45d8438385f61a0418c43819cca27a219fcafd1a362a6a176c21311f90b3677c8a40854302e44a080b4853f066c54a42318736324a0f9c07d157d07661c1837d005106ee07e80c9079a10fa098c9a5026e29b2036c38b067d0066166806d00320abc188412385da048a070c49d05e61b4a040c3771cc1019603e80b6803307cc17c81d905c201b403282cd01020c5c34c869101c23a2c09681310c260a8c211801906f20dc41c084630bda10e405285950ad60d2455c88cb15ca2bcc10489e481c301b4040831701b7135c5cf408183e60be40ec82e100da0194070831701b63a2c0408c53091e360c5bc863b0d1e16541188af11572084c0dd8a63026e26520ddc23b118d02060708081091e06ea040c08d03e60be406d806d062e076417080e1060e0b3473d868b0d1e332c0dd8d5b1b06144c1c88b79182e08346a581ab186212345a285950102117c05b879f17da105421f835115722b8c11d8d76837701940f982f90542036e03681f305f207641708065059a0a8c2f1829f023e011436e86d70b7a03840438081087e187459f879f016a0a7c66580db02620de40dd88cb95722bb44f18af11153131473241bb919604f60a189c081b7))) (q (ReplayFast.packedGroup 6 0x22342f681990629075612d81c9108e2bd43238c93051e191c0e4884701b217bc5d9819986fe0df417a862081b3096c44f8af50c8e0ca4192825703aa225455f80d910d610ac40881c9108e0b4441485cf057a06640e882011031095e06c886b04b62bd43238abf116e005c00e832508562044217808b04ad066621784170bee1f7443b87a101e60d0c3b98b8d0c96149206cc2771052096c44f8af50c8e324c19188031a4a03640ca81990636158c40740d990520af42e785f70f462e4406c829884ef07244238af504b6191c5df8c9284b72bd412d8277060e0c0e2168302860f2bd412d8277085a219c45b8325104a108421b843b10e621543ec888b05763af45c987ff1122043e03b8343021d09de44d866910fd096e3238af506fa0dbc00b8377004a096c13b843d086e10c43ee842511062e64435848b10ee12cc41480e90932035c2668a3684ef15d412d8b4310b1096e2ba8af50cd2096c43d842d060610ec2ba8823086e10b400b802501d210b443187d501ae2144192842110e209dc4438343146109de00b801d03c2022c5c5425b95ea19a41be836f002e009412d843d086e10c43e98b9910c2122c41080e901ae19da12dcaf50cd2096c13b8307080232144304401885a0c0c21d842d0842217c00b802501d215d4194832508021fe40ea8865068630a45184401903e009c00b81e117790c1e427842d109509de57a8669116e0cb413b884e8607005c012843b05cf03941674277916e0cb41eb8017004a10ec5cc87cd103a03a406b8a2484b7191c0e488b715ea23cc2168843107207c62ba8437107e0cb441b41c9916e2bd418381c90c8e19ac47988ef0d5e10dc216857510b221ac196888c839310044518af51a7e0c1c44f82c303e222342e581c9176a096a0e4c40111462bd469f88e7060e227c16181f1111a0c0c42d841f10ee172c6fa87ed05ce03d43598af50e360ca419281c9175214cc3fa889303a216a413b82728607227c45b8af5065a21ac54187a10f5a1dcc5bd825b1bea1fb417f88350606105c43b430381ea38ec133caf506520c940e48533112607441a182730812125c73a425b8e3615dc2c5858704e6224c0e88b3883e3100469f889f05862bd447383070e36228c45b83250e0e216c12d87f517522364449830304e6099c37185770b5e07c403a82568dc70c9c00e8377064a37d405286e3068621dc25684150562198a371c325162a091c4f6430395ea0c1c69f840111461c6c46c889311ce227c161870704b61fd45d4885b0606162c3318df5092e12b43f6887705ce0d0c07a8c4e8b5f1bac3d686e30ee616ba5d4c71b039e073444988f504e5096e57a871b06520c940ea88931752074412d82729753227c57a885b06520c940ea889317722f3c5d4886a979f17342fb87a10ee62dec2118877068614945e3857719c52ee644f87dd175221ac5dc87ad088a0c9425684b1171e1fb45e7883497530ca419185eb0a2a06540d98ba910511c1e2008d3f113e2bd447383070e36228c191832511b20d8c215889300ea21ac38388cd0fe91c1e2e681cf06121c1a69fc4011a7e15d444d4d3f8802223445b8d3f110610dc42c832d085a21aa69fc4011686216421e8d2f830e1f72692c829111a009c00b8803177b070c6e14b439732223445b8027002e0cb443585e1177a070c5a1488f90ba223c196886c8aeb15d4455c563196519d6194832510a607543fb44018802005c01288ab0cea2e6474046758cea22aa5e8c3051bc923761828e9291572bd41838017004a03ac0728b9911ce0c8c1928119087222aa33acaf50cea2f44473488b91120cb443344018802289233bc12b1471100633b8b9915ea19d418388b711ce3494200886901aa237468685ed11160cb421c885a88030c8c19385ef0801349657a88e706fa0dbc2498bd1885e06043ed467795ea19dc6928bd1185210ec41080d910c1349633a830711ce209c06980d911ba10bc4344c299852207c06987ce97a310b45e848f391e621244238669107933fe67f88429a07177446b4c479a06311a570c37d004a04cc570812e91df23bc33a866f1145346e19483231d5d32ce19483231965345643f86791131340e68188850cde2202681c6790ce2228267fc89d0ce221fa12dc3030b16096a671cdf50fd9336e2f685169967177c2874cb186520c8c2874c9391322274333889a986319b444c4bd186fa17843404697804e005c2f28696972f0dbc00b828301312b862578b8e91b30ca419288d8931b2b8410c898c9687200c4468dc31051153e444854f11352afe55f8b43110a199c4414b438cda19cc4514abf913e2284334888091fb04dc53248f586520c942c48b42900f201c0cc819b104523ce47988a30ce2220a479c6770cd62212473c8e7113e19e444148f18856219a477c8a10cd6227a476caf5108e21143338673109237d441e48e98ffe0b4442145759d7a15d2473c6750cee220246ec7db0cea1f2a46cc5870a591bde15586f6910f0ca4192888703aa1fea46bc60f1845234e55d8211132d2336191832501120d8a408c85710b2199c42e427384e620423fac7f5100515d61948323004e005c2ba88bb8bbe145245bc32315bd224e4498894900308545bc47f58fea19d44004893912619d442048ab81f6216e41b88570cea216240bc89d113219bc421471b9136) (q (ReplayFast.packedGroup 6 0x99421dc5a50a9a18aa134c25f040a215c0528859087609a414fc56512c109a63fb8851004e005c0e0829f1011099613e82871026099440442058fee0ca41938693014a21642ee85c50c2a20bc5dd883704d209f41438813040a2022134c0a510b216ac2b2880904d22ae212fc25f10ae1a4c3c580a510b1097e1468465014a216421d885104be0c5c41b425f8b96029442c8af503c219d414682c30cde17dc42e87a10f46097c46b87731722204c2f481d1103a2ce459d8577101215942d3446583c219d433286990d1a1a0c41b885910ba0b0c2e4860305d217d43d087bd092a194415d85771026074c3f184a3109a108c0bd87cc887f10ec42c80a50b92199434c8683106e2174134860305d220242b182ff103a3a0c70b85430f4237143de85370ca110ee34685e515ea235c42e866f177620da216c3290b7d10862f485c488130ca4191855f0a2d100668a8842873f005c012838381ca2c6a1bdc017004a316a1b8c37d004a1854319813318a50d36618887e8687179c46b430386520c94181852c862b11cc38542ff83720bfa183c37f06de15ac6a5857086070dfc00b8021003a0ddc01283251762139c2c842ff86520c8c66d40d78f96206c422883b01ae20e217ac89910e61f64412886701af035c34542dd864e0c94080841485a7228424c888085830b242fa42bb8af636820e4c1c9014a211a06cc0a501b2228a15bc54f10190a9e24d887885330ca419188ba833f117c0cf419985f6066214ac2bb17950a4e1c98c2e850b01a41a6427986c23842070c66901c109de1d58b7684eb0b541c1427389a23282133c0490f39074e13a81d284b7177414a4073875601ca052c6230149095e1d58c34849b0dc477841f185ca34ca0eac37108c9068604d87b6833f17041bd411d86e634c2067c389019d043e1cc8dd081eb00dc1cf40ef87460472069c31f034102960698af5014a03bc358828f01e903be0698bbb01b2227406982fb062a043c07780d305a60b2c3ec88251b361e8c5c882b711e1043e052889881df0294077889901a60364077889d05f607242e4885501ea098c18a8329064a0b4c47487d91b4a07340e788150b1e224207ac31701a503be5dd80d2814b03bc21b80a481a3201c3fd87f3033e1fc2052c0ef085a034c06c88b7064a029418180d1111e21b44158ebd1726108421d8805112e21e43ef82b9021d029606982d507062e5c06980ef05aa0e0c14480f501a60b54077842d06fa0dbc00e837704f202c405284af04ed03d600b801d0c6d03be06982d501b203bc5d2889c81df034c06c8af506fa0dbc00b8377004a03bc07a8293182e2214068843d08621f7c212848b10da03a406b84b308f2131c51b40f581a60b5407a80d9173220aa077c0d305aa0d4407786130aea034c06c88b706fe0df4447882b0bc2075431040f58c26034a077c35101a60b542ba80d9116e03bc1eb8ba5111d03be06980d901de0a4c1a8857505aa22dc0138017064a17844478bd505160a140e187f9100e1962077c5ad01a7072457a80d3099e20f2069c0d30392210c216883903e222da069c1c901de206c2ea80d910922bd419383250e36211433982bd107a03d4069883b0962105421187e1082e0ac43e588390cc636645e5858b11261bfc5f1827281a72bd40e480d9109203bc40d85d50e36211415e8673107a03d45c7882d0c12034c12688ed17a2162c090827305d61b7416e424d81a607244228af501b22124077881b0baa1c6c15e8673107a03d4126885b0fc210bc41c88d911260d0c3a78bc681a72bd40e480ef1036175442282bd0ce620f407a824d10b622dc3e58cc51072136440d832507e6034c1a98a20849b107c26c883b08e210e421587cb1072035c5e58e0d0e9a1c0a07ac1c915ea2114339883d01de206c2ea80d91092125c25684af10761f8407a824d0f96095c42d82671696096a133c1c9108a0af43a88b911796096e215883884af072442282bd04ae20b412d87570f56366a12dc1c9108a03d457a871b01b22124204834310822e8c2c3826684af03d40e48af50e3603644248329064e186c5c382ff0cbe15dc2c3827311260bbc0e88709054e1ddc3ab8b39169620fc2f58838849b072406c884915ea2114339883d095a20ec25787e101ea125c077881b057a10bc5d7883881df03640e4884915ea0ca41938b99108a19cc41e825718462e1c300882d04b620ec0778497095e1f8409180f502ea1c5c3e58753085e2d2c41c40ef83920c9c19480d91092095c5c3882d173221142e48af50ce620f4611860115c21c6c45b82990fc223b41828bd102da15dc2c5858702de1f2c04d8273112603bc16482eb03a21c4426c824d0f7611c4131862f0a9a01f214cc1c91732211457a8673107a0df41b781750f9610bc13bc49309b1096e06c81c910922e644228af50ce620f419284b108461f840ba87ca84af07245cc88450b922bd4339883d01b2212445b837d06de16e42f785ed11ba20e4249883f0fc211fc196885b083e136441d8497087203d467880d50f950806012837d026621fc412883110ce28243f540d983922bd4323825b192603643338bbb1089075616582c081b32bd412d86471926072442380d905962afc10081d506fa0dbc1bb849309b2107c21f84b88403075443581c9108e03641658af504b6191c45b8811065a) (ReplayFast.packedGroup 6 0x20600e8323064a036404082f108720d8c26b84d501a20e7c1be8025014e310c0978b9e81a30c8c1928363015a05ea040c2f106460c94040808706c50206191832506c6036c0408bad087d02062dc801d01b20df41b7848b01021a6c147832706ee009419284431636029c74e8133118a12dc20a82ad186d020600e80d90bf6007406c81290d2a022404080d105aa066418840d1803a0dfc1b78027002e0a0c05680ab0ae232cc0e282b701a2093c4bf408181b21a5404082ce81b7005c01280e481030b540138017004a03a42f183071ce232c40cc831105120a0c076402185a621d200ec0db06860df4012801d01020084185814b172e34f41b88c530c72308a0a5c08105e2052c032808906de005c1508099086a08b434b827118450086040837d004a008422a4081803a036c1a182f106fa0dbc00b802515ea0c0c67f8dfd086210f404c848d070500760a5834306ee0c9400e85dd0d1211542ff85a30b560aac13e8c44803b052c06d834306de005c00e8af5188e37f414781d2803b0bc41be80250252007413480218c2a18cc15d401d81b60ca400e85130c662f0a00ec32701b60d0c1be8377064a0704158801d0602196c20a82a715d900760e082af05e2021c1a188cd0d1e0b6c012801701c6052c0138021003a0c9423284e7038602042d282870699070606d83430d1e00940a5894106fa0ddc0e08297096e104469e816a852f0bc406d808715da131414ac7d304b7060441e41c185e2021c06d8343004a052c4a0837d06ee12cc12d81c1054d096e1be837709662bb20e0c16d0266185428c8442829718c40e0814b01b60d0c57a8bbb188d0706178814b119a159400b80270abe07041b783510c460df4191802106ee009419286890ab60d8c2188b9915ea021c07280d108e60d94549414b81b60d0c0a5863115ea096c67f414b81b60d0c181863115e9036e1be802501b609a430a8133029609c63198b9e82f70d44191832506c6135406f414b81b60bc42158439002e00940a580e51741052e57a80db05e210dc0a5834305960a7c40b414b85e20d0c06d814b004a10e400b842b01ca2edc1b78099102e2bd41348633073d052e0128439002e10ac07285e9004e10b446681c10549048e42287cb107603cc13840db85e210e406d82f10646005c012832501c605ec0918af50c662c6c55c80ad06c5048e0bd82f1004a005c071842b1852036c30a86010b7210d40a584bb06860c94189843708fe048c14a8a171406370409c89bf143218d403e4295850e0a34764840908e505ee0a5828b05e210ac0a583430d1a10dc57a847f0612211440d87cb0b9a0af43568294824705ec422881b105a1f2c2e681230e260a520bdc8a7052e19bc0bd87de852f209c41985db052e1c4c0914313886e205a06dc2f106460c941b1814b0686115406d8af5102e0bc41be836f002e00841bb8025010e038c18985650132156c58d4313804a005c178808701c602240a5834308aa036c57a8817091230a414f831308e511fe43688690cde20e2239c027002e070c0688a0a88cb17941948323004e005c28785150ad232ea06dc0db086b0df421a44558bba308a0a5c37d004a052c577813282971a446fe814b0d2237f418b828f05123b243cb414b89760bc41b78323002e0c9404c82a105123b2422a80d1029602ac1b1414b864a093c4bd895912d6052c6e0445586520c8c52c436587be3274264836486870bc4191832506c6021c3078269004a005c1a180e9087f30a4512442186460a1c14685a10636346c76442659a360c8c013801704c910063f2847f0fd90d360688a94861710043508af486070d3444e42f180320b46192835315c90a9e1688885054e1fba168c2d10fd212643f342d1893a128c43742c7889a1d1215dc133173d0a2e42181810fb109a61948327084109960de831a84c31a1c05282fb05062d743168ae10fba05d46ed87ec830b0df40c2425f8b920b0c69685f4840b09945ec8685014a203c1458bab100506162f5868081c319fc68181c8803308144278019030a20da00cc2050032038412f82fb0cfa2d7446b85e70bba112212fc019040a213c42e88550d1e2bd4336825b10ad074e04c82a081c30a3c42a401990b2029400c868510a9006642c80a50cca08141be8017003a0ddc42e860300321fdc07084b3109a074c429826110ae1a6c2e4828f0be61e843de82bb04be204c3f184870146022c05b41d381c22164052826910ba213c426849910b2180c052866510ae1a6c16388f50bf2204c3d082f116b5038642c885d0c060294332884f03a6214c13488570d360b1c47a85f910261e8417887bd0ca6038424b82dd0fc509a634a830283a7216405281d304c31a5442a41d390b2217430180a50cca213c42b869b0b920a3c2f987a10f7a0aec07088130fc6115413083108033216442e8603014a1994102884f03c20b4442a86950cea215c2e481d300321e843de82bb01c2204c48087e2803334e4160881d0f9a03e400c41d390ae17240528665109a126462a8603014a199415d825f0c9e204c3f1857703a50816102885484cb179446b425f85e6128c369420584be1fdc1028857058e09a433286990d1a1a0c41b885910ba0ba42e485f50f421ea43d187ad0f7a1ba43b7871d0cf60994428843f061509962bb860310ae172433287f7058e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c1da424586aa380a0e2c39b0389031e1c880c71b11090e386824d0c6608c65e1848c845334dc105cd7f1c0508161a987c0840300fc75d41d39c3a08f45ce41c984522fc20e2c9270f31070600b838d090506f628186f51da506e600b8bf707120ecc047833b067214141fd83ea805f00c439e873b0e7e1c8c35c8333066201ec0cb802e83330e541ab831f0f22049475d8c791c961cf439d873f09b613d45fa8d490e5a1ae43ba8779078236b475487870eae03cc22b418789b613fc7154185805e03be077873483033aec59e8c7882ff062c10b85391aae25d20bec6ef042e33e410586e5048a183438a417b872a0d5c7688ebb18f2049439d873f0bae136c0e7872d0d7213f43768edf1d521db40798b94813b015c1cd80311c9a08c41dc8d9503c607a439e873b17ae1bbc5a8809d01e20bbc353818b042e14e46d785550aa618242e884f10f0e0c8400783c71a9105de1238a6d18e901fe03f83b8829711240768446813f015c1cd873b0e7e2d4435c809f013a371c6678243048203c462f412b8476079c107826c825318ec61e820d1279048e6418c6e822722bc459832d116103de048846d1a8903b62f58c3e81c3005c06180491a0a04bc28581730ace03dc07f8cc317d2038a06dcd7f1c6503662318e9e81ab306405a40d186ae2d82052cb670d4502661ae8e08810f355456740819d4e35d460640279c06008639e801d8dde140a00bc017116d00661ca8c610e620d1a00bc01700420b4400c801d08720a2a00ec02705a2006400b801d00420724351843d06fa0dbc2508cfd01020b3c6144081803a04a451c40278042007400b81c90d460b4400c843d0942036a00bc0270306007401081c9002e1a4c12d8027803a00840e480170d2603841be836f06ee0bc421e842508621f743e987df09661f4467e87cf08f2126458e4017802e007401081c90cca0c8c19282f1119a0d8c03a8087004e1a7446c8081014a02643e787db0f961f543e387d7058603b44bb87a90f921ba42f78da9184613e4300825e8133009c0108099030620f204cc2f106460c941b18087004e00840c3829481030bc4191832506c6021c010801d03921a741eb80d902fa0bc4191832506c6021c010801d03921a741eb80d90f961f4c0bf87c4804f0bc4191832506c6021c00e802103921994341842b004e1f3c3ed87cb0fba1f7c2e980ed05d2180c3d087a301a21ef43b7867b0aee10ea013c2f1004210ac01381811071009e1788323064a107c1b1808700ea00840c080d50245009601988c6802f007401081c90cca0ca41918325004e0a6428a82f10b8e17ac2f680170d4610e420f836300ea0bd200bc02705e20d4419483230a2a17b42f5831b09da007401081c9002e0094192859b06c6021c07480810e66052c5124081804e0bc41a884ed003a00840e4832306360ca428a85eb064a0d8c04384d50bda009400b80e90b360df41b78cfd1636009400b80e906fa0ddc19280a701323b5c04083b9007e1cec4de84b51419026601e8081864a3aec1cc8395073627c2013c01d0042072419380270102108404c84d50d3a195c32a8e450b49020601382f1003a00840e4808106fa0dbc67e832906460c943518439083e23341b18075025605dc089850e82ef06e400e8021039219942e382f482570dfc1b7857104c9035e74d8d0f0e7502661788323064a0d8c043801d00420724210808106fa0dbc67e8017004a03940bd841f02562c6c178808700ea009c040801d00420724332836f06520c8c00b8099014e332c17f850f0b8e16e406b818502da05dc200418586fa009466e412b803a00840e4808105e20d442108323064a0d8c043817b0976009400b80e506fa0dbc67e84ed1af204ac36b896282f7009400b80e5003a00840e4837d06de33f458d801d025204ae0538ccb1195009e1788081004e005c012843d119a04ac45582e70379052e01e8eba82570bc421e801d004207242fd8cb101020df41b78cfd06fe15c4089c229073d0206191832916e617ac1eb84ed003a00840e4832505e210ac218869d0d46166c61186550e660202076c01d0042072433285c9058217d416187ca814b007401088471a5e220a040c2f106a2373c19740218296044c052812b0d0a03b434a82f101020c8c1928419004217241b1807508660d4433283d7072e131463c886f0fa600f4345414b81da0df400e836f0922052c08980a502560bc4076837d0d0a0ddc040841909662c720a5c323064a044c052812b0d2a0bc41b1807501021064219866501da050c265888110de1f4c2e4868a8257020407682f1086600741948323002e0094095818501c60dec1838b72825700741b7837f0ad62bc400e82b70506044c07682f1014a04ac34d82fb004e005c615827f038633dc444412b88620202089c01d05e2020421987dd01da060c44140ed810210ac17840d98886044c16e408181020364095868501d904ae06c801d02560a241418265056e2bc2095c08105f600741be836f062e308434380db09162c6c00e808101b20bec18882cb06fa0dbc18b86870916009461080db055a2fb43cd827b040104a6095886b08f6220a076c28f0b55036600e80d906fe0dbc14782830ae10366040801d06fe0dbc13a80d90ae215cc3428bd5014a0b2c44f8205105103661be836f004a0984245879b0575) (q (ReplayFast.packedGroup 6 0x15b20bec0ad07220a3c0be83b11225009e1c8845d17f60e44147802702fa0ec4160c91318c627a215ec91518c627aa147c63d1311009e1a9828f054a133c0138ad6854b318439e86ef0a062ae2147c353051e1cf463084cf166d0a3e01f872306620f5c684417d88ba0e440468261033e1512065c3910196089c0be863b1c3e16842b683f105130fbc30e417d892e05f411b80bf0c9a27a211bc0a913fd05f61ab8471072a046c1db84cf15e9032e03a80cb02fa2af40e9c12b160d05f622e8391011a319c1f78d1705120ec405b410d9cba13aa065c49708e202f608d87908177016c1ab83950066318400c8a970e7a1cec08587230e5a38b419983450bae33d2057c10d02fa02ec05780cb054a2a5411b8395127e02f44848361042e14e40e984e3051e0af411989ab180e26da05ec0bd13310a9605d80af021a032c152877d13690af63138e6f1cc50aee27687c2854b04340be84cb017602bc4c0829f92d238da0e9c92116a506ae08c8bfe821b02ec05780cb02fa132c54a895d021a242405581d3130d04364ae84cb06ae016c2db81ab00621cf439d873f130e2a5c377872d0d7202fc08681091d4e01ec0e7817e82fb02ec05789a6819702ec4d980af82fa0a9405780cb053e2a5415d82b1071a14e414782bd0f0a2bb215ec77d015a2b5215dc139056202b452b429f815e0a940be8a95053e029c15bc0ad13b50a7e26581d2819702bc152817d152a0a7c06589e9056202b455e42b189963992065c4cb0156074c55e40bd89f202f2057c2a502fa0ac40578a95019608260568ad2819704e41c68061072a08245998a7b01962ca46ce8351120a08d60a18a408197099429a8e47041e08e452f86c8815f0ac41528235160a0e54731873b16a2395c5a9872d00c23604265831f06a602f401f80191d9a37e427981d1169602bc3aa84510eee032c634423580c2132c54f8353125e37046ce8139029208d2158c17d014e27f2152c17d054a2a545918661055b02b456442a781c22fc2152c17d052b029c4f9417d952a0a540be8237127105f654a817d12a2244c26581d3015224ca0e9c395063e0eec0e9873c853f33dc05e417d89960e5418f835700b616dc0d580310e7a1cfc54b86b9021a042403d81e3053e0a94717817c854b1bbc0bf429f93fa02a45694295952a2c8c4a3829513e605443c84295928e2a5401884dd01522b22147c395063e113439c8ab4846f16dc1ab873f0d722fac0188d62846b28545298c0f1561074e3778bd7043a062c29c8b591df625d46a48daf1ae613c427b8625046e113c680415186ae01846ce8031072a1cec39f8b510e5a1ae45a98e5702a23a9c6d68dc703a207a4388877b0eb210142da83c307d214820cec23b1a81037e1a9805b00662a5c753807b046a0cca065c53d0a4102ee0658aeb017602b414780ab12ba132c1a9892f1b82037c09c89670292303c4b9419b8026359a05dcaeb019602ec484835700b616dc39d872d1d4e146c0cd89b50a821674137895d1b3a32dc1d789aa833716dc39d8b51017e34dc4ae40bd86a636c401f8eb481772a5405d8939044e02a42658031152e042c5f88605145102ee265832b06a624bc6d8803f06c61cf439d873f0e461ae4199833107ae02a405d8605124502ee276872d0726089c1ca831f00b62a5c03d8dad020e066c0ce81970806232435284450bc602ec5cc85a10179046e019805b06a60e5439e873b0e7e1c8c39686b91c5a0ccc6d68ea9199a13ec08d40cb81962a5414a8987134e26640d5838b03a6242214ac29507262b7c63f829995d60a5e0a18a24852b2a5414b8aeb09960a6414f8933143600c414a429f8356050c491429987ee2d5c5cf4297957a2bec0d58942852b042c54b428f93320e2c0e9cc7f163506ae2db8d6f01a1032e1a980cb03562a5401f81d3134e24bc6d889670e7a010c08c872306620f5c3ce8c5283a70e4c54a803f0aee0d4c1ca8ed118f23aec39d83d716a20a3c49780a7052a04e40308d9d03a62b3c13e8a56852b271408c826705bd0a3e1c980a713e601846ce8ba7163a09f453741ab83562ae454a828f1b621cfc35c8b6312710a3e4a38dfb1c95032e06581ab807e2a52065c0cb152a06ac1a98db10e7a1c8c1998331051e0a544c380cb152a06ac1a98db10e7a1c8c1998331003a0a3a14ac92f052a286c0108db0852b0d4c6d8873d0e460cc41eb811904ce2e7a147c9b515aa074c145c0a713cd074e6d8873b0e5a2d441a980611b3a12045a983a103a637e20d5ca95164a0d4c701873d0dde140c56440cb819600cc01f892a8197032c54a81ab1b621cf437789330a0624ea0d5cdb10e7e1ae45b18ab881973b4439f86b90e7a1bbc1a980cb03560a3c02d8b63199a2862065ced10e7a1bbc549828f01960a2a147c9490a0624c2145c353072a3aec2798ed10e7e1ae439d872d18f2175c18f805b16c6392c6d68ea9159a065c079818519e106ae4968a0f02163aa200bc017035506de00b81b68513005c2ae4103802e040a143c0171ab109fe00b8e6682e3005c0b8427d802e336213dc01712c906be00b81ae84eb005c72f4271802e32d2136c0170c2109a600b8d9283e3005c0f84265802e2d920dac0170369098600b83868053005c014425f86c2312a12dc73d1da1093601f8395063e140c3a286f10d56112c39287430662) (ReplayFast.packedGroup 6 0x54466580a712a106261c9838d160905460a881c915e1054602d83b1011e2c1c57d85b70e7a1cfc37286b908a6241c53282871451053e0538497032a0544265814e82a301fc4a3414f814e125c0ca8c6100fe1cf44a98947125e248c6af853f072a0c7c4928d73126d043611788d0819f04d44b340cd811e09ea05ec01d132502be05589868077133c26289b0803b02bc00c801c805715046514019872200642a680bd0076018454a802b019a118c086804d07de37fc60e849316ea033a086cd8115fd033603083951b96353c3658b510d721cec0668e8f06a236741db828b0062060c66740cd9b96353c3648395063e2bfc53284591a9100ee00c80bd0a9a0e440468a95005600ec06682c1076609340268c6307de37fc49181351252118c24982610a8e3442066c1c5019a3a3c0e280750722002a067c4d70c8103364f480a9157901b62318391011a0ecc13085470a923bec5e18eb280770e441ca831f07e63a5c01d8c631d1e0d44036828b125211642f88e9080db0714005403b9ab6153411680a913c100ae1c8808d08ba09a426885470a9208c2013c14f04d10066013810d00322bc4030808d063e09ec54a806d05162ad436486cd16a21b6439d803b005602b472a8185124500ee2cd859915bd00ae262802b1d1e0d441de402b82a6131450f803b02360624066802a80db023413d8357006201b45ee810b1452368c747406d95fe01341f7806d0a02141c62b80ce829f151c2a48bc319f500662bb8a95029e0062086c027013615dc0868151046e01244be80b70383318c56f4151978201841a98d9d16522f0402483f3013625f405b811918e60fb45c08415088612ec00c8a94821b026c6ad8075016e089c578402782a2009c11b82c1014e07044a1402782a20814013810d015227f2086c0a9138a395409a89ca804f016c1ab8a9502a208140138ad3160a0fbc67d8b29098a0432013c075016e023413d8201098a009a102c209040a0b04152c0a71271082602480a912fa27f2102c075016e2bc40e08ade8403070457f4151952a054403d820904020e44056820484130824144c07d13f908261c8817b040b248c489817108c6061609a892880f711c42bb828900f505461f98bc102a224e40bdc0a713c905462bb847100f612ec26784c5091e367c594407f806605ec725401d803a02bc0c2807f02a21df454a41d187e608120a8ca95037a01841ab81511b3a37dc25d8ae307de2cac1718bc1058501fe0e88a95041201fc16080bf059d08166ad820d0a6e0e441ca831f1b1a12ec10283ba80ff074454a8395043a0a940268e8f07de37fc1a884ed00fd0a960e88a9504120934160422998c624a2102c73d17ae0812104c1c50f22247c39e8229017e08244e2422994361e4439e820997ae14dc1f9820583ca112c06941d1952a27fc0548ad5037a07160188c88830b007405ec205152900861318064803b02bc01080bd16662a540c28951003a08220c2c061072a0d5c01881851482333408586b9190e1cfc0bc83bc830b356c1068176829f0d4c1ca8bcd1da2061448c873a817b02bc01080bd152a053c0e280ad0c9a250a0e2c1bd059e00763cc801d0d91053e0a780ad1271053e0a781c51571053e54a8019099e12ec1a980611b3a0e4459b8d87165500661a980611b3a00fc6e08c610032053c39e873b0e462d44396833106662d4c6fc84f303a22d2c5cd8520817b00840308395063e0d5c54a80bd054a0af41ab8228857b089c6ad864d05790b0e521813514f90af60188a2b026a3334085818b14ce1adc64386db001d0a9603a809b016d02f61ab806108e2367405e423792a2318c582402180422a544fe80a712a202a4599812b15a508065f689fc804f0d5c72e8026830b0e541a982008237312455c40d193b6140c4ff40cb8722023422e83b104c1009e02d835701a2333450d4021952a009c0658185023608dc01084c5051725346318afe804306140de82c1059e00841a88e8f049b029c4a1402180420ef211bc185072a0d5c02d8237049a13140958ace849b061431d8391021a2af463383ef0a02141c36a4237830a2b5427586b90e7e05f41db418589ae18ec1c882270b4227e208dc03f06a618ec1c8811b05160614262824d159d06161a9863b0722318439e872306620f5c67e844b0dc9046e01f835308e2061411b84c50236380a11bc07506a60cac26b839518c22a5c39e873b020e1c8c3968e2d1b5a0f5c201836308810616238807b02fb131459540cb804e032c056817d030a0a9405482bc830b089c6ad835700b608dc05f8e27138905f6056847102fa0614152c0bf12250616056895282fb05f405f8185099e13144fd418580b600fc1a98395063e318400c873d0e761cfc08d851d0e461cb435c8edd1c5a36b427d818b0309032e01382c301960a9426784c51606318c4a742a5837a0a94167c93318c62af2152c0211c6d06f64a98c63160d032e0138395054a133c06581bd15ad0a9601382c3054a0a2a165c0a713b50a2e145895285870d5c02d82c30596133c0958ad685970d5c02d810d15710b0e56a80cb02190a261ca84c502363b4a0bec07b0197133c2628b3080f700c402d8357072a2a5c00c8c6102161cf439d873f02361c8c39686b91dba38b46d6807b09f61caa013c39101960a3c013822702fa18ec70f85a10512))) (q (ReplayFast.packedGroup 6 0x290a02ec395198e1af43618783006e0c7c02e8b44803b318c485401995be082400e8a9500da0e24631801913b624cc0798ad302e2118422f8d270f62053e0a08a1a81e7016c1ab80370aee0e546c782210d861af4360808118121aac39686b9039e07a46d6807901e605fa00ccc6307120e540df82c10032254409fc17108c6118422f89291a4e1ec409a89228033331c36183ef006e00641a8863f09da3b92036c06d01a70514564407b826e295a036c00100da01ec1b0878f018f33bc58d407b80da2a540df8001072a244c4a3895100f60d44677839c80f7023c2a083b3195e2a5466386bf0e7a086c01b8bdf1d3613244a6895504560752036ca95006e0e542a68b45003212ec1a8806d09c6132c26284cf13e62c74593806307a229bc09a8a3907ee09e45468e3d0f7e07f42c9406d952a00dc1ca8b45198e1b0c3c186bd037e0c7c4a3805d8a720c545be403d872a0d5c0168018803b2a54104801d007a2af200ec01d0136000463180b2803b082400e805d159101962678b78803b082400e8065157a04fc52b81470356286a032c20900bb2a5401eccc70d7a2d4464a401d8002026c0594019843e059a000c00103920d0400c803d003a2f2201ec03d00320d0404980bd003a0d4c6658b04807b006401e801d06a608b4000803d0032010400e806d06a637bc032820d15c600041c8805d0f3232e436486230b1a034a00ec01d003101b60498341007a02f40538ccb0002006401e8c6306a62c141a989e900020e44046839500c23604576845d04d207442a38c950d922d445eb873b07763bec25d8c1e80cb12ec732403d80320d4c1ab8943003b0d4474780008033000400e8093072a0d040a781e500da00640328041014e26fc4ef807b13ae00f40c28ccb017900f67018537007901ee0008c6300cb01b400e82008033031c03681e50002053c2318391003201946658171139e243c03d89d680cb00640368065157901b603680c7814e07944f2406d818e01b400082051996066405b40c780020814665839518ce13b457883b90e7a2f5c5ac406d800201b40a780a7040a332c06381e5072a06c44fe80a700960ee439e8bd713d237341eb853907b501b61028ccb15e2053c05b8001072a0ee439e8bd700d9031e0008c63003300040a784630722023405b83b304c2152400c846307220fbc0638dec803300041a0801883cb081c0f28af0807b1cf401e8c7917ae1ad20f2c75f1571053e000814f03930e441a080930461053e0a78ab8830b07cc4ee414f8002053c0c2891f045204d40c2c01d1449053e1ca822f07721cec5a8818500ea053c1178185123e098c00e81e4829f098c00e8ba7029d06161ca822f07721cec5a8854d030a072452d89410ebe27220e4c135045e098c00e81c903cb079450241c9845e0e541dc873b16a2061400e8ba7014e27020c2c54d04c600740c2824c829f15340a7807d0391093648b891b174e01f4486423793e602ac4a341e58a9a007403e8a030ebe26ea0d8c9c5003b00040f2835106a60d5c1a08093003a356c5c483f3126a04640d88cde84631ee405e41e5872a08bc1dc873d17ae00041ca831f0a72352422583f303c908be1038af084130d0405e4207999608160498341003900060498341000107461d782088393244448f89c0833301f45788ae303a2053e50f891f1269037e2cf8596800302f40a78993040e02b4103822304c6066410280010aee06545f8806102720e5418f80fb1af6120439e873b0e7e05243918d490e5a1ae422580df14ca250c3da81c881bf132c49780df12461ed44944207833208140008187899605ee7328ab88003066400080ad04462fc413184cb0aee06541ca80fb1af61cf439d873f0e461cb435c80a913d2037c48940018332132c1028395000205ec1a88357069613b40c38e310595061e718893282f705ec1ca8d7b0e7e1ae439e8577063e14e46b98dbf030e276c4998a57159e016c4838d5f1435061e0ca8187127100060008353045a03ea000c199040a081c000822d814e27a2000c0a70002276a103c3951af615dc0ca8207157a061c4a14207872a35ec265854d045a000618f83951af61cf46a4844f08a214e46b9873b0e5a1bbc5eb84cb16b23bec10984f508ea3b3400180011b5e081c1a382eb1cee0b5c38b422d8e7e1ae439d872d0e7a1c8c03e80df121d061e18f83950e7a352429c8bd716b23bec109862908ea1cec396873d0e461bbc7538e2d030d06661028395045a01840cc822f06a20d5c1a5894709da2a6c156422f840a08b40cc838d0f7208ba0cccafb046206640568946833315dc0cc423195f60d4c117c75f159106660198198845b0814116822f06ae0a544a3422f871a02341ca831f13e60ecc0548ac907721cf45eb8d4916b2112c27682611a523852116c2050a9a27cc5f68afa80d711a4035420988ce1524130420599962bc20a7c14f13ca2bac265829f15e50806499891f143507264838a28829f081426580bd029e07244da82011355081605e814f134e072657581c9054a0e5418f835715e614dc4058aec83932bac26581c919962ca4100ce37089a1b9439e41c999962cca0e2c0331db906260198357072a392c0e78180829f02f40a7899282a3259c29f8d731abe25ca0a7c14f054a247c5758a251abe0e5418f8af31c5e29820a7c14f0312) (q (ReplayFast.packedGroup 6 0x26644ae803f005d010e064838b1a3e0f52020c017121100fe0ab84bd197900be1ac831d0062015c25e8e9b197a1cf439f802f02b2056c39186b91c5a0ccc6e383d903d2078c0cb8d6a802f2a5400b80a7002e00fc0208993026e02ac69d807b198e1afc39e8e3f14e5010604b803f00022a2201fc017007e0204031835f04ee01cc0c9803d163500fe00b80810191005e4f28017017e15040218393011a31b422580ad01e6121413d816d152a372c576803f00d2044c1a887a7080601043b287411c7d044e7488edd0e7a13b4391802b0662046c18b83d706be044a079cb9f017e15040218393011a31b422580ad00d209f455c80f3163a054c26281251bee0d443d3840300821da436881278472374a092c043072609f405f80f3163a15040468c6d089601a439d8737024903ce021839304fa2bb405f83ab00d203cc73e83511ca6050c0728a2481e703cc39d41258082100c07fc35f0f4d03ce05f83ab06be351a00bc1c1008602fc00b8ade80830e6c0a984c5094d005e2a08393011a31b402080f3002e0d7417b40178a820e4c0468c6d00820eac034835d0f4e01cc4828413002d03ce6958eaa808702fc0218485061903be26b85fc80872bac0a28992807b010c01e40e58086347401e40d3899e131458840c98002267c062c145161102fe0008ae4817b2a441078ab881770a5c58440a3952208544c740978002267a041c541075e07541304081871e118c0b8407f876605240518097095101e6024897c80c3170c23785bd0a29016e06280c308dd00f604880c3005100660488d2b04c1005e274802907a60322000c001024e016c1a0801717120e24040807f003200f4005405b81e62baa00ccaf100b6020407980010032050451c8ca51481016e00086bb0031000603f806100b601fc0408001181a263402d80790102020c02d80fe81070e3c09b8d2314b5016e040805b16d202fa02dc07f00f211c402d407f802e24e203cc079017a020403f80f3049e0d4c04089d501063a4457440838032065439f86b90176060c754407f81e6005c4a3405b80b6020401c8353003206541ca831f077231e474281250e76284c2eb818909b61cb403f80ef1c1d005e00c80810002005c0698045028a0c34575809101861ec41fe8b89022e0394075808304fd034e09f801781a6005c00083411c49034e55c80d301e600640408017043e329c09b80e78232039c56e8ce114b5039e1b083f71802039c5f381b30335034e069813f810205140a08c631471034e06980ff82aa020207ac6bf0dde16ca069c017010202fe2a6807d049d01761f38338802f02044b680d318c60174569805d01fe005c701873b16a21e6405f40d381ea034a07fc3531609017607f8ab9003204fc02e8cd102ce0d4c56f405d80ba034e069835300f1034e040816701a504fe07f80810282286c00c813f18960d440b3c01701020e540a3413f8102050409f41478422264209fc081072a28a450d8353007208440b3401781fe005a093cd79010103fe4b68080802f005c631801701eb017459180f3828a0202073c3f70232039a02ec25f0031005e56f80171572020401c8019032a017200bc0bd017e2bcc00c800101e628941868541071e099400b40f38282020203cc079010102fe1448b04817b020403c8353010200e46e4873d0d7e38d455c4095851e09842a2819f07ca387a040c0011325005e2a0838f0122118c60980c304c205c4285817301fe3b5400b81af1a7a3b1a032c3f717cd00ae1c7859b005500764d4801d133500661a080bd152a006403280190d7e096a032c2151bc1006600c8a9480c30d5c1ca86bf1bb9006610a8145006e025435e8b5100ca006403c80811a9e2d4c1198ab5026e018404d8001072a077c5378b1d008e0d8404880bf16460bdc0bb8b24817f0d8458e8037012a1afc39e854d1ba2138c5938c07164a05e471b4081803200dc0a280950d7e1cf41ca8c5d046d01e60a28afa80cb01e40d08081006e04dc63183ef1252118c05f89511ae2255410a8064817f0fbc6318389006e0e541108d8f116a1b0c35e86bf06a21e0c5a8873d066e2ad46a78dd109da0a2c0a489551a261c7c0de4081826e29940d0894319c2055203cc01900f203cc040821506ae00dc45a408198c60e2416080bf027e06f203cc01901e600dc63183ef00f225440a08a4100a21dc459484c5026e2a5c3a38a7a80f300640798037072a0c7c1108d8f0d861af436086bf0f061aac39686b90e7a062c29c89751b5e1c2c175844b01ea0d5c02d8141010230246d680790d4a073c0f483c3024d03d61ca8dd107de318c1c4895519fa188c3b88557051613b47008e9081e70d041ca89e9015602fc07d8b0701e62c141c7817108c623f2079c0370442059a00ccab90682006405e40978c8e358202ec353072a3b4439d8b510e5a2d4c1d0823d030100661ca801906a600e40b3821b15290066000805d0032261a036cdbf1d95006602e801915aa01b402e80d280db2a540a380f300da0e2402e83ef159e24cc68b8357028203d450d8ad30f62025c6c84147952a00dc09b84c501e601b402e83ef1266295c0a08a971436041c5fe40f398c601b655e805d84122a5466386c30d56140c00c8b0704122a5466386c30d56140c1048a95037e006402e81bd164901760df895300ba2ccc1c58c7f028e) (ReplayFast.packedGroup 6 0x1d0c39d86fb0e6e049411981db04260d74524809904d607846be841d17de008c5b640e581722bb41cb800102260394262814516d62d145508035026e283460d8a4c81cb02d405c80471a4202e41ae8a4915da044c10f814500d22aac35f8cc7024204dc0728a4e8227000405c8aed072e044c2628145168a00d409b832b18c6039c5164113816a02e45768145072e13145a283bb006a1cf435f86ef18c6044c01185b31475049670487810f3d04866638d6d141d046e047835b00a60cec19c850d00bd045e65582a6822b01a41e683c9050a00a2089c35d149201a4546802307ee2d045f3405f875a01bc7048a4916fe105c20e84e100be052a088c3a30e6e1d6c3a5410586b6040e1a58e1b14921384640410180d2107407e81b51af9013e20b841d115901162dd8b6f1491008e03483610f4e104c206802307ea10746168d7d009e2d22011c361075601cc6c28be706e60114027802280bf09b420b869b0c2e017c13040fb955a05144c040f580660d6475d40f3827225c2077ce190cba186413040eb80222652071c0ad1369010e1d6806f0c920e5c261873b0086160c39b82330a361e7c255834e81bb272467088da81ab051456640cd81ea1e22064c50312f5010e1d6806f09860e8c32487430e76160c3b387370a3631941a78369008503061ac8be0814b274416389e2802f005c05286790ce223fa052c01711ca19b4470409180022b02045c359038902263328b2080630eb40184087871e0a3a042c54d05d9020e1cc8e2e802300040088ae480bf18642e283cf07961112015c351189603ea00fc24f133d00460088d3b00bd004600f8b85002100561af80ee8023150400883ab0322005402f801f071e01a46268c6d08c2117c722802b0ad6020c225835f1ca61e9c2c484030f3e05245768a2315e9020e230845f1c8a0a4c05a405f803e00541c7801103220eac2a0805f170a313202fc011002a007c2a0805f052602e202fc011071e06442848c570aa205c45c1401f802a0e3c0088c91002214241c781910756150402f8635189a315c7228bc3003e32b203dc06906be01cc751404585520aac1ba835f0089016e2628d96804733946a682b4802b0044665802300f6016c0088023002a150405a808f009e020c0398045822a0112041c35f00b50116034804501161e9c0d48103169101ee00881910a121584629809100f5018607e80288047008c58d404f8756021c3d9403f82c20962011c03f0022018402d859b0046005414e804f1546069c03480b5010a023c0b4802909b20374397403f80b6008c008829b002a00fc1d580b501aa023c68580c1010500fe008829b154607d4044803e8047016c00a80230192008c0088191009e314c17e80c3014a0fe407540238022008c02d40a5818632ac099406180b601a400a85410756018404380a480c3004402d806900c207d40fd80890f4e104c15a40619546016a011c02303ea07ec15a806900c1008e02781c30046063c071811719cd032603480a584b202d2043c30506021652030c0c10826044476a810480b7005405c401791f623dc33788de802b004400a850900c20eac00b805b044a02c415181150851005603080170b3a0044112856d010e30e400a85e91a1a0f840584083809e3054041405b8022089402d808783f202c2041c2b519ca104c67581048103093c4db406180222abc030405b8b3a094c02d4061802e02c202dcd6105f60a4201fcec319ca1e9a00bcc53002216741d582551ac21e7c1828251044a31640ae81f705220c3c38282e10e1e2c6a008c00115ca2a5400b8939007e02341c98cc90022117c230805b06a20d6430f8ade80b700fc008857d00c200fc046801100b609ec55c81e7041e2bb4262811b1815018601f801115be2a2c106802b09da016c046827b00c1016e046839319920eac13d85410b3a089c57e8a8b189a149c6194011952a004405f403180de292420f834e8023005c0088938805f158c5f84011973e00fc00883930756150400c8c8a802300fc0468393199211a4008801700b62b7c0908359006202041ac8031005e079c72689e4810337a4040405b807e02341c98cc9053201bc1d5805b195638e46eb84270832099a02dc46d08d2016c0248cc303b2347427740819c9a27ca017c9db005e2b3a030c03106b21c9c76e8086802300fc04683ab0a8216741c98227199238a4136856f0bca190c04180a912fa2fc45fc801100c217941d58cab09c2375c3808c2503ae0404096407b9956332201fca95002e000403d8945002e01ec484803f090a01ec00b879280f7264c040803f002e000403d835101f62e24051c141146101ee0408001014a00c41cb80a300f50296040803f00022c2c066824e810300fc040824f075615042ce838f011e09bc12a81710a4e1e7c22f8271189a32a412b85df0ae20a0c26b80a4807f2a5401f8aea80ff015c6ce407b898a2f7a020c09b049d00fe0a289a701920eac2a0803f011e010403d835106b238e44cc8caf19de259c23e838b003211b464c407b80f6113425e8397019200fc00b8e9b0e761cdc05c859d04aa01fc3cf407b819200fc03d8081802e02e203dc2550f3e26ac035c16318a5010e20184a4807f03240208043133200fc4ae806b06b200c44db84c917d605d4709406b9356103c2658d4300d625ca01fc0410086)))) (q (q (ReplayFast.packedGroup 6 0x2c04f80b900ae0d640a181391cfa367453b873d0e7e1be451f40b98172002a065c049184d027e005800700a2027c06580e90c0a050c52140e986b2050c09c8beb148e346454040cb8016014405cc3591cfa1cec5a88158813f0d6404f814302722fac5218d1914f9027e1cd803306b20c74701869f18f203d439e847517ae25e465c4051801627cc0288b2480d7015c295405180ae0d641238d94800f002c0038051028a139407440518016001c035801100a2269c4d98359063a26ac1cb809d889a17c474d40518002267c12a805080d7001c00889a71366002c4ae806180660d6473e809d013d001e2d8800680a301ac3cf400f842a062c5aa8de0800f001c00589a7136a0e641ac80510996003c702405187320c740a18d7b02a21cf2007c73b1a1e26aa003c24f136a093c4ae800b000e269c02b839900660d6418e83b91d7631e405d80250e7a1cec1ee83df07b20b145a887af1bbe03c4124805703962fcc00740078016014400384e51369014600584e5136a002c27283591c061cec5a88172809f0eb40378391011a032c207818903e20d3c30b85290a95002e027800b1579013e028800b009d006600c8060816315340824053821e03fa028c00b0171013e086804f00162b22022c0b100a5002e00589430016060c005804f008a01346908946808b002c0278947121231ac354400b809e0114028800b022504761c8808d04d20744268854717860b8a074c0111645033e026838d06b601740bb834a80170e34096800b1d1d0146022804f00a22b7a058c46b07220ea420784d10816334c69a811c80a70e4404683a9081e1174139818904c22f4c1828c8d02d60acc1e24051809a3484575404595be013c022805301620144096813317120e240054051819e00441ad8e3900a20e241f785bb038e118c688849280a300441ad8e3900e601bc01f8255151e2d7c02883f719d6030c0c9833d01d217b428840cf8022033c5388c6b0275033e12a879f06b638242098e9502de0aa41d9806f0406004457583ef0b7631ac0e384ed023e1efc22484d7043230343618783019e0d9c2a940cf981a1afc39e8dd1148a04d453f4053809e01144cc8191134e025c6358d2106b616ec0298e39002234441f783891d4a033a0c9c3f71595064604b89a70ed6257402b8d81135501fe4ae807f135501160228ade8313134472c4045808a02fa099c14102650116058808f009e0eb40c48e9503220e24690835b0b760fbc022805314923824270879f16da104c68882af0a5d0646690835b0b760fbc18c85071b1501161ad80448313062459180c786b6031a0c4c007164905fe0f4817e830b042c5f240cf819e25ca0b9c9b502c705644ae404f82e624cc0b9804f0121056e1d6816308d21e7c25c82331c85043e021810e809f013c0b98abc809f05cc0ad808f00de0eb4027801106b63824209840d030a02e41c6804d0696386c0818b0f0a1a2dfc20b80f7037600a601481ad17e106161ad8905017101de4c580431309013e02783ad00de023c1ad80b9009a2414030404f9d2a11c402d80b9030a169407f866509b20d6c5248e090696386c4758b41009e01dc4604185817201341c683ad06b6017400c834a82af2d440ab4183800225120bbcb0f0a1a03da0abc15302ee055a01bc0371001060629f8ab682ef15e46e940198716141c00c41758e86390202ec35b00b900662a2801882e7056c0a280a913250586000816082e30e5c25e8eb082b72b7c0ad80b082d3085c4ac4167802229ea0b0c011162505764f8801113dd056e1c680010286056c00589051441056e68f8a2482b3015c1238dde82af11341d2414b8eba2f5c25f82bb0ab1045e1cb8116827f004458a4133800228c2096c001161103460688a9481931cf437780c882430e6c1cb895a80c30d2400d80608237000457341178736137a089c00115ed04460468116821b00040268d21158103fe00e8ab881cb01a407f407d8d8a363a011c3510a36292200ec023003901ee5a4807a804701f4144802300fa2bb44a8835900fd02ee01982be804701f41448aed004601f459a82a1010a0e4405d8b330133131404c40db800227b203ec0db00fa279206dc8a915d902ee26b82770485026606d8e3680472bc4011801d803a2b7a011caed00fa008c45489f280472bb41cb8e410e7a113418e8d48803b008c00e808580022c4a011c023009a3484011801d06b624141664023810a318c00e89b3003a02144a8802d042238d436186e11a4216ec02984ed0046068c54a4085803a26cc00e878e804735544a8401d80460074576839706c202141a54023803a2bb4011839718ce02162768eb680472bb400e80231c7e1cf45eb8001010a0fdc05d40859c2a13b45ac4023816e007408280b7003a15f400e838d00462bb41cb83bb0e760e3401183ad011a0e5c08d8d1f06b613641a58e1b14923824282841b191e146c201804f148a23dc300826d059223e42e485f50f421ef4042810b1295021639b844d1d62044425282f30ca1008e08d8b20803b039404b80b9008e348400e80e5134d007605a8aed097a007405c835d072e39043a1873b0df61cdc0928085013208cc13581e11afa108c086401d817203945768113016a0e5c26283bb0e861d9c1ae8a490a3601d419580230b0a0072089c0b5097a0d741cb8a491c82) (q (ReplayFast.packedGroup 6 0x2d640db878302ea253200bc01f002e242200fc033017e009c00f8029800e2b7a00fc03100de0e34026801f011a0d6c68f80cf005100c60588020803f02fc003800b04c602dc00f80210a9a001c00582630b4a005c02780ff0062043c57f4017800e002c01082630a9a005a00fc02700421534003800b04c6005c00f803115f60654767873d0e862f5c377876700420e64003800b000200aa018c007160d007e010854d000e002c131801700de169400081ff1aaa0c6c3fe88c3067e132c46080310a362c1c29b839901063b3c0368743008a1d9c2078e2102b6007c27b8a4a802f0eb403785a5011a01341c68e9506b60ce419d80ff1c1229245bf83f5082e017c5b78b6d01de1e7c1558e73002d0116003800b160204ac54e402b96b23bec2e8819d0b0a06343b085228043000401089450002008458980010042004458a802b19960112015c0110002008458a802b0092312c1a8800700160004010899f0732051a024c0110002008458a8045800e002c0958a9480570084003800b0002265c0228a9900222be41cc82630056234c4d24045802200040958af88043009c022802112a101160198011008a008400389428047033401140218042009a016caed014a279a010c02100660134024806f011e001c005802d009601441ad80cf120a00a61a58e0901fa00a2028c38d009a01bc1d6808f04c6169400e866501de0d6c02e834b1492386c5878b6d16fe09b437b88e280970124010810500650126010801100660116026801986b638242068ced071601bc1d6808f00320cea016ce950041009e003891d001500860108007160900860108ccb000e002c13180b3000e009c58240238732051c0118584804f001c0088b07000e002c016839906a229240138998805b001c0058399028e2662013c51b005a0b62010c007160a001c005801103a62a5200fc007085610e420f88bd114a22fc084810b077e101c3a483e2800f001c010801e800f001c0008945008a00440134045803e098c05b80331996001c00f892b07320e9c281851b0d5629243a18eb880773b042c240339822007a013c953000f001c012c01115e5001e18e854d000e0e6407a8359006631e4701873d0e861d9c37785030bae14fc01283c106d5009611d853b06d616042bf860b09b6325a00fc939000f001c55c401387320e5c5684007802602a40098007001600cc1ac801f00220e3c012800100761ccc01380d31c0a1cf4391833107ae025c09b81411442335452e402780221ccc00085a1004e267404584ed193500ee01283ad00760114024838f002204dc3c6827514c5012657a810f15d9011600885a10c0e009a01dc025002201144da80111b7200ec70289ab008626da022c025193613b404589aa804f18ec1ac81290976381459f80c0804b0e3c008808f08ba0ec404a401f80162bc427289928027001c005801f004a004c01382271ab600cc1ac89f51d221cf4391833107ae271409a89c901b22fe417c8c50804f004c012801f00160cac013822300922bb2013c00b000e007c012801307221ee46ad832b004e042c02280499be2022a022c9f713a6053402c4027938e270c02889bc8027009400f800700160d6402b8027044e356c6ce8013008a0122009c05706b236741138033021604d470987a5099e13b4260801314f101260088a1100d628fa013c057004a007c003800b06b23674594802704460272013cd5b004e01160258dee804f015c1ac8d9d0066009c0858d07026a384c35b84bb0e460cc41eb82e314ea01e4528402780ae0d646ce8a3d00f22842009c39108c637bc009812f1a7a052424884bb197900960128007003e0e4404680270002011408e807101b5011602289f0804f15dc02280da804b002c003801f004e089c6ad801107220cac268804500c200945a7804880c311741c88bf91a7a1dfa024c0870b4218ec30e84c0804b01240858024809300045038a35099e350a013c00b000e007c0248391011a009c030407189a211745e282e500e20622030c0010722011458c80790f722a9a024c00100660d642bb8061008a2f040c28a32803f093c00f800b06b201fa00fc24f12ba0124003800b0102000400f839b06b209cc0a4820b0f5d020607589b28093002c272804912b901661ac84f90de6085c24f8c710e521c9c0e680590d5605fa024c0010092002c2728007136a007c0c482730cae052404084cf197901861cc83591c061cec5a88b4d00ae02ec0128d950f5e03c4162824b049225ba024c00b09ca0d64701873b16a2058a003c00701520122028c4f9011501264f28aeb00a20044003800b00c208d402b801106b2012404f81391cfa36746f18a74813f027c09c816680c3002c0308aea813f0e6c0198359181e052436387af020e1b2461d8266813b2a5403cc39b06b213e437987a50e421c945a8873f1b55014602880070016027c06189ff022e0d6404e80791af61cf439d8723193a343c4e1409d822e0d6418e80b90196270c04e89c681970d6406b803306b20c741228c7913920d64701873f0d721cf4391873b019611dc48140b980660d6405c40d781ae27da061c9ff027a01e4074832b021a13b46f882231dda27f40248001011a0d6418e824513da272c60780c302be059465f410d873203d2074c39900660d644e280b987be31e204fc051000e) (ReplayFast.packedGroup 6 0xe44ea835103da14e410c845b0f2a2c5435f82330e7a374458b859f09aa195c06f8c07070a0dcc2a3854903de07742988645050633a454680048027005c000800300262a1455d8bc900cd004e00b8001154a000400c801313aa33dc5178658803b054c2ec4017800e00744a089e50016264c00b8aed098a05ea00ec00b000e00ac00f80a715da131400e402b803e000c00b8abc803f000c4cc401d80060e02009c00315b5002e0038d3b017d00260018112800b063c73c8cf31bd5000e0058011000e00140018c630f1d001600180070016004400280a7136500160008005000600cc003800b002215dc4af802d02b900160018033001615dc015815c800700740a2800700260074002821f00120e5c2628e3f168a1cf43a1800317ae1bbc37d81371c6236bc6a08efb09da17441758e77003e1c646be87bb03c23bd474440098016001c021804d0026029c0048c6300d20d743d38047082601ec01f8130801300740a28007009a001400e8c6300122aa41cb84c5168a38c401a84ed00ca283a004c01d000a01340038c63198e1afc39e8e3f1639001600e81450016001c0048043009a004c022801d18c601a41ae87a7008e2b1c1cb8e3f08261cf403d8005007e2952022c009009a00740038c63028a2b1c543807d1c7d007600380130086029c034835d00161e9c2018047003a012c02680450e761cdc209807b04b200fc0a4817101e501160038043014e0134735401d808a001c0098043014e002c1d58c030a4e0d7400480110096013426589ab152a0e5c71f821d0e7a1cec0a5873700920072026c0071a76004a025c0070086318c05389a68093369c0924045800e010c0538009130d010e0038043002701140a28012808b001c04b80a7000227b4019c09b000e00cc021c02b0012002c05a802d8756300c293806906ba1e9c023802c806700cc0b0800a8067002c01980070756300c293809b005601a41ae87a7008e010c016c08d071a0d2c70d850d022a03b407b802c8087026c00480b48067004c158800100122b02017c093016900b648281008057002c00383ab1806149c1ae80090022011c091838d0169009e0c586df1b5e069415c86e703d500661cd87830e861b3c0bc83ba801300240a2800718c62baa009c001000e318c5844009800e002c00880ad1366002c00380ad015600a469d80e50242100c009895d1356054c727844d02e200246a487628027001c05689a718c6001a005c00718c600040058b090002006400580070026051405389a2803300040a280130016001c00c802b014e009c003402b800e029c1cc80070156132c4c189a11c6e1cf43a18bd70dde1d9c195802a8033002c0098195000e02ac05384cb1306032471b4013801604b40098018804f097c4bd4013804e002c00980db028a0e640008e630e7a1bbc0a1802d012e2a441ff8a20805b00040ca80bd18e900a60008007015a267a013c0130996002c0008027158a27c47328b18804f000400984cb0016009c56189ef1c6e026409c873b161a29ac5a88c410292303c0a18a32804f0004009800b030e27b200cc00b0235004e0098017815a001a009c00b028a025a005c007008e005c00c800b164a00340058013163a02644f9401380262ae200bc02700170514003804700160064003835d071631bc28385010026003405a80170272050c5318111144d005e2658007001a045c009835d071631bc05a8017193e00bc12e887d11aa2ae411f802c802f001c1ae838b18de31f4034842f082e36ec602400b802600340058007002e2b644dc8b2f014e38fc50080218e76054c5a88126802f0034009800b000e005c05385a500a626b200bc01304ba003400584cb0026001c05a808d0b4a03fc09c866509b2235400b837902862fc401080e102da273445c4021938e08fc50e401786ba386c1a5806918060d245a080168027004c01080070156003408b8029008600cc5924043800e02ac4f94033800e327c018c181152900a6010802780162c8a010c1450027001c056800b018e26ca005c013001a045c005854d0042016c1dd873d0eba2f5c05a85a501fe009c3328acd158e276426c864902a622e46f988fa804f15342d280ff000e0d7470d83d7004e12fc56840278a9a001c1ae834b0b4a13b466b80fe80432bac010814501c6001a010c145000e00341ae8069002602b401081f9099638dc39d8007151a26ac0ab814312ad00860a28013001a045c731873b0996001c01080ad1356055c0b44021800e01a41ae8b4709da31bc71e801f06da0f5c602834905020a34467401f80d20d7463d40138016153400380ab014e003400985a500b60eec07f807701aa001c055805b0776153407f8043028a2b1a005c00b04c602d4006800b022e098c2a6800706ba0d2c27685a501fe02247184017883a3012005c007014e00340058db9028a3baa005c00706ba0034053800b00460034003835d014e002c0a2832b163e131471f8b4516d61cf401a80fb000a039c51d400b9492146c00589a90a3e00ec71b400b9492146c26583bb0e861d9c2c283bb0e761cdc39e86ef135e14e4036800b0249003669d8007800e00a2005c2330019001e003800b002e024c6084017802e000400f8944802f009c1ad801f0042001c005854d1c12005c71c8909020601341c6834b1c3606e427680ed128e))) (q (ReplayFast.packedGroup 4 0x6400b8007152a007469d80030022004c595401d802e003a00cc017000e000c05680ea802f0e6c0188015800e02b41cd801507761cec5a880291a7600744d54015800e02b426280971a7626aa009c4c5006d003e0008009827e000a002c0eb0007000c00780071a7600240028b29004238fa007c00501090026004800f000e0014520813714f633843c7400f82820026002800915a5000e0018007128200144fe4009800e02b400289b2800700140018b04800b005c004800712820014049800f00d2004c1af8ce90232236a009c007001e005c0048941000a2a5469d8d8f156627d2007c0010012001c4a0800513d90036131802e800b005c1cd84d3002e026c04980b5001e001400b80150032001c03489d506a2024c04d8ce90f4e03e403980390736003422d86bf0e7a37441dd8007098a31dc596859f16e2004a00cc007001e07e40028aa3002e1bf43c64015800e003c0fc8005002e2a8c0018154801f005c004839b000e01d467b8a951b1e1afc39e8dd11b1e1b0c35586e10f061af4110833500720c7429c800f048235442ab8475004d004e072840d04ee396c00a400980062b7a002c0910026001c00b81f9000a00244ea801906a200040038b0b1982015454680a28033086400b40058026001c0fc801700020e6c04d80930012) (q (ReplayFast.packedGroup 3 0x372004c0070012029c005800700120e64000899f1a760d7c4d58a491c7e146c01d400b800e00240538007015e0026001800b0012332c001800704c6001400880131a7627d471f873d0dde0342009c001000a27b2005c005000e0adc004c95d000b000c00480070016026c034800501260d7c6748119002600443c640098002004c00440058006002c66580050027026c009802f0006002c6658013000e025c69d80168027010400a400f804a000a005c00f00160e6c009801907761cec5a88aed02a608e40504019800600440be400f8016001c69d800e8017004c04c800b15d9004e0098ab8802f26ac04c89868027) (ReplayFast.packedGroup 2 0x3c0048003000a008c003800900020312003c0050012000c01180090002001c09b8a6902823384518400580120034001c00900060044003800500c602ac0008ac106be0eb400d813714ae00f40a74005800a001c03a89db001608dc0a28008801700140038009026e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22311 : (runProg 6 (evenMask 217) (s22311,get4 s22311 0) p22311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h30 h38 h52 h56 h72 h80 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6517 u30 30) u52 52) u94 94) u116 116)
  have u89 := (R (R (R (R Z6518 u30 30) u52 52) u94 94) u116 116)
  have u59 := (R (R (R (R Z6519 u30 30) u52 52) u94 94) u116 116)
  have u123 := (R (R (R (R Z6520 u30 30) u52 52) u94 94) u116 116)
  have u21 := (R (R (R (R (R Z7584 u30 30) u52 52) u85 85) u94 94) u116 116)
  have u40 := (R (R (R (R (R Z7708 u30 30) u52 52) u94 94) u104 104) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4304,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u116 116),Z7170,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2168,Z3105⟩,⟨⟨(R u72 Z172 72),Z4664,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u72 Z1239 72),Z7395,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R Z2350 u38 38),Z3297⟩,⟨⟨(R u91 Z557 91),(R Z5871 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),Z7761,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2573,Z3564⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z6957,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,(R u101 Z1901 101),(R Z2830 u56 56),Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4444,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z7239 u30 30) u94 94),Z1114,Z1114⟩,(R u108 Z2255 108),Z3155⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4728,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1355 u89 89) u94 94),Z7533,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,Z2398,Z3315⟩,⟨⟨Z618,Z6759,Z618,Z618⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7836,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2616 u52 52) u59 59),Z3632⟩,⟨⟨Z904,Z7006,Z904,Z904⟩,(R u37 Z1971 37),Z2900,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1160 21),(R (R Z7287 u52 52) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2271 108),(R Z3206 u94 94)⟩,⟨⟨(R u65 Z434 65),(R Z5399 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1400 27),(R (R Z7656 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u16 Z2439 16),Z3375⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z6843,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,Z1765,(R u101 Z2729 101),Z3692⟩,⟨⟨Z932,(R (R Z7042 u30 30) u94 94),Z932,Z932⟩,(R u57 Z2070 57),(R u121 Z2940 121),Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R (R (R (R Z7349 u30 30) u52 52) u94 94) u116 116),Z1199,Z1199⟩,(R u101 Z2310 101),(R Z3260 u123 123)⟩,⟨⟨Z501,(R Z5747 u56 56),Z501,Z501⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R Z7694 u30 30) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,(R u121 Z2516 121),Z3495⟩,⟨⟨Z764,Z6901,Z764,Z764⟩,(R u108 Z1859 108),Z2791,Z3750⟩,⟨⟨Z989,(R (R Z7118 u30 30) u94 94),Z989,Z989⟩,(R Z2140 u44 44),(R u121 Z2975 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4332,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z7182,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u72 Z186 72),(R Z4680 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z1244 72),Z7507,(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2367,Z3301⟩,⟨⟨(R u16 Z570 16),(R (R Z6727 u52 52) u116 116),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u16 Z1626 16),(R (R Z7783 u52 52) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2585,Z3574⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z6979,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R u101 Z1936 101),Z2839,Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z7253 u52 52) u116 116),Z1140,Z1140⟩,(R u108 Z2259 108),Z3175⟩,⟨⟨(R u72 Z382 72),(R Z5017 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1379 91),Z7552,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2406,Z3322⟩,⟨⟨Z656,(R (R Z6775 u52 52) u116 116),Z656,Z656⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7843 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2636,Z3639⟩,⟨⟨Z913,Z7025,Z913,Z913⟩,(R u101 Z1995 101),(R (R Z2910 u104 104) u116 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4552,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z7309 u30 30) u94 94),Z1167,Z1167⟩,(R u108 Z2275 108),Z3219⟩,⟨⟨(R Z455 u89 89),Z5433,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1404 27),(R (R Z7674 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u40 Z2449 40),Z3384⟩,⟨⟨Z724,Z6872,Z724,Z724⟩,Z1813,(R u101 Z2740 101),Z3708⟩,⟨⟨Z936,(R (R Z7057 u30 30) u94 94),Z936,Z936⟩,(R u121 Z2093 121),(R u57 Z2947 57),Z4072⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4612,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,(R (R Z7366 u52 52) u116 116),Z1212,Z1212⟩,(R u101 Z2317 101),Z3267⟩,⟨⟨Z509,Z5767,Z509,Z509⟩,⟨(R u27 Z1560 27),(R (R Z7718 u30 30) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2532 121),Z3512⟩,⟨⟨Z770,Z6916,Z770,Z770⟩,(R u37 Z1885 37),Z2797,Z3757⟩,⟨⟨Z1003,(R (R Z7133 u52 52) u116 116),Z1003,Z1003⟩,(R u108 Z2147 108),(R u121 Z2979 121),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1098 21),Z7210,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u108 Z2203 108),(R u121 Z3136 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4696 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1249,(R (R Z7513 u30 30) u94 94),Z1249,Z1249⟩,(R Z2379 u78 78),Z3306⟩,⟨⟨Z593,(R (R Z6737 u30 30) u94 94),Z593,Z593⟩,⟨(R (R Z1653 u80 80) u94 94),Z7790,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R Z2589 u116 116),Z3579⟩,⟨⟨(R u65 Z866 65),(R (R Z6986 u30 30) u94 94),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1940 101),Z2853,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4500 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z7261 u52 52) u116 116),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u108 Z2263 108),Z3186⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5259,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u91 Z1388 91),Z7558,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2427,Z3339⟩,⟨⟨(R Z668 u78 78),Z6823,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1734 u38 38),Z7848,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2644 u116 116) u123 123),Z3645⟩,⟨⟨Z920,Z7030,Z920,Z920⟩,(R u101 Z1999 101),(R u57 Z2923 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z7315,Z1182,Z1182⟩,(R u37 Z2284 37),(R Z3233 u59 59)⟩,⟨⟨Z469,(R Z5490 u56 56),Z469,Z469⟩,⟨(R u91 Z1425 91),Z7680,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2462 108),Z3390⟩,⟨⟨(R u16 Z732 16),(R (R Z6878 u52 52) u116 116),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1818,(R (R Z2774 u38 38) u56 56),Z3718⟩,⟨⟨(R u27 Z954 27),(R (R Z7084 u30 30) u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2106 121),(R u57 Z2951 57),Z4092⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4628,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z7385,Z1229,Z1229⟩,Z2329,Z3274⟩,⟨⟨(R u27 Z518 27),Z5782,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1571 27),(R (R (R (R Z7727 u30 30) u52 52) u94 94) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2548,Z3521⟩,⟨⟨(R Z774 u80 80),Z6927,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 Z1891 101),Z2803,Z3780⟩,⟨⟨(R Z1014 u52 52),Z7143,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2155 108),Z2998,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),Z7232,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2251 108),(R u121 Z3143 121)⟩,⟨⟨(R Z298 u78 78),(R Z4712 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1331 u25 25),Z7522,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2388,Z3310⟩,⟨⟨(R u108 Z606 108),(R (R Z6753 u30 30) u94 94),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1657 u80 80),Z7794,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2593 u116 116),Z3596⟩,⟨⟨Z894,(R (R Z6997 u52 52) u116 116),Z894,Z894⟩,(R u40 (R u37 Z1961 37) 40),Z2858,Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1151 21),(R (R Z7279 u52 52) u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2267 108),Z3196⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R Z5294 u56 56),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u27 Z1396 27),(R (R (R (R Z7639 u30 30) u52 52) u94 94) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2434,Z3353⟩,⟨⟨(R u16 (R u14 Z675 14) 16),(R (R (R (R Z6835 u30 30) u52 52) u94 94) u116 116),(R u16 (R u14 Z675 14) 16),(R u16 (R u14 Z675 14) 16)⟩,Z1760,(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨⟨Z927,Z7034,Z927,Z927⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R u121 Z2931 121),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4584,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,Z7340,Z1194,Z1194⟩,(R u37 Z2291 37),Z3246⟩,⟨⟨(R u14 Z478 14),Z5671,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1429 91),Z7685,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2485 u80 80) u104 104),Z3472⟩,⟨⟨Z742,Z6887,Z742,Z742⟩,(R u40 Z1831 40),(R (R Z2779 u38 38) u56 56),Z3724⟩,⟨⟨(R u91 Z979 91),Z7112,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2122,(R u57 Z2955 57),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4648,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u72 Z1235 72),Z7391,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2341,Z3283⟩,⟨⟨(R u91 Z548 91),(R Z5848 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1585 91),Z7739,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2560,Z3545⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R Z6948 u30 30) u94 94),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,(R u101 Z1895 101),Z2821,Z3791⟩,⟨⟨Z1027,Z7165,Z1027,Z1027⟩,(R u108 Z2159 108),(R (R (R Z3077 u44 44) u52 52) u59 59),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4308,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1041 u116 116),Z7176,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2170,(R u57 Z3106 57)⟩,⟨⟨Z176,Z4668,Z176,Z176⟩,⟨(R u72 Z1241 72),(R (R Z7501 u30 30) u94 94),(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2356,Z3298⟩,⟨⟨(R u91 Z558 91),Z6722,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1597 91),Z7762,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2574,Z3569⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z6973,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,(R u101 Z1902 101),(R Z2831 u56 56),Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z7242 u30 30) u94 94),Z1133,Z1133⟩,(R u108 Z2256 108),Z3158⟩,⟨⟨(R u72 Z334 72),Z4732,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7535 u52 52) u116 116),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2401,Z3316⟩,⟨⟨(R u14 Z621 14),(R (R Z6760 u52 52) u116 116),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7837 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2618 u52 52) u59 59),Z3633⟩,⟨⟨Z906,Z7007,Z906,Z906⟩,(R u37 Z1972 37),(R (R Z2906 u104 104) u116 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1162 21),(R (R Z7288 u52 52) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2272 108),(R Z3207 u94 94)⟩,⟨⟨(R u65 Z437 65),(R Z5404 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1401 27),Z7657,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u40 Z2443 40),Z3378⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R (R Z6844 u52 52) u116 116),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,Z1773,(R u101 Z2732 101),Z3694⟩,⟨⟨Z933,Z7048,Z933,Z933⟩,(R u57 Z2076 57),(R u121 Z2942 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4600,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z7351 u30 30) u94 94),Z1201,Z1201⟩,(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨⟨(R Z506 u78 78),(R Z5748 u56 56),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z7695 u30 30) u94 94),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u121 Z2519 121),Z3508⟩,⟨⟨Z765,Z6911,Z765,Z765⟩,(R (R Z1867 u104 104) u116 116),Z2792,Z3752⟩,⟨⟨Z992,(R (R Z7122 u30 30) u94 94),Z992,Z992⟩,(R Z2141 u44 44),(R u121 Z2976 121),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4348,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7204 u30 30) u94 94),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2197 108),(R u57 Z3117 57)⟩,⟨⟨Z191,Z4684,Z191,Z191⟩,⟨Z1245,(R (R Z7508 u52 52) u116 116),Z1245,Z1245⟩,Z2376,Z3303⟩,⟨⟨(R u16 Z576 16),Z6729,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1628 u30 30),(R (R Z7787 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2586,Z3575⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6980,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1937 101),Z2841,Z3823⟩⟩,⟨⟨⟨Z35,Z4468,Z35,Z35⟩,⟨(R (R Z1142 u85 85) u94 94),Z7255,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R u108 Z2260 108),(R Z3180 u30 30)⟩,⟨⟨(R u72 Z385 72),Z5020,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1380 91),(R (R Z7553 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2407,Z3326⟩,⟨⟨Z660,(R (R Z6795 u30 30) u94 94),Z660,Z660⟩,⟨Z1712,(R (R Z7844 u52 52) u116 116),Z1712,Z1712⟩,Z2639,Z3641⟩,⟨⟨Z914,(R (R Z7027 u52 52) u116 116),Z914,Z914⟩,(R u101 Z1996 101),(R (R Z2911 u104 104) u116 116),Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4556,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1168,Z7310,Z1168,Z1168⟩,Z2276,Z3220⟩,⟨⟨Z459,Z5467,Z459,Z459⟩,⟨(R u91 Z1421 91),Z7675,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u40 (R u16 Z2450 16) 40),Z3385⟩,⟨⟨(R u16 Z726 16),Z6873,(R u16 Z726 16),(R u16 Z726 16)⟩,Z1814,(R Z2748 u85 85),Z3712⟩,⟨⟨(R u27 Z938 27),(R (R Z7064 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u121 Z2096 121),(R u57 Z2948 57),Z4080⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4616,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7367,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2320 101),Z3268⟩,⟨⟨(R Z510 u78 78),(R Z5770 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7719 u30 30) u52 52) u94 94) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2537,Z3515⟩,⟨⟨(R Z771 u80 80),Z6918,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2800,Z3763⟩,⟨⟨Z1006,Z7135,Z1006,Z1006⟩,Z2148,(R u121 Z2980 121),(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1099 21),(R (R Z7211 u52 52) u116 116),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u108 Z2205 108),(R u121 Z3137 121)⟩,⟨⟨Z247,Z4700,Z247,Z247⟩,⟨Z1307,(R (R Z7516 u30 30) u94 94),Z1307,Z1307⟩,(R Z2380 u78 78),Z3307⟩,⟨⟨(R u108 Z595 108),(R (R Z6744 u52 52) u116 116),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1654 u94 94),(R (R Z7791 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2590 u116 116),Z3589⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R (R Z6988 u30 30) u52 52) u94 94) u116 116),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u101 Z1941 101),Z2855,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4504,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z7262,Z1148,Z1148⟩,(R u108 Z2264 108),Z3187⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z5262,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u91 Z1390 91),(R (R Z7561 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2429,Z3341⟩,⟨⟨(R Z669 u78 78),(R (R Z6825 u52 52) u116 116),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1735 u38 38),(R (R Z7849 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2646 u123 123),Z3661⟩,⟨⟨Z924,(R (R Z7031 u52 52) u116 116),Z924,Z924⟩,(R u101 Z2000 101),(R u57 Z2924 57),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,Z7317,Z1183,Z1183⟩,(R u37 Z2285 37),(R Z3234 u59 59)⟩,⟨⟨(R u14 Z471 14),Z5550,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1426 91),(R (R Z7682 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2464,Z3403⟩,⟨⟨(R u16 Z733 16),(R (R Z6879 u52 52) u116 116),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u40 Z1819 40),(R (R Z2776 u38 38) u56 56),Z3719⟩,⟨⟨(R u91 Z967 91),Z7090,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2109 121),(R u57 Z2952 57),Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4636 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1232,(R (R Z7388 u52 52) u116 116),Z1232,Z1232⟩,Z2332,Z3276⟩,⟨⟨(R u27 Z522 27),(R Z5785 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7728 u30 30) u52 52) u94 94) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2551,Z3524⟩,⟨⟨(R Z775 u80 80),(R (R Z6928 u52 52) u116 116),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 Z1892 101),Z2804,Z3784⟩,⟨⟨Z1016,(R (R Z7159 u52 52) u116 116),Z1016,Z1016⟩,(R u108 Z2156 108),(R (R (R Z3073 u44 44) u52 52) u59 59),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R (R Z7234 u52 52) u116 116),Z1107,Z1107⟩,(R u108 Z2252 108),(R u121 Z3144 121)⟩,⟨⟨Z300,(R Z4716 u56 56),Z300,Z300⟩,⟨Z1347,Z7525,Z1347,Z1347⟩,Z2389,Z3311⟩,⟨⟨(R u108 Z607 108),Z6754,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1658 u80 80) u94 94),Z7795,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2594,Z3613⟩,⟨⟨Z896,Z6999,Z896,Z896⟩,(R u40 (R u37 Z1962 37) 40),Z2887,Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1152 21),Z7281,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2268 108),Z3198⟩,⟨⟨Z406,Z5381,Z406,Z406⟩,⟨(R u27 Z1397 27),Z7643,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2435,Z3359⟩,⟨⟨(R u14 Z676 14),(R (R Z6837 u30 30) u94 94),(R u14 Z676 14),(R u14 Z676 14)⟩,Z1761,(R u37 Z2712 37),Z3689⟩,⟨⟨Z929,Z7037,Z929,Z929⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u121 Z2932 121),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4587,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u85 85),(R (R Z7343 u30 30) u94 94),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2299,Z3247⟩,⟨⟨Z488,(R Z5713 u56 56),Z488,Z488⟩,⟨Z1446,(R (R Z7688 u30 30) u94 94),Z1446,Z1446⟩,(R u57 Z2490 57),Z3475⟩,⟨⟨Z744,Z6896,Z744,Z744⟩,(R u108 Z1846 108),Z2781,Z3733⟩,⟨⟨(R u91 Z980 91),(R (R Z7114 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2126,(R u57 Z2956 57),Z4112⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4652,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1236,(R (R Z7392 u52 52) u116 116),Z1236,Z1236⟩,(R u14 Z2342 14),Z3292⟩,⟨⟨(R u91 Z550 91),(R Z5849 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1586 91),(R (R Z7755 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2561,Z3550⟩,⟨⟨(R u16 Z783 16),Z6950,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u101 Z1896 101),Z2824,Z3792⟩,⟨⟨Z1029,Z7166,Z1029,Z1029⟩,Z2160,(R u108 Z3090 108),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4312,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1044 21),Z7178,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2193 u44 44) u59 59),(R u57 Z3110 57)⟩,⟨⟨(R u72 Z184 72),Z4672,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1242,Z7503,Z1242,Z1242⟩,Z2358,Z3299⟩,⟨⟨Z560,Z6725,Z560,Z560⟩,⟨(R u91 Z1598 91),(R (R Z7763 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2577,Z3570⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z6977,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,(R u101 Z1903 101),Z2833,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4456 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R (R (R (R Z7244 u30 30) u52 52) u94 94) u116 116),Z1134,Z1134⟩,(R u108 Z2257 108),Z3166⟩,⟨⟨Z352,(R Z4948 u56 56),Z352,Z352⟩,⟨(R (R Z1358 u89 89) u94 94),Z7536,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,Z2403,Z3317⟩,⟨⟨(R u14 Z628 14),(R (R Z6768 u30 30) u94 94),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7838 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨⟨Z908,Z7022,Z908,Z908⟩,(R u37 Z1973 37),(R (R Z2908 u104 104) u116 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1163 21),(R (R Z7289 u52 52) u116 116),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u108 Z2273 108),(R Z3209 u94 94)⟩,⟨⟨(R u65 Z441 65),Z5424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),Z7658,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u40 (R u16 Z2444 16) 40),Z3380⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R (R Z6852 u52 52) u116 116),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,Z1787,(R u101 Z2734 101),Z3696⟩,⟨⟨Z934,(R (R Z7049 u52 52) u116 116),Z934,Z934⟩,(R u57 Z2080 57),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4056⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4604,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R (R Z7358 u52 52) u116 116),Z1202,Z1202⟩,(R u101 Z2313 101),Z3264⟩,⟨⟨(R Z507 u78 78),(R Z5749 u56 56),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7701 u30 30) u52 52) u94 94) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2525 121),Z3509⟩,⟨⟨Z766,Z6912,Z766,Z766⟩,(R u37 Z1879 37),Z2794,Z3754⟩,⟨⟨Z995,(R (R (R (R Z7124 u30 30) u52 52) u94 94) u116 116),Z995,Z995⟩,(R u108 Z2144 108),(R u121 Z2977 121),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4356 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z7206,Z1095,Z1095⟩,(R u108 Z2198 108),(R u57 Z3124 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4688,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1246 72),Z7509,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R Z2377 u78 78),Z3304⟩,⟨⟨(R u16 Z582 16),Z6731,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1641,Z7788,Z1641,Z1641⟩,Z2587,Z3577⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6982 u30 30) u94 94),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1938 101),Z2843,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1143 u85 85) u94 94),Z7259,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u108 Z2261 108),(R Z3181 u30 30)⟩,⟨⟨(R u72 Z391 72),(R Z5038 u56 56),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1381 91),Z7555,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2414,Z3331⟩,⟨⟨(R Z665 u78 78),Z6800,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1726,(R (R Z7845 u52 52) u116 116),Z1726,Z1726⟩,(R (R Z2641 u116 116) u123 123),Z3642⟩,⟨⟨Z916,Z7028,Z916,Z916⟩,(R u101 Z1997 101),(R u57 Z2915 57),Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1173,Z7311,Z1173,Z1173⟩,(R u37 Z2278 37),Z3231⟩,⟨⟨(R u14 Z460 14),Z5472,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1423 91),Z7676,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u16 Z2451 16),Z3386⟩,⟨⟨(R u16 Z728 16),(R (R Z6874 u52 52) u116 116),(R u16 Z728 16),(R u16 Z728 16)⟩,Z1815,Z2753,Z3713⟩,⟨⟨(R u27 Z941 27),Z7065,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2100 121),(R u57 Z2949 57),Z4084⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7383,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2322 101),Z3270⟩,⟨⟨(R Z511 u78 78),Z5773,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7723 u30 30) u52 52) u94 94) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2541,Z3517⟩,⟨⟨(R Z772 u80 80),(R (R Z6921 u30 30) u94 94),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 Z1889 101),Z2801,Z3775⟩,⟨⟨(R Z1011 u52 52),(R (R Z7141 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2150,(R u121 Z2981 121),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1101 21),Z7212,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2222 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4704,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R (R (R Z7518 u30 30) u52 52) u94 94) u116 116),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,(R Z2381 u78 78),Z3308⟩,⟨⟨(R u108 Z600 108),Z6746,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7792 u52 52) u116 116),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R Z2591 u116 116),Z3591⟩,⟨⟨Z883,(R (R Z6990 u30 30) u94 94),Z883,Z883⟩,(R u40 (R u37 Z1959 37) 40),Z2856,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1149 21),Z7264,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u108 Z2265 108),Z3192⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z5273 u56 56),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7562 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2430,Z3351⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(R (R Z6829 u30 30) u94 94),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R Z1737 u38 38),(R (R Z7850 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2700,Z3663⟩,⟨⟨Z925,(R (R Z7032 u52 52) u116 116),Z925,Z925⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R u57 Z2926 57),Z3874⟩⟩,⟨⟨⟨Z88,(R Z4576 u56 56),Z88,Z88⟩,⟨Z1184,Z7337,Z1184,Z1184⟩,(R u37 Z2287 37),Z3240⟩,⟨⟨(R u14 Z472 14),(R Z5568 u56 56),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1427 91),(R (R Z7683 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2467 108),Z3432⟩,⟨⟨(R u16 Z734 16),(R (R Z6880 u52 52) u116 116),(R u16 Z734 16),(R u16 Z734 16)⟩,Z1822,(R (R Z2777 u38 38) u56 56),Z3721⟩,⟨⟨(R u91 Z971 91),(R (R Z7091 u52 52) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2112,(R u57 Z2953 57),Z4100⟩⟩,⟨⟨⟨Z141,Z4640,Z141,Z141⟩,⟨(R u72 Z1233 72),Z7389,(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2335,Z3277⟩,⟨⟨(R u27 Z531 27),Z5788,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7729 u30 30) u52 52) u94 94) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2558,Z3525⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z6929,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,(R u101 Z1893 101),Z2805,Z3786⟩,⟨⟨Z1018,(R (R Z7163 u52 52) u116 116),Z1018,Z1018⟩,(R u108 Z2157 108),(R (R Z3074 u52 52) u59 59),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z7235,Z1108,Z1108⟩,(R u108 Z2253 108),(R u121 Z3149 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4720 u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1353,Z7526,Z1353,Z1353⟩,Z2392,Z3313⟩,⟨⟨(R u108 Z611 108),Z6755,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7833 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2606,Z3619⟩,⟨⟨Z898,Z7004,Z898,Z898⟩,(R u37 Z1969 37),Z2889,Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z7284,Z1154,Z1154⟩,(R u108 Z2269 108),Z3201⟩,⟨⟨(R u1 Z411 1),(R Z5386 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1398 27),(R (R Z7648 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u40 Z2437 40),Z3372⟩,⟨⟨(R u14 Z678 14),Z6839,(R u14 Z678 14),(R u14 Z678 14)⟩,Z1762,(R u37 Z2714 37),Z3690⟩,⟨⟨Z930,Z7039,Z930,Z930⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u121 Z2933 121),Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4588,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1197 u85 85),(R (R Z7344 u30 30) u94 94),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨⟨Z495,Z5716,Z495,Z495⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z7691 u30 30) u94 94),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R u57 Z2493 57),Z3489⟩,⟨⟨Z761,(R (R Z6897 u52 52) u116 116),Z761,Z761⟩,Z1848,Z2784,Z3743⟩,⟨⟨(R u91 Z982 91),Z7115,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2134,(R u121 Z2973 121),Z4116⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4659 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1237 72),(R (R Z7393 u52 52) u116 116),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u14 Z2345 14),Z3294⟩,⟨⟨(R u91 Z554 91),(R Z5869 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1591 91),Z7756,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2563 u52 52),Z3551⟩,⟨⟨(R u16 Z784 16),(R (R Z6955 u52 52) u116 116),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u101 Z1898 101),(R Z2827 u56 56),Z3810⟩,⟨⟨(R Z1037 u116 116),(R (R Z7167 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2161,(R u108 Z3097 108),(R Z4299 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z7179,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u72 Z185 72),Z4676,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u72 Z1243 72),Z7506,(R u72 Z1243 72),(R u72 Z1243 72)⟩,Z2366,Z3300⟩,⟨⟨Z565,Z6726,Z565,Z565⟩,⟨Z1606,(R (R Z7764 u52 52) u116 116),Z1606,Z1606⟩,Z2584,Z3572⟩,⟨⟨(R u16 Z796 16),(R (R Z6978 u52 52) u116 116),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u101 Z1904 101),Z2837,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R (R Z7246 u30 30) u94 94),Z1137,Z1137⟩,(R u108 Z2258 108),Z3172⟩,⟨⟨(R u72 Z380 72),Z4988,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7537,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2404,Z3319⟩,⟨⟨Z637,Z6769,Z637,Z637⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7839 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2632,Z3637⟩,⟨⟨Z911,(R (R Z7023 u52 52) u116 116),Z911,Z911⟩,(R u37 Z1974 37),(R Z2909 u104 104),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),Z7290,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2274 108),Z3211⟩,⟨⟨(R u65 Z450 65),(R Z5427 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),Z7673,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u16 Z2445 16),Z3382⟩,⟨⟨(R u14 Z689 14),(R (R Z6870 u52 52) u116 116),(R u14 Z689 14),(R u14 Z689 14)⟩,Z1788,(R u101 Z2738 101),Z3707⟩,⟨⟨Z935,Z7050,Z935,Z935⟩,(R u57 Z2083 57),Z2946,Z4060⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4608 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,Z7360,Z1206,Z1206⟩,(R u101 Z2316 101),Z3265⟩,⟨⟨(R Z508 u78 78),Z5760,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1559 27),(R (R Z7703 u30 30) u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2529 121),Z3510⟩,⟨⟨Z768,(R (R Z6913 u52 52) u116 116),Z768,Z768⟩,(R u37 Z1880 37),Z2796,Z3756⟩,⟨⟨Z1001,(R (R Z7126 u30 30) u94 94),Z1001,Z1001⟩,(R u108 Z2145 108),(R u121 Z2978 121),Z4224⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4364,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1096 21),Z7209,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u108 Z2201 108),(R u121 Z3132 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4692,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1247 72),Z7510,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R Z2378 u78 78),Z3305⟩,⟨⟨(R Z589 u44 44),Z6736,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1650,Z7789,Z1650,Z1650⟩,(R Z2588 u116 116),Z3578⟩,⟨⟨(R u65 Z859 65),(R (R Z6983 u30 30) u94 94),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1939 101),Z2850,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4476,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u85 85),Z7260,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2262 108),(R Z3183 u30 30)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5258,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1387 91),(R (R Z7557 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2418,Z3337⟩,⟨⟨(R Z666 u78 78),(R (R Z6802 u52 52) u116 116),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1733 u38 38),Z7846,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R (R Z2642 u116 116) u123 123),Z3644⟩,⟨⟨Z918,Z7029,Z918,Z918⟩,(R u101 Z1998 101),(R u57 Z2916 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z7314,Z1180,Z1180⟩,(R u37 Z2281 37),(R Z3232 u59 59)⟩,⟨⟨Z463,(R Z5477 u56 56),Z463,Z463⟩,⟨(R u91 Z1424 91),(R (R Z7678 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u40 (R u16 Z2455 16) 40),Z3388⟩,⟨⟨(R u16 Z729 16),Z6877,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1817,Z2771,Z3716⟩,⟨⟨(R u27 Z945 27),Z7083,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2102 121),(R u57 Z2950 57),Z4088⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4624,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7384 u52 52) u116 116),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2325,Z3271⟩,⟨⟨Z512,Z5778,Z512,Z512⟩,⟨(R u27 Z1570 27),(R (R Z7725 u30 30) u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2547,Z3519⟩,⟨⟨(R Z773 u80 80),Z6926,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1890 101),Z2802,Z3776⟩,⟨⟨(R Z1013 u52 52),Z7142,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2154 108),(R u121 Z2982 121),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1102 21),Z7229,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2250 108),(R u121 Z3142 121)⟩,⟨⟨(R u72 Z289 72),Z4708,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z7519 u30 30) u94 94),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2382,Z3309⟩,⟨⟨Z605,Z6748,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7793 u52 52) u116 116),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2592,Z3593⟩,⟨⟨Z887,Z6992,Z887,Z887⟩,(R u40 (R u37 Z1960 37) 40),Z2857,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4516,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1150 21),Z7278,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u108 Z2266 108),Z3195⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z5276,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z7563 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2432,Z3352⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(R (R Z6833 u30 30) u94 94),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1759,(R (R Z7851 u52 52) u116 116),Z1759,Z1759⟩,(R u37 Z2703 37),Z3668⟩,⟨⟨Z926,(R (R Z7033 u52 52) u116 116),Z926,Z926⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4580,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z7339 u52 52) u116 116),Z1193,Z1193⟩,(R u37 Z2290 37),Z3245⟩,⟨⟨Z475,Z5616,Z475,Z475⟩,⟨(R u91 Z1428 91),(R (R Z7684 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u108 Z2473 108),Z3437⟩,⟨⟨Z739,Z6884,Z739,Z739⟩,(R u40 Z1825 40),(R Z2778 u38 38),Z3722⟩,⟨⟨(R u91 Z977 91),Z7108,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2117,(R u57 Z2954 57),Z4104⟩⟩,⟨⟨⟨Z161,Z4644,Z161,Z161⟩,⟨Z1234,Z7390,Z1234,Z1234⟩,(R u14 Z2336 14),Z3280⟩,⟨⟨(R u91 Z544 91),(R Z5847 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1584 91),(R (R Z7737 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2559,Z3539⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z6947,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,(R u101 Z1894 101),Z2806,Z3789⟩,⟨⟨Z1026,Z7164,Z1026,Z1026⟩,(R u108 Z2158 108),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R (R Z7238 u30 30) u94 94),Z1111,Z1111⟩,(R u108 Z2254 108),(R u121 Z3150 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4724,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1354 u89 89) u94 94),Z7528,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,Z2394,Z3314⟩,⟨⟨(R Z612 u80 80),Z6758,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7835,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2613,Z3620⟩,⟨⟨Z901,(R (R Z7005 u52 52) u116 116),Z901,Z901⟩,(R u37 Z1970 37),Z2894,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4532,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,Z7285,Z1158,Z1158⟩,(R u108 Z2270 108),Z3205⟩,⟨⟨(R Z429 u25 25),(R Z5393 u56 56),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u27 Z1399 27),Z7649,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2438,Z3373⟩,⟨⟨(R u14 Z680 14),Z6842,(R u14 Z680 14),(R u14 Z680 14)⟩,Z1763,(R u37 (R u21 Z2716 21) 37),Z3691⟩,⟨⟨Z931,Z7041,Z931,Z931⟩,(R u57 Z2067 57),(R u121 Z2939 121),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4592,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u85 85),(R (R Z7347 u30 30) u94 94),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2307 101),(R Z3259 u123 123)⟩,⟨⟨Z499,(R Z5734 u56 56),Z499,Z499⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R (R Z7693 u30 30) u52 52) u94 94) u116 116),(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,(R u57 Z2497 57),Z3491⟩,⟨⟨Z763,Z6898,Z763,Z763⟩,(R u108 Z1853 108),Z2790,Z3746⟩,⟨⟨Z985,Z7116,Z985,Z985⟩,Z2135,(R u121 Z2974 121),Z4120⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4660 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1238,(R (R Z7394 u52 52) u116 116),Z1238,Z1238⟩,(R u14 Z2348 14),Z3295⟩,⟨⟨(R u91 Z555 91),(R Z5870 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1592 91),(R (R Z7759 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2565 u52 52),Z3563⟩,⟨⟨(R u16 Z787 16),Z6956,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u101 Z1899 101),(R Z2829 u56 56),Z3811⟩,⟨⟨(R Z1038 u116 116),(R (R Z7168 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2162,(R (R Z3100 u116 116) u123 123),(R Z4300 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22311 ok22311)
