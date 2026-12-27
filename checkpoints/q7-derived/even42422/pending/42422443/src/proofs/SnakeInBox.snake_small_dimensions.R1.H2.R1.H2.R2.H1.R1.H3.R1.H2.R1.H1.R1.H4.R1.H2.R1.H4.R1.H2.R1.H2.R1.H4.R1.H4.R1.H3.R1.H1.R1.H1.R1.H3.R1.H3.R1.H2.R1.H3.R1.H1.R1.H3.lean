import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s16146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 96763331870734) (lf 57349) (lf 57349)) (lf 59927477723149) (lf 15504007331) (lf 9664593931)) (node (node (lf 88520417976457) (lf 792723699068698660) (lf 88520417976457) (lf 88520417976457)) (lf 4094107701) (lf 2023669) (lf 711654510547943452)) (node (node (lf 6241394717) (lf 127550328799302) (lf 6241394717) (lf 6241394717)) (lf 139101174472877) (lf 1153061709118619838) (lf 1035953272043389028)) (node (lf 88253503491431971867082756) (lf 761941) (lf 3359023) (lf 9127460872))) (node (node (node (lf 872488965) (lf 87971265249306) (lf 872488965) (lf 872488965)) (lf 130304007577741) (lf 15638257891) (lf 92368641327144)) (node (node (lf 10182981046451145162756) (lf 990882084283973668) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1564823) (lf 16443547829) (lf 7084324430306089467934)) (node (lf 121508719763613) (lf 12819226783) (lf 141304224751841) (lf 135799081926668)) (node (lf 8412526040113757855876) (lf 8120967253) (lf 3309885) (lf 693631314737446924))) (node (node (node (lf 91269532549255) (lf 127553684439066) (lf 91269532549255) (lf 91269532549255)) (lf 1450033) (lf 1117020815994978472) (lf 109964048859200)) (node (node (lf 270361) (lf 990888681353740336) (lf 270361) (lf 270361)) (lf 16711622825) (lf 1153058410315284664) (lf 7084360466799689891884)) (node (lf 104464343359638) (lf 141300197728417) (lf 3293449) (lf 15570108467)) (node (lf 57727112224777) (lf 138553297895580) (lf 3342673) (lf 9395814412))) (node (node (node (lf 122891) (lf 8117414157129253093408) (lf 122891) (lf 122891)) (lf 7084346957107568115856) (lf 15906668716) (lf 136349106503792)) (node (node (lf 86871888846994) (lf 15838576710) (lf 86871888846994) (lf 86871888846994)) (lf 33539064438813) (lf 141304224768237) (lf 1135012667536048192)) (node (lf 123705863905425) (lf 15570903176) (lf 3162395) (lf 9126920200)) (node (lf 12550791341) (lf 6510321697) (lf 3309933) (lf 792718200033984526)))) (node (node (node (node (lf 286727) (lf 573454) (lf 286727) (lf 286727)) (lf 15906250925) (lf 130307497681061) (lf 810733704497758236)) (node (node (lf 87970662154376) (lf 846766894597242916) (lf 87970662154376) (lf 87970662154376)) (lf 103916265447589) (lf 2056439) (lf 7084324429206577840156)) (node (node (lf 4093878285) (lf 127550328913990) (lf 4093878285) (lf 4093878285)) (lf 4362592303) (lf 70927023841345) (lf 1117019164847833190)) (node (lf 88255274414894044026257412) (lf 1761367) (lf 3211569) (lf 129751499767816))) (node (node (node (lf 2483134469) (lf 738675006653104154) (lf 2483134469) (lf 2483134469)) (lf 130304812884109) (lf 66528037642343) (lf 109962706681900)) (node (node (lf 10182981059645553180676) (lf 11811733552) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 8120639541) (lf 974951) (lf 8412724190796216795166)) (node (lf 1302559) (lf 35738356162593) (lf 1157564759124213952) (lf 135804450734094)) (node (lf 11745435815) (lf 6376104027) (lf 3162439) (lf 720652911562194956))) (node (node (node (lf 1188972292462395396) (lf 84668704145434) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 35737416622121) (lf 1941613) (lf 1144019868133081152)) (node (node (lf 88520954929289) (lf 12617039932) (lf 88520954929289) (lf 88520954929289)) (lf 11585104751533025091634) (lf 8389615675) (lf 1026930677746794540)) (node (lf 35736342749209) (lf 9445602264933595545776) (lf 3244301) (lf 15838666860)) (node (lf 92919941079177) (lf 1843297) (lf 3244381) (lf 127552744914956))) (node (node (node (lf 1206988890263601156) (lf 10738188320) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 864788446912512144) (lf 2089191) (lf 1144052853481914492)) (node (node (lf 1286173) (lf 15570108496) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 141304224653533) (lf 116561655234644)) (node (lf 8265006124671490523280) (lf 1486246157188874250) (lf 3440927) (lf 84671522357256)) (node (lf 12483657890) (lf 8657838161) (lf 3424627) (lf 84667764260878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15570108430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12684992653) (lf 1099008067021611234) (lf 774706006990356510)) (node (node (lf 1204243) (lf 11006623780) (lf 1204243) (lf 1204243)) (lf 1098981675319574692) (lf 8389566549) (lf 7084360458003596869660)) (node (node (lf 88521223397517) (lf 1153042459476590672) (lf 88521223397517) (lf 88521223397517)) (lf 8523341871) (lf 70927023743041) (lf 1144037459111051360)) (node (lf 125906229469349) (lf 135254360342678) (lf 3424567) (lf 1062924286098653192))) (node (node (node (lf 11074117765) (lf 792718202181648410) (lf 11074117765) (lf 11074117765)) (lf 1360121175547961382) (lf 62129454227497) (lf 864786795630952494)) (node (node (lf 10671562903) (lf 127555160834096) (lf 10671562903) (lf 10671562903)) (lf 12953526453) (lf 2023655) (lf 1008916278968844328)) (node (lf 34636831121423) (lf 70922862567457) (lf 3195139) (lf 11006271524)) (node (lf 15503581351) (lf 12839366271999406669852) (lf 3342663) (lf 738667310071709708))) (node (node (node (lf 92919001391241) (lf 1062934181703303194) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672361) (lf 13429788193594314408036) (lf 126457260146790)) (node (node (lf 1269787) (lf 127555966140476) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 16980598971) (lf 1008916279774150708)) (node (lf 10625756967207516225564) (lf 9445602263833815416992) (lf 3162383) (lf 16576659526)) (node (lf 128104447385737) (lf 6510338129) (lf 3277151) (lf 990868890010042380))) (node (node (node (lf 774704907479523460) (lf 1044923081460072480) (lf 774704907479523460) (lf 774704907479523460)) (lf 417827) (lf 70926084186193) (lf 900814493674995736)) (node (node (lf 51129505521691) (lf 127558113624156) (lf 51129505521691) (lf 51129505521691)) (lf 95509714830349899919622172) (lf 139104127525053) (lf 117661166862422)) (node (lf 11208532131) (lf 184725470445649) (lf 3277089) (lf 738665111048454152)) (node (lf 26941055082509) (lf 17181712604) (lf 3449251) (lf 87966299193358)))) (node (node (node (node (lf 1335431) (lf 6308806670) (lf 1335431) (lf 1335431)) (lf 97318390243469) (lf 1892455) (lf 783718703803252776)) (node (node (lf 14161207443) (lf 90165322760228) (lf 14161207443) (lf 14161207443)) (lf 1515687) (lf 16712114389) (lf 109961632677916)) (node (lf 121506572230797) (lf 17114341567) (lf 70926621089857) (lf 1144052852273938544)) (node (lf 8412526040113757855906) (lf 8120885333) (lf 3359035) (lf 76971182768140))) (node (node (node (lf 2617368583) (lf 10335338522) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 13282196226605860028456) (lf 109963243552820)) (node (node (lf 14429642887) (lf 990888681219342384) (lf 14429642887) (lf 14429642887)) (lf 12953526441) (lf 113643749955258445950943288) (lf 1117002670025932840)) (node (lf 88521357615255) (lf 106115691421873) (lf 3178761) (lf 1466438)) (node (lf 26940786647049) (lf 139103322218709) (lf 3211601) (lf 792710506539778060))) (node (node (node (lf 7379454317793297612932) (lf 96767761055776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11216124835161333661736) (lf 13429788193594314358828) (lf 139651399680126)) (node (node (lf 85232590957989897477251082) (lf 655430) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 35738222026797) (lf 70926889492541) (lf 1008911877164236864)) (node (lf 88521223381137) (lf 1468220762288046086) (lf 3326223) (lf 630578719991365640)) (node (lf 8560081976655523119240) (lf 53332689952801) (lf 3539303) (lf 76972122832908))) (node (node (node (lf 94568470126724) (lf 990879885260718112) (lf 94568470126724) (lf 94568470126724)) (lf 1466531) (lf 70926084153393) (lf 1008916277895102488)) (node (node (lf 33537051025421) (lf 17180917854) (lf 33537051025421) (lf 33537051025421)) (lf 103916399665309) (lf 9445872510601273245884) (lf 1035951073020133472)) (node (lf 1351717) (lf 14430134419) (lf 3195173) (lf 792708306576998408)) (node (lf 59926672416781) (lf 6913040483) (lf 3416479) (lf 11811553294))))) (node (node (node (node (node (lf 155653) (lf 1062946276330831886) (lf 155653) (lf 155653)) (lf 11879686309) (lf 1876069) (lf 9664593987)) (node (node (lf 97316510998665) (lf 8117360116132747804708) (lf 97316510998665) (lf 97316510998665)) (lf 3825639461) (lf 2056437) (lf 8264898035527627112476)) (node (node (lf 33537319477261) (lf 140746078945350) (lf 33537319477261) (lf 33537319477261)) (lf 139101174472861) (lf 2105473) (lf 125357748256868)) (node (lf 88255274414894044227608610) (lf 7852499029) (lf 3440943) (lf 120955406614536))) (node (node (node (lf 73733) (lf 6936714446720102334490) (lf 73733) (lf 73733)) (lf 103915460010125) (lf 1108013067185963174) (lf 810742500590780460)) (node (node (lf 10182981059645553180690) (lf 1062939679261442084) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1368215) (lf 16443416757) (lf 8264916051025648255006)) (node (lf 121508719730829) (lf 17114325167) (lf 141304224751809) (lf 1466382)) (node (lf 3154452519) (lf 6510256153) (lf 3350935) (lf 9445426597056309575692))) (node (node (node (lf 1122313) (lf 129752707727386) (lf 1122313) (lf 1122313)) (lf 26941189365801) (lf 7315742819) (lf 1008911879311720512)) (node (node (lf 3825410057) (lf 8560280138883256778800) (lf 3825410057) (lf 3825410057)) (lf 16711622809) (lf 1121531563521933496) (lf 7084387488397454164012)) (node (lf 104464276209814) (lf 106115288670369) (lf 3326217) (lf 15570231400)) (node (lf 57727649128457) (lf 53332690001951) (lf 3195219) (lf 9395896332))) (node (node (node (lf 221195) (lf 10737991712) (lf 221195) (lf 221195)) (lf 864788446912544936) (lf 16913375404) (lf 138548129792112)) (node (node (lf 102265185861787) (lf 17180917830) (lf 102265185861787) (lf 102265185861787)) (lf 35738221977645) (lf 139105067180253) (lf 9298276011418640646208)) (node (lf 123708011454609) (lf 15570903176) (lf 3195163) (lf 74772159512584)) (node (lf 12550774947) (lf 70925010313297) (lf 3285391) (lf 846761396367736846)))) (node (node (node (node (lf 548871) (lf 655374) (lf 548871) (lf 548871)) (lf 12684992677) (lf 134706081112293) (lf 109961632940060)) (node (node (lf 96766755176584) (lf 11006427172) (lf 96766755176584) (lf 96766755176584)) (lf 846777897163571364) (lf 2056419) (lf 8264916049926136627228)) (node (node (lf 6241361933) (lf 140746079060038) (lf 6241361933) (lf 6241361933)) (lf 4228341791) (lf 70927023808625) (lf 136352864600176)) (node (lf 88255274414894044227608580) (lf 6376054867) (lf 3309873) (lf 140746616209416))) (node (node (node (lf 303109) (lf 8707601877799440515098) (lf 303109) (lf 303109)) (lf 1433647) (lf 62129454243881) (lf 1008900884195442732)) (node (node (lf 2080579607) (lf 11811815472) (lf 2080579607) (lf 2080579607)) (lf 4362543129) (lf 974935) (lf 7084324435803647606824)) (node (lf 18144022454287) (lf 35738222010401) (lf 1157564758855778496) (lf 10335182874)) (node (lf 15503532199) (lf 6241869851) (lf 3211591) (lf 8117288045344570212364))) (node (node (node (lf 1188972293469052932) (lf 1044919782925189146) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 62125695688745) (lf 68727060930667) (lf 116561655496788)) (node (node (lf 101715631349897) (lf 12617121852) (lf 101715631349897) (lf 101715631349897)) (lf 12819341499) (lf 8523833403) (lf 1008900882047959084)) (node (lf 53328528777241) (lf 9445602264933595545760) (lf 3260685) (lf 12013142086)) (node (lf 97318121808009) (lf 6510338141) (lf 3277149) (lf 129751768203276))) (node (node (node (lf 1206988891270258698) (lf 127554087092256) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 864788446778294416) (lf 2089135) (lf 6641530511643681980440)) (node (node (lf 2214830107) (lf 15838576720) (lf 2214830107) (lf 2214830107)) (lf 33538661785629) (lf 141304224653501) (lf 1117009269243183188)) (node (lf 1335331) (lf 22549364817) (lf 3490079) (lf 693629115714191368)) (node (lf 12483674274) (lf 6510223393) (lf 3539315) (lf 1044919782924828686)))) (node (node (node (node (lf 1106053) (lf 15838576654) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 1062977070778040484) (lf 864777999537930270)) (node (node (lf 221203) (lf 127554355527716) (lf 221203) (lf 221203)) (lf 516153) (lf 8389566517) (lf 7896017197248293535772)) (node (node (lf 103914654638235) (lf 140746079060048) (lf 103914654638235) (lf 103914654638235)) (lf 12953575611) (lf 70927023611969) (lf 9372063005305799114848)) (node (lf 125905424130181) (lf 16510541974) (lf 3473719) (lf 1152996279988240392))) (node (node (node (lf 1006706695) (lf 792718203121172506) (lf 1006706695) (lf 1006706695)) (lf 11879702695) (lf 66527500738601) (lf 95667176210478)) (node (node (lf 14429659287) (lf 129754184122416) (lf 14429659287) (lf 14429659287)) (lf 12416622761) (lf 2023639) (lf 1026930677478359080)) (node (lf 52229017165839) (lf 70922862469153) (lf 3227907) (lf 12013928496)) (node (lf 15503515783) (lf 12839492374438441861148) (lf 3162443) (lf 96766418878476))) (node (node (node (lf 110512261177481) (lf 90170691190816) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 13429734148749317144620) (lf 13422952560)) (node (node (lf 17044376608787) (lf 129754989428796) (lf 17044376608787) (lf 17044376608787)) (lf 16845856923) (lf 17114816699) (lf 954873085050912832)) (node (lf 10625756967207516209176) (lf 581699) (lf 3211535) (lf 135805256138822)) (node (lf 128105521225897) (lf 8657838175) (lf 3318163) (lf 76972122750988))) (node (node (node (lf 85771571798148) (lf 990879885126402080) (lf 85771571798148) (lf 85771571798148)) (lf 417811) (lf 70926084186161) (lf 900818891721572376)) (node (node (lf 1946378253) (lf 129757136912476) (lf 1946378253) (lf 1946378253)) (lf 95509714816837451367415836) (lf 9445872513900345000124) (lf 1117010368754810966)) (node (lf 1351843) (lf 184725470445649) (lf 3326241) (lf 8117306057544056471560)) (node (lf 59926672416805) (lf 15101296800) (lf 3187075) (lf 11006148622)))) (node (node (node (node (lf 1335443) (lf 127550328717326) (lf 1335443) (lf 1335443)) (lf 130304007577765) (lf 57731273482311) (lf 864783497096069160)) (node (node (lf 14161240211) (lf 990882084149575716) (lf 14161240211) (lf 14161240211)) (lf 1515671) (lf 16712114357) (lf 1008892085954936860)) (node (lf 121508719730843) (lf 12819325103) (lf 70926084087873) (lf 9395658764)) (node (lf 8412490009117514285188) (lf 8120967255) (lf 3522875) (lf 84671790792716))) (node (node (node (lf 4764852231) (lf 10335420442) (lf 4764852231) (lf 4764852231)) (lf 12819243183) (lf 128108608659657) (lf 1026919680751468596)) (node (node (lf 1253401) (lf 96763332050992) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 141303956185273) (lf 8412724196293774934056)) (node (lf 105014166282395) (lf 106115691323553) (lf 3211529) (lf 974918)) (node (lf 57727649128485) (lf 139103322218653) (lf 3244369) (lf 103363488743436))) (node (node (node (lf 7379454317793767399558) (lf 792721500045443104) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106114751783081) (lf 139104127590573) (lf 1026943870007279712)) (node (node (lf 85232590957988797898440714) (lf 14764703814) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35738222026781) (lf 70926889361469) (lf 9150593972437638709312)) (node (lf 106113677893777) (lf 1468229558381068294) (lf 3195157) (lf 693629111150690312)) (node (lf 8560118005452542083208) (lf 70925010329633) (lf 3309929) (lf 1044912086343876620))) (node (node (node (lf 1215988393071165446) (lf 9445723845626832846880) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1466515) (lf 62129454063665) (lf 1117002668952191000)) (node (node (lf 51129237069837) (lf 129757942218856) (lf 51129237069837) (lf 51129237069837)) (lf 139100906021045) (lf 14093889002893577470014) (lf 123158725001312)) (node (lf 29140078338083) (lf 117661972979858) (lf 3227941) (lf 8117360100739585015816)) (node (lf 33538124849165) (lf 7181492323) (lf 3383707) (lf 96761721257998))))) (node (node (node (node (node (lf 286725) (lf 12616957966) (lf 286725) (lf 286725)) (lf 12685025453) (lf 59930430971941) (lf 109961364504600)) (node (node (lf 97317584773261) (lf 792723700679311396) (lf 97317584773261) (lf 97317584773261)) (lf 4094074917) (lf 2007267) (lf 6641602571436743295004)) (node (node (lf 51129505521677) (lf 120952588042310) (lf 51129505521677) (lf 51129505521677)) (lf 139100905971885) (lf 70927023841401) (lf 1117018065336205412)) (node (lf 88255274378863047984037892) (lf 14765695186) (lf 3506479) (lf 9127575560))) (node (node (node (lf 2483101701) (lf 90170288537626) (lf 2483101701) (lf 2483101701)) (lf 130304812884133) (lf 1908841) (lf 837764098355052588)) (node (node (lf 10182981059645284696068) (lf 1153011673151029284) (lf 10182981059645284696068) (lf 10182981059645284696068)) (lf 2023575) (lf 991351) (lf 774706004842872862)) (node (lf 990895282853224602) (lf 17114325151) (lf 141304224555201) (lf 974862)) (node (lf 6912532515) (lf 8120868889) (lf 3375425) (lf 6936696424625011425292))) (node (node (node (lf 9740061028098481635332) (lf 140747824168986) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35737416622125) (lf 8255283307) (lf 105562780860480)) (node (node (lf 204809) (lf 8707854091473201627184) (lf 204809) (lf 204809)) (lf 9150449853405299277976) (lf 1153058410315186360) (lf 8265006130714777223212)) (node (lf 1318945) (lf 141300197630113) (lf 3178765) (lf 15838576691)) (node (lf 89464347826477860678582308) (lf 12913153249393756520478) (lf 3178845) (lf 120955675049996))) (node (node (node (lf 1155085) (lf 10738073632) (lf 1155085) (lf 1155085)) (lf 797232803100295312) (lf 138554371768492) (lf 139647641436272)) (node (node (lf 102265051635858) (lf 14764703824) (lf 102265051635858) (lf 102265051635858)) (lf 35738221977629) (lf 139105067180221) (lf 9372062987713613070400)) (node (lf 8264866511433774596240) (lf 15570903176) (lf 3244315) (lf 1062924286097997832)) (node (lf 11678351522) (lf 53332555735073) (lf 3482023) (lf 10334978062)))) (node (node (node (node (lf 286739) (lf 14764703758) (lf 286739) (lf 286739)) (lf 11611185293) (lf 130307766132901) (lf 85771571560476)) (node (node (lf 96767761850508) (lf 11006509092) (lf 96767761850508) (lf 96767761850508)) (lf 1098981675520925874) (lf 9224480056518695862450) (lf 8412490002516081475612)) (node (node (lf 6241624093) (lf 1153049056546455622) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 70927023808577) (lf 1144050658216755320)) (node (lf 99517145063587) (lf 6376054855) (lf 3391797) (lf 74773099577352))) (node (node (node (lf 9463472261) (lf 96767358402586) (lf 9463472261) (lf 9463472261)) (lf 26941189316623) (lf 66527500754985) (lf 94567664582700)) (node (node (lf 5838675991) (lf 120958090969136) (lf 5838675991) (lf 5838675991)) (lf 3825541145) (lf 2040055) (lf 8412490009113151242280)) (node (lf 52229017165851) (lf 35738221944865) (lf 1157563659344150720) (lf 10335739930)) (node (lf 15503515811) (lf 6376087579) (lf 3227975) (lf 90169349013516))) (node (node (node (lf 92918464454791) (lf 84668704227354) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 68726792478765) (lf 123158725263456)) (node (node (lf 101165808427158) (lf 120958896275516) (lf 101165808427158) (lf 101165808427158)) (lf 105016045559963) (lf 8255266875) (lf 7084387492795500675124)) (node (lf 10625612834976808796184) (lf 9445602264933595480224) (lf 3293453) (lf 16576544838)) (node (lf 128104984289445) (lf 53332690051153) (lf 3342685) (lf 140746884644876))) (node (node (node (lf 9887652997285959254020) (lf 129753110380576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 434227) (lf 17047535790) (lf 702645112269930520)) (node (node (lf 18143888236557) (lf 17180917840) (lf 18143888236557) (lf 18143888236557)) (lf 95507501207548606221221916) (lf 141304224522429) (lf 1144030867007455316)) (node (lf 6644080675) (lf 22549495889) (lf 3178785) (lf 8707556831907562078216)) (node (lf 1417261) (lf 70925010214945) (lf 3252619) (lf 1062934181702746126)))) (node (node (node (node (lf 1204357) (lf 17180917774) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 1099005867797004452) (lf 1008893187614048286)) (node (node (lf 679955) (lf 129753378816036) (lf 679955) (lf 679955)) (lf 93696104730989123072213014) (lf 16980582645) (lf 7084387479601361141788)) (node (node (lf 121506840682651) (lf 1044956066809102428) (lf 121506840682651) (lf 121506840682651)) (lf 12953575599) (lf 70926889590849) (lf 1135043453861691504)) (node (lf 125906229436549) (lf 135254360342678) (lf 3522871) (lf 9395355660))) (node (node (node (lf 4764803079) (lf 103364428267546) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 66528037642281) (lf 837768496401563700)) (node (node (lf 14429642899) (lf 140749300564016) (lf 14429642899) (lf 14429642899)) (lf 12416622745) (lf 8121131113) (lf 1035937876733116456)) (node (lf 52228882915343) (lf 96718788228421268288176160) (lf 3318163) (lf 135801497763888)) (node (lf 1384489) (lf 12839492372788973043740) (lf 3195211) (lf 792710504929165324))) (node (node (node (lf 6198790635083801870468) (lf 738678304516898848) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11216124826914795126824) (lf 13429788193594314407980) (lf 136352864796792)) (node (node (lf 85231410240267290920763402) (lf 140750105870396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9224227824150620029082) (lf 2072701) (lf 1008916280579457088)) (node (lf 123705863954585) (lf 680003) (lf 3244303) (lf 630578715562180616)) (node (lf 128104984289417) (lf 6510338081) (lf 3514795) (lf 1044912086343794700))) (node (node (node (lf 94567664820356) (lf 87967239110688) (lf 94567664820356) (lf 94567664820356)) (lf 1482931) (lf 62129722499121) (lf 900825488791437336)) (node (node (lf 4093878299) (lf 15570108510) (lf 4093878299) (lf 4093878299)) (lf 95509714830349899516968988) (lf 9445872513899808129212) (lf 1144031966519083094)) (node (lf 1368227) (lf 102157552558725185994768402) (lf 3457315) (lf 8707601867903835865096)) (node (lf 33538393350157) (lf 140752589652128) (lf 3219847) (lf 90164651393038)))) (node (node (node (node (lf 89070240841860) (lf 6308888590) (lf 89070240841860) (lf 89070240841860)) (lf 103915728511117) (lf 57731273252903) (lf 109962438246440)) (node (node (lf 5704687645) (lf 90166262366244) (lf 5704687645) (lf 5704687645)) (lf 2023609) (lf 16980549861) (lf 1116978477548830748)) (node (lf 103914654638221) (lf 12819325087) (lf 141304359002361) (lf 12013633548)) (node (lf 8412526037914533249156) (lf 6510272537) (lf 3195197) (lf 693631313126834188))) (node (node (node (lf 10134560903) (lf 120956614574106) (lf 10134560903) (lf 10134560903)) (lf 1433767) (lf 128108608659625) (lf 864793392700719162)) (node (node (lf 2214797321) (lf 1044931877553094704) (lf 2214797321) (lf 2214797321)) (lf 16711688377) (lf 1153058410315284712) (lf 1008898683024703528)) (node (lf 87971601793174) (lf 106115557171361) (lf 3227913) (lf 2023494)) (node (lf 31338833158153) (lf 1135030266232471708) (lf 3260753) (lf 846753700457709580))) (node (node (node (lf 7379454317793767399556) (lf 792721500716531744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 106114751783057) (lf 16913375460) (lf 123154966904928)) (node (node (lf 102814874558611) (lf 770118) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 68726792364093) (lf 9371954901322555981888)) (node (lf 123705863938193) (lf 1900745) (lf 3227925) (lf 738665108095483912)) (node (lf 8560118009301034123400) (lf 6510321745) (lf 3441003) (lf 1152998479011381260))) (node (node (node (lf 1215997189164187654) (lf 1153009474127773728) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1482805) (lf 70926083956785) (lf 1144024266716463128)) (node (node (lf 2214830093) (lf 120952453726278) (lf 2214830093) (lf 2214830093)) (lf 139100906021021) (lf 17249067259) (lf 1117015866312949856)) (node (lf 55528357437477) (lf 696403) (lf 3309861) (lf 103363220307976)) (node (lf 59927477723173) (lf 6913024035) (lf 3441023) (lf 96762392346638))))) (node (node (node (node (node (lf 155655) (lf 990895278289027086) (lf 155655) (lf 155655)) (lf 11879686285) (lf 130307766132963) (lf 774704907478728732)) (node (node (lf 97317584773257) (lf 103365099356196) (lf 97317584773257) (lf 97317584773257)) (lf 93091568025198314593337380) (lf 2007251) (lf 6862963500321660567580)) (node (node (lf 51131384602653) (lf 1044956066809086022) (lf 51131384602653) (lf 51131384602653)) (lf 9298023808193998979228) (lf 70927023841393) (lf 126457259884646)) (node (lf 88255274414891845003001860) (lf 16376365269) (lf 3178801) (lf 127552476479496))) (node (node (node (lf 106501) (lf 738675005982015514) (lf 106501) (lf 106501)) (lf 130303739076749) (lf 62129454243941) (lf 864785696119324716)) (node (node (lf 10182981059645553131524) (lf 103365904662576) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 9076653869361316282518) (lf 1040503) (lf 8265096195010743402526)) (node (lf 990895282853224588) (lf 1581121) (lf 1157564759124410560) (lf 2023438)) (node (lf 6912598055) (lf 8120967193) (lf 3547567) (lf 87970325725196))) (node (node (node (lf 1188963496369373188) (lf 84667764621338) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 62125695688749) (lf 1630370142566047842) (lf 1116998270368809024)) (node (node (lf 2214797321) (lf 1062946276331208752) (lf 2214797321) (lf 2214797321)) (lf 1531963) (lf 8389615723) (lf 954873083708735532)) (node (lf 53328528793629) (lf 7121298999747529801888) (lf 3195149) (lf 15839158380)) (node (lf 97318121824421) (lf 12913288357932669026334) (lf 3195229) (lf 9396011020))) (node (node (node (lf 1206980094170578948) (lf 120957017227296) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 864788446912544912) (lf 138554371768492) (lf 1144050654458658936)) (node (node (lf 102265185853586) (lf 770128) (lf 102265185853586) (lf 102265185853586)) (lf 68723839311925) (lf 141304224719085) (lf 1008922878186094676)) (node (lf 8265006124671624773776) (lf 876635) (lf 3277083) (lf 6493947543058389352456)) (node (lf 12483674284) (lf 70925010313249) (lf 3359091) (lf 84667093172238)))) (node (node (node (node (lf 548883) (lf 770062) (lf 548883) (lf 548883)) (lf 15906218149) (lf 134706081079461) (lf 1134992877669023772)) (node (node (lf 96767761850504) (lf 120957285662756) (lf 96767761850504) (lf 96767761850504)) (lf 1098979476296319140) (lf 8121131061) (lf 6862999529118679597084)) (node (node (lf 51131384569869) (lf 120952588042320) (lf 51131384569869) (lf 51131384569869)) (lf 4228243487) (lf 70927023743073) (lf 1117015860944175200)) (node (lf 125905424130211) (lf 5839052823) (lf 3359031) (lf 8560280116893024223240))) (node (node (node (lf 11074084997) (lf 792718201510559770) (lf 11074084997) (lf 11074084997)) (lf 34637904994319) (lf 66528037642341) (lf 1135001673762045996)) (node (node (lf 5838725143) (lf 11811930160) (lf 5838725143) (lf 5838725143)) (lf 94300641436780481642561560) (lf 2089207) (lf 954873083440300072)) (node (lf 18144022421519) (lf 70922862567473) (lf 3162371) (lf 16577151002)) (node (lf 11745419399) (lf 1810525) (lf 3260743) (lf 738667309400621068))) (node (node (node (lf 110510650499207) (lf 1044919782925385754) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605737) (lf 68727060930605) (lf 125357748519012)) (node (node (lf 101165338640520) (lf 12617236540) (lf 101165338640520) (lf 101165338640520)) (lf 12685107355) (lf 17114833147) (lf 954873084245606452)) (node (lf 10625756950164884652056) (lf 9445602264933327044768) (lf 3326221) (lf 135804450734150)) (node (lf 101716168319113) (lf 53332690051105) (lf 3162463) (lf 76971183226892))) (node (node (node (lf 95118293082253) (lf 87966299504672) (lf 95118293082253) (lf 95118293082253)) (lf 483379) (lf 62129722695761) (lf 900812294651707416)) (node (node (lf 33537319477275) (lf 14764720220) (lf 33537319477275) (lf 33537319477275)) (lf 95509714830349899919687708) (lf 139104664527069) (lf 1008923977697722454)) (node (lf 10699552943005363372067) (lf 184725470445649) (lf 3211553) (lf 90169080578056)) (node (lf 33538393350181) (lf 141302345474209) (lf 3408249) (lf 10737680398)))) (node (node (node (node (lf 1335429) (lf 5369282574) (lf 1335429) (lf 1335429)) (lf 103915728511141) (lf 1099008067021611172) (lf 86871083188254)) (node (node (lf 10403111059) (lf 140748495257636) (lf 10403111059) (lf 10403111059)) (lf 1564857) (lf 16712114405) (lf 864776897878818844)) (node (node (lf 103914386186381) (lf 1153042459476607068) (lf 103914386186381) (lf 103914386186381)) (lf 12953575583) (lf 70926621089889) (lf 1144050653250650224)) (node (lf 6641602578041397330052) (lf 6510272597) (lf 3309881) (lf 76970511679500))) (node (node (node (lf 1543626759) (lf 846761397039104026) (lf 1543626759) (lf 1543626759)) (lf 1450159) (lf 13282160193960349040680) (lf 864790094165835828)) (node (node (lf 14429708439) (lf 96762392526896) (lf 14429708439) (lf 14429708439)) (lf 16711622837) (lf 8658034793) (lf 109962437984296)) (node (lf 86441664369572614550798358) (lf 96718788228420168508112928) (lf 3383707) (lf 573491)) (node (lf 22542605918217) (lf 12839492374438441811996) (lf 3178833) (lf 792710505600253964))) (node (node (node (lf 7379454313395251101828) (lf 738678305187987488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11216124835161333678124) (lf 13429788191944845590572) (lf 138551888052348)) (node (node (lf 85232590831888008332066826) (lf 1044938474622861372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738222026805) (lf 70926889492573) (lf 109964048597056)) (node (lf 123705863954577) (lf 1468229559387742274) (lf 3260687) (lf 76974940848136)) (node (lf 6789194545579406164104) (lf 70925010329681) (lf 3424615) (lf 990868890010124300))) (node (node (node (lf 94568470151309) (lf 1153009474127659040) (lf 94568470151309) (lf 94568470151309)) (lf 1532083) (lf 70926084153425) (lf 963880281621315608)) (node (node (lf 6241361947) (lf 15838576734) (lf 6241361947) (lf 6241361947)) (lf 139101174472891) (lf 9335178535360133824700) (lf 1026943873765376096)) (node (lf 1859747) (lf 14430150867) (lf 3522851) (lf 96766150443016)) (node (lf 59927477755949) (lf 17181712544) (lf 3375485) (lf 90165322481678)))) (node (node (node (node (lf 1089541) (lf 1062970465587003406) (lf 1089541) (lf 1089541)) (lf 130304812916909) (lf 13208400238713586335782) (lf 1008898685172187176)) (node (node (lf 10182836931263069306884) (lf 1153011673150914596) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1564839) (lf 16980549813) (lf 1134992876326748188)) (node (lf 121506840682637) (lf 17114325179) (lf 141304359002305) (lf 9396215820)) (node (lf 8412526040113556504708) (lf 8120885273) (lf 3277117) (lf 693631313797922828))) (node (node (node (lf 11208302727) (lf 10335535130) (lf 11208302727) (lf 11208302727)) (lf 1564847) (lf 136904835899561) (lf 109963646206010)) (node (node (lf 3825475609) (lf 96763332132912) (lf 3825475609) (lf 3825475609)) (lf 12416524441) (lf 9445854497302812360888) (lf 6862999537914772619308)) (node (lf 104464343359642) (lf 106115557105825) (lf 3260681) (lf 1466462)) (node (lf 57728185999397) (lf 138553499295900) (lf 3293521) (lf 8117414146134136815628))) (node (node (node (lf 106507) (lf 103364830920736) (lf 106507) (lf 106507)) (lf 106114751733905) (lf 138554371768492) (lf 1117015862554853472)) (node (node (lf 837756402579759250) (lf 15570108486) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 114852675792889672658288700) (lf 1116998268758130752)) (node (lf 106113677861009) (lf 1646728) (lf 3326229) (lf 846751500762988552)) (node (lf 8560118009301034107016) (lf 8657838173) (lf 3195245) (lf 9445723834631716569100))) (node (node (node (lf 1215997190170861578) (lf 96768029491236) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 33538930286629) (lf 111830139851395718072385586) (lf 8265096191712208519192)) (node (node (lf 4093911069) (lf 6308888646) (lf 4093911069) (lf 4093911069)) (lf 139101174472885) (lf 17249067199) (lf 1144037464077221984)) (node (lf 55528894308389) (lf 6241820755) (lf 3375401) (lf 9127378952)) (node (lf 59926403915789) (lf 15504023779) (lf 3539327) (lf 990888681219162126))))))
set_option maxRecDepth 524288 in
private def p16146 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16a429c49b98062086403849b7812603dc06b49b5925201ea4d9c5670aae01ea4d2c085134926c61038998935f06e4012804580660314022496d8a5e14e4024493f87960ec2496c09307560184299822b125e154c2b180110bd217fe0b5896c8a6707940f3816b058e14cc2b280da8bfb00940dc80488bf70e3429c85a906b117e601885f880ab00fc02a45f9841a01c22fac08703aa09a22f9c34504d117c62cd85fe88ab11542f6c367076517ae2ba85fc8bd30eac04980da8bcf008403344b9875a12e22f2c03300f502b605680548bc707e44a845dd83f216ca2e9c033008d173e019892e8b87154c2dac98f0b67009c03445ad80760a561c6835882df05bc14a45a7826a129c2d1c00700f513ee01d8358838b00840e244b9804e179a253c0630bf10fe625483f8883f12a420f44a5894a12e21adc4a709f5035603180d481b7018c06d40d980c603621abc35306ad0a1e1a9835a81af018c06b407f80c201fa136c26d050d01ee030807a86b30d4c1ac406780be019a035c05f00d501b602f806c8a63169c298459b8b4e166a2c8c5f10b2115d62f885748abf168c2af45598b4615621bac5f506e90da62fa8368802317d400845798bea15e20b7c5e502dd16062fd8580855f174c15745a18ba61682299c5ed0a65165e2f685ac8aef17cc2bb452f8be614ba2c9c5f30b9d11fe2f5847e8b2317a423f44478bba111a1bac5c306e90da62da83688aef16cc1b442af8b2e0aba14ac593052915d62c8829482df15d40b745318aee05ba008c531002114ce29980108a5f14bc00844ad80c224b21ffc4b107fd0b0e25682c2898312b449f44bf895a12fa25ec4ad097912ce25684c0851b09d414644238962108a1cac4b307290e4e2598392887f083c1c84417887e105a2e8c5e30ba1179e02f80f30126179c03641e38036078c07249ad846e080c1c849ab896e10e24c1c2030335151e03485470bea260a056c343007d01f601d806106a614ec2a985ab008e012403d807d06b202b418781a30389059626881e88177018429d8553008e01ec05d812902c900fe01e803e93530cec11d8268934f021408f89a5840e01da4cfc05f133d268604089a0807f00fc1534953810a254a0e2c94b008e0ab40e249a3852a16442f885830461266e011899a9343047c0168072933f00844cf45438b46150a4cfc0670a9f153c2d185c106d9267608a80e093370314023405d87ae0dba02dc05b002601724ccc23703c9265e26e83b2932b00d44a541a1806a26020ccc1a1002e06624c9c3d512dd165614a85a70b29158e2fa8562932314ec4c7c5f50a8d263601a898b804626024c4c8cd09ae23524c3c33311a9247613b891c930b137422a49838a76011a1a3c317068e050216ac27705a90d1e14d834684af0cb412b4981818e011a4bfc20d12fb05cc0f445d78be2175a3ebc109021a1f5a4bdc403087125e600c819a8bab00640cb456b8baa15aa4bbc3810761177e2ef85f50b7125d64aa80688ab717d42ad42a185420d1a4b9c3d50d8915762f6855c80970314011804a8ac315842f9856c92e303fc4b745738b4615ca4b7c32d02a125b616381e892d70ddc3314961806225824b4c20d0721259e0b981968b3b17d42ce4965802a03924aec03102e625722cfc5e30b3d258e2d1854e92c3083403c45718bc615c22e3c5f50b8d257e1f5837292bb08340cb495b87c60dca4acc3ed06e5255e08383b28b97172c2f185bd06e525562a785a30b820dca4a9c11f00e525460108068929f0dcc12c894d8b1616fa4a5c0210091038e16780e28acf178c2b3494987d61e9a4a3c3dd07d6219a491c1730335244e491845490f30f741f588788b17174c2c549118b820daa487c3d3121e0f441ee8916921f0f4c48883cb12250f4e1e983e907be243a4a2c01500f1178602f802701fa019a264c3e506e512be2e985e0863f12bc18f84c88a0312bc280494384ea0ad41464941808e15462a885f30a7124c6034871786d61c562a785a30b8114f62f6853c8e2317d42ef46df895a24c22fcc3ad026a035a2f7c15b0699179e06b85db924e15122ccc5ad0bda15522c7c5fb0b31101e203848c898712b416084c28aff12b426141c5838a0a542c7857e89eb03dc410429184ea0a4209fc4f50bdd04f609e82a1027d163624f84f28a6f12b424d82b7097d13e629b85e708fd0ffe1ff842289eb17e42c644c989a61402261c495097d0a3e13a828e890b1324164c26f05910e460b981e4851709d4145437789f2120c27a40b3896602cc1bb8390882f12b424b84c2882712b44a043518826121420b434d86a20a5c1a645358dba1c4428c87128a131b7c38a85090e2d131629a85da890f089c0188074870f0ae40ee829f06910e161c28487070d077e10c807483b3076414c81de89870b0426142c3858613124a0c2c3098524fe24b84bc927b0ac41a5493b8a9624e62f185ca926f00940e080488afb085423042cd8ba615f209dc2cd0276037a490c029124201a602f8068926b06e4499c035009124c624a84c0925f018403e434f85760d3a2d4c5f30b51163e2fd858e925b00ec03e492b8a8a24a62f985508193032415349278be61582492c5630bea154a491c5e10ba61532490c1850af715242f6857a923f1014229491d863e134c16a491b831e064c00e4919834e08c21fcc3f9083d) (q (ReplayFast.packedGroup 6 0x12642094aef820a01aa576c02f0512073c0cb4aeb805a020455f4ae991a607d43e54ae784220b92572c12315a12b8e08c807893e300a44f84ae184562aea56fc1350d0d038e08d80e295bb04240364adb83de2a7a56cc22b12d12b5e29e899a95ab06e4567c025159d2b4e108807695a300c41118078848b09140a84acd806a2b32176c0c1029d0526049855b0ac6167404f80d502920bb2373c2c712fd181e1038606825f0f741c086e6806f00dc097807a936b26d402349798066262a009c01312f124ce0128932930700bc4c14acf80662b361b68a3700912b2e1b68a3713292b261b68ac78b7614f44c54ac5823a08740384ac38ada24a403f4139812e04e4070428b85660a2a560c211157f04740384abd820e25ba55dc20b07212ae60e48171032d2ade49d806a956b089454c4ab3881e10242464ab192aa29ca557c3cd06e10c061808376955b04cc3434aab890e05744fb4aa988f60dca553c2cf03cd031e1f580c70d8125f6107897c954b1034551c22708c1270600b81e503d208d44e04aa1845201da54fc32d04b128962d6803b144a16c206bc3ab01e2035a54ec107079e0ea44cb4a9b87d20daa54cc173059e07a2143c035050d2a5e0fc806892c70ecc4b185cc8bb7176c0334a9589d6117a52ec01b012e0c7618e8140928300843604717804e153c0334685850a07bc34240f981f2169a384c5bd06d51b3638b80668d8700cc4cd466b850a19aa0bfc2bb069505f60be817f05e91b060198a53008d151e01985468d132974143463787d60daa2f2c2d90c6d0bae09a85e485d31fcc409840510210b96091807885c30ba417582e10d990b7e17282db0d0a0b5c34442db85ca0b6c16f86c08d7f1c2435c84290d691a1e01989b5009119de04980270cee036a172c6870d7e0b9436146f3919207dc45445478042151a2e8c5d103d11bbe0198941125d0ef609084ed077919ee20287c88b4f249c49485a68cf3159c2de40b5816a00720cec173005e067233bc5670a9601b218ec321063a07aa1cfc677073e19e41cd867a873f0e7c1ce86fc8cef1bbc33b83a70de52a4e1a0852c9523239c09a880a951f0f441b84775838606ec3ba44a5891e12922c7c58f0bed1c2621a842b0e111c1607c806a894f24942534703807e0162219ca8f0e0a1c0c219870a8e0b10c421a8704951f1adc35c842f0d652a3623d836c95130e045444a8b88ea0dba544c10b14e624ec1d84a878e2e1782542c3a906d12a0e01d828695030f441b54a7f87ba0daa50ec02d143929f6091821d00ed0afe15f81da9227244c03649b7875626da49fc21503d1173e1c0893e838b008401985cf00f6252c023830f0156090c0d181c494f70b3c53cc0e5003607a253bc36b14eb16e44c78a73804e042c0334a71806a0d62537c2cf01c929b6151842294d70c441ad42d586260b52534c47506d9299e1b68a43125d2996267850094c700a40ff806894c30db452fca430959297651e836c94b7086403c4a3b820a28ec51f4a5989aa118a0efc03103bd295e11584ac94ab04140334a53946e0daa528c11f13e526d64da8538949f009c079809300ce15142a485a90aba29361ac8a17073a0282525c98f149616e41b54a4b806a15142a485a90a7a0d641ce804694930d141354a4782562916520836a948715642e04a418b6e24a42f24a3f87ca0daa51cc46f004a24cc1b68a378a8617024cfca39133d28d62a68545059a16a4143842b084e06124f4c021146a27a451b4a3d8b2e16ea51dc71500cd28de01a853b0b5628da51cc03500ce15142a485a90a7a28de143842b132928d60108a3386da1c540344a3187560da2517c083137128b607489609457134416a4a11804a2842514c3f30d45289e01d807a944b15644ff4a13805a284a039c11900e5288e10a81e4894b0aa42524a218126283a50fc1290bc928760418a1b844201d2503c133079e281a50cc5590b9928060118033130214e44948a00942f0e5c1ac4a15840e01e2509c083040e01d22b2c5970ac92486201892093bb05cc4ee4a11834200d42fd49fb8a76263c2f3459b804227ec0d0447f8b3611fa507c12d075a035a506c32704c5282e1d5812b01ae15862b0814e93670eac09589b301ad282609983d5140f27fc502c14f140715c42ab4a01825601ea4ffc13300f527f603d892b00cd260e0b989829267070449949fb8a76263c2f049f9805a020403949f7844e00c403c49f5842a01e24f9c085044201da4f8c1f100d112ce24d84b293df00644f249ed826a01fa4f5c3ef077d27a64c7806893cf024c07984a693cb065c0cd840f05191726274846288cf165c2e44441841211820ccc40d043607342338441033213bc27484b3856e12ca4f1c9bf125d278615b828c93bf24a44df84ac8b331664256404b83e206e402549dd841e066a4edc1f1037227664a889911295275e11589d584120792025c9510a9214f402549d3843611824e8c13500f5273e1078460939b00b44e5c0811393085403a49c7841207541324591898e164422349c589ce12324e1c4e908b902b610d80ac880f102c20349c185aa134423149a985660a3211cc3ab01b502b60178087039609944d4826b047202b4064c0cb019124fe1d4893e82f705ec297496392c6019a4dfc22b087d174618d82d48b5f0f142e885ae937b16ac4c780669377) (ReplayFast.packedGroup 6 0x1b02391c0211496179a19cc5a9067115de01a83d10e45002e03089290aee002c4ff456194420f6407580bd0ac11c5638a8a7e927f07c4519471995b22982347c5b90d1e16da371c02d13e919ee0108a4a818f00940634669837224fa137c20504dd142633d87ac8a0f006400b80568a0b19a428385090e321412283c50b0a22141c37147198a32143438c45058a16141437047198a2a1c624c0c1ff03f221fa176c3d505d924ee0808a06924b04d44db8925144d1d1e539810b12751cfe01a899b13f51ce607986cc8e472afc1b546c38a7a1b0a38ec3d106d616f651e85ac876313a44f5424d82660f341d483b10b8a173449c89290ae616f403f8151049a2aba389c11113f11b961f58a5313011b7611482e48db708ac3774695802a27d2347c5631252035a310c12315a517b61f28475099216e42e3871108a916be1148af48a37045c5684401835a100421145178256289a22bc5ed08ad0b7e1c685af09f50b6e16d81f503e2221a16dc8a703f621fa16cc2df05b6145c34782d90d21145e17182dd0d29143e28b850f0db61444389450f8a1e146c37245178a32145c28586dc819f0a8c14c80ce8c3711c446a461981f6019a1d1c08514f90d660188a5a814f188430d824d0c31027e05383a3013d09de237802903fe28ca0f4c74703d209dc38e41e983d216cc2a2898f0b721c8c1b587390b5224a401d8359144e0f0c39f4b3f8a3204fa59ec11113e52cee08e8aa09673045458346ef804603143774b378b6a16e2593ca67000228ca580c9290b6e257a0f4c1ed03d12b360758b00927f11d45664927804609e623d81c3159909de13c8277127d1cce49387328e0f00ac38342ad855a16dc51f444b8b8e01841f280f1075613241b4844b0765249e13c8277164d0ab6494892701ad09d610d827483470c3c0d182ad0156268a13ac1cb04e91b3601386cc8c9b0fcc3264ac7806a2b1c51f4ad795ae16ea0f4c27904ee07a259ac22900f12cce049899e966315b40a74a5d950a2972564c03515912c3601081a088bf13a422f41a187d606822cdc59b10c90ede08684dd076d2a1e24f82908b37166c3c045eb865617aa49dc93b0b9d245e2de8aae846b08d403445679442159c2de83708e1700ac07f8285013d1c1e14281888b470fac543457b82120a142bd806c84eb00bc13a43bf89e20efa250c3e5122d10b635f870b0e0e10b435b43078942065a06bc12b0b46035a147c121067e087c2788307161a0a3c5824a7b824229ea597c0fb0b4d05960b2830c8c0b075410f8b04874b19541d28604965b25f40b982c708c6065c26a827d05dd0b2e1a28262846b263c2dc8636829708d41654147828e052c4da4b2b8456056c1314b2984560992119c40304650e5e0998a2686730e5c27d427584ea09e40cb4261846a0ce41304a6f823629ba58fc275163d2c9e11b81ea964b072c0178b0a93070d142fa4943846e081413144a18942250a17dc2fb03d108ce0e58982838f071c1198260964704244654b21821223524dac03313690716494853d03892bb626c8662941f08dc132499192a226442e94217867e085a02acaed00a902c60b480b102cd244e2d485ac819315542cb85ac80ab032402a4217842e09aa25dc4bb019d0efe08d83be875b0f541d645f7879e17da2edc10b09ae244a076c0ed0bb603b45074b1f85620a9a58ec54f0b65088e018822296372b044654b198dce17a255fca3d0529088e1118abe962f0f4432e45df8bbe116243bc32f10ed054e06081528343294c0d0425795b2095a491c031041a248a22ac1f709ba041c22a4097812e00720e4c1cf03920a9a1d6c38d0759095e0fb825690f30f6443c498583ee2612589c3ab16252c5608c8960962703c41d843db8162025c070433386660f6c0a843c582320f020a9c0ff02a50eb609683ad0789259610882cf022e259403c4b1182060542439c103021e21ca587c33f060d2186085810910c1074e1a181d304d52c3610f8aa690fb0f341f1887c96170d7402b4b09843e2bca06cc3ad025a0362583c27b04ee039248bc3d907da245a1b8c3d906e129762dc8aae9417120c2458414936713ac53240cd816203324cfc0f113651c160788a0a85c3297409e42db85c20b6a33bc0f30ced0aa6010899e827f0aa409f437584021c121aac35506e914c613885308337083c0cd42cb84260b2a55cc02f15712b160428ac49533082c54c43bd87de0ef22f4c0f70bd119a633386490a2a19a2582c087067e09aa581c40d08c12a9e278846484df08dc553423984e609bc11c413b822604ea165c2cb03cd01d611480748143001c2b7855b0141066e01781d102e610340cd4b0187d60bb257fc3eb15512bf6252867914412bee0168207010601c2136c26d078d2be649582ea817700cc05d4af7879a0daa567c03313fd17de1d483b289f313e42fb84de944303ac51044538b8e1c441d8836708a529de56c84ac933716c42a1899a948314f42dd8a7e93f700d414a470992721c222f8c3dd14ed17460e08ace8997290451f44a587b20daa1adc46f06d90c362e881e484db0c3426582c90be20d6a09fc26d027e1292247c085090d09b6247826c8dbf148c15e86de8af715ec0c442b3804200cc4fd8048851f0acc2508191051d167e2cf854a95eb13ac2314af389e2118a578c22b03cd0aee15d80cc8933))) (q (ReplayFast.packedGroup 6 0x125409743e3802e272203ec02100f90ee61078b2c874b07ec2bd4275804e176a056c27501590e8609a8820860b0bfc49e42fb860a0bea1bdc4d10b190b6e16d87bb0f6607bc3d6436593ae12b21a7c3e311ca0fb44334323947e16ec29e897885870f940e342bd837225b215ac9bf14c10a964f385650b590a5e2de8a8e84f70eac07b897683630b3c1098a78832b00ec099807b140625ba0c9ca590b7104fe13d809b156502de14c828d1571007e2068365003d027623b88b4803f064c00f809d027e148405b842c82ab0ad407f834e827f007c0c9840d016e12f421640b7887e10340d883fe803f02dc018801f081a135409f840d11d10276206809d11d2027405b8031003e103426a813f91e21f2447a810b09bd04be29182bc813b02dc0ca840d08b60e1404e84bd0dbe13ac09788cb027e0e04472413f8d8e1b3c17186d2825f116c0178195027e02dc04e86df081a12f416184eb02aa0e1409741558f06233406286710ce60b8c33a409d816e0e140ca819300620a5c0aa83810f8a23bc1e886d1013a1b320aac1550d5d0a5e1c288e507420e040aac6e9086a1baa067c61d054a194a05bc193052e0c8c1bd842d081210340aa8193052e0c8c1bd842d016e00bc204840d0846033c1cf437b881a00bc47a87870e7e237a152c4350ca905565368392816f13c400b845b02ca0ee41dd829709d2005420680e1016e055c0aa84c1074a192a05bc45b07760e44072831b01c20ee41528141016e0dea152c3bb09c6116c58380e501c22acc1c8831b054a05021b2c02f06c90c8e274840d097904fe09f8297805e10341b0413f832a064c204840d08b61274017803102f20a5c28184eb09d2147c28e846908d610b40bc84f704c6022c31c863f0caa18a416e813e852f133c532831f13120a7c14b8323084615fc131808b085a18e431f86550c8218a432982dd167d0e8635c86af07421ac2259c8830bc10e6e1938253014d0ad6430834f021a1eaa02dc1cf005e016c28382b5032d0d3e1a780fd02021efa1a7c8610f49025e01e809681671c3437f834f0dfe0e84376839b01661bd21a7c3a70cf909a62a7806a8037006c072420382be0d3a0e3c68f06dd01564798a53111d012e02580f30ed21b6c37782410e6603f40798821010e1acc013810910a209a42598843106a1cbc4228471067e0fa41b785b9131e01a453181ed104a00bc0e581c702e6080c02a44b389da20d2134c0e901e603f441086b313d603cc422810901e603f441086ef0a0a009c25982688a0b0cfc41a44b381d2042407980fd10421acc3778851004e0fa4259897508e2210a259c4b303da2c3c41a42698a0a021c4a081d508d609a24a0c3e9063e25041b985b9131e01a40f68772928311dc4204505810e1412428cb0910691f8e4aa89f08ddf1f8c37780f3004e210c54b898f0b7220ae540883e904711d40fc8a328ddf03cc08488350dde1aca3f1c0f310591bbe1098af28097012c36dc0f310751ace07986b2809703cc02586b3821620f2025c0c501e6009c02589910fc9012e0798109009607b406286db03fe1bbc46985c911aa1acc3f146ef8dde2bcc3f646ef818a25041e88af310a11b6e4128391135a1b6c3f0404b83da012c0fc86ef11a6208c21f86db0fc51bbe3778af310551bbe1c8822b0dde1f9258fc29b052e05024d4c4eb0426118a491c20d02e626a4491445186ce114257ac29f052e077218bc317028129662e38a590765068601281a0860f00d4024842b050d004e0e580130a0e0c1c02d4ae981062b4e0ea8ad1840e283a55fc2090b912a860f988a694fb05942314a5b944e290c1ad4a4f879a2ac24d4c9a9033d28ae4be843f13ee103418d82fd08c9278623d8b1c897f16dc4948a76893707fc4a842bd857a12fa05cc49b13c102d605c80b485870b0c20984950a510bf617e8a2a92c7048c550470581261c12370c42f0ca9163e06489fe89bf0ea41e6896287cf056c37042c98592163c26f43e387c60f9c43249898632140227ac10109e901c601680708027072c00947df805a0b92009c02f0026015a380c0f701e61f7a06fc0df0037006c0f546b58212229a0d7c315035e2c7a359c3e91281186e469861b1195136e26d898911a5136e26d84d911e5109e21386b308561c02359c6b3084f109c21886b489ef134421f84f685ab134416a4a3d95d207dc0fc87ba94130db451e84fa936b03ac09585a716610b7e09983cf07520b7a176c029126102860998a0901420bb239cca4f0e71267e08c89f4918704cc4da4883925627fa25ec4bd0982125422e478f84422b8c225c0171361003e095899f00f6003c2a989290b6e112a3bdc31f08d91dce11b81e683170a14002418387760c0c1bb4005831600140c145618ef6220c2b087728ef71dec46181b90f1d1dee0dd81c10ef5294e20288f090db21b443544578b8e1c4422b486d90da101442949bd853e0a5c0eb45cf84220792242c021137a2a0a233c5550b2e27ea19bc4670b9d0cd609982ec81cf07ac00d80e686170c2c2424293866e0a4c19a4a07807612962528a4313fd25b61a9803512d927e64ff8a4306e124d601289348ac3070c4494261825a1582101c20504c1071e10181c690f3051443c487d87ca21f2496c0f7125914ce0318532829303fc0a4499b817a24ea4bbc3dd12ed1b0601183dd018a) (q (ReplayFast.packedGroup 6 0x8e41d584490b7e13142e3847b037627342a783e5055a2c4c33a83b306fe0e0c11484d508ca1c94201843708361642297c353007614ba377c9270a3e1da21fdc3fb0ddb147c4164569823a2cd2297c21512590fee28f83fb0fc9147e1ee870904f5111e3b0821d10250fee03281af07f6111c28f8081005a210c23a836d158216e441a83398e22043426e898506ce0ce228fc843099b1da410e8824888f01940d789cd08fd0fee2b4852f06a6158c30485e9099a147c49485a9095a2a0c11683fb083e175c22343b5876a2bda375c081090d1ba60b98a7c8db70d8430e44a78076129a369c3610d6d1b4628b847b16011b3e4ff83d9125216dc55444df8e3a1e4202ec47d00b911fe23f87610ff2137c3f9447f842a1b043c283cd07522bdc49285b908fe043452c46c7910e24cc3af46758fe611ec2df858b03762b6c40244f78fe61fe427b87608ce71c64237847b118919c611b8773123a11b2334c8b308f61c622b0c361011e121c0ec85610c3918fe38e87848c6f18dc447863988ea1c6231bc21d0f05187e04085f88a4325344af44bf8c56234a0e8c7891086098447b41af893a153c25f83ad035e1f2453f89ad0f2a16dc494839703a20f940468929095a0fcc30f865d04961ee224ec3ad035e18fc2a784bf147e153c1d681af0b7614f424e44bf875a1f140d7c6370a4226b425f403d803200f40d78196897f18dc2a784bf147e1fe42dc85630bda2c644028a990fc918de2a784bf101a26b401d84a50e3211d4460462b87d6054a25fc54f0c5618dc25f8a3e8c6f18dc01d84a5122918de55288f28c5720445528812846708cc228455f95921da224ec98d0ea911fe33a876888af1cfc460445189ba114435743ad8a9e003c33841b184262a9a08dc11b0361003e007854f0662127451286370b7216dc2ad89290a2e289c41f81290232038404880c10e161ae2198c54f0fe60fac1b585b70b82164c2b98331101e0eb43f2811915f61fe40a98116866306843b04323905a0984457426d901e09843f240d981b218da10ec0250cd1060e10887de81b3290c28b40a38c7222d419888a6801f153c23f80a3043a00ec06c8183001e09b422b826f0645115e51287a084db00ec13643238f76157c3e3426d8f6611d44fc87c684d707f426e810708ad039e51384ad025208ac073421d88fe028c3ca418388fe028c3e240d988fe1f2c051c0a30ce60c8c2a780d903062104408821d116201c4468855f11e908762f681b392ca23420c1c1b310210366051854f0ce60c8c06c821d04d609b44b2862b0abe07f426e83e5115e07540c1462b95d2229a136c54f01b200ec0078ae91059060e041818284d72ba443f421d8076153c23a85ed13f21ae42a7803b08ea27e4007883e81e317b401d800f01e1036606c821c80e3020c038418395f6081c317862b030609aa10ecae90ff103662f680d9022f259440240d9822e03643f2411787ca2a2c2dc85c704f620fa078c82512ca221a06cc3e5151616e41d485c10ae616dc2c985630bda03c409680d9066609b2051c6730146204a038c21d022e01c2051c54f112a00ec599884312ca028a339c3230a9e203433988f08d732594467467391e619cc57488ac8ce700ec23a89f911dd0c8e2a786730d720c8c3c4854f0076003c3b489650efa1e142afc39714322a72051c8d3020e0a141f28381018224442af80a28d73153c33986b1958e1d82357c4dd12ad0d5e25484ab06ad19f63bb87690bda19d64b2877c88ff11fc33a8a1d0f2a18fe31f854e8ceb19d42a78ac70f0a28943b0467588fe19cc50e87c48ce7153c4478783142223ba23fc54f0c9a11fc338c7950c7f28943e3447f8a9e18fc23f87f9144a22ba23fca3f0b8215cc1f2847f02a619c223fca3f0b72171c01685af04522cd423180e9022e135423f85f7055a20fa338c805144a233a31fc54f07ca0d7c31f464d8a9e203451288ee82a70cb40a9463f811e193231cc32d130d1326599883e88ff0f9440a87e508fa0eac0c984c8861711fc18545918b8e03c41d586090b220eca307c4d50bed18260318a308bbf0f4449845db8c1e2a1c30445bd88ea2c722dac87d10f516ae035859593be15122c6c71500d515fe23d82b48af711bc48f44a7894e27422b4c5b914fd1596237835b080a177a2a7c8630fde1c74434452f88ea148e291836c826b04d43524525858e2bc2291c5b90b8e09ea290c4bf14fd147e2db8a7e876b169c2db433986da16e42db85c7076a0ce41d94273880a06ec139436987520f341d98939122d01260308025006a0d4c2dc85b70b7624a42d4853d095a289c1438a710092069c18780af037a15d42ca85690bb2107c1fd8369150a0eac09b43078b6e16ec2d4853d060d06661af81988a3b2b5c5344507865e0962282c4770b9222d227bc02504f1137e5208934887b28dc57b42e7821e265a139c459000a0b9c12c427184e209cc29741ab835610f41ff44c188ee25620d9c03b001d02a609a80fb13f9028e0548003014506b60d681b3003910ce21983ff085912f6013804b00d904c601b8a27095a04c44d1411388de296c5048a61015e12f206fc2cf0226037a25ec30f134512765128890892b16d42d5446b83ee221a150c1fd15410a6e14d82a088d3045c59a443585360a8c0ee43a580560e92211c20d1455060e2928182825f) (ReplayFast.packedGroup 6 0x44405280bd11e605143a48745112a23dc0248af6817b010c4fa8017144608ac25685550a7a26bc23f888e814b22cc03188ad008611fa031c00f0e261e2423f8782801f079c0a48063014a003c01880bd0a9e03540ef80830eb600d401186e4817b254c3f040a5814a008c01d80d90dca153a052c00f135a018c0a4876700c6052401d81e71342153c2528832801f003c03180a5017a28e441240bd817a0352052c0d500c6048a006c4ab125200ec0308353005610141388131017e0a0c0df8187087200341cc80a48247284c3b4400f80c6003c3f240bd83ce01944d383ac801f03642a7800f00c6008c05e88c3107d036606a89a703cd035603181491059003e03180d9001e1d6c50e87ec801f03640f3814900c603542a7803b001e077c04184a50ed5003e06c8a1303ce052403180d500ca003c21280d90eda08844d88af301eb100433840d983ce052403180d50292018c2a787e1140e20ca06ac9a1023e1d9c4f9876c80c7036407a80d5024605e401a806306a6024c564898b004611bc29d8539002216a414381a507fa10da091c14500ca003c2378ac881b3079c06c81810326048c57d87608327060406c80f501aa26b4509814500ca003c1ad85bb0a7a16e42bc871106a6081c363875d012603ac01581fd080a15ec38383670012064a0c0c14901ea2bf440080d981b203d60f3854f023e26940a488af03ce153c4d081490e7e1dda06ac181142603d40e881810442287406a80f503ce066450e826d0ec1066607580930a2e280425389290b6e13042e487928303052445980f50292060401681e70dba229c07780930ff2129c457418181ea0524191877681ab079c07a818101aa204c06a814500ca0eb40ef80830332204206ac14500ca0eb41ac80e90432145c09585530ac6024c0e980d48303052445980f5028a01941d68149154a22c207ac54f0292079c07a8181114e22cc0f3823989e208a423141818746294446940f583ce153c08f80f5134a05243fc40f581ea024c0f3811f094e2694457814983ce0604572814904aa20d20a4c1e70472052423a836d0b72060457285630a9e28844678255829211d41b682390a9e16fc2c58257030308e4032800f029211d41b685bf0b1616e42bc87110892153c0f3825508ea0db42df84c50b1616e42bc85630e220ebc04980eb030222440f98405037615ec2b28adb000a10e412c8367088a124c28a83290592036a0a4c14905160af40f38ae5006a08e42a7898b0a7e15c425f42bd808608e4185428b829208e4021824100ca003c0e1842503b20d84032800f08f61ada0a4c14905160af4421857f0fc90c2e2438241011d0af61458149108608e42a78aa50fd6281c427428b829208e4032800f0a9e1f9401d86cf107d052611c81e7057a052440981e715ca089c374418187b20a2c510414980ca003c2a78761102600b4573847b042a1fcc402802b037607bc1428adb0b1215e40a485ff03010af611c854f00ca145c09585530ac6024c07586d101aa1b9c1d64239857a079c08f89a1047225842664239857a08e415e81e713421d8423a836d0b6e24a401d89d10f090af615e830b10850dfe23d8425048207643ba86d2857b079c08f89610616079c4d087891026225401182bd11ed0c2e0f3811f05f327d410a801715e629f215ec1b915bd0a2e33c8aa8847300d428e41e782ca019441e81e70a9e06bc11c835b0b6e24a428b880c8473059441e81e70a9e01940d782390f0623cc50e88ad101a00ec36788ee8473098447741e782ca20f40f38081005a024c56088cd01ea203441e84a711dd079e0b2878303ce08e40428449039a0a2c146c11d13490a2e4478207119a0a140fe862305162b4211cc1650f0600d428e88ac83cf059447981e7010a2cec111ca1b002e088453e41e782ca22b441e80630126079c4478423124e23c20f3c8ad00460af449a816b0a72288c494822b095a20320e9c2c70ee505960b28383048201940e9854f035e13d451f84250b6e24a42d4822310861cb4395846f0abe020c3f284ad150608ac20e820715f625a40f38131024a20941a882f90506101431d4223947e16e42b185c707ca0d4c1d582ad0c122c4c11c83b3098e12444098725136e17a41bf86af08860c2a0e9c1650706021428f8843040e073441281d30ed22bac1fd883483a71b043f241cd810a088c10c803102e60c34241848b124610440e6895d03a60a321fdc1fd09ba0a143118a870c5d064e11b853282cb0e0c0b28221143a1da456384530a9d05961c18a1d02ca123c2a782ad0d6105961d58383044211940b2854f09ea0f940c98a3e82cb1094110808514362cec00b816507f60c32232c383044201940d78453810a286c59d89c087f7282c23243838706132429883fb105a22cc229835a87f714c44168383090e14c41fd80810eee1fe4011852e8a63132454685b712520e0c2988a770fc914c61c184c9151a114e22985b889930e0c376851f0992210c31c87e489932a9442044538ac62c6221bc5310bb2107a1c1c3830dd90fee2a782ad0ff10e0e1fd8a8d0b7216fc38885790b160e0c28f825488370e04229425588f6210c41281f3080a09cc01581bb030a20d412a822b02d6173a1c1c3fb0dde0e0c4e6854f0fca00ec25284c887071bbc1c189cd0a9e0ab43f94383951a16e42b1835301ee)))) (q (q (ReplayFast.packedGroup 6 0x2ae01d802900be0d4c034854713b215140de81b7125216a413884ad144e2a0c18780ab0952268a0b6c06103aa05b40f681ff03f62c14469416d80c200ec014805f04820d4c0348a330a9a151416689290b5209c42568a27150613ec115830f0952069c05789830bea0cfc30d82310b06175c2ba83f9083e09fc0b68188829300a43c481ff14c624c42a289290b52289c27d83c30f09045e0308117029105961a284e907de117c52484170a59045e08b87610aee203a08bc0290c0a20140fd8116829300a440981ff022d04c61f78b168247138429341138236012a030c11300c21fe2089c11300c21fcc01481f1022f177c407411380c203c6006879481bb11f44ad40d18042208a061c71d11e9018603880610186034404140d9805207c411a40d18e3a00ec44888f713e200a40f8854d0a8a28cc166892908fa24bc47c824b138626a4201818b119d030e38e88af00c226042de40bf8b46153a048c47503f22c72041c71d115d01c6038807b8e3a23ba03cc47107ae25d2038c5f100c1019638a89f080c3003402ec71d0f8d003e0fc847504d10036006800f0027112c50a400f80260464007400d8026003c08c8961001a004c02e89a1066101760068011901e1cfc3b0400d8026003c00680110076046410a894501c204a403d85550b2e13ec1c688ae8023004c0078119001a1b8c006800f002600ec08c82150022023c03b401182320ec44d089f7042a2514070812900f61554494853d0b6e004402e87850bfa2242008c78b0bfa225a006c013001e04644b0800d002600444d0854f00c2289446340618026004400689a100ca0eb4007802d0a9e00ec367847b023201e40f688a303761ae4011c521153d00360098011134201941d6803b08de1a2420e835b0b7e13142dc85790ab628242db854f094a008c00688848047004c008800f134201941d6835b0b8215cc2a7803b094a18ac35c40118022137c39f88f6802300443bb873f115d0046009800f023200ec23a836d0b6e24a403d812901c2024431f803b08ea0db42db892900f616a427d80af150616ec29e85b914ce08b41178353043a12a403080230ba609c400880c307fa05ba024c5fb1269004e03280490062079c09880bf0432044c0418071035e004c212835c817f04c406881e903ce02fc0248031022e0374091854f11e611a43ff8729100e2a3419685b90b3a036206ec13103ce03c408b8049009f00c423489f7090e089c212817312d225f411e80dd003a013c026843312ba0adc4f240f181e2045a098c1e7017e012409881130c9904c608b842503ce02fc024813113ee04442b0413181a202fc4794123822227dc40f411781a2079c05f804900ca06bc08889f711e5034602489ad01a1044e04281111371034605f880d00ca03440d7844901e302fc339804881a302fc40681e70222012430f80bf0c6e22b205fc049017e034410c8a2f010628740e5816501e204442a78a3f0b6e24a4409803b165224ba078c0bf01a20124517806502ca01c4088854f035e28fc2dc87110b8e11bc1f281130466201206cc9f701d200c40b9843f12fa025c07840d182ca034405f804900ca1c4c0d781e90e26153c51f85b90b3a16dc49480d9006205cc4b28097100a204c3fc872701fe0cb421f897d01e30c6c0e483b881b300ec4f1866881a3012403280f10a9e06bc0b2811312ca20142f687f8817f02fc06881170a9e1ac41f2836b0b6e24a41cb8ac701b1045e0248085137204440f340d1817e012403280d1093a044c06886b10a9d03462248085137204440e640bf8092019406880f1093a02fc03280f1093a0344024808f090e19a2068c0f10a9e05940688ac70cf9044e237871881e301240b2811112c1035656c892e817f023c24380be817b0a842354049817a012440640bd8092003c05e80d502261094078854f07ca28fc2dc85bb0a7a24cc3b08a1d00e20ba4409826b100903c606a80bd009203c2089c0d5017a012403281af01e3003c08889f31026003c0428111022e07f40868606817b012400780f10fe613dc01687130a9e28fc2df858b001e1fe423d81bb017a2b6c4098469100903c60078065035e1c4c06a804901e211fc40940f18ff2112422340d580921fca05fc803124e1d9205ec40507ca0d6c2dc846f03e6040420d404980ca01240d780bd0a9e02fc01d84a511dd02fe06a803b094a02fc0d080d991ee28743c240d5947e16fc2c5803b094a003c05f88af08f606ec56d86b8817f00ec2528890817b019402481af0a9e00ec25280bd11de00ec2378689083a0d6c2df84c50b7215e42ad8a090b6e003c05f8241001a09042378a0909560d6c2dc859d02021dbc3988071040e1dcc4438113058e1374140832b05dd02fe1f2803b08de0d6c2dc87110b8e129400780bf080a114435c40bf81e221fa05ec065009206bc1ad85bb0a7a25e42a740a582222692024c00f0222269402480a50d82115a031c2d301cd01260528049043a003c447896500c502960528049115a003c088887f12ca229c26e8285021a1ddc04085da814b012400780a50e2618da031c063110d0296024800f12ca018c389877c80c711d41b683390b7101260248063124e008c43f85d1115a22bc1838af680c7012403188b3001e1c4c1bf4063801e044438989f5002e288c1158a6108f61dda024c063001e) (q (ReplayFast.packedGroup 6 0xec006804f111a239c4928a250b5a20ec43285b10e26150c49b8780817f232c0fa810f0b5502ae2b4886508d22ccc41d404f844e121c4fb80310482013c0478569012b0444374404f844e118c4fb896912fe08fc02782fc810714dc4b3407d879e0652038c31f12f9017e23c850680bb232c051887710b9011e00687c280870034405400f840216ca006c08300ba010c0068071001e017c068809512a201f4100804706da11c422789ad0116229c45a84ed06be195a04ac05d0cf6003a03ec05d00be003c4a88201100a01f402e800f0bce25440f680ab00e101f605f805c80bf003c061805f01a601744a8804706da01f404a88b280fb094412389950aa212b202fc05d004200d402f804302f20d4c2a28549131e24a42d482710a7a16e42568357050e252c1b6824b085601f2069c0710186017400780210086179c4a880e903da011c1b6836b028e153c1d880f3135a0db402180d301e103ce0f6847d03ea2bcc46a40f1960622c2069c05d001e008403882790a09011e02e8951004200d402f83530b6e16ec49485a904e214f42568a2706ae252c02382430345030e02e800f0042292c04a800f00ba179c06186b5001e01744a881f51009030e007805d12a201c40f68af31025003e04a80830eee03c43be808301861e2402e8109001d030e06980c3010601c402e8043137e12b42a9898f00d603a408180f30a9e11f41d8878a81e7030c02e8043137e034c59340f181061ddc06980c300ba010c10583910456170c25640d380e2020c02e81ed03ea07e40b687888187020c3b0407180e20254406805d0216034c061808300ba1ddc3c1877d03ea1632061c08300ba030c078810b00ba030c391808300ba003c3bb40f1915a03443c140c38186017402186b301e22ad447940f182160172061c08301a6030c3c140d38e460172061c08300ba010c3bb878914e608944c785b9151a03743c3840d152a1e2a041c09501a6030c04140d38ff2030e061809100b9030e04a80c2815b086c0e5802f010e02b4585829d13dd030e0c980430336017402180c3116623ec23d8a8d0b72263c4098a6104560e440f685b28187034c061881081a7034c07880830ff103c6021847b056a03c402e871702122012078c05d02261c5a069c05d01a603c407988f100ba010c2ca8a7281e703cc456805d02161b341e688ae81e715fc02140d3916623cc06988fa81e3204402e880d01a61fe204fc21b015a021c0e584810912292410b84f308c502564d6804280f713444be404380f61c74021800d0f8d01ee02180f080c302541aa40438be203cc03d80610086109404f88a1015f08dc10481e50b9210040c5409f8086225404f806100f600ec120846f14b6299c344830f083a08c42c2856b0b46018404f846f141200ec5338a5b061e02bc0798739026d03ce38e809e80f717c403d40d394ea2a3203dc09f00f61c7402188850e3a010c450806108f6298438e8061151a16fc262847b0086034c0f681f50486172446788a5036212dc4bd40d393c2018204fc0430fe501ee021887f008622540308a8d00cf16e44c785dc8087018403389330a7a16ec53f806100ce070456589330a7216a41438429083a12a429e85bb06d629c423b803500be00a41a982711252150415489e903f606045868577071e0e740218687095a0c3c48c85830b0a16042ba856b0b4a04dc14980d302f60aba021c06700c209dc4f481c1126614e456584770a7a16ec1b58043084a0d8c0f681fb0b5229c41438419013e2c342a783c9071203cc03d880c81e7018421288d3067e26644a1817503b60b0415f839e813f10940ec86bf084e125c209839d0cdd019e2f8806680f707b40fd818880cf01840cc80f308ee019c07480fd0212153c04f814b00f620320a5c3b111aa087c147816c813f019c07e854f0212012c03080f308ee06640c088b5114e22b41f783be80cf01840798477033206040148067131e16e40a580bf0052019c2a285a90d9a10941ae809f0f060e14043864b142e00ec406409f8052019c4c785b9084a0d7458481651056024c04f87390076201204fc02900ce15242ae86cd050a027a0b2c1150c160ec4043878a82972a0445740f380c210941ae8181005209dc0068a330e2e07ec07e80f30a9e05bc0b28653010e052a0b7c2db02de22b20ccc06104ee064e409871d11ed036e043818680070eac06d80030c31062e11b877b0ee506262e48b0911a9052e13b84250f1208dc104818913aa07ec200877d08da052c4d98462831300ec01480691466151451a892902d60d920c3c237041226643b9826708020cec1a2846d09a614020c0c02908f624fa0b7c8b3023620b20b2c813100a203408d87e4829308dc4e3406180c20176006805d0f2902ae53d804a80c3018444880610e3a1fca030c061015617c403d4117836a24a452b8262815701842f8880c80c302fc08b8061005202ac0f681fb15e62342055c0ab00d1045e030802911f607fc53180ab8a8a24a42d488111262289c27d83c311e901860a48061022e09040b280ab03da07ec579871d119d0596014816f03da07ec0b6808703aa18140b2826511aa08ac52f8a9a82df01a44988545125216a42568a2709f608ac1e1863f13060fa447c416d95e61df20a4c061022e00ec120816d029202ac0f681ff03f6234c53d87391085) (ReplayFast.packedGroup 6 0x2a42e088bb0ae60cd2011c04f0a9e03cc001808d0046084c04e80d303e21f02069c54f00061ed406980291476046c45c4023804601943da81ef0f79008e08581bb030211ec01187bc82171ed41f582ec81e708dc104877313aa10040bb846d08c6118418f84e70829039e1f2890902662b0c55e40db87ca22a441c847b038d034e2a78003019320bc57e88ba818700b423440ab87020932054ca7f155222e204ec35d0c5102663fa8827055a226a03ec7af1132168c42a404f939a013a02fc1bb1355017623d809c809f000c46c805d0006013c02f4065808a22040fa888880bf1f04404888b115227c42a2898f0b722374547847d11c60ec407481150b4e20e202ec00311b2000c02787c11116236c03288a8809f021c0c38087029101160fd8044808f0ffc236404583e2229a01ec1cb005e00f4592404384760cec133401d807e026400e4035821a02aa008c3ab0ced000e00889ad001a202c0018011143a003401d8035161203c402240358006004450e800d006a010a022c0f311c900d600181130021000e00889ad008e0044001826f0069010e432888d0f02284447340358022000c584800d10162234472803b005220ec05488e68007011c006880b008600344658045000621cc44681fb001a00d42a289290221000e006888d002208243b982d30006003446581fb041208dc2208463009e102c0da82cb09e5010e006804500861e6401d87d900ba163c3d4404380860034591800d1196017c0fd888c80bf011400688cb002201ac2a685450b4224a4256822b0412118455f80e708c60b1c26a818b05e206ac506405d802209043998115076204e411b820908c2275400d817505a2062c25881ab054e0d0c13140458022009e11b82090ce21dcc231802708c100d603680291119009e16a81ab04c500460088027154a000c018c031044e0b9457186e8804f009c00687d9004e003400881370f31004603e8027001a011400887fd0fee00d43cc8119103a1fdc3fe80db005a1fc423488cb050a0cb407f805d0d220a6c1c9838d0d25017614884a309de0f02008c045001a00443fe4035801a1d8c40e8035009100460228011008a009c006805f005a1b7446589a1042a1fc43fb87e9027a20742e4812d03de017202fc00d0f310116013800d008a1edc45f805f02961cfc3bc405f801a011401387b7117e00ec41889d10aa6158c02f823900c7085417c8a7d023e023c1f1405f9342288442e4045804e0034061805f008a1e3444e87d9004a06e408c868702521a540704045801a011408c8215128a038409480c9144d01163d88759004a06e44fd89bb0089017e006816d00be052c0068a250f51017e00687130f621c4c006811507621f7401d811b119607bc03187db0376017c14a85a90b0d018e00687130e4204541d88b390b5a16c42ac8a27095a018c073812904560c7c4ce846d01361084246840709de1172061c027001a030c069810b011e04743c6884d140221d208ec00d12c6232c09e80bf144e08542ab85c90c2215c408e410b804e030c069800d023e05bc3c6889d004a06e402285391252042a0b7c02701a6047c01d89f5002e288c11580c9125d030e013800d01a6268409e80c3017e289c2ab857102dd030e006802701a600b436e88cb134204f444e884d10ea07bc09580c282df00b436e88cb1342085406185c90239034e006879f01a61f620b6c7d9029700b44cf411d83de20a442b889f01de0cca061c02d018627d202ec05d069a184c35082150119030e10a802d139217242f7805d0d4102fe09983a0804f047403e80c30296009c05f811502720ec41c9819b001a0d7447388e911da0e3423c86f0817f0034405800d11ce034c41d4027801a202c03e80c3001a009c0f881f5113a232c08d82a51051009e006816d0236232c05f8545004e2b72069c03b01a505b600688e71226151425e416591ce2a4425c414b801a2194021800d144a239a08ec00d1156003408e8780828f167c17a411d806a276c006811d0ee21d8c3c68137887e16b41158598823b003439f88e6822f2bbc43241118076003407dc86513fe239a03ec00d11ca003403e874711cd01f600688e50086003403e80471156003407d88e7124a20ea07dc003154a00ec00680fb01e6044410a857d12ca102c4658291021a1a12085c4ad0456288c00b89f480fb010c023802d1396003403e803b10762ccc432407d805a0034389846911960434455886500fa239a07dc00d0ee21cfc44e40db8e261e62001c00d00062392069c0c913a102ae19b85ac8007003447480d306c202ac0018043001a036c07d88cb021e1e045398485056615140da81c1085624a444686990ca612b410d8b2a81f7003410f833f0f02042c53982b3022e151206dc00d0b35034e05580030086036c01d800d10ca12cc47340ab8006010c00680d311d2003405580fb0f86044e4f980850222088a07dc03b001a03ce3c088651336239a055c047015603c608e89f281570034055878110ca223401581c1155a239a055c03b001a1f0c01880aa81a7003450e87c28007000c061c00d115501d62b4808f00e9013e0f2846102d62482001c00d11ca00344748043001a013c0238003111a27c42a280bf8b5216b44734003801a02fc006843f12fa2a6411582c7107612b407d8553131e158c001404f8086))) (q (q (ReplayFast.packedGroup 6 0xfc448786fb0dfa10bc37b4027802e00645518027000602a41b0805a804f110400cc00301e2005c00f802500820064261818f035600c4013848713ee013402980511236044c05a83bb073d00c600c81ab002e1124001810b01e20104018807509c61cf400e897d063e0c6c23640318006112408580f1004a005c02086eb003213c4272873d003a00c409d805c80631cf409f805c803b00745594019800603c40128017003e116c207808300ae026c00c8031004f01c4046806511c5006627983f50032133c013807a8137116c27883f5003201ec04d851b01920374061409b811a032a03dc903121a22d423d80c280af0d7402b4075881e01ec279405d81e6012c06c405780ae005c00180f108b6007c01280830082103c02e890d117a235c06e832f0dad017605b843280af005c00180f108b6007c0418057053e03da02bc0030892042c078802508b601045758017003e020c06284e509e2299446f873d086610b406780570e0606b40ac810d027e026a020c00301e2009400b801f08b601742618af5086a063c0d58a6508da06a40ee8041053a25f448d84d1027e0c3403a88e30116019202ec01706c2000c0788025003e116c041805d011e033c46f405d802e000c078845b003e0094041807106c2047424389f7155602cc471805d0a1e144c36b411d8116033c08dc0651219044e1fa80190daa1be437d86fd0852146448641118ca619542148650821b0f4c471410b83d21d2a082c29901ef10cc46f4047853e0c6418a804680b7022c32786410c3a194c21882531179015e017803f0866058414c8702803b00bc0e7818f003a072201fc02f00ae016c01f40f3915203cc46c88db11ba0f34558847b11bd03ce3e987cf0fa21e5c1da879c81130d8446f8089019d032645b80c910b503c600b820f08c5037623c847d1201036e46d810d119103663e880f70f390166017870300b20ac42ea40b586f202d2069c77f11be070c454403d802e086c12e803c816b02d41ca40cb8c86197c28c865c817f02fc4078869025620fa05fc0bf0fde04b43f240c5839e0a2419e80cb0589030e36c86cb049e1af204ec2f712f900661a780188137009c45a809b0d061a6c128868a81371c0402587a280330064476407d813604fc27e809c80cb019403e85190a22199a057c7d7119501f6330850d0cc901b603e806c8157194c370864e815300bc4ee409d82462714293407d80fa0b742f2407d8c6a0b8c31e40658c8a191c285864880c705cc107819e80bb056c0ae850f0df5009e28785350e1e143436c4025935a005a00cc4a10b69005e00188d9013a005c001877f004e006411c8017000601740318003004e006408c805d004a237445481b910122ab434382150a9e04a44a2899c80bb29443c782210a9e172402e807d00ca02fc522409984c220e2032c2610fcd009e001888b002e000c3bf800311b6006401385af0452000c23184d500ca22a446e88e308fa0da407b806992ca20e2032c0f10a9e237440481330995009e0348003004e236c001880911ba026445440278006236c032802680fb2064523884880cb0064110846309aa000c4648065167a153a032c10707ca237438485f68033019400c406d8c46189416b862680cb000c4458017000601943bf40698006005c3bf406580da01a40018065004a01f440480a9115101f658483d100fa24c2032c00300d202bc05581ed15e60192057cb0900fa02ae40c80c50a8d02a601989da813b000c4454099887a26ba034c00311b6000c027c5f10f810116510883a804717042b985b702660f642d38151106a0cb44164017802e006600188d8802f000c404804f002e000c10a846311161354016854f143a000c45489f501d2085446e83eb026600644648ae70156236a00cc1ef065a25bc2b7856d0b3a24a4178852500fd005e00188090006013c011888b0006153c0368029002e00641098af31476236a00cc0290a9e000c02288c900d2152c2b8810307d622a446e813312dd005e11b82090ee60754131801705ee118a00bc2090a9e000c00b83f307d6026200bc2090ee6075411b82630626275400b80190b92118418f817f08da10ec02c409982aa049c345807d83f62322036c0030f8101761f683d91215008e027800300462264001886f102e01b450e802d042a017457380c311fa211c1f080c10e09017600188b710de232c0f7832d00ba172447f83f7069a25ca02ec00310de22dc465832d102e23f41f088ff07e60172036c00310de205c3e7802900fa22dc04681f100da232c109809c80db000c081806d0a9615c447f8133132501f600180af041223f40828a550a9624e4231860f11fd008e079804f0a9e000c011889311020fac55485c10ae601f4016815311122b9c061809880fb000c011804f00f9008e001880901e6013c2a78003004622f406c87d5005a08540548ae70b5e030c483890d10961a3c06e40a98a9e000c1f588bd11ae07bc19680a908fa118c48684e907e6242402ec6c502660d1c3514023809e153c0798003004600b44fa805d01a62b9c06180db11b5034e23d80e9042a153c00180a903de0fac55485b70b8224a42b980d3106e04ac122807e81a70cd435c40a98a9e02a42e4834d07d6028c1fb86c48153153c1f988790d95017607482150152172408c88bb00ba159c41740a987d6) (ReplayFast.packedGroup 6 0x287c0714023824204e41f7834100a2016425d816880330074045801f006a00fc01180190f9a211440a807711a9008e0458475022a18340118b210f99008e0458018803f007401f803511da1e043e181f912a21514494898f003e202c045806705d60fbc41d81150175007600e803500ba2b944d0808308ea00fc037813d017e01f41b88a2d0b8215cc1ec802312de201203ec85f03ee0834352406f806a017458a801c80bb020c01a805d00de11d4046807d012901be02e801d007e020c01a806f07a22a2c2db8929012e1e543cd8ae113d9025e23a81f9041618b436583ef02ae211409a881480df017400e8035041629ea02ec083007e28f400683d10f822cdc545401d80ba00b401a8ae70106003401a805d134211d400e8097027a02fc04a86a500de1a042a788c901de20e204bc083001a01740168035134211d401f811915c6078c04b8119063a153c40488c9026603fc340405d8106017401f4095827a02fc30b407d80fa038a02ec00d08ea1f0402e888a811307cc0fc87ac8107202c01a803f0106025446c88650266289c2a98557131e15c404d8ae50111026e43285e10f85025644688650266236451385530aae263c2b88a630f8600b45738089919621941ea8152810700fc01a89a10f8607e44d087c311b200ec24a829480ef03e42a28374804f0fdc0134073806627e200cc4750261005658a80730232005403b80e501c22c7c00c82a303ae18841a380828033050418b89bd06420062041c1e1003101f61708a6e806b00d403ac8eb00e30034470404783761aec32d80530ded00d601a804700af003446d4047806a011c02b800d08ea153c034c8090bda0b0c03488c880af015c01f8035008e01c423a8aaf0b6e24a4006877f00f600cc06a407188ea0204301807080af00fc01a804700ea00342a780570bda2322004c9f903e6002203ac03500ea01ee006880880eb00d401f8475155e16ec29e800d008e01d43bf89af111501d60168081158211d400688c909ba036c1b440718c02297410685f90c5a03a4226836880af153c00684750422259409e80570fea1f9c0f9812d0d49015e0068475058604cc41381f30d4900d601f8047006a015c3c0880b006623644b4822b08ce24ba02bc781111a202c01980498092236201ac047007e00d446c88e510160b7c4324035810200b446c880b163600d44724047808e00fc02b806d801a1f0202bc475001a293c46d4047807e23943e181f911b2202c01d804701f624ac08b40478f86202c0fc83a911b20f2c02b88cb00da24a459784ad144e011c41d406d8a8a29ca033c78110162b3c432406595b201fa031c1f704e500260dd8405001200040c2405d87a21f8a02dc067151501661f78121068201441de849902d1015e0878ab705cd01461f784ed1525013607f866a808f08ac09480de80832c7c066403f8062239a01ec8cf058625944244031801a2372017c285028d009e1a680a30db1009600688a8803f00843c04019814e007c1cd8018803f19141248632803b090405e40178a06136a001c017041e000a00cc24b0c61000e00b8b03002e273c001835d003203c4013812f004a1384275801708b6007c023802f00621124085873d003900be22d8041007d009e00b89cf004a1124001810b01e2006427584e909aa005c22d803d090e27dc0748027005e015c02086eb009a014448d405780ae1d4a028c40900fa0492020c9f70082121a017c417004f005c00c80f1003e116c275802f00a20d7401340578e6a1d343a8874f08f60da2028c017007a000c078801909d213ac01280510dd627dc074845b09aa240448488bd1036241c46b887106d20cb4073824b048e1aaa028c9f7090e116c020c095011d00f601e81ab002e064400c84490006042c078845b004a1384275873d1192105c01f801d09fe14ac236831b00da0b640ae808c807f022c028403d86ba000c0788019002e13ac46f801f08b6009c017c0f10032005c275801f08b602e44b34019800603c400b8019025e00bc24389f70606056c2f78a1d13a6097c1b08047020a0d2a017c017139e03c4017801909e2005c22d801f008e00f41a482b10572259a01ec00301e200bc27180191312005c00f845b09e204bc020803f015a00f201fc3610063237c013c4330532009a017c00301e2005c00c803100ae00bc01f805b0006005c01880f10032015c01f802f05fe018a01fc003002e112408580f1003200c402b80470e7a00fc15c801d09ca0d2201fc4490006042c0788019008e00c439e845b002e015c1ae803f0406016202bc08b01a61b6c04e838680a30d8446f81110356033a018c017043600c404f8461007b005c0e5802f0436006400180f1008e29941828197080211b439e803c8063005c10d8461003203c40238a65006201060d5825b08d900c600180f10032005c00f88df06c2086c097808908660cfc1a1802782e2279200cc017004e006455140278032005c01889d3000603c4278802711c6232402088a901ba0cbc32280530dad00c6018800301e2009c00c801700a200bc02b805b92fa0dec031405781e2015c00b8027031a0bea02bc00301e2005c013803100a200bc00c806280a3130c1b08af50116299432a86410cb21434471404189860d8457a808b14ca02ac08d4031804e005c0e583610032000c07884c311be)) (q (ReplayFast.packedGroup 6 0x280401b4007800e232a01bc0070f0100d600388d88067001c4724031800e23b2016c00711d100a60038864804f001c4054025800e20ea011c0071099007e00388468037001c47f4019800e226200ac00711190036003889c80171f0c003c003000d00260168ac4800f01c403d8009012200944d6800d1152002c0048019001a222c46e87370e7600a40ff8a6300f215142a588e3125215c411b89830a9e04cc1ec803713fe01fc003803901da20e4137802700a22c440a783090556268a005c0450013002c00d80090091002e036800b0029006e00c80150012005c02c806d003e006c2a780230a9e003448285ed0079008e09983710b6e24a4032401f803e00340048059117604cc1b885b7125201fc115801512d201b200fc0090032005c42c401580f600c4036800900b2005400d8073003e04cc00683d90032005c1088965027a222c0f986a3006a0fd200fc07306e216e42b185b7003e22b200dc0150032060c0364015801201640188019002e153c1ec8133004e0dbc00685c1115215cc4b8400980da019c004400b8032090400b84750a9e003446e800b00d2015a005c4750032090400b854f06e216fc2c5800d15ca095c464400980ee006c00480190482005c4a3800b151617042b9805b009d002e00c8241002e017c433400980122b9423a8241002a0064120806a80130064120801700c2251c1f980470066002454585b7125216e42b187410e86204447880d7001601ba004ca8b0b7e162c2dc85790e220d4400c8241002e008c0048965027a02fc30a86a900a6015415682e8804711d42f68022808f0d4400c8241002e21ac429886d008d01860198019005a11d454785b90af201840318ae7001311d440288d10012221a031c475151e17042b983d102a501862df858b0b7215e43888019005a090400b847510d6214c0318ae710bd00ce00c802d0482005c23a8869112223d41f581f30376253c19688cf0d722b9c108813d017e28a200dc01900ee090400b894900360fcc01980190f920d443d68509008d006e03b87c7075e006c019c01900ee090400b87a70f922bfc2db89290f8e11d43ca813300fe08ac55d801480371f2400c8241002e1e9c57f85bf098a162c2dc87110e361c7c23a87ad0112142400d81bb00662b6c22c843906ce110c22284b509f20df41c58060803f24a406b801e80ef01dc03e8059115e22a414b87f880fb284c00c40778f921f043e3846f052e1e52039c01900d7005c2a74069801a01a202dc07312ca11d41ee806b00b61f92035c47500d501ce1ee847506e616e42e3871108aa009a02fc019002e11d41ee836b0b72171c02f885f12ca148c410404f8032005c43388ad101a054c4668965009d01be0d9884080a700641088965104a07cc0dd84050d5a014c364406b8586003441c406795d2006202fc381076d013e02f883c804f003446440158032005c00a850307da009a00cc019009d00ce0f9857a803301ac00c800d00ce11d4120844911ba2024019803511c60f5c54585bf0b6e162c494892f05d608ac41c896912ca222c46486f30372141a035c019001a019c06887c080cf003400188e0802704640094019804a0064027405f82562b3200cc01900be015c0098119023e153c006809911b9017e036800d00062024470805f135a011202fc003001a238439d87370042109446e8a8107a216dc2dd805f1261010e36185488033010c00c877680bf07fc0e240198086006202cc4710029002e08380590015016e2e5827a80b3135c23883688087010c027c00d0efd010e0018071009e016c0428059001a029414688c909ba07f41038773134a010c17e862e80bb081c07a89b080b7153c02c80c700f5016636089ad0fe5013e006804e806b140c00a402380c6223a00bc003002d006e23e805e802f0164011801b006a11f44d08081005a2b04281801712d500d601a8059804a006a024c00d0ff500d600d803500e1011600688df04ee222a01ac01b00da008c00d83e900b5006e45588eb0036020401a802d158100d600d8081004611cc4d0850311960ddc576401b91d6202c3e181f9006a008c02281210b661514494801b02ca20ea00dc01b01c501160fc847311ca0f7c13a8367151100d63e18023119613640fb832f08e600d4025806b0a9a12bc2c585a108b2096417a8403036a05f413e819d111900d6465802308e6136419781f7006a140c08a8109008a1a7c34b815f0dbe058c336869b074e1a7201ac0230a0600d200dc129059e006c03f403586ee02bc01a8662808b0424322862d0cc6183408a8300803708ac00d403587ce1a7a011c0030029007e4b2882c803b0094455400b879e04cc1d48a9d020e17142e689290b26002c2b989ff006e01fc1e3844502a200e453583110bd5006636087f8802b006400a8024803322ac00ac075006a00fc00e8019003e023c011886500ce154c00a85630089008e23a80150129007e01a8019023e007c00e800d08ea25843bf800d11162b54404401f806a006400e803f0f02202c019811f12c201244464019807e007400f8019004501462a781031191008e23a80230f4e1d5c03987948047016c1ec854e8033007401a803f0116006401180510f161f34422881515f2178a028c12107de13b41a08167016214a419281428047022c011878b0f9a20542f185451252) (ReplayFast.packedGroup 4 0x138003000200fc39f80348003001400380370002005c0408ad2800f001c01b8001002e0014004805c800f00140008713006d0016002800b000e007403a802100862a5a003c005001601d44d68015093615142d480350b5a00fa002c005008e0002002c00b006e00040438005005a075403a89ad002a07fc11b8a0f130617d41028031064e001c26c800f021200ba002c001010e109403a89ad002a0d440ff8405000a001c102826f001a1dcc0128033058e0042002c23703fe0e940078109050a05ac2a681eb059a1684163800505e606d426c85f300610036102826f0242012c34640018052000401f80410065000600080490182006401e801f0036008c01d8517012603ac2a985550aae01342ad85970ae229340a6802b065a004c006401f81820f5451289b5003d00660608119003225944b080450019006608c80c1144a25944b080450031004e5728006800300740248a1300020124009803880930124005404182660fcc1f0838501820e0433f80410d4d01365028a26800300cc000803e809303f42f0854b0ae20cd401f400187020404060893b00020304050403d825600f2023c017006d011608c8145000e011c02480ff050a0cb4022869080930464003804d008f0a4424f84a3078901161ed82ba807b04cc0114039804a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16146 : (runProg 6 (evenMask 217) (s16146,get4 s16146 0) p16146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u119 (R u103 (R u101 Z1987 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z1996 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z1998 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2000 101) 103) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7113 u71 71) u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1115,(R u121 Z2529 121),(R (R Z4033 u8 8) u120 120)⟩,⟨⟨Z390,(R Z7503 u99 99),Z390,Z390⟩,(R u10 Z1319 10),(R u121 Z2930 121),(R Z5069 u120 120)⟩,⟨⟨(R u10 Z684 10),(R (R Z7772 u99 99) u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1541,(R Z3260 u111 111),(R Z5774 u36 36)⟩,⟨Z904,(R u44 (R u10 Z2130 10) 44),Z3536,(R (R (R Z6840 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7297 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1137,(R u119 Z2621 119),(R (R Z4795 u8 8) u120 120)⟩,⟨⟨(R u10 Z481 10),(R Z7552 u111 111),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u91 Z1388 91),(R u121 Z2981 121),Z5211⟩,⟨Z713,(R u91 Z1596 91),Z3302,(R Z6072 u104 104)⟩,⟨Z935,(R u44 Z2235 44),Z3603,(R Z6927 u111 111)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z7358 u34 34) u98 98),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1201,(R Z2699 u120 120),(R (R Z4849 u8 8) u36 36)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z7673 u111 111),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R u91 Z1429 91),(R Z3101 u108 108),Z5432⟩,⟨(R (R Z775 u71 71) u111 111),Z1648,Z3357,(R (R Z6553 u34 34) u98 98)⟩,⟨Z1005,(R (R Z2380 u102 102) u109 109),Z3696,(R (R (R Z6992 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7438,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1248,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z4898 u8 8) u120 120)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7738 u34 34) u98 98) u99 99),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1508,Z3186,(R Z5748 u120 120)⟩,⟨Z821,(R (R (R Z1867 u98 98) u99 99) u104 104),Z3441,(R (R (R Z6738 u34 34) u71 71) u98 98)⟩,⟨(R u85 Z1070 85),(R u44 Z2448 44),Z3816,(R Z7056 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1125 85),Z2574,(R Z4755 u8 8)⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z7513 u99 99),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1344,(R u121 Z2935 121),Z5091⟩,⟨⟨(R u10 Z688 10),(R (R Z7787 u99 99) u111 111),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u27 Z1558 27),Z3268,(R Z5780 u36 36)⟩,⟨Z908,Z2170,Z3546,(R (R Z6845 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7312 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1141,Z2652,(R (R Z4803 u8 8) u36 36)⟩,⟨⟨(R u10 Z485 10),(R (R (R Z7643 u34 34) u98 98) u99 99),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u27 Z1398 27),(R u57 (R u27 Z3014 27) 57),Z5292⟩,⟨Z724,Z1614,(R Z3314 u120 120),(R Z6148 u71 71)⟩,⟨(R u91 Z967 91),(R u37 Z2278 37),Z3642,(R Z6938 u104 104)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7365 u99 99) u111 111),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1206,Z2753,(R Z4858 u8 8)⟩,⟨⟨Z596,(R (R (R Z7688 u34 34) u98 98) u99 99),Z596,Z596⟩,(R Z1469 u21 21),(R u57 Z3112 57),(R Z5467 u36 36)⟩,⟨Z783,Z1654,Z3375,(R (R Z6559 u34 34) u98 98)⟩,⟨Z1018,Z2435,Z3745,(R (R Z6997 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7448 u34 34) u98 98) u111 111),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R Z1252 u120 120),(R u119 (R u103 Z2849 103) 119),(R Z4903 u8 8)⟩,⟨⟨Z671,(R (R (R Z7744 u34 34) u98 98) u104 104),Z671,Z671⟩,Z1514,Z3198,(R (R Z5757 u36 36) u120 120)⟩,⟨Z829,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3463,(R (R Z6769 u34 34) u98 98)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u44 Z2452 44),Z3837,(R (R Z7060 u71 71) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7133 u34 34) u71 71) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u85 Z1129 85),(R Z2588 u98 98),(R Z4769 u8 8)⟩,⟨⟨Z406,(R (R (R Z7526 u34 34) u98 98) u111 111),Z406,Z406⟩,(R Z1358 u74 74),(R u57 Z2952 57),Z5116⟩,⟨⟨Z699,(R Z7807 u104 104),Z699,Z699⟩,(R u27 Z1571 27),Z3273,(R Z5849 u120 120)⟩,⟨Z924,(R (R Z2219 u108 108) u111 111),Z3575,(R Z6875 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7335 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1170 u21 21) u55 55),Z2660,(R Z4815 u8 8)⟩,⟨⟨(R u91 Z544 91),(R (R Z7648 u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1421 91),(R u121 (R u91 Z3040 91) 121),(R Z5375 u36 36)⟩,⟨Z732,Z1622,Z3319,(R (R Z6361 u34 34) u98 98)⟩,⟨(R u91 Z980 91),(R Z2351 u38 38),Z3651,(R Z6951 u104 104)⟩⟩,⟨⟨⟨Z184,(R Z7389 u111 111),Z184,Z184⟩,Z1214,(R Z2774 u38 38),(R (R Z4863 u8 8) u36 36)⟩,⟨⟨Z618,(R (R Z7693 u34 34) u98 98),Z618,Z618⟩,(R u85 Z1487 85),(R u121 Z3138 121),(R Z5610 u36 36)⟩,⟨(R Z801 u8 8),Z1658,Z3382,(R (R Z6584 u99 99) u111 111)⟩,⟨Z1031,(R u44 Z2440 44),Z3754,(R Z7003 u99 99)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7457 u99 99),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 (R u27 Z1269 27) 57),Z2873,(R Z4956 u36 36)⟩,⟨⟨Z675,(R (R Z7755 u34 34) u98 98),Z675,Z675⟩,Z1524,Z3204,(R (R Z5764 u36 36) u120 120)⟩,⟨(R u65 Z859 65),(R (R (R Z2036 u8 8) u36 36) u39 39),Z3472,(R Z6798 u104 104)⟩,⟨Z1107,(R (R (R Z2482 u104 104) u108 108) u111 111),Z3861,(R (R Z7074 u71 71) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7140 u71 71) u99 99) u111 111),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1133,Z2594,(R Z4785 u8 8)⟩,⟨⟨(R u65 Z447 65),(R (R Z7531 u99 99) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1380 91),(R u121 Z2975 121),(R (R Z5153 u36 36) u120 120)⟩,⟨Z706,(R u91 Z1586 91),Z3282,(R Z5871 u120 120)⟩,⟨Z931,(R u44 Z2226 44),Z3589,(R (R Z6893 u71 71) u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7353 u34 34) u98 98) u99 99),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1181 119),(R Z2673 u36 36),(R (R Z4828 u8 8) u36 36)⟩,⟨⟨(R u91 Z558 91),(R Z7654 u99 99),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1425 91),Z3074,(R Z5379 u36 36)⟩,⟨Z751,Z1634,Z3351,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩,⟨Z1001,Z2367,Z3690,(R Z6977 u111 111)⟩⟩,⟨⟨⟨Z191,(R (R Z7424 u34 34) u98 98),Z191,Z191⟩,(R Z1227 u8 8),(R Z2779 u38 38),(R (R Z4867 u8 8) u36 36)⟩,⟨⟨Z642,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u104 104),Z642,Z642⟩,Z1502,Z3173,(R Z5734 u120 120)⟩,⟨Z814,(R (R Z1787 u36 36) u39 39),Z3390,(R Z6723 u104 104)⟩,⟨Z1038,Z2444,Z3792,(R (R Z7011 u104 104) u111 111)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7474 u111 111),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u121 (R u91 Z1295 91) 121),Z2877,(R Z5014 u36 36)⟩,⟨⟨Z679,(R (R (R Z7762 u34 34) u98 98) u111 111),Z679,Z679⟩,Z1532,Z3210,(R Z5769 u36 36)⟩,⟨Z883,(R u121 Z2106 121),Z3489,(R Z6821 u104 104)⟩,⟨Z1111,(R u57 Z2490 57),Z3875,(R (R (R Z7108 u34 34) u71 71) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7115 u71 71),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1122 85),Z2541,(R (R Z4035 u8 8) u120 120)⟩,⟨⟨Z391,Z7506,Z391,Z391⟩,(R u10 Z1321 10),(R u121 Z2931 121),Z5081⟩,⟨⟨Z685,(R (R Z7775 u99 99) u104 104),Z685,Z685⟩,Z1542,Z3264,(R (R Z5775 u36 36) u120 120)⟩,⟨Z905,(R u10 Z2136 10),Z3539,(R (R Z6842 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z7309,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1138,(R Z2644 u99 99),(R Z4800 u8 8)⟩,⟨⟨(R u10 Z482 10),(R Z7558 u111 111),(R u10 Z482 10),(R u10 Z482 10)⟩,(R u91 Z1390 91),(R u121 Z2982 121),Z5215⟩,⟨Z717,(R u91 Z1597 91),Z3303,(R (R (R Z6130 u34 34) u71 71) u98 98)⟩,⟨(R u27 Z941 27),(R u44 Z2236 44),Z3613,Z6931⟩⟩,⟨⟨⟨Z141,(R (R Z7359 u34 34) u98 98),Z141,Z141⟩,Z1202,(R u37 Z2706 37),(R Z4852 u8 8)⟩,⟨⟨(R u10 Z579 10),Z7674,(R u10 Z579 10),(R u10 Z579 10)⟩,(R u91 Z1430 91),(R Z3102 u108 108),Z5443⟩,⟨(R (R Z776 u71 71) u111 111),Z1649,Z3359,(R (R Z6555 u34 34) u98 98)⟩,⟨Z1008,Z2389,Z3699,(R (R (R Z6993 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7444 u34 34) u98 98) u99 99),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1249 u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z4899 u8 8) u120 120)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7740 u34 34) u98 98) u99 99),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1511,Z3192,Z5750⟩,⟨Z823,(R (R (R Z1869 u99 99) u104 104) u108 108),Z3443,(R (R Z6740 u71 71) u104 104)⟩,⟨(R u85 Z1073 85),Z2449,Z3823,(R Z7057 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1126 85),Z2578,(R (R Z4758 u8 8) u36 36)⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R (R (R Z7522 u34 34) u98 98) u99 99),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,(R Z1354 u74 74),(R u121 Z2939 121),Z5095⟩,⟨⟨(R u10 Z689 10),(R (R Z7790 u99 99) u111 111),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u27 Z1565 27),Z3269,(R (R Z5783 u36 36) u120 120)⟩,⟨Z909,(R u44 Z2171 44),Z3550,(R (R Z6847 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z7317,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1148,Z2654,(R Z4806 u8 8)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1400 27),(R u57 (R u27 Z3015 27) 57),Z5316⟩,⟨Z726,Z1618,(R Z3315 u120 120),(R (R Z6253 u34 34) u98 98)⟩,⟨(R u91 Z971 91),(R u37 Z2285 37),Z3644,Z6940⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z7366 u99 99),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1208,Z2755,(R (R Z4859 u8 8) u36 36)⟩,⟨⟨Z608,(R (R (R Z7689 u34 34) u98 98) u104 104),Z608,Z608⟩,(R u85 Z1475 85),(R u57 Z3118 57),(R Z5490 u120 120)⟩,⟨Z790,Z1655,Z3376,(R (R Z6570 u99 99) u104 104)⟩,⟨Z1027,(R u44 Z2436 44),Z3746,(R (R Z6998 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7449 u34 34) u98 98),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1253 u120 120),(R u119 (R u103 Z2852 103) 119),Z4908⟩,⟨⟨(R u10 Z672 10),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1517,Z3199,(R Z5758 u36 36)⟩,⟨Z830,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3465,(R Z6774 u111 111)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u44 Z2453 44),Z3841,(R Z7064 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7134 u34 34) u71 71) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1130 85),(R Z2590 u98 98),(R Z4773 u8 8)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z7527 u34 34) u98 98),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u27 Z1363 27),(R u57 Z2953 57),Z5119⟩,⟨⟨Z700,(R (R Z7811 u104 104) u111 111),Z700,Z700⟩,(R u91 Z1580 91),Z3274,Z5851⟩,⟨Z925,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3577,(R Z6877 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7338 u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1175 85),Z2662,(R (R Z4822 u8 8) u120 120)⟩,⟨⟨(R u91 Z548 91),(R (R Z7649 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1422 91),(R u121 (R u91 Z3041 91) 121),(R Z5376 u36 36)⟩,⟨Z733,Z1626,Z3321,(R (R Z6454 u34 34) u98 98)⟩,⟨(R u91 Z982 91),(R Z2353 u38 38),Z3661,(R (R Z6972 u34 34) u98 98)⟩⟩,⟨⟨⟨Z186,(R (R Z7401 u34 34) u98 98),Z186,Z186⟩,Z1219,(R Z2776 u38 38),(R (R (R Z4864 u8 8) u36 36) u120 120)⟩,⟨⟨Z619,(R (R Z7694 u34 34) u98 98),Z619,Z619⟩,(R u85 Z1493 85),(R u121 Z3144 121),(R Z5708 u36 36)⟩,⟨(R Z803 u8 8),(R u37 (R u1 Z1672 1) 37),Z3384,(R Z6588 u99 99)⟩,⟨Z1033,(R u44 Z2441 44),Z3756,(R (R Z7004 u99 99) u111 111)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7462 u104 104),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u57 (R u27 Z1270 27) 57),Z2874,(R Z4981 u36 36)⟩,⟨⟨(R u10 Z676 10),(R (R Z7756 u34 34) u98 98),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1525,Z3207,(R Z5765 u36 36)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3475,Z6800⟩,⟨Z1108,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3866,(R (R (R Z7085 u34 34) u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7141 u71 71) u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1134,Z2597,(R Z4788 u8 8)⟩,⟨⟨(R u65 Z450 65),(R Z7533 u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1381 91),(R u121 Z2976 121),(R Z5174 u120 120)⟩,⟨Z707,(R u91 Z1590 91),Z3284,(R (R Z6061 u34 34) u98 98)⟩,⟨Z932,(R u44 Z2229 44),Z3596,(R (R Z6922 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1183 119),Z2676,(R Z4832 u8 8)⟩,⟨⟨Z565,(R (R Z7655 u99 99) u111 111),Z565,Z565⟩,(R u91 Z1426 91),Z3096,Z5397⟩,⟨Z753,Z1640,Z3352,(R (R (R Z6535 u34 34) u98 98) u99 99)⟩,⟨Z1002,Z2371,Z3691,(R (R Z6982 u34 34) u98 98)⟩⟩,⟨⟨⟨Z192,(R Z7425 u99 99),Z192,Z192⟩,Z1232,Z2797,(R Z4883 u8 8)⟩,⟨⟨Z643,(R (R (R Z7735 u34 34) u98 98) u99 99),Z643,Z643⟩,Z1503,Z3174,Z5735⟩,⟨Z817,(R (R Z1788 u36 36) u39 39),Z3413,(R Z6732 u71 71)⟩,⟨Z1039,Z2445,Z3799,(R Z7012 u104 104)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z7478,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u121 (R u91 Z1296 91) 121),Z2878,(R Z5018 u36 36)⟩,⟨⟨Z680,(R (R Z7763 u34 34) u98 98),Z680,Z680⟩,Z1533,(R Z3233 u55 55),(R (R Z5770 u36 36) u120 120)⟩,⟨Z888,(R (R Z2112 u97 97) u109 109),Z3491,Z6823⟩,⟨Z1112,(R u57 Z2499 57),Z3881,(R (R Z7109 u71 71) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7118 u34 34) u71 71) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1123 85),Z2554,(R (R Z4741 u8 8) u36 36)⟩,⟨⟨Z393,(R Z7507 u111 111),Z393,Z393⟩,(R u10 Z1324 10),(R u121 Z2932 121),Z5089⟩,⟨⟨Z686,(R (R Z7782 u99 99) u111 111),Z686,Z686⟩,Z1544,Z3265,(R Z5776 u36 36)⟩,⟨Z906,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3542,(R (R (R Z6843 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7310 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1139,Z2647,(R Z4801 u8 8)⟩,⟨⟨(R u10 Z483 10),(R Z7560 u111 111),(R u10 Z483 10),(R u10 Z483 10)⟩,(R u91 Z1392 91),(R u57 (R u27 Z3003 27) 57),(R Z5218 u120 120)⟩,⟨(R Z720 u74 74),(R u91 Z1598 91),Z3306,(R (R (R Z6131 u34 34) u71 71) u98 98)⟩,⟨(R u27 Z951 27),(R u44 Z2239 44),Z3614,Z6935⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7361 u34 34) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1203,(R u37 Z2708 37),(R (R Z4855 u8 8) u120 120)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z7675,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1446,(R Z3103 u108 108),Z5457⟩,⟨Z777,Z1652,Z3372,(R (R Z6557 u34 34) u98 98)⟩,⟨Z1011,(R Z2404 u39 39),Z3742,(R (R Z6995 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7445 u34 34) u98 98) u104 104),Z247,Z247⟩,(R Z1250 u120 120),(R (R Z2804 u102 102) u117 117),(R (R Z4900 u8 8) u120 120)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z7742 u34 34) u98 98) u104 104),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1512,Z3193,Z5751⟩,⟨Z825,(R (R (R Z1870 u98 98) u104 104) u108 108),Z3445,(R Z6745 u71 71)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2450,Z3830,(R (R (R Z7058 u34 34) u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7131 u34 34) u71 71) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1127 85),Z2580,(R (R Z4764 u8 8) u120 120)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R (R (R Z7523 u34 34) u98 98) u104 104),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,(R Z1356 u74 74),(R u121 Z2945 121),Z5096⟩,⟨⟨(R u10 Z690 10),(R Z7793 u99 99),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u27 Z1566 27),Z3271,(R Z5787 u36 36)⟩,⟨Z911,(R u44 Z2175 44),Z3564,(R (R Z6858 u104 104) u111 111)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7333 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1154,Z2656,(R (R Z4809 u8 8) u120 120)⟩,⟨⟨(R u27 Z522 27),(R (R Z7646 u34 34) u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1402 27),(R u121 (R u91 Z3029 91) 121),Z5321⟩,⟨Z728,Z1620,(R Z3316 u120 120),(R (R Z6255 u34 34) u98 98)⟩,⟨(R u91 Z977 91),(R u37 Z2291 37),Z3645,(R (R Z6949 u34 34) u98 98)⟩⟩,⟨⟨⟨Z173,(R (R Z7372 u104 104) u111 111),Z173,Z173⟩,Z1210,Z2762,(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7691 u34 34) u98 98),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1476,(R u57 Z3123 57),Z5587⟩,⟨(R Z798 u8 8),Z1656,Z3378,(R (R Z6572 u99 99) u104 104)⟩,⟨Z1028,Z2437,Z3749,(R (R Z7000 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z7450 u34 34) u98 98),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u57 (R u27 Z1258 27) 57),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R Z4917 u120 120)⟩,⟨⟨Z673,(R (R (R Z7747 u34 34) u98 98) u104 104),Z673,Z673⟩,Z1521,Z3200,(R Z5760 u36 36)⟩,⟨(R u1 Z840 1),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3469,Z6776⟩,⟨Z1095,Z2455,Z3854,(R Z7065 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7136 u34 34) u71 71) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1131 85),(R Z2591 u98 98),(R Z4777 u8 8)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z7528 u34 34) u98 98),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u27 Z1377 27),(R u121 Z2973 121),Z5127⟩,⟨⟨Z701,(R Z7833 u111 111),Z701,Z701⟩,(R u91 Z1584 91),Z3277,(R Z5869 u120 120)⟩,⟨Z929,(R (R Z2222 u99 99) u111 111),Z3579,(R (R (R Z6891 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7343 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1176 85),Z2665,(R Z4826 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7651 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1423 91),(R u44 Z3066 44),(R Z5377 u36 36)⟩,⟨Z739,Z1630,Z3326,(R Z6460 u99 99)⟩,⟨Z989,(R Z2354 u38 38),Z3663,(R Z6973 u99 99)⟩⟩,⟨⟨⟨Z188,(R Z7402 u99 99),Z188,Z188⟩,(R Z1224 u8 8),(R Z2777 u38 38),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨Z639,(R (R Z7696 u34 34) u98 98),Z639,Z639⟩,Z1496,Z3158,(R Z5710 u36 36)⟩,⟨Z810,(R u37 (R u1 Z1677 1) 37),Z3385,(R Z6713 u71 71)⟩,⟨Z1034,(R u44 Z2442 44),Z3763,(R Z7005 u99 99)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7463 u104 104) u111 111),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u121 (R u91 Z1284 91) 121),Z2875,(R Z5002 u36 36)⟩,⟨⟨(R u10 Z677 10),(R (R (R Z7759 u34 34) u98 98) u111 111),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1526,Z3208,(R Z5767 u36 36)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2086,Z3483,Z6803⟩,⟨Z1109,(R (R Z2485 u104 104) u111 111),Z3868,(R (R Z7086 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z7147 u71 71) u104 104) u111 111),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1135,Z2604,(R (R Z4789 u8 8) u36 36)⟩,⟨⟨(R u10 Z478 10),(R (R Z7541 u104 104) u111 111),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u91 Z1382 91),(R u121 Z2977 121),(R Z5187 u120 120)⟩,⟨Z711,(R u91 Z1591 91),Z3291,(R (R Z6062 u34 34) u98 98)⟩,⟨Z933,(R u44 Z2230 44),Z3599,(R Z6923 u99 99)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7356 u34 34) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 (R u85 Z1187 85) 119),Z2677,(R Z4838 u8 8)⟩,⟨⟨(R u10 Z576 10),(R Z7656 u99 99),(R u10 Z576 10),(R u10 Z576 10)⟩,(R u91 Z1427 91),(R Z3099 u108 108),(R Z5399 u120 120)⟩,⟨(R (R Z772 u71 71) u111 111),Z1644,Z3353,(R (R (R Z6536 u34 34) u98 98) u99 99)⟩,⟨Z1003,(R Z2378 u109 109),Z3692,(R Z6983 u99 99)⟩⟩,⟨⟨⟨Z193,(R Z7426 u104 104),Z193,Z193⟩,Z1235,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4885 u8 8) u120 120)⟩,⟨⟨Z650,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z650,Z650⟩,Z1505,Z3178,Z5737⟩,⟨Z818,(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),Z3415,(R Z6734 u71 71)⟩,⟨Z1040,(R u44 Z2446 44),Z3805,(R Z7015 u104 104)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z7482 u111 111),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1307,Z2879,(R Z5020 u36 36)⟩,⟨⟨(R u10 Z682 10),(R (R Z7770 u99 99) u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1536,(R u119 Z3239 119),(R Z5771 u36 36)⟩,⟨Z896,(R u44 (R u10 Z2121 10) 44),Z3495,(R (R Z6829 u34 34) u98 98)⟩,⟨Z1113,(R u57 Z2503 57),Z3883,(R (R Z7110 u71 71) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7122 u71 71),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1124 85),Z2568,(R Z4753 u8 8)⟩,⟨⟨Z396,(R (R Z7512 u34 34) u98 98),Z396,Z396⟩,Z1329,(R u121 Z2933 121),Z5090⟩,⟨⟨Z687,(R Z7783 u99 99),Z687,Z687⟩,Z1552,Z3266,(R (R Z5779 u36 36) u120 120)⟩,⟨Z907,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3545,(R (R Z6844 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z7311 u99 99),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1140,Z2648,(R Z4802 u8 8)⟩,⟨⟨(R u10 Z484 10),(R (R Z7633 u34 34) u98 98),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1393 91),(R u57 (R u27 Z3012 27) 57),Z5278⟩,⟨(R Z723 u74 74),Z1606,(R Z3312 u120 120),(R (R (R Z6132 u34 34) u71 71) u98 98)⟩,⟨(R u27 Z954 27),(R u44 Z2242 44),Z3620,(R (R Z6936 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7362 u99 99) u104 104),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1205,(R (R Z2722 u21 21) u55 55),(R Z4856 u8 8)⟩,⟨⟨(R u44 Z583 44),(R Z7679 u111 111),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1447,(R u57 Z3110 57),(R Z5464 u36 36)⟩,⟨Z781,Z1653,Z3373,(R (R Z6558 u34 34) u98 98)⟩,⟨Z1016,(R Z2406 u39 39),Z3743,(R (R (R Z6996 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7447 u34 34) u98 98),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R Z1251 u120 120),(R (R Z2805 u102 102) u120 120),(R Z4902 u8 8)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R (R Z7743 u34 34) u98 98) u104 104) u111 111),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1513,Z3195,(R Z5754 u36 36)⟩,⟨Z827,(R u37 Z1885 37),Z3446,Z6767⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2451,Z3833,(R (R Z7059 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1128 85),Z2585,(R Z4766 u8 8)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z7525 u34 34) u98 98),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R Z1357 u74 74),(R u57 Z2950 57),Z5115⟩,⟨⟨Z691,(R (R Z7803 u104 104) u111 111),Z691,Z691⟩,(R u27 Z1570 27),Z3272,(R Z5847 u120 120)⟩,⟨Z913,(R u44 Z2179 44),Z3572,Z6870⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7334 u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1156,Z2658,(R Z4811 u8 8)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z7647 u34 34) u98 98) u111 111),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1420,(R u121 (R u91 Z3038 91) 121),(R Z5373 u36 36)⟩,⟨Z729,Z1621,Z3317,(R (R Z6256 u34 34) u98 98)⟩,⟨(R u91 Z979 91),Z2329,Z3647,(R Z6950 u99 99)⟩⟩,⟨⟨⟨Z174,(R Z7388 u111 111),Z174,Z174⟩,Z1212,Z2768,(R (R Z4862 u8 8) u36 36)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z7692 u34 34) u98 98) u111 111),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u85 Z1481 85),(R u121 Z3132 121),(R Z5608 u36 36)⟩,⟨(R Z799 u8 8),Z1657,Z3380,(R Z6580 u99 99)⟩,⟨Z1029,Z2439,Z3750,(R (R Z7001 u99 99) u104 104)⟩⟩,⟨⟨⟨Z287,(R (R Z7453 u99 99) u104 104),Z287,Z287⟩,(R u57 (R u27 Z1267 27) 57),Z2871,(R Z4942 u36 36)⟩,⟨⟨Z674,(R (R (R Z7754 u34 34) u98 98) u111 111),Z674,Z674⟩,Z1523,Z3201,(R Z5761 u36 36)⟩,⟨(R Z852 u21 21),(R (R (R Z2035 u8 8) u38 38) u39 39),Z3470,(R (R Z6796 u34 34) u98 98)⟩,⟨Z1106,Z2477,Z3859,(R (R (R Z7072 u34 34) u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7137 u71 71) u99 99) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1132,(R Z2593 u98 98),(R (R Z4780 u8 8) u120 120)⟩,⟨⟨(R u65 Z443 65),(R (R Z7530 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1379 91),(R u121 Z2974 121),(R Z5144 u120 120)⟩,⟨⟨Z705,(R Z7836 u111 111),Z705,Z705⟩,(R u91 Z1585 91),Z3281,(R Z5870 u120 120)⟩,⟨Z930,(R u44 Z2224 44),Z3586,(R (R Z6892 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7344 u99 99),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 (R u85 Z1178 85) 119),(R Z2670 u36 36),(R Z4827 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R Z7652 u99 99) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1424 91),(R u44 Z3069 44),(R (R Z5378 u36 36) u120 120)⟩,⟨Z747,Z1632,Z3341,(R (R (R Z6533 u34 34) u98 98) u99 99)⟩,⟨Z992,(R Z2355 u38 38),Z3689,(R Z6974 u104 104)⟩⟩,⟨⟨⟨Z190,(R Z7403 u104 104),Z190,Z190⟩,(R Z1225 u8 8),(R Z2778 u38 38),(R (R Z4866 u8 8) u36 36)⟩,⟨⟨Z640,(R Z7701 u99 99),Z640,Z640⟩,Z1501,Z3172,(R (R Z5713 u36 36) u120 120)⟩,⟨Z812,(R (R Z1786 u36 36) u39 39),Z3386,(R (R Z6721 u34 34) u98 98)⟩,⟨Z1036,Z2443,Z3787,(R Z7010 u104 104)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7467 u104 104),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u121 (R u91 Z1293 91) 121),Z2876,(R Z5013 u36 36)⟩,⟨⟨(R u10 Z678 10),(R (R (R Z7760 u34 34) u98 98) u111 111),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1530,Z3209,(R Z5768 u36 36)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2093 121),Z3486,(R (R Z6819 u34 34) u98 98)⟩,⟨Z1110,(R (R (R Z2486 u104 104) u108 108) u111 111),Z3873,(R (R Z7087 u71 71) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7160 u71 71),Z35,Z35⟩,Z1136,(R Z2616 u55 55),(R Z4792 u8 8)⟩,⟨⟨(R u10 Z480 10),(R Z7545 u104 104),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u91 Z1387 91),(R u121 Z2979 121),(R Z5188 u120 120)⟩,⟨Z712,(R u91 Z1592 91),Z3294,(R (R Z6063 u34 34) u98 98)⟩,⟨Z934,(R u44 Z2233 44),Z3602,(R Z6924 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7357 u34 34) u98 98) u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u119 (R u85 Z1189 85) 119),Z2688,(R (R Z4839 u8 8) u36 36)⟩,⟨⟨(R u10 Z577 10),(R (R Z7662 u104 104) u111 111),(R u10 Z577 10),(R u10 Z577 10)⟩,(R u91 Z1428 91),Z3100,Z5431⟩,⟨(R (R Z774 u71 71) u111 111),Z1646,Z3355,(R (R (R Z6550 u34 34) u98 98) u111 111)⟩,⟨Z1004,(R (R Z2379 u102 102) u109 109),Z3694,Z6986⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7434 u34 34) u98 98),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1244,(R (R Z2801 u117 117) u120 120),(R Z4886 u8 8)⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7737 u34 34) u98 98) u99 99),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1506,Z3181,(R Z5747 u120 120)⟩,⟨Z820,(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),Z3420,(R Z6737 u71 71)⟩,⟨Z1041,(R u44 Z2447 44),Z3811,Z7026⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z7502 u34 34) u98 98),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,Z1318,(R u57 Z2929 57),Z5022⟩,⟨⟨(R u10 Z683 10),(R (R (R Z7771 u99 99) u104 104) u111 111),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1539,(R u119 Z3246 119),(R Z5773 u36 36)⟩,⟨Z898,(R u10 Z2124 10),Z3508,(R (R (R Z6839 u34 34) u98 98) u99 99)⟩,⟨Z1114,(R u121 Z2516 121),Z3886,(R Z7112 u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16146 ok16146)
