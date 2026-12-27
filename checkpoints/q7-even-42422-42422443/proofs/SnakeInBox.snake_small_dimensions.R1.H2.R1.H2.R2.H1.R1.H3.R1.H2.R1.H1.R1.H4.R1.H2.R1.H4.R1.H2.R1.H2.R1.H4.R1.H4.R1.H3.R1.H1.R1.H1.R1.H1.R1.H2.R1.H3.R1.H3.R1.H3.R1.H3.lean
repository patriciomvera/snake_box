import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s41756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089857) (lf 127553281785876) (lf 57349)) (node (lf 1297089473536049180) (lf 6420241642551826022428) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298010295745849426076) (lf 891789696731340812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 8781496930589865377800) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268778631) (lf 3195173) (lf 7305757420083579682852) (lf 10268778631)) (node (lf 11342766217) (lf 900814494748737576) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035271) (lf 806234503587856410) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 6051225687487578062860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283283) (lf 3375445) (lf 8191246189211708604484) (lf 117110136283283)) (node (lf 1581229) (lf 7896044232040197341236) (lf 1581229) (lf 1581229)) (node (lf 117112149942421) (lf 13288529990) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 8781641047976964751372) (lf 2056371) (lf 2056371))) (node (node (lf 6241361947) (lf 3359103) (lf 8781641085360360095824) (lf 6241361947)) (node (lf 12416524441) (lf 1135030259722092640) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 6936606350433440595976) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 120955809267726) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 1157564759124410560) (lf 90170288537626) (lf 1335443)) (node (lf 29140078370853) (lf 8264952078723155656732) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 999897532962947084) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 8191291192222633558024) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1286285) (lf 3440943) (lf 8781541981979301953572) (lf 1286285)) (node (lf 3959808035) (lf 8265096200508301541416) (lf 3959808035) (lf 3959808035)) (node (lf 1712325) (lf 1062947928685772826) (lf 1712325) (lf 1712325)) (node (lf 69826572574767) (lf 90169349013516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838659603) (lf 3342685) (lf 130855037943876) (lf 5838659603)) (node (lf 93089501971846011145191444) (lf 109963645943866) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 999913472794427443) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 81373390077966) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186389) (lf 6862891440528599253016) (lf 130857453863016) (lf 103914386186389)) (node (lf 1126004373065261234) (lf 114361222750288) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321745) (lf 7305550239107557474312) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527037) (lf 9445777878926756741134) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 8560172040397571784730) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1035937875927810076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 9529876494) (lf 17248559293) (lf 17248559293)) (node (lf 66527500754985) (lf 8707863076682223829000) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1712269) (lf 3178813) (lf 8707863092075386617892) (lf 1712269)) (node (lf 59927477723149) (lf 810742498443296812) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731143) (lf 1062947929356861476) (lf 7449731143) (lf 7449731143)) (node (lf 139654017630382) (lf 7674728317161321299980) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410057) (lf 3539303) (lf 114362497499206) (lf 3825410057)) (node (lf 9002857884217955877012) (lf 9298276011418640646208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 16577790056) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 90169483231246) (lf 2023655) (lf 2023655))) (node (node (lf 2080563215) (lf 8264916047727113371672) (lf 8781713150650979549278) (lf 2080563215)) (node (lf 35738221977629) (lf 891811141637423112) (lf 35738221977629) (lf 35738221977629)) (node (lf 126459139874978) (lf 8559955857719852957704) (lf 126459139874978) (lf 126459139874978)) (node (lf 115457138711701987074490430) (lf 8117306064141126238228) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134560903) (lf 3490067) (lf 127553684439066) (lf 10134560903)) (node (lf 15503581351) (lf 9150611967044938924060) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404100) (lf 936830091722645524) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1049465172316979368) (lf 8559928838321111941132) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 114361826410556) (lf 7748434236364146507923)) (node (lf 7449468943) (lf 9298113870836938735660) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 13153894451) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 114358605185036) (lf 958515) (lf 958515))) (node (node (lf 10404368998033204142098) (lf 3473779) (lf 8707863110767084290118) (lf 10404368998033204142098)) (node (lf 9076653869361316282518) (lf 126457259884646) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232471708) (lf 1044957171353976926) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615707) (lf 8191237152325639897102) (lf 8389615707) (lf 8389615707))) (node (node (lf 999886538786652302) (lf 8486511163792654336024) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665309) (lf 1071931486091722760) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328208785445) (lf 7231862342004387381256) (lf 64328208785445) (lf 64328208785445)) (node (lf 2105473) (lf 8781532965983954173972) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 116061638510497148659564608) (lf 8560280123490093989908) (lf 155655)) (node (lf 303139) (lf 900814493943431196) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 936825693676134412) (lf 4362592303) (lf 4362592303)) (node (lf 9003056068993060733092) (lf 8117450172732132589576) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10268778629) (lf 3408169) (lf 8781496945983028166692) (lf 10268778629)) (node (lf 15637749925) (lf 9297933724652820332584) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035209) (lf 891797393312735258) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148749317144620) (lf 7674539165976971395084) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136316053) (lf 3539285) (lf 9445624786226239815748) (lf 117110136316053)) (node (lf 434227) (lf 9150422829054728552500) (lf 434227) (lf 434227)) (node (lf 1098999269653364932) (lf 999907980940656710) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 8781650055176219508748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 3473791) (lf 9445732879214366670928) (lf 51129237069837)) (node (lf 1531963) (lf 1035953266137808996) (lf 1531963) (lf 1531963)) (node (lf 123160269340830) (lf 76974940848136) (lf 123160269340830) (lf 123160269340830)) (node (lf 114852675792889672121417788) (lf 130851414065166) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 1157563659344150720) (lf 9445471640749164757018) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7084387479601361141788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 1062926485860220940) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 120955406614536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1215997190170861574) (lf 3424565) (lf 8707800041680603316260) (lf 1215997190170861574)) (node (lf 1342130966965354530) (lf 8486529186987256873000) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1810629) (lf 846775147242684452) (lf 1810629) (lf 1810629)) (node (lf 69826438324271) (lf 8707601870102859120652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893319) (lf 3318163) (lf 8707854102468317904964) (lf 10268893319)) (node (lf 103916265447589) (lf 9298185936127558189114) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 1062963873282097232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8707529813608332689422) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 8264843990133075312664) (lf 140753461313646) (lf 121508719730843)) (node (lf 1548349) (lf 630578718045208584) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 8559928836122088685576) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131196) (lf 7231817312605183361044) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 108861986488346) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1144024266984898588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1044913185855266830) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 9445777875628221857800) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1543675923) (lf 3350935) (lf 9445795905419894161444) (lf 1543675923)) (node (lf 15906218149) (lf 9297996777246626889772) (lf 15906218149) (lf 15906218149)) (node (lf 7449731087) (lf 891816092325429308) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202601) (lf 8560172032700990390284) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 828746454143238280) (lf 3244397) (lf 8781587036667273412678) (lf 828746454143238280)) (node (lf 417815) (lf 1135023667752697940) (lf 417815) (lf 417815)) (node (lf 51133398294557) (lf 16577822828) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950943288) (lf 8707601871202370748430) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6375858207) (lf 6862999526919656341528) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311901) (lf 9127223304) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162520133) (lf 6051225685288554807304) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887647) (lf 7231970434992514236436) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 8191345245313766752282) (lf 11208351879)) (node (lf 22542605918217) (lf 1116978477548830748) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 12013699092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 5682263784414951669772) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3162443) (lf 129754989428796) (lf 46731190542357)) (node (lf 16040452263) (lf 9298167914032467279916) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 990899676335603763) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8707800028486463782924) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 3408249) (lf 8781695123058330501190) (lf 102815008792731)) (node (lf 3825639449) (lf 1144050658216755320) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 1062971565836959838) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 9445615749340171108366) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612377) (lf 8264852999531353325596) (lf 2080612377) (lf 2080612377)) (node (lf 139100906021021) (lf 666609714087493644) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474425541) (lf 8117306057544056471560) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808625) (lf 8117459186528457113620) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548883) (lf 141304359002305) (lf 8560289130689348747284) (lf 548883)) (node (lf 15235063971) (lf 9297933718055750565916) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 9395658764) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616163) (lf 8781532959386884407304) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 13490135177) (lf 3162411) (lf 8117450188125295378468) (lf 13490135177)) (node (lf 12416524425) (lf 900825489865179176) (lf 12416524425) (lf 12416524425)) (node (lf 1044949476249747592) (lf 10335182874) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 8559982881516640485388) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309074) (lf 3473751) (lf 8560226106682844512324) (lf 7822230220957885309074)) (node (lf 1482931) (lf 1008916279774150708) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 1062958375723958342) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131061) (lf 9445777877827245113356) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361941) (lf 1008889885857701912) (lf 129757136912476) (lf 6241361941)) (node (lf 67624059232283) (lf 1135043453861691504) (lf 67624059232283) (lf 67624059232283)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 8707854072781503954958) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 8560136011600552755226) (lf 2483134469)) (node (lf 125905424130211) (lf 9150422815860589019164) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575997) (lf 666610813599121422) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266164902) (lf 130851011411976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873598982) (lf 3408183) (lf 127554355527716) (lf 9961593105864873598982)) (node (lf 3020201997) (lf 9150620980841263448104) (lf 3020201997) (lf 3020201997)) (node (lf 1810573) (lf 936838890433151012) (lf 1810573) (lf 1810573)) (node (lf 110621361578709332567638062) (lf 7305757406889440149516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671546503) (lf 3391845) (lf 8707863109667572662340) (lf 10671546503)) (node (lf 103915996881045) (lf 8486511185782886891584) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255152219) (lf 1071971072536854608) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 6936669404126758780942) (lf 16443416757) (lf 16443416757))) (node (node (lf 990878240020267148) (lf 9297870665461944008728) (lf 9445732885811436437596) (lf 990878240020267148)) (node (lf 68723839311931) (lf 639585921863368712) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668560) (lf 6051198663690790535176) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445872510601273245884) (lf 8117261028144852451348) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 114359544709146) (lf 1006706695)) (node (lf 6912532515) (lf 8265105201110486532124) (lf 6912532515) (lf 6912532515)) (node (lf 1459212463387459588) (lf 1062947927880466446) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608659657) (lf 6051171644292049518604) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5570256915) (lf 3547567) (lf 8560172059089269456956) (lf 5570256915)) (node (lf 103915460010125) (lf 1008916279237279788) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 12617441340) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129722695761) (lf 7674737324360576057356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165338624136) (lf 3309935) (lf 129755660517446) (lf 101165338624136)) (node (lf 1515687) (lf 123158725001312) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 999920069864292403) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 7305757407988951777294) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87421577519247) (lf 8265006119719660945432) (lf 87421577519247) (lf 87421577519247)) (node (lf 95507501207548606221221916) (lf 990866692798906376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 59930430971973) (lf 7674539163777948139528) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824383) (lf 8560136008302017871892) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1122313) (lf 3195163) (lf 9445723842328297963546) (lf 1122313)) (node (lf 57728185999369) (lf 9372062967922403770396) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 999897533499818004) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960547) (lf 7674512144379207122956) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 8560280145480326545468) (lf 83418980732527781374738436)) (node (lf 131403384938639) (lf 6862999539014284247086) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 1071964475467087940) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 122055186694156) (lf 2007267) (lf 2007267))) (node (node (lf 86871888846994) (lf 3539321) (lf 122059750096976) (lf 86871888846994)) (node (lf 3825541145) (lf 9150593983432754987092) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451359) (lf 1062977062656868403) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 8560181040999756775438) (lf 2072701) (lf 2072701))) (node (node (lf 6509813785) (lf 900812294920142876) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472861) (lf 806229005090111500) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081112293) (lf 9445471630853560107016) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023743041) (lf 114359142055956) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 8781713109969049321492) (lf 1204357)) (node (lf 29139809902627) (lf 9297942725255005323292) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 990868890009886732) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 147336437276676) (lf 3326251) (lf 9445615761434799013924) (lf 147336437276676)) (node (lf 8560118005452542083208) (lf 1035937876733116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 745539) (lf 990890334647713818) (lf 745539) (lf 745539)) (node (lf 69826572574827) (lf 6936714439023520940044) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 3490139) (lf 120959433146436) (lf 1237015)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 16577593424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 6051198666989325418510) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537050976269) (lf 123152819290179) (lf 129757271130206) (lf 33537050976269)) (node (lf 138001528627387) (lf 135798813253640) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329681) (lf 5682236760618164142088) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719037) (lf 8707863079980758712334) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7674728324857902694426) (lf 4630814725)) (node (lf 125906229469349) (lf 8265006121918684200988) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 806234502782550030) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500755045) (lf 8707854069482969071624) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171597) (lf 3522871) (lf 8191345250811324891172) (lf 1171597)) (node (lf 7315234829) (lf 7084360466799689891884) (lf 7315234829) (lf 7315234829)) (node (lf 6376005711) (lf 990882084149420068) (lf 6376005711) (lf 6376005711)) (node (lf 17047609574) (lf 8560136003903971360780) (lf 17047609574) (lf 17047609574))) (node (node (lf 1253401) (lf 3408231) (lf 9445777908613570691140) (lf 1253401)) (node (lf 6936804533563976614036) (lf 9371954901322555981888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 14764925020) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8559982882616152113166) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 756688307798474776) (lf 8781713149551467921500) (lf 1302559)) (node (lf 33539064438813) (lf 1112479277041090568) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913024035) (lf 7674512142180183867400) (lf 6913024035) (lf 6913024035)) (node (lf 69827243663455) (lf 6936714443421567451156) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1543626759) (lf 3293455) (lf 8707800036183045177370) (lf 1543626759)) (node (lf 15503532199) (lf 9150593952646429409308) (lf 15503532199) (lf 15503532199)) (node (lf 15369576645) (lf 806234503185203220) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899561) (lf 7674485122781442850828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3260741) (lf 108864268189756) (lf 14161191059)) (node (lf 3154436111) (lf 1117002670294368300) (lf 3154436111) (lf 3154436111)) (node (lf 1712329) (lf 1071960072789655603) (lf 1712329) (lf 1712329)) (node (lf 13577312605488510992464) (lf 8560181039900245147660) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738724379) (lf 3482023) (lf 8560280150977884684358) (lf 50031738724379)) (node (lf 1466519) (lf 1035953272043389028) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 1112518865097424988) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 8781496933888400261134) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365592731) (lf 1026930676404617240) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187765) (lf 1062947927477813256) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731139018789) (lf 8559982879317617229832) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106302) (lf 8117450179329202356244) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188972292462395396) (lf 3178785) (lf 8781695098869074690074) (lf 1188972292462395396)) (node (lf 10920940896786378424328) (lf 9298023791147809767454) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035945575462789254) (lf 1062947928283119636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 3244369) (lf 8707908141265799938108) (lf 99516071190675)) (node (lf 12953444521) (lf 109962840637486) (lf 12953444521) (lf 12953444521)) (node (lf 64327672045589) (lf 936857582130823238) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023651) (lf 140746884644876) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 3391869) (lf 140751448047696) (lf 1286173)) (node (lf 12416622745) (lf 1026943867859796064) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186910) (lf 5239505895649074839560) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889492573) (lf 8191291195521168441358) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6510092317) (lf 8486258964412544385052) (lf 6510092317) (lf 6510092317)) (node (lf 139100905906333) (lf 846775145632071692) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 8117414143935113560072) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 8707800032884510294036) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 129752305074196) (lf 155653)) (node (lf 1297089473536049176) (lf 6641602571436743295004) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9298023808193998979228) (lf 891811141905858572) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041039229124) (lf 7305793433487435923464) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13490004103) (lf 3227941) (lf 103365099356196) (lf 13490004103)) (node (lf 15637749927) (lf 8264916056523206393896) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147913) (lf 846761396367941658) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 6936669403027247153164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339658901) (lf 3391829) (lf 8560181070686570725444) (lf 99516339658901)) (node (lf 1581225) (lf 8264979113515059462196) (lf 1581225) (lf 1581225)) (node (lf 121510330671253) (lf 16577511494) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 9445723834631716569100) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 3383707) (lf 9445723872015111913552) (lf 15944730714125)) (node (lf 16711622825) (lf 1144037459111051360) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 7231754255613330292744) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 122055320911886) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 89070240841860) (lf 9482770506747171569856) (lf 8117306067439661121562) (lf 89070240841860)) (node (lf 55528357437477) (lf 8412526031313100505116) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 1044912086343639052) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 8560226073697495678984) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1417357) (lf 3457327) (lf 114360215797796) (lf 1417357)) (node (lf 1342104577880981538) (lf 9298113868637915480104) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1810641) (lf 1071941381091909658) (lf 1810641) (lf 1810641)) (node (lf 62129856700463) (lf 8117306059743079727116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838725143) (lf 3162463) (lf 140750642741316) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 1144024268998164538) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1044949469739221043) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 8117234003248553295886) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230805) (lf 7084252369413516525592) (lf 140753058660456) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 135805256138803) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838173) (lf 7674485120582419595272) (lf 8657838173) (lf 8657838173)) (node (lf 139104664395965) (lf 8781713106670514438158) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 8707745992987516633114) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 109961632677916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 12013649934) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 8781650052977196253192) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1712265) (lf 3195197) (lf 8781650068370359042084) (lf 1712265)) (node (lf 11068532865973856010252) (lf 9297969755648862617644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5302181903) (lf 1071946878650048548) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 107761535320076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 3309929) (lf 8117504250012521594950) (lf 10330428896601853558792)) (node (lf 466995) (lf 9372062987713613070400) (lf 466995) (lf 466995)) (node (lf 53332555817045) (lf 15838576691) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023639) (lf 8117306060842591354894) (lf 2023639) (lf 2023639))) (node (node (lf 6375596055) (lf 774702706307989528) (lf 9445795937305731367006) (lf 6375596055)) (node (lf 68723839311925) (lf 936823494652878856) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 8707529810309797806088) (lf 1876069) (lf 1876069)) (node (lf 141304358985967) (lf 8191093040436098662420) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3522835) (lf 129752707727386) (lf 11208302727)) (node (lf 15503515783) (lf 9298185919634883772444) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 936830094340128788) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8707502790911056789516) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3227975) (lf 120958896275516) (lf 1220629)) (node (lf 61026049777679) (lf 8412724198492798189612) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 13154803780) (lf 5839151123) (lf 5839151123)) (node (lf 1007715) (lf 8117504218126684389388) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501156891) (lf 3506547) (lf 8781650087062056714310) (lf 10404369013426501156891)) (node (lf 1515577) (lf 1117019164847833190) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1112516666208354398) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 8560172033800502018062) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 1008889886931681304) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 1112519958971924488) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 7305649318299359805448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841401) (lf 9445615752638705991700) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 116061638510497148122693696) (lf 8707854076080038838292) (lf 286727)) (node (lf 319523) (lf 7822194192156302082076) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 936847138179645452) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 8191237149027105013768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13490004101) (lf 3424553) (lf 7305793448880598712356) (lf 13490004101)) (node (lf 101716168319113) (lf 8264925063722461151272) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249747652) (lf 891811142845382682) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429788193594314407980) (lf 84671790792716) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117110136348821) (lf 3359063) (lf 114362363281476) (lf 117110136348821)) (node (lf 483379) (lf 9297996781644673400884) (lf 483379) (lf 483379)) (node (lf 990909030104334484) (lf 999907976914124870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 3506559) (lf 8707908152260916215888) (lf 51131384569883)) (node (lf 4228358203) (lf 9150621013826612281444) (lf 4228358203) (lf 4228358203)) (node (lf 139653010940062) (lf 8117197971152999383048) (lf 139653010940062) (lf 139653010940062)) (node (lf 114852675792886373586534460) (lf 140747018862606) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 7231970438291049119770) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 900822190524940316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588751483038) (lf 1071933684510515212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394310) (lf 122054918258696) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1216014782356905990) (lf 3473717) (lf 9445669804630327558180) (lf 1216014782356905990)) (node (lf 1342130966965370914) (lf 1026913081534218280) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1941701) (lf 1112496871106445348) (lf 1941701) (lf 1941701)) (node (lf 69826438291503) (lf 8781388846397831544844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429659287) (lf 3342687) (lf 8781641078763290329156) (lf 14429659287)) (node (lf 103916265447573) (lf 1008916280579457088) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1062963869255565392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8781316789903305113614) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386137229) (lf 702645112269930520) (lf 8560289170271767347292) (lf 103914386137229)) (node (lf 35738222026805) (lf 806221308240166920) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 8707502788712033533960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345000124) (lf 7305604288900155785236) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 8560181047596826542106) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 8265096193911231774748) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 1044933529370951694) (lf 811075) (lf 811075)) (node (lf 13282196226605860044900) (lf 8781713103371979554824) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812111379) (lf 3375425) (lf 7305793462074738245692) (lf 1812111379)) (node (lf 12684992653) (lf 900825490133614636) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 1112497972228702268) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8707745985290935238668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122707067016) (lf 3309933) (lf 9445669823322025230406) (lf 84122707067016)) (node (lf 93696104730989123072213014) (lf 1144030867007455316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 15972810803) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 8781388847497343172622) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52228882915343) (lf 7084360455804573614104) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 12013600776) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520101) (lf 6936669400828223897608) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358887615) (lf 7305757411287486660628) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3326229) (lf 8560280126788628873242) (lf 13355835527)) (node (lf 57727112241161) (lf 1134992876326748188) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 9933086740) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742819) (lf 6051198665889813790732) (lf 7315742819) (lf 7315742819))) (node (node (lf 46732801155093) (lf 3195211) (lf 130854501072956) (lf 46732801155093)) (node (lf 12819226767) (lf 9371954890327439704108) (lf 12819226767) (lf 12819226767)) (node (lf 117661972979858) (lf 990899682174271556) (lf 117661972979858) (lf 117661972979858)) (node (lf 111830139851395718072385586) (lf 8781587004781436207116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102814874558611) (lf 3424633) (lf 9445777909713082318918) (lf 102814874558611)) (node (lf 8120639541) (lf 1144052857240010876) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 1112518865231642718) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 108861181181966) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362330141) (lf 9371657643955939688476) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138605) (lf 806225706555179020) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108474425509) (lf 8191093033839028895752) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808609) (lf 8560181044298291658772) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548899) (lf 141304358969569) (lf 8707863083279293595668) (lf 548899)) (node (lf 15235080355) (lf 6641611578635998052380) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 12013633548) (lf 8523341871) (lf 8523341871)) (node (lf 57731273482311) (lf 9445615746041636225032) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 110512261243017) (lf 3195179) (lf 8191237164420267802660) (lf 110512261243017)) (node (lf 15637881001) (lf 8265006128515753967656) (lf 15637881001) (lf 15637881001)) (node (lf 1044949476249731208) (lf 12013748250) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371768492) (lf 8707556834106585333772) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 8707800059272789360708) (lf 7822230218758660702340)) (node (lf 1532083) (lf 1035937877538422836) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 13959299123) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8781713105571002810380) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878285) (lf 774704902311346204) (lf 130856648556636) (lf 4093878285)) (node (lf 8254873627) (lf 1144050653250650224) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 8781280757807751200776) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 8781641049076476379150) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8707709964190497603610) (lf 4630618117)) (node (lf 125906229436579) (lf 9371783744745506291740) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575993) (lf 806225706689396750) (lf 8657575993) (lf 8657575993)) (node (lf 9076870067985174806694) (lf 140746616209416) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671480967) (lf 3424567) (lf 129753378816036) (lf 10671480967)) (node (lf 7315234853) (lf 1116985074618597416) (lf 7315234853) (lf 7315234853)) (node (lf 1941645) (lf 11006271524) (lf 1941645) (lf 1941645)) (node (lf 110621361578709332299202606) (lf 103363488743436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429708439) (lf 3424613) (lf 8781650085962545086532) (lf 14429708439)) (node (lf 134702859460773) (lf 1008911877164236864) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 1112519963803762768) (lf 6241869851) (lf 6241869851)) (node (lf 2023543) (lf 7231817309306648477710) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 900812294651707416) (lf 8707908158857985982556) (lf 990895282651873420)) (node (lf 33539064504365) (lf 806225706286743560) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589652176) (lf 6936642379230459625480) (lf 140752589652176) (lf 140752589652176)) (node (lf 2089087) (lf 8559982885914686996500) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 8117504225823265783834) (lf 1543577607)) (node (lf 6912598055) (lf 9371909845535072895004) (lf 6912598055) (lf 6912598055)) (node (lf 1459221259480481796) (lf 1112518859862933518) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608659625) (lf 6936615359831718608908) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 8707746011679214305340) (lf 82814444134824463330082835)) (node (lf 130304812884133) (lf 1026930677746794540) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 990895278289027123) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 108861046964236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1269787) (lf 3375473) (lf 130855172161606) (lf 1269787)) (node (lf 1515671) (lf 1117015866312949856) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 1044956066809086003) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 103363622961166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218076311) (lf 864774698855563288) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919622172) (lf 1112510063367127048) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930430971941) (lf 84671522357256) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204578693311) (lf 7305793440084505690132) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 22541666164743) (lf 3277083) (lf 8560289133987883630618) (lf 22541666164743)) (node (lf 10920724715757726105608) (lf 8264898036627138740254) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 126458200129735) (lf 1044933529773604884) (lf 126458200129735) (lf 126458200129735)) (node (lf 8255299691) (lf 81373255860236) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371656237074) (lf 3342667) (lf 8707854098070271393852) (lf 83418980840616371656237074)) (node (lf 131404458745999) (lf 7084360467899201519662) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 1153029268759904324) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 127552744914956) (lf 2007251) (lf 2007251))) (node (node (lf 102265185861787) (lf 3187075) (lf 127557308317776) (lf 102265185861787)) (node (lf 8120639529) (lf 9298167936022699835476) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 1062977063395098728) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 8707754993589701623822) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6510092319) (lf 7822176177757792567324) (lf 6510092319) (lf 6510092319)) (node (lf 103915996946589) (lf 738667308125552652) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132933) (lf 7231970428395444469768) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023611969) (lf 8117504222524730900500) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 9445795896623801139220) (lf 1335429)) (node (lf 55528088969251) (lf 6862999529118679597084) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 990890333708189708) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 8707754990291166740488) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 147337511018500) (lf 3457325) (lf 7674737337554715590692) (lf 147337511018500)) (node (lf 3959808045) (lf 109962437984296) (lf 3959808045) (lf 3959808045)) (node (lf 876611) (lf 999883785980239898) (lf 876611) (lf 876611)) (node (lf 62129856929839) (lf 7231862344203410636812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677910035) (lf 3178845) (lf 122058944790596) (lf 1677910035)) (node (lf 33538930286613) (lf 9298023806540972556346) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 990906273405468723) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564533) (lf 7231790287708884205582) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 1144037459110920259) (lf 130856782774366) (lf 51129237020685)) (node (lf 138001394393243) (lf 135802974158899) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338129) (lf 6051171642093026263048) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653533) (lf 8781650056275731136526) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 107762474844186) (lf 10000343173)) (node (lf 125905424130181) (lf 954873082634993692) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559295) (lf 891811142040076302) (lf 17248559295) (lf 17248559295)) (node (lf 57731273498665) (lf 8781641045777941495816) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171593) (lf 3359035) (lf 8707854084876131860516) (lf 1171593)) (node (lf 33538124849165) (lf 900818893063749676) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 990890335318802468) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 8707709956493916209164) (lf 16040902830) (lf 16040902830))) (node (node (lf 1677910025) (lf 3424615) (lf 8781713136357328388164) (lf 1677910025)) (node (lf 9002857885867424759972) (lf 1116998268758130752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 15570108467) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 8707556835206096961550) (lf 974935) (lf 974935))) (node (node (lf 2080595991) (lf 9150341748868272947224) (lf 9445795936206219739228) (lf 2080595991)) (node (lf 68723570860077) (lf 846751500763291656) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 81372987424776) (lf 15504023779) (lf 15504023779)) (node (lf 69826438225983) (lf 7231862348601457147924) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 8781587012478017601562) (lf 2617368583)) (node (lf 11745419427) (lf 9298167905236374257692) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 882803943187972116) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 78074720927756) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403111059) (lf 3293509) (lf 8117459208518689669180) (lf 10403111059)) (node (lf 7449468967) (lf 1135017068803883052) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 891820490371940420) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161132323242064) (lf 8707754992490189996044) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 50031738740763) (lf 3359091) (lf 8707854103567829532742) (lf 50031738740763)) (node (lf 1564839) (lf 125357748256868) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 1071977664975962163) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1121531563521933496) (lf 7674728318260832927758) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218043535) (lf 109961364242456) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 1112518859460280328) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918533) (lf 8707556831907562078216) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099733975230) (lf 8191237155624174780436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 8781713113267584204826) (lf 9740061028098481635332)) (node (lf 11342766245) (lf 1144024267119116318) (lf 11342766245) (lf 11342766245)) (node (lf 126458200121478) (lf 1062930883906732052) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722712165) (lf 8707529812508821061644) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 117108257235091) (lf 3260753) (lf 8781695117560772362300) (lf 117108257235091)) (node (lf 1433769) (lf 1144024268192858158) (lf 1433769) (lf 1433769)) (node (lf 12544308438262509879364) (lf 1112503470458011718) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 8191345237617185357836) (lf 2023635) (lf 2023635))) (node (node (lf 1946378261) (lf 3416479) (lf 8191345275000580702288) (lf 1946378261)) (node (lf 16711622837) (lf 9298185957018279116896) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 5460866824533992112136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 8560226076996030562318) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6510092313) (lf 756690506821730332) (lf 6510092313) (lf 6510092313)) (node (lf 7084401006900703232156) (lf 846753703746043916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474179749) (lf 8191201120230085984264) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926889525345) (lf 8781587009179482718228) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 286725) (lf 70926084087873) (lf 130851816718356) (lf 286725)) (node (lf 1297089473536032792) (lf 6862963500321660567580) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1564735) (lf 891789700019830796) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 7674728314962298044424) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 92919001325703) (lf 3309861) (lf 8117414159328276348964) (lf 92919001325703)) (node (lf 12416524453) (lf 8486276985408123666472) (lf 12416524453) (lf 12416524453)) (node (lf 114912455598217) (lf 846775146571595802) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722662957) (lf 7231817308207136849932) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190661) (lf 3473749) (lf 8707755023276515573828) (lf 99516071190661)) (node (lf 105564794618024) (lf 8412553066105004310580) (lf 105564794618024) (lf 105564794618024)) (node (lf 134705007206549) (lf 990900781685899334) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 8560289126291302236172) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069845) (lf 3408255) (lf 8560289163674697580624) (lf 51129237069845)) (node (lf 16711622809) (lf 9298276029010826690656) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 7305541231908302716936) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 127552879132686) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 1157564759124213952) (lf 8707601877799440515098) (lf 1089541)) (node (lf 55528894308389) (lf 810733702350274588) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 1062926485121556492) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 8707800026287440527368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 3375413) (lf 8117504231320823922724) (lf 95118293049477)) (node (lf 1342130966160048162) (lf 1008898683024703528) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1941713) (lf 1153006175592538138) (lf 1941713) (lf 1941713)) (node (lf 69826438324327) (lf 8191093036038052151308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893331) (lf 3211615) (lf 8191345268403510935620) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 1008908578629353530) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1044949470746050640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 8191020979543525720078) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 900805697581842456) (lf 130857722298476) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 135805658841139) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838161) (lf 78074452492296) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 9445795893325266255886) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 8781532969282489057306) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1117002669220626460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 9530433550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129454227497) (lf 9445732839631948070920) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 114358739894408) (lf 3277117) (lf 8707908128071660404772) (lf 114358739894408)) (node (lf 12684992677) (lf 7084387488397454164012) (lf 12684992677) (lf 12684992677)) (node (lf 7449862223) (lf 1071946879254511652) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8117450174931155845132) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122774184073) (lf 3178861) (lf 8191291226307494019142) (lf 84122774184073)) (node (lf 516147) (lf 9372081002112122585152) (lf 516147) (lf 516147)) (node (lf 68725987057755) (lf 15839158380) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 8191093037137563779086) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 6641611576436974796824) (lf 8781713156148537688168) (lf 4228112399)) (node (lf 35738221912093) (lf 936823497270362120) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731139264581) (lf 8781316786604770230280) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358985951) (lf 8707601874500905631764) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 130852219371546) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 1035913683719208988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511682) (lf 1112503467102568468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129196200) (lf 8781289767206029213708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46730922074131) (lf 3293511) (lf 122058407919676) (lf 46730922074131)) (node (lf 11142328850567594819598) (lf 1008900882047959084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 13154312260) (lf 14430150867) (lf 14430150867)) (node (lf 1007667) (lf 8191291194421656813580) (lf 1007667) (lf 1007667))) (node (node (lf 10404369013426366930962) (lf 3539315) (lf 9445732873716808532038) (lf 10404369013426366930962)) (node (lf 4362543157) (lf 136352864600176) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034775) (lf 1062971565098647603) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523833435) (lf 8707745986390446866446) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581552459918) (lf 1134990677303492632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399599773) (lf 1152996279987888136) (lf 103916399599773) (lf 103916399599773)) (node (lf 107598678058756990325784612) (lf 7674584199774221926408) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841393) (lf 7674737328758622568468) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 8781641052375011262484) (lf 548871)) (node (lf 811043) (lf 8264916049926136627228) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 936825696293617676) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 8560172030501967134728) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 3457321) (lf 7674728330355460833316) (lf 92919001325701)) (node (lf 128105521160357) (lf 6862999535715749363752) (lf 128105521160357) (lf 128105521160357)) (node (lf 936859236700815496) (lf 936833390257528858) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845590572) (lf 8117261023746805940236) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6641530511650192507012) (lf 3408215) (lf 8117504248913009967172) (lf 6641530511650192507012)) (node (lf 417827) (lf 7822284277342989189172) (lf 417827) (lf 417827)) (node (lf 1098999269653364884) (lf 1112511167039520838) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131109) (lf 8707908114877520871436) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946329101) (lf 3178881) (lf 122060555403356) (lf 1946329101)) (node (lf 4094124059) (lf 1117018059967430756) (lf 4094124059) (lf 4094124059)) (node (lf 1144037465621446814) (lf 8190984947447971807240) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768237) (lf 8191345238716696985614) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 103364428267546) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 8264979100320919928860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 1071955127001006092) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 127552476479496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1216014783430647814) (lf 3522869) (lf 120957285662756) (lf 1216014783430647814)) (node (lf 1417261) (lf 9150611973642008690728) (lf 1417261) (lf 1417261)) (node (lf 1613965) (lf 891811143516471332) (lf 1613965) (lf 1613965)) (node (lf 110621361578709332567834702) (lf 9445471633052583362572) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671546515) (lf 3514795) (lf 9445723865418042146884) (lf 10671546515)) (node (lf 101716973625493) (lf 109964048597056) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 1112518864292118608) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 9445399576558056931342) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 9371648634557661675544) (lf 8707863122861712195676) (lf 121508719730837)) (node (lf 35738222026797) (lf 630578722608611336) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958095056) (lf 8781289765007005958152) (lf 123709958095056) (lf 123709958095056)) (node (lf 9445872513899808129212) (lf 7674539170375017906196) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 8781541976481743814682) (lf 7231862348606289805445)) (node (lf 3154452519) (lf 8412670146501176623132) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 1044913186862333966) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 5460875833932270125068) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5570207763) (lf 3440961) (lf 107764756545596) (lf 5570207763)) (node (lf 15906349229) (lf 8265006130714777223212) (lf 15906349229) (lf 15906349229)) (node (lf 1513271053890756686) (lf 12616958003) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 8781532961585907662860) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101165338640532) (lf 3342701) (lf 120959567364166) (lf 101165338640532)) (node (lf 1515699) (lf 1026943873765376096) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 15973376110) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164280) (lf 9445471634152094990350) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882882575) (lf 810731503327019032) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 990866690986631176) (lf 68723570810925) (lf 68723570810925)) (node (lf 55531981545509) (lf 7231817306008113594376) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358756543) (lf 103364025614356) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 8707854079378573721626) (lf 13355901063)) (node (lf 31338833158153) (lf 1144000075715706908) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 990873288056397844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 6936642381429482881036) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801187861) (lf 3244363) (lf 140750105870396) (lf 46732801187861)) (node (lf 16040583343) (lf 1035922479812231212) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 999906881429028932) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 9445669791436188024844) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 3449251) (lf 9445795924111591833670) (lf 102815008776339)) (node (lf 4362543145) (lf 8412724220483030745172) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 1071978764487606323) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8117459183229922230286) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509813789) (lf 6641584557038233780252) (lf 6509813789) (lf 6509813789)) (node (lf 106115557138589) (lf 666609718650896396) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 8707601867903835865096) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808577) (lf 8707754996888236507156) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969537) (lf 8707908119275567382548) (lf 9518817198302440767492)) (node (lf 1017911383462019235) (lf 900815593455075356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 9396215820) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 108860778528776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 8707745998485074772004) (lf 7379454317793297612932)) (node (lf 15637749897) (lf 1008916278968844328) (lf 15637749897) (lf 15637749897)) (node (lf 745551) (lf 10335739930) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3539287) (lf 8781587035567761784900) (lf 7822230220957683957892)) (node (lf 1466531) (lf 1144024268595511348) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 13960110160) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 9445795892225754628108) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361933) (lf 1008892084880957468) (lf 140752253354076) (lf 6241361933)) (node (lf 94905178124558541550665754) (lf 1144052852273938544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 9445363544462503018504) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 9445723835731228196878) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8781496940485470027802) (lf 2483200005)) (node (lf 99517413531813) (lf 900825489059872796) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705601592) (lf 693632411363393550) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 8191345235418162102280) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3473719) (lf 130852890460196) (lf 11745353871)) (node (lf 4094009357) (lf 900815594528817196) (lf 4094009357) (lf 4094009357)) (node (lf 1062970472298741900) (lf 12013830180) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 110621361574202983892762670) (lf 8117414146134136815628) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642887) (lf 3457381) (lf 8707908145663846449220) (lf 14429642887)) (node (lf 134702859460757) (lf 9150593972437638709312) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376087635) (lf 14764703795) (lf 6376087635) (lf 6376087635)) (node (lf 991351) (lf 84671925010446) (lf 991351) (lf 991351))) (node (node (lf 8117414155484147122316) (lf 8264898033328603856920) (lf 8781695135152958406748) (lf 8117414155484147122316)) (node (lf 33539064504349) (lf 806229004821676040) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 7231790284410349322248) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 8707556838504631844884) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 8191291202118238208026) (lf 2617319431)) (node (lf 11342766243) (lf 8412724189696705167388) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 1071934784626606094) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915977) (lf 7231763265011608305676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3195205) (lf 8781532987974186729532) (lf 10134659219)) (node (lf 1062952877763625100) (lf 1035937877001551916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470445649) (lf 1112516663926652988) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084153425) (lf 8117459182130410602508) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 32437673631771) (lf 3408241) (lf 140750776959046) (lf 32437673631771)) (node (lf 1564851) (lf 1135030264822464608) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 1044956067815817308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284712) (lf 8117414147233648443406) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014032031887) (lf 9298023787849274884120) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714816837451367415836) (lf 999873890375589896) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 64328477483077) (lf 8117261021547782684680) (lf 64328477483077) (lf 64328477483077)) (node (lf 140203773386943) (lf 7674728321559367811092) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740061028098481635332) (lf 3293467) (lf 8707863086577828479002) (lf 9740061028098481635332)) (node (lf 10920940896786378440740) (lf 900814494077648926) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 117661167575174) (lf 1112516661242298388) (lf 117661167575174) (lf 117661167575174)) (node (lf 909419) (lf 8117234002149041668108) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371454885892) (lf 3178833) (lf 8781641074365243818044) (lf 83418980840616371454885892)) (node (lf 1071961176664227982) (lf 900825490267832366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 936857579513495603) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007219) (lf 129751768203276) (lf 2007219) (lf 2007219))) (node (node (lf 102265051635858) (lf 3219847) (lf 129756331606096) (lf 102265051635858)) (node (lf 12953526453) (lf 9298185950421209350228) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186958) (lf 1071984262045827123) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019261) (lf 114358739402766) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4362313753) (lf 8264898035527627112476) (lf 4362313753) (lf 4362313753)) (node (lf 139100905971885) (lf 738667312688955404) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 7305757404690416893960) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590897) (lf 8191291198819703324692) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1204359) (lf 141303956119745) (lf 7231862351899992031258) (lf 1204359)) (node (lf 55528357404707) (lf 7084360458003596869660) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 990868891822161932) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 114358336749576) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 147337511141389) (lf 3359023) (lf 108862657576996) (lf 147337511141389)) (node (lf 7181033517) (lf 1117002670025932840) (lf 7181033517) (lf 7181033517)) (node (lf 876635) (lf 1044919782925033498) (lf 876635) (lf 876635)) (node (lf 62129856897071) (lf 7305649320498383061004) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080579607) (lf 3195229) (lf 127556503011396) (lf 2080579607)) (node (lf 33538661720085) (lf 1008916280176803898) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 990906279244038224) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 7305577264003856629774) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569869) (lf 6346382606463792283672) (lf 140752387571806) (lf 51131384569869)) (node (lf 138001528610971) (lf 108863664611398) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838175) (lf 6936615357632695353352) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 8707908115977032499214) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 8117450182627737239578) (lf 11074084997)) (node (lf 125906229502117) (lf 1008916278163537948) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 891790799531458574) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642343) (lf 9445723832432693313544) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1712271) (lf 3391803) (lf 8781641061171104284708) (lf 1712271)) (node (lf 59927477723173) (lf 8264952087519248678956) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465167) (lf 999897534573559844) (lf 5436465167) (lf 5436465167)) (node (lf 17047609518) (lf 8781496932788888633356) (lf 17047609518) (lf 17047609518))) (node (node (lf 1677893641) (lf 3457383) (lf 9445795923012080205892) (lf 1677893641)) (node (lf 9002857885867424759956) (lf 1135012667536048192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255135771) (lf 15570722920) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 7231862345302922264590) (lf 2040055) (lf 2040055))) (node (node (lf 2080595983) (lf 900814493674995736) (lf 8707908159957497610334) (lf 2080595983)) (node (lf 68723570860061) (lf 846775145363636232) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 8117233999950018412552) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 7674584206371291693076) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3391763) (lf 120956614574106) (lf 4764852231)) (node (lf 15503515811) (lf 9371954881531346681884) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 1112496870032703508) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 8117206980551277395980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 3342661) (lf 8560181066288524214332) (lf 14161207443)) (node (lf 4228243471) (lf 1144024268058640428) (lf 4228243471) (lf 4228243471)) (node (lf 6107603027) (lf 1112497972765573188) (lf 6107603027) (lf 6107603027)) (node (lf 13577380161132323209296) (lf 8781541968785162420236) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 50031738707987) (lf 3391859) (lf 9445723866517553774662) (lf 50031738707987)) (node (lf 1564823) (lf 1117018065336205412) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 1071977665580089436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315186360) (lf 107761669537806) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365592719) (lf 1135017067461705752) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 1071931485487259656) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918501) (lf 8781343808202534502408) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445881518900173848766) (lf 8560172037099036901396) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188972293469052934) (lf 3277089) (lf 9445795899922336022554) (lf 1188972293469052934)) (node (lf 92919941079177) (lf 8486511167091189219358) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 1112518860265586708) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 8781316788803793485836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 3293521) (lf 108864805060676) (lf 99516339626131)) (node (lf 1581231) (lf 1008901981559586862) (lf 1581231) (lf 1581231)) (node (lf 12544308438262509879316) (lf 13288128563) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 8560280119092047478796) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 3441021) (lf 8560280156475442823248) (lf 1946378253)) (node (lf 12953526425) (lf 1035951067114553440) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 5682227753418909384712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 8707800029585975410702) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1297071879068287000) (lf 9150341751067296202780) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808194401697964) (lf 882803942651101196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 8560136001704948105224) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525313) (lf 9445669795834234535956) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 548869) (lf 116061638510497148659695712) (lf 8191345242015231868948) (lf 548869)) (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 1112497969007476748) (lf 4362592315) (lf 4362592315)) (node (lf 8707908163813707907236) (lf 107761266884616) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 110511187370119) (lf 3375401) (lf 8707709969688055742500) (lf 110511187370119)) (node (lf 11342749833) (lf 774711502401011752) (lf 11342749833) (lf 11342749833)) (node (lf 128106595131529) (lf 882803943590625306) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 7305604284502109274124) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117108257235077) (lf 3490133) (lf 8781541999571487998020) (lf 117108257235077)) (node (lf 1466419) (lf 837768494254080052) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1112510067527876678) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 8707863078881247084556) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 3441023) (lf 8781650092559614853200) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 9372063005305799114848) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139653010940118) (lf 7674476113383164837896) (lf 139653010940118) (lf 139653010940118)) (node (lf 114852675792889672658288700) (lf 129751902421006) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 1157564758855778496) (lf 8781388854094412939290) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 9150395794262824747036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 1062947927746248716) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 8781587002582412951560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3391797) (lf 8191291207615796346916) (lf 1171471)) (node (lf 1342130966965370924) (lf 9298167911833444024360) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712269) (lf 846766893926080548) (lf 1712269) (lf 1712269)) (node (lf 61030076833839) (lf 8560027917512914272268) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671562903) (lf 3277151) (lf 8560280149878373056580) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 9298167921729048674362) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 1062963868517138483) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 8559955861018387841038) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 7822122132363240767512) (lf 140753327095916) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 140754065293363) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 8117206978352254140424) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 6936669407425293664276) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 7674737332057157451802) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1135017067730141212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 990890333842407438) (lf 565315) (lf 565315)) (node (lf 66527500738601) (lf 8707908112678497615880) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3309885) (lf 8781713118765142343716) (lf 1204243)) (node (lf 11611185293) (lf 900822191598682156) (lf 11611185293) (lf 11611185293)) (node (lf 6375989263) (lf 882808893070671932) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 8191237151226128269324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 3195245) (lf 8560226107782356140102) (lf 101715094446217)) (node (lf 417831) (lf 1008922878186094676) (lf 417831) (lf 417831)) (node (lf 68725718605909) (lf 15838666860) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621024313) (lf 8560027918612425900046) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6375596047) (lf 900815593186639896) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311917) (lf 1112503466297262088) (lf 68723839311917) (lf 68723839311917)) (node (lf 57731139264549) (lf 9445399573259522048008) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304358985919) (lf 8781388850795878055956) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 140747824168986) (lf 10134610055)) (node (lf 1384489) (lf 9150620974244193681436) (lf 1384489) (lf 1384489)) (node (lf 12027664488512300269574) (lf 9932529684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020815994978472) (lf 9445372553860781031436) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 29139004497941) (lf 3342663) (lf 127555966140476) (lf 29139004497941)) (node (lf 11745419407) (lf 9150593961442522431532) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 16577495108) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8560226075896518934540) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 3252619) (lf 8707908146763358076998) (lf 87421711769747)) (node (lf 3825639465) (lf 139651399532656) (lf 3825639465) (lf 3825639465)) (node (lf 53332690034719) (lf 1062971569863491678) (lf 53332690034719) (lf 53332690034719)) (node (lf 8255135803) (lf 8781532962685419290638) (lf 8255135803) (lf 8255135803))) (node (node (lf 999903581552427150) (lf 7895918118056491204636) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021037) (lf 806222408020246540) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132963) (lf 90169080578056) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 108861583835156) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 9445723839029763080212) (lf 286739)) (node (lf 11208532131) (lf 774704905331245084) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1112503466565697548) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 8707745983091911983112) (lf 1892455) (lf 1892455))) (node (node (lf 11342651529) (lf 3522857) (lf 107763145932836) (lf 11342651529)) (node (lf 128104447385737) (lf 900818892795314216) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 936833392875012122) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484325) (lf 8191048000041778364428) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822122132367603810436) (lf 3424599) (lf 8191291225207982391364) (lf 7822122132367603810436)) (node (lf 417811) (lf 9298023803242437673012) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 1112516664597741638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 8781695091172493295628) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878293) (lf 3309953) (lf 127558113624156) (lf 4093878293)) (node (lf 8254890043) (lf 1117019159479058534) (lf 8254890043) (lf 8254890043)) (node (lf 139652943757470) (lf 8559919828922833928200) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304224768221) (lf 8560280120191559106574) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8117414153830718210074) (lf 1409392645)) (node (lf 99517145063587) (lf 837755300114546716) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575929) (lf 1071933685114978316) (lf 4362575929) (lf 4362575929)) (node (lf 9076843046387410583718) (lf 129751499767816) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1216014783430770703) (lf 3359031) (lf 122056797306916) (lf 1216014783430770703)) (node (lf 4094009381) (lf 1035920280788975656) (lf 4094009381) (lf 4094009381)) (node (lf 1941725) (lf 936838887815667748) (lf 1941725) (lf 1941725)) (node (lf 110620845065368920025317422) (lf 7231970430594467725324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 3375461) (lf 8560289157077627813956) (lf 14429642899)) (node (lf 134702591025317) (lf 1144024269400817728) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869907) (lf 1071971067906097203) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 6051225688587089690638) (lf 16443547829) (lf 16443547829))) (node (node (lf 846763051944411276) (lf 711652311524687896) (lf 8781650099156684619868) (lf 846763051944411276)) (node (lf 35738222026781) (lf 806222407751811080) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 5682263782215928414216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9335178535360133824700) (lf 84672327663636) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3326221) (lf 9445624763136495632410) (lf 1105927)) (node (lf 6912548903) (lf 9298113862040845713436) (lf 6912548903) (lf 6912548903)) (node (lf 1459221260487139394) (lf 1112516660839645198) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835916005) (lf 5682236762817187397644) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3522881) (lf 8117450201319434911804) (lf 1812127763)) (node (lf 15906218125) (lf 9298023798844391161900) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 12617932860) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084186217) (lf 9445615748240659480588) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101165338640520) (lf 3285391) (lf 122059079008326) (lf 101165338640520)) (node (lf 1564857) (lf 1035951073020133472) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 15972884590) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259417144) (lf 7231970431693979353102) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52231030431759) (lf 7822284261949826400280) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570745373) (lf 990890333439754248) (lf 68723570745373) (lf 68723570745373)) (node (lf 64328745951333) (lf 7305604282303086018568) (lf 64328745951333) (lf 64328745951333)) (node (lf 140204578824415) (lf 8117414150532183326740) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13356032135) (lf 3162395) (lf 8781641055673546145818) (lf 13356032135)) (node (lf 57727112224777) (lf 9298275991627431346204) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 990890334245060628) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 7231790286609372577804) (lf 893035) (lf 893035))) (node (node (lf 83417800140907063963435012) (lf 3260747) (lf 8191345264005464424508) (lf 83417800140907063963435012)) (node (lf 16040452239) (lf 1116987273641852972) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 1044942877702815812) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 120955675049996) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759250) (lf 3473785) (lf 120960238452816) (lf 837756402579759250)) (node (lf 8120705081) (lf 1008922872280514644) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451415) (lf 1071978765091717214) (lf 69825364451415) (lf 69825364451415)) (node (lf 139654890217658) (lf 8191246159524894654478) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 4362330137) (lf 6862945485923151052828) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472885) (lf 693631311851765772) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 8781388844198808289288) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023743073) (lf 9445624759837960749076) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 8781695095570539806740) (lf 1106053)) (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 16577036300) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 8117459179931387346952) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3309867) (lf 8781532974780047196196) (lf 1155085)) (node (lf 128105521160329) (lf 1026930677478359080) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 990876586591281178) (lf 876623) (lf 876623)) (node (lf 62129856929895) (lf 9445426597056309575692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309060) (lf 3359067) (lf 9445669822222513602628) (lf 7822230220957885309060)) (node (lf 1466515) (lf 1008905280094470196) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 13959618640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 5682263785514463297550) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624093) (lf 1008911876090257472) (lf 127558247841886) (lf 6241624093)) (node (lf 105016045559963) (lf 9372081032898448162936) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338141) (lf 5460875831733246869512) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 8560289127390813863950) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 7305793443383040573466) (lf 4630683653)) (node (lf 99517145063557) (lf 7822284264148849655836) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575613) (lf 806229005224329230) (lf 12953575613) (lf 12953575613)) (node (lf 62129454243941) (lf 8560280116893024223240) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95668115988614) (lf 3506487) (lf 140748495257636) (lf 95668115988614)) (node (lf 7315365933) (lf 6862999537914772619308) (lf 7315365933) (lf 7315365933)) (node (lf 5436465223) (lf 11006828580) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 8191201122429109239820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 8781695121958818873412) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 9298167925027583557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255168603) (lf 14765416540) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 8191048001141289992206) (lf 1040503) (lf 1040503))) (node (node (lf 990895282651824268) (lf 8412471985918548705304) (lf 9445777921807710224476) (lf 990895282651824268)) (node (lf 68723570860085) (lf 806234502379896840) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726655) (lf 9445426601454356086804) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4764803079) (lf 3260687) (lf 8560226083593100328986) (lf 4764803079)) (node (lf 11342766215) (lf 1008892085954936860) (lf 11342766215) (lf 11342766215)) (node (lf 14295834821) (lf 806229005626982420) (lf 14295834821) (lf 14295834821)) (node (lf 136904835915945) (lf 7305550241306580729868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3227973) (lf 9445615774628938547260) (lf 10403094675)) (node (lf 1433647) (lf 109962706419756) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1062952878165819452) (lf 15101206729) (lf 15101206729)) (node (lf 13577380161132323242088) (lf 8191246158425383026700) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 50029859676187) (lf 3441009) (lf 8191345269503022563398) (lf 50029859676187)) (node (lf 1466535) (lf 1144037464077221984) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 1112516666074136668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360888) (lf 8560136005003482988558) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076303) (lf 1008916277895102488) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899516968988) (lf 999897532694511624) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328477483045) (lf 8191047997842755108872) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445881521099734106334) (lf 107762072190996) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188963496369373188) (lf 3326235) (lf 8707908122574102265882) (lf 1188963496369373188)) (node (lf 10920940896786378440712) (lf 864777997390446622) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 126457260597382) (lf 1062930883168067604) (lf 126457260597382) (lf 126457260597382)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 83418980840616371656237060) (lf 3211601) (lf 8560289152679581302844) (lf 83418980840616371656237060)) (node (lf 1433773) (lf 1008916279371497518) (lf 1433773) (lf 1433773)) (node (lf 51132995510293) (lf 936857586157355078) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 130851279847436) (lf 2056439) (lf 2056439))) (node (node (lf 102265185853586) (lf 3375485) (lf 130855843250256) (lf 102265185853586)) (node (lf 12416622761) (lf 1008923971792142422) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 1153049056546455603) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727731888189) (lf 8117504219226196017166) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6509797401) (lf 8412471988117571960860) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971869) (lf 846753699786547212) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705812644037) (lf 103363220307976) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590881) (lf 8560226080294565445652) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1335431) (lf 1157564759124410592) (lf 7674584209669826576410) (lf 1335431)) (node (lf 55528894275619) (lf 900818891990007836) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 999876089398845452) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 8117504215927661133832) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206988891270258692) (lf 3408175) (lf 8707755005684329529380) (lf 1206988891270258692)) (node (lf 7181131821) (lf 1144024267790204968) (lf 7181131821) (lf 7181131821)) (node (lf 1486246157188972610) (lf 1112516661644951578) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574799) (lf 7674584201973245181964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838675991) (lf 3277149) (lf 129755526299716) (lf 5838675991)) (node (lf 64325524299797) (lf 1035937877941076026) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631495) (lf 990906275217506384) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 7674512145478718750734) (lf 16980582645) (lf 16980582645))) (node (node (lf 86322065875085) (lf 6641530511643681980440) (lf 129757942218856) (lf 86322065875085)) (node (lf 855787295844221082) (lf 135803645329459) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 7231763262812585050120) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 8781695092272004923406) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 8191237158922709663770) (lf 13221568645)) (node (lf 125906229436549) (lf 1026930676673052700) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 1112497969141694478) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129454243881) (lf 8560289124092278980616) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155209) (lf 3522875) (lf 9445723847825856102436) (lf 1155209)) (node (lf 59926403915789) (lf 8412526040109193527340) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 1044925280483172388) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 7305793435686459179020) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410069) (lf 3506535) (lf 9445804930211334963268) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 1144019866925006912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961242) (lf 15570231400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089207) (lf 7674584203072756809742) (lf 2089207) (lf 2089207))) (node (node (lf 6375596059) (lf 7822194189957278826520) (lf 8781695136252470034526) (lf 6375596059)) (node (lf 35738221977645) (lf 882803942382665736) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634616894) (lf 90169885884436) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764917767) (lf 3473683) (lf 122056126218266) (lf 4764917767)) (node (lf 11745419399) (lf 1026906484464451612) (lf 11745419399) (lf 11745419399)) (node (lf 15369674949) (lf 891811142442729492) (lf 15369674949) (lf 15369674949)) (node (lf 1117020816129425576) (lf 8190993956846249820172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161240211) (lf 3162439) (lf 8781541995173441486908) (lf 14161240211)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 936856482619195460) (lf 5704933395) (lf 5704933395)) (node (lf 1007733) (lf 9445624755439914237964) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 8560289158177139441734) (lf 10404224882845128286226)) (node (lf 1368215) (lf 1144039663100477540) (lf 1368215) (lf 1368215)) (node (lf 15101304989) (lf 1153042459476590643) (lf 15101304989) (lf 15101304989)) (node (lf 8523849851) (lf 8117450176030667472910) (lf 8523849851) (lf 8523849851))) (node (node (lf 855771350710796430) (lf 1144024266716463128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 1071955126732570632) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 9445426594857286320136) (lf 59930162274341) (lf 59930162274341)) (node (lf 9408965512754617893054) (lf 8707745989688981749780) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188972293469052932) (lf 3326241) (lf 7231970443788607258660) (lf 1188972293469052932)) (node (lf 128104447402149) (lf 1008893185466564638) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 738675004706947098) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712109) (lf 9445399575458545303564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117108525670547) (lf 3342673) (lf 8117459212916736180292) (lf 117108525670547)) (node (lf 1417385) (lf 7084387492795500675124) (lf 1417385) (lf 1417385)) (node (lf 121510330785941) (lf 13289021510) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 8707854071681992327180) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 3539325) (lf 8707854109065387671632) (lf 4093878299)) (node (lf 16711688377) (lf 1117015860944175200) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 6051162634893771505672) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 8781587005880947834894) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1297089471254331416) (lf 9297915703657241051164) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401632412) (lf 1112496869495832588) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 8707709954294892953608) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926621089889) (lf 120956211920916) (lf 70926621089889) (lf 70926621089889)))))))
set_option maxRecDepth 524288 in
private def p41756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65c74653278b461562992c753104d24ee4b6893aa647059400782a8a6431394384495d92ba1baa98fc01f04894c760bf8e88a637170c3445319806617449085317923a23da4a3c94712ea23da432c83f00ff25d4432407d80fe000403e5281a44617449405315824e2e3a989c84b10fa0812988c0f510cf259c433530f81960592986c97311a5243e4b6890e87430c4c1d0486f90de25cc43c530b870a0d8243fc8c910fd4c261968360a60f458c8a484c52289458e25d84b922c54c1609e8029019603ba981c139021d4c063e486bca5ff1c7c3d752fd8ed60e82461c975118523061e9889112e6230297dc5950ab14be69128944a5ef051c1b05287892a4a1a97ac4ed022523164a788c4909f232442752f38f861af243ec94f10f924764ba891c8a4f1d0c29352f1a43a1562977c7c925db169c2c552eb897a3daa974c1970ab14b8601392e0a5cf064c04e52e581ae05c2971c02701354b8624b92c0a5bf1d0c39f858ea5bb1d0c39f8586a5b7188435d52d98516025296ac099108a211c4b9897510de20fc0b0800900f14a1694285a125aa12a496bc5a523294b562d2928522454b4e18c8246a5a3009c03c52cf82fa4acc065927e90e7253c43952b78b423bba942c4bd0b424a1495b52cd807e02523ccc7910f321c22965c06508fe11da95bcf8109523d72942c591256e4a143e4858b016a1af295dc5d3211d4a1625d85a1257612a48c9494b928a252c4b9892910de213494252c1a586026a95bd2c1256d4b1e3c092c6a593012408752c78582067434591e101394b1618b831500454b0e8f0868aa58312a425c92bf8b42463295ec62108fa11da95dc4bb22414ae63e4881ea56f12e488d52b591fe248426784950aad49ee019927a852f0a5c0a38094a56700bc0c68098a563093c8e352af8b421352956c02f013e478434452ab9252252a954c04b08c14a9e1c0814ea54b04bc29252558e7e108c92a47db8e7e1f6a951c0d700454a86188810306f20cf294fc20923bd4a7603b885190a225cc41e48f391e6127a94dc8d511ed4a66019929781364a562679293909e232447f47598e7a1d62948c09b109201e4420c96710814a3e4ba8946a4071cf4901528d870a480a1cac30b07294a2e1a9834f03bd26064c18980a51314e40e58160a50f032c0b052858132000c0b0528390a623564ba88d4a5032524229527f82c249f68f38844a4f702642289279909e232446e527791c6259c42a5275924625cc47a48cf919e23444bf48a992da22a2939c0eb064922ee4c188ba8bcf179c38452518e7a0e0c92852718e7a19643ab526f8e7a4942936c6ff0f5547de21386ba915b09d41a591f7110d20e641c88ac864b0c24192526b8e7e1da43eb490392f6240a934c17b03223a32933c31107de0dd4395833c911b2564446496b919a25b44b5434186220d02932c88d12b225ba931c31106ea0cf20f2c17d1f4d07860f0835d03c949860ff884712ea21ea92fc72b0f55497639587690f55496e41c88cea4b341ac0be8efc927b16ec30149119222256449e495b8e7a1c941bd8756907720ec4ad86ea90db229c43652578b7618ba453c97b114d49563b687daa3f30d9c184826f04d647e419348af907622bc1a55253919a222e4b6888a926f260c49b51ffa3fe476a928c71f0ead493e3808360a49b1cbc19f524b86261cfc3b6870886770c4419d433f86220cfa924c22304e9491e49b8983110d491615c866f0d15242e4c1890aa4871da43ec5241841e0992434c94f10d11ec618983a10dee0d8219cc31106711eb63d886ef0f590e96189876b074948fe3a1812b09ca14921cfc313073d48f639487aea4571cf4915460d8e8209742df862c8c0f1bbc37f850c82a3181c378860c829705441a9814aa4772ce45c18801170d2e4659d8b910fce2e4a91cc72d0c0548de40b841d0fb5250e221843b06c120d641a89429293252446bc96711ad146e39d851a8ebb0dfc3ae451185ca0d2c450896d1165142e28586f30a21262637786ff0a111f0639b84130f820b944c488a392b2228a91ac381246704ac0a75231862e04b48eb522f84b218c2916c3850eb948ae1c2875aa45309842dd862c8eab1c843aa52278266161421485250dfe1f6a912c9731121224e22385d1005a114a417c82f11260a92911c5d10d1148861ba8444a43f212c90ec94f123d486e22385df08a5486622385df0072114a90bc02b0ba609bc114521585c202b2909c02b04de01e244bc835112d484622988339066235a907c039088e114c116920d91b622164948884a417478c152520992ea224a903c0ad23c7478c44951df8062477c04d520580ae01e2901c71f0eb1480628b91ff8dd624348fec97b12b920ce41988490135237e4b988dea3f70c8c8fcc34b114a47de4c188aea3eb04f40ff51f3912225cc42251f180ba02b28ecc4290ed247628f7c497054947b605691eb908a47a64b98850a3cf25cc43751e590e2478e4ba8852a3c3252c494884ca3bf08a4441c84912ce220a8eec5d30d11476e26d8516a3b31cfc2c1880f0fb5475e3a0825906c14756211876d0745473e38c8685239d474e118823b00452e3e1be814e956709843194ab195662e3c3228ab0956718dc31d8ab2a3a3096431651cf8c6e16d42f151cd825614928e5c29305060d828e4c365075610d28e3c5b50c35) (ReplayFast.packedGroup 6 0x506e1178022a8330434398810ea82f130430a8464a82b026ca09d27908a55046429940f908e026aa06c241048a17f419e540b88d20b5c30786baa8130ac4a03c67504124e4aa02c84f11e5500e33a88b2a80319d445b53ff8b86114a9fec8b712494fee1338078a7c3131c9f053f98422187c2e053f786f61d629fac0d909d54fce0108244a6bf4d7c19e411788d249dc8f84111822e006408853f1a662026a9f7c9391246178a9f6c2c90512011c1228021021d4fae20f892ca7d34f8c04c53e7a66202629f2c19b09ee49ea9dcd3b925c54f8e424884100ed4f860e580aaa7bf1e5c3844979909a211444b91e912f14f7600580aca7b713dc22853d990a6211c04e53d790564f4a9ead22527a7211404f53d19052209c3efc7690fbd17c6211876d0fbd179e2f885e6a79f16ec31653cd8bc624d447651efa3de4c1a9e5c80d0f554f2626482e1260d4f1e8f982a4a78b21cc24f53c38a6605929e0c52d0aad4efe4278098a77b237c46953bb8bb2114a9dcc0332682088c2295369840e4da29dbc7290f554ed646f883ca767177c104868d25f20a929d8c7c90b0d04c6096813100454ebe8f480aaa75b21cc42b80aaa757482c05853a984120a929d3c62108e54e962e9864ca747019401153a1a47e11d29cfd36d08a54e76152939b913223ca98cc21126314e664988938a72f191403c53958dfe149a9c9c2e105494e46289846ca71f14b4479538d80d60b5c05b538b841e008a9c4c53302c54e1e2808708a70b066c017809ea7070cb49ab53818d164dfe24e8558a6fb17bc3008708a6f713dc22a53798e42193c2dd8604a6eb479c299937502c1261e4318986a6ef479c299816526eb0044459530f8a664c3a9b9c61508d1239623486af12a223929b8c60f0f661ab29adc02701314d5629c8182a6a3014405553198bd618742e0421f843e20aa983c05101594bf603580b6a563035c08752a58136484600080aca3db162c8edc76d08460e828e4c1cb2512471e00480aaa2c70084086498f8c4211da148c06b25790a06140829106c1260e02891ec92f722e427986ea92f302b400582a492eb009c9aa4973824e053a4b6c0332421060e017818292cf12dc9a64965896e13424b1c44726312586223935a852f00ec14b495f8e724ac24aec739238d186e39c861a88a3111c2284455888e1152227c447089d114e22384528a3b1cec28e45178e76145a4acc73b23b51d2e39a874a8e9f1cd43a747498e6a1d223a6c7350e99146639d85188f7f1cdc3df47bd8e6e1ef2236c44908d91196224846488d711242354469889211a2190c30906410c8e1848322864f0c2419344678892119a499c407239124b618992fc91a34c1c25b916290bb234442e48bf91a222fa447c8d1111d23be4b688ee90c725b443148c992da24ca41bc8c9106d2266464889890ef232443b486b919221aa42dc8c910b522de4ba88b6802b25d400a488192ea2202475c92d11d521864968860922724b44894907925a241a49ac9591269226e4ac889a926325ec4ae482d92f620b2494c97b12f1248e4bd8930917b25ec45e453f930614fa44ec98311392466494898e918f24a4463483192ce20c2471c96711c522ce4b988b2905725cc415491792e6248a375c9650dd523c64b186ea91df257c37548ed92c21baa29fc9170a7d23ae48c853e893f23bc24f48e991da127a45bc8eb093d22d6478849e916723a424f434b916e0d2a458c8b50695218e459834a90bf22c41a540d390be034a430c86101a5217643180d2905b21740694015905a005241bc837002920c64188014905720ac00a528d888e17440169350a3e3130c8f8527f8e7a4a32938c4e92549490e39f9242a4af0e0c93852378e82495a917c73f246d489e39f9226a45b1cf491647558e7a1d523aec73d0eb948a63a09228a3a31d0491747d78e7e1f5a1d3c313074d1f7e39f87de8fb31cfc3ec475b8e7a1d6a3abc73d0ead1f7639f87dc81c30c5c070433d86220cf2317c7410c5d2ace3a08ab28c671d04319462b8e8218aa8e6c74123a118b63a0862c8c631d043184215862a08524a7c743239914ae3a1852a8a4b1d0c29245298e8614a2493c94f124d060e0c180cb24fe027a9b7c62904c94db646a883ea6d7187c38453698b8609129b3c2e7248125464948950a6cb17a42fb8708a55b19bc15c92aca6c71ed43584219843203ba9b0c2ef0d754d7e0238244a6bb0174224883f10a6238403b8079015602b4233811f082209349aa535b80660afc2ef9210a6af01849ab53598c1e19829abc06306c14d56968807726a70dc44565247a48e09d29a8c453269f2524344534980664d229a6c02726914d2e47f807710872324421534989a24d1e47b884701314d1624a93438f0215629a0c05725a147f61a586eb23fa22c2125c28d06c1090e125801b04854cfe0e88360a60f4c1c25f84c1230d4c760c9931ca67b225c43a48b98696234445c52ff904a4bfc413487192ea21c299dc19702fe414a99cc02102254cde2468660a66b00f4147824aa66740bc74181811d6940be0be8195205d4cc641f884792ea211a86bd0cf0ef2435a8eac31323a9247e48f894f11b14cbe27b8f20a65b4cb477d818b1d1d4cb60c3819d20d14c363c0868aa5ab009c96a4891a61a2242995c7cb05e61af21d1c31308420e8a994c19302fe)) (q (ReplayFast.packedGroup 6 0x4a22ad6c0470222043c18894deab57258c8b955a9a6ae02525aed5a916ba2d6c3238b6496bb19143248b5cab532a6c54e8643152d569e33484bb11654ebe02893af108956964bc809cab4706e4289857c864f0f541e98365064d56860dc8588ab3f06242998160ab3b066cabe959ba43e155aaccd51511ee23549ed55978b424d12acac52d097222daac9d2932ae95646424884711ae23dc22884cf09da16442b0558f80ba11a2a21c17b2885560642391e92b020262ac6c76b0745562e019952aa5e34bc424f52c3a586027aac4c05d08cd561e228891f0aad561694984d2ab07051c195810c90b3213442c809b2b030004055557f8cde0aa2abec02f03360262abdc05708cd55e694d8450aaef0624abac033013121b644688ec82870c9c4368142aae71f743eb834f0dde1d62917c57f245e1bfc4a7425b80464b1412d83608f7b104c3de5571802e007c124556f890601944c754ff8062174ca7f496d888e25b2ab6c3f725410e8e0b483a2a51b224c94688d7092e23e4268556b897a1344ab4d51b0159559e3b487daa5f714b497d5565839614e4a7280aaa8d3212442388d7243651a4229556380620afc04d5561a6e6557e0008098aabb12ec36584d0a9971124a65555b8f921afaaacc0572aaf4dcc365897daa0a2592445c88b12f955563da8b82aaa706549a39514aaa3167caa7c6cd099955368f594b6aa970e241535549861e005249dc6d712ae24ec48795478c361b9c28b55458416094c152554384125506106820b124551a602b883f11c201dc03c846906e251a2a9fc8412605532602b852d299154f6112832304ea22ae44688aaa95f52bc972492384ea248c2f1553b80ae4f9c0168447107e238447b807708ce133c09d859b03ee026493d884928ce235c38c8452aa730b5c8f8492392462222a9bc68508a554d62d393b0a84f00a4a1353878a0e4e1aa99c19f25c954c6a96952fa5265452a96c0272a57065404c5529aa22133aa93d3af107952fe90488470cde0ae404d8005297e05d20acd209108e19bc15c88b7013a026c0ac800505514fb62fa93ecaa4b1cf432f53d7856208249eb552390622122a90d1eb2791547e2d081bd2a3b12f4a8c84ceaa37216c47f551991ea47a49a85517837a02aaa8ac5a1099d544e3689512a9974dcc33494caaa2700aca1889652a23210c47f550f802a5436416885eaa0719bc3688057096e259447b88f511f24a3c46f88410d1253c6a78846892cf12dca818966a53f0ac494f550b84de0ac48ef550980ae4f9e01393e6aa0f24b40bb4229909a211444288df08d218fc31b8228aa03082411454fd896e009ca7e940f2a01541647188f8aa03015c41f88e12a01540e02b8099108a212446f88412a0311a431f9340a9ff1a248f0809aa9fb009ca7dc96529f34a4c04d54f78a6622daa7ac9150a2d53ce017809aa9e318ec90252d9828e4b62a77c62506c153b601c8891243548369068452a9d70de40a654e9a3d25332a73c8d508a1539642d88f2a9c700b4261935125074a0c22954e183ae4b92a63c72f298d537e06a8360a9bb114c46d88dd110a210c114800b00f14f169e28164a9b704e408954d9a41a08a2a6bc02301fa0922a6ac40f0a2150062609400a9a7210c03c54d191aa114aa67c66f1165533602e84c30155532e47188e8a60700b4228930300ed5326298852f005a119c03b811f29914c0e2769302a9931144229846708d213d42da9200a98f08f419d54c58cde22daa61c5770a2611d2a60c66f054952fe1c482a8a86705d4a198170a97b13dc9ed94bb923e4f02a5cc7790b461572a5bc2e123e1222e4458276a96b2244229486991b22374434884301e303c40048076a967032ca3e54b180a200dca13936d27b552be2108174a7b700dc9ed54ad837207faa55c4e50a194eae17093aaa89b071c2cb944ca953015c0149373276a509aa53d21d093d52969e0943f10b62482a51d40723c647c2a21c02900a2509c41f883d10e247a4a2154a1837a4d42a4fc25d0b7e0852a4ec8472565526e26288b2a9330de419e5497883e0e82a4ac0b72927076c0ee8360a92313a429353c18b2e4f02a47c1a3291b035c0ba548b907e5226423935aa90f06e405b548581b2520e28f84eaa90304e40ff547f8466008a45fc395117e1baaa3ec1bf0a72058210cc21910554f9e0c693e7284d51ee33a82a4a8f3019c0348360a6e713049b9547783aa4cfaa3ac17503aa24b2a39c53b0a7a51c627e946f920e23c2a36c4db0b6a13f4a35c5e3126a2412a34c24f248e257aa33c4db0a2e13f4481890ca8cb476c2c754639172245428b89590a5e155a437c86f03fd5186280937ca8bf14cc0de93ad02c1517600f8246a8b722bc4438276a8b319bc15c82a923e60272a2bc7c90b6551560a0945391722452a28d1e3015d513e0dc80aaa89b50fc0ff944b90fa215a958c1a32561512601e82870129511e0a28360a88b01bc1b0543f898e50faa21c1bd250e02aaa20c0cb01e150fe0e380aaa87b10841d0543b80ba130c0de817d287302ac8f58098a86f19a434e8688a86b05d4a19c421125950c61379204a85f0ae44b1542d821e0454093942b86f2053aa14c05100ed504ea098098a84f04f403b542588d249dc05554238c421982a10d27926f5507e434884aa83b1e6c901421f843e03d29fbc72527ed) (q (ReplayFast.packedGroup 6 0x4fdc333550b8a5a1562981c1a3260525de10485d92a151e1e41d89770f0d52ce0bd94b2ade7013c98156f1833e035c98156ef892a133a435c5a1005a13dc09e8191256a210c43580f0a88305eca2056ed80ae509ab75c4bb0d8e1342b74c4490a5a12fc45940ed8aae12e490e80ecadcf131ca6156e584de00acb2f5519897a5464a8a54d9a9b2114ab71c59b099d4ed60e384c70b2e14b49da56e182e605dc06b81b6adbf12f4a8a54d3a9a62372b6ec52d29354a062239280adb71b444b243e787ce4faa9e2c38d0cea4f12b6cc0d702dd5b5e037938aadab182425586048a1f117c30184af0a1d5b4e095814cada31f7492a841d07fd5b3e3b18786ad9b1c4c3b186830f095b2e38d8324a6674ca499956c98ad6048ab63c731021252623a7c3730c921d3ab62c2b1218d5b0e38586490e915b061268274ad7f0dd4b5ec72b067522ee40d837f24051c4645d839486d71c441b556bb850e0912b5ccf1505663ab2b5bc76307295ad621387dcad671d7c3df56b1883e1af2b57c4bd275f4ebc9ad56ad8e4248aab55d22523ce0a9c151849d001e0592a28c4c928a2501a441c88304595aa615882b921655276a4e88f6ad4f0d7c17a505f838e417aa45c02700a2522c03c56a586ee1cbc11c833ead47170ca0956a18c8a504ab4fc481131d5a66392969880b3016402d8862ad3b106c22251ef908a47a4426889723dd5a6e1bd833cad330dec3ad569786f61c9419d540b8986502a462c187071a027c1ea88c510955a5609e80eead2705f40ca905c9f5f05f40c68faead2301449f1809aad1f00c4b46c2b1252d5a2e4a3868aad1306f40df8f82ad0f0ae404f56858e4648aa9dad3b50aed24ae42d892aad07065404e5681807a0ca41458240acff09fcb3ec62524811e8e3d18708acf718a41b056798b42134a8fac19123e959de2168402aceb1e3c384565d80ae59744b2567386f20ce296cc03d25b11ace03588fd0d66254424e86acace30e34154566f80ba4dcab36c38d0cea4ddab35d3170ab159a602c81c10155549ea938076a1a73b2c15a90d2a8335064284810eaccf06e42168200a63f005c98f5665803e183423b5431805650c2b31c4c12c55598603284768c5716ec31553b59256216c055407ba76a01eab2fc4bd00a21344b2ed51100f1481629981bd02c5126e02b9205276a4dca24cc4990022126cb2c838d10ea596e44b82a8acb30e340c58164acaf0cc4120565583425382b29c27d041e0902b28c0d5028a044ab27d21f0139582e33a960aac9b17f42f68708ac975614abe46b391fa23d44a889170af615d40dc8513016e11ec16b860f0d6559262c996478972134ab22c4bb097244caa9dc4b72a75590e01f8460ac831e0433492c2ac7f07149a854f1805a23dc47a88f911aa237c42094f108a558f625d86c709a556262619588ac7712ec26853cd8cd219cc9e65639ab7e573aa05c05d23d2237ca0580ac86670914121821106661c22b1bc66f056e0e3424f88b510e6225c0b2800f2afd486e01c921b11b6225c95585df04120acc337920f2afe1a3418c83890ee21002b1ac53303020582b19c1970b2e14b49a156318326027ab17c9470d1158b60168450ab4300cc22854c38a5a245c8f48597287e071c02794c2ab13237c8f4805d2b1202ac28995a0aa8b55144ae562b80ae11a2b14c7710d0d589e24b82bf0d1158960998524ac4717d43495621832a4efe2ac93bf1241587e28f80df09d51ca6394850cac3b49f404c561b8712586616b82aaac2f472c1b09615887a0c12b09c79d0d25566eacd809cac230a94a6ad4d50551048e091895886d70dac3a5544580da5112b07c02f01324a4c4b2560d83ae05dab05c7b50d59582621883d6ac0f1b5426a560580a24f9ab01c0910295580602884bd2a5354a403b55ff8982119aafec0210036044a99cc04726720922afdc091029d2c3626d84fc946f106caf949cf874205d2076c8fb099d039e51b80ed01d2039a4e5d2950131039e0738b0c81db03b44d1485180a212f49a888512bb503b64e580ed139d57e60be9574abef01ac23a55f58246519aaf9c37d088957c61ae834f029d57be00b945ca87b05d4a1e8170abdb011c08995eb8042091aaf4c4c32b1128de4d18a1d01d628daaf3c4bd099d579615d809eabc71e943d18602abc306b408855df8e1e1d2a5b1cb631e7a3d1c2e88f4896c72d8c2ec85df1f392d8e7b285d31ec5041e23b852681f7041c07d8022958b0f141e583b915fd2ae656283b514060eac50343b5958a0ebc1da8ab8953b2d8c54e863d15315776028952700f143e615c82b521f12b3e292847a958b281455b83c115892b26aee8acf15860eac56455ddabba2b141db8ab8abbb0ec41e18ab6ab8b00b49cf95da82530424ae241258252049401155db805a01daaecc0330135575e25e80acabab12f4028929da53a02b2ae9c5df0ba63b228e4d1e723d2131c8e455d1908e23dc26855cf8ba2114aa09c033282557360978022ab97189c23d55c990e6212c04f55c78e821cfc36055c58e620cfa753cea70bbe3c32ae1c4bd015d570625e84d0ab7f4a6c26855bd806e1142addc4d1006e55e24bfc83912fd29963208a6496c7192431f8b62ab7300cc4198450ab6f1d0439f86b8ab6b014403c55b380da11daad8c0512ad556be023810ca51319543ad51e5a3ca) (ReplayFast.packedGroup 6 0xa641a983770692078c28e86e987fa05a4201451d8f3a559a1a4cbc90d2a0d141a38659017a490c9b08259138a0b94450890f2e960a641bb81b9095e1af4374834906160c242b181d70b0a289c6448b0108c614724e2d74b05320e041bb830306160c245798af1138a289c0fa81691425490e05e86592e9600cc16b82ef016a329c6b68d750b8619d4a5a4d7580661a4c3d2879d1aee02644268847112e23dca43955d09765d54b3c8d529adb2f746ba89771985357e3a09524994f00cc6534ba797322e7c5d28b9b174e32fe366965c8cb3196405e974b197e17d434987711abe2eee2578bba99b302d418283752d392eee185830900664f549068099109a225c4638bbb2e8e33626afc5f50d260a24121872b05de12bc35e83050ed220443d54cbf8cb200cc65f8ca7994e0ad40c9809b2e222134b958cc2994f0c2c186803319b2329c33a82b12e69346e0dc830f061600cc9ea920d013221344228847112e479c47b815f1a362eee25d8bbb2a625cdc6694bbbae6e2eea65fc659088e0bbc65f8c83816e0074027952302f205f40c98171190532fe9b086230c420bbc35e95b70cb202f4257842903720c1c185830900664834644809903ae07444258361239621f4182842d12860dfc1ba820124aa2c245838ab70ffe0ad48764659997e19642fa82890d26356e12183ef0609354631093608cb332fc32c84af088e34be6bb95230cb7013c05b4659895e02cc9298cbf017a34bc3ce84410d260c1432d86590506473441084770e7e490a697c1b9061e0c2c0198cb9013221344228847112e479c47b815f1a365d4ca434d1b9a5e356c65181d72df235b265cc1792eb606540eb8d5b1a3632e46af8d512c1616bc15885a50f6a2baa929ccbf060e111c9b095b70d7a188431184af248602dc00e804f00ce548cb0b81792eb6108c0b75243817a0c1c0dc842919120744b0b4c89861e0c2c019975b0132211442391e711ee057c64b8c8d2e1a322265fc3a9017a18d416b82eb05de02d417e82fb197e085c2fa869304861e943ce924307ee0f8c6bb8a3386860d1c1a2830b145e28cc4f78a2904ea1fc49298434997f00cc2578cbf1aee02644268897290e5d4c3ce96a30d2535de6bb975aaea712ec0198099108e23dc26895150d9a357aa43ccaf05625cf25f2c4bb17ca133ca9885a51abd2f965f28bd5179a1b34b244d7782f206540c692e518d932fe185830d1986356c15897532b1528962ec972094470c3c185803302fa026442289eda3ce521c0af43a386121a4c257876b2d7e02dc90683a31446289450189ed18ff19141118cbe944f5d2c133830305320ddc1c183e90b8631fa1f4c3090d2612bc3ce83e92eb6288cbab8a27143a190c4008d76a41b064c0ca8cd298ff483463f817d28254836019920caeb706540be8c96a41b0c34184920caeb3250c182575787d20f8c512520da41a08aa9b1c4c526c54f5601990e11a5e346c15a9737032a4f52a5ac30b061a52d415557558d961b346bb5753a3e60a8aba8c0332e622592ba7c19528255d2e05d974aae9b114c94d96f8ae972f246205713861a0c2401997212e2632faba4c12702995d1e15a83d4ae2300cc04c884d118e0c2c18482bb2e220f54ba2c5c32e871dc434957178662090ab68d2932cf159b624b97169a2704bc68954d980725362462c2b5118959060c5966c86d30b04b20414386d2050a9ebc03127ad55962639564a8bf0604a2f53b385664ecab05d26b2da14a9625e92a4a8a30b84a284ac5898a582a1dacac507695c3625b951492cf009c4b354ff857e53faaa8c4bb2aa15b0e014970cacb314ccb2c52058302481224cc7f52d85004e0098498ac63009cb1855838076560aba0c0392775594e01593baa7cb111c9f24861861e2182069c30f01a52176187885c905b0c3c416537b806e4deab28c03b2ca1563e01e9652a61f130cac752898e464a220c2c185261d257e31d895ea69f4d3c22956bf87de5afab9fc81924fd04a61bc8128aadb1cacab652718e8649c292bc72124ad5cf6185830d2e7719d41545739ae6213429afd35f04855cde33a9728ae6b026c8f982a8ae673234b908c9cae634a6c229572f909a19d4b2d572da7ee197ab91d72301295cae33a88972e515c4601982bb2e22026ab94c30b061a0ad41545727856a4b8ab92c12703cd2f265e484af1a695c8e93f8666ae2321344429710ae43114c94d955cae3f151c343571d8a5a15da988d31118cd5c6e42289170af55c66350857aae2f14b42c9869b0d52592493ad2750af55066a97958a9a2704ac290941897930654223952300a2344c0618bc8ae270ac49075577831255dc93e9712ae2b23dcb6f4d13ab16211c47b96df1a255c4e187830b2785548e187830d0066548caba51f7a3ee1ae2b5dc03d2d7547362dd865323994c46019830f061255f427b9310acaf011cb2b542180665084abe56398da258e2954c5fb25515c461868309006208b2988c19b26222122b87c44724f520de25e8447061e0c34028802d09a220dc47f570d861e0c24b4a570b83464b92b84c30d061200c4113570780ae576ab82c4b72c5552f60c894bcae071764a0957018c1e4e442c45385a4f24e12b7fc3850eb15bf6b3c92932d054a1e0bd9286adf703e401156f98972164c26756e389725b8a984d6d726115bde028943eadeb)))) (q (q (ReplayFast.packedGroup 6 0x569c3b2856f23fd5d960938360aec70cb4ad7576191be4dcabafc14501aa04dabaec66f05664ea2badc669269d5d5e299818b2c6d5d5609981e2a57f166c95f575389da113aa77c483052e53bc23b54f9807a0a2ca7c538d83724e32ba5c02104815d1e0ee82f325f94c260d1970b01ae04540e881d526115cde3bd868aae6b49c4011572f8a665cbab99c33107f95cbe0c08556ae57049c06d8170ae270bcc0ee80b6ae2351dc05a9240ad7f14ccb3c967bab4e23d2b23c2d12cad092e13f824aac2f59e49ba88f4aaef23f4b3c55258c464902a7cc32d048115de0df85390aed53c60bf9636a96b0e54a4ec8bd10bd526e06b819f021d51fe06b81a12b5d51ee198814ca8eb06a42b053f3871210029eac38d2afd4e16b178a12a67f168c988c4310401494e0c6817d032a3ec2921c23f28fd48c600c93f2a41b0c4418a8248a3b30a141968242a363013c9fd931e83cb064c0c681e4a05f025c994902ea1df06dc1f481b2a0df14cc0c48558a06b429464491809aef075c6bac0b7003a05da6b6c7410e8601ac23d4d5b9ab6061c0ce906e9ab740d40c490f49a5f05e40c9818d205e43bca708fce9a4313942844d1b8066061c1c6972f013d3366299852d1bad334e69b84f718d132e625b84b91c31329e1668ca58f4a1a4a651d38527b532760198c9ba9f21342646c74108f53226104947a990738c43668e3298ff06549e04be589761b2c2664bd5898255ea5e4c05729e12eee1779300974f0ad46fc4ba581ae51d49724ba3ae625b8a5cfc2b121452e6e25c8b998a7222ca584c3312672090c09c826700f92c167108e27160714b433a949a960304f4a138af3801203ba578c05726e52b3e1428608956f14cc2969054951b14e40df816294675bbc2ac4a3186220c4c200489f862e0c4c0ba478389764012370c12d024e56ba1a3c59b0b4a46c21a1cbc9188212bc1a143458b4a43b21a1c0bd06860ab45e4803301362134423889711ee1b841668345068e55dcb948c8d092e5452370ca3117920d0c1568033013621341a2920d088e0c3418788451056013c42388f71092235c48b88c7112e0c2c184834707aa1b9437093d51a425ca417780b70d7a14b42cb849703721ecc2bd46e181761b82372c1d705ee02da370c6e12c5a153426784972e511b86b7c8bd4868f00cc04d884711ee213444b830b061a43842d082a9092e133a1a2c8c7112e0ab43728347068a1b84185830d061219e4669819307aa0f44b9b82a308620b943c18929113d28c616683429447035c0d08a22944f035c511c04706620452509c59b2c8d272694d84d4938b23dcb24434397920d0c620490f913223fa451d5850131228624984768fb3026c32cc4bb2ba11826194824287d3035c0bb43a3a93a13521a4c72f06750d0e1a485c3068627121a4c343069202f4ba586930ee22eea1a1c3a3068612bc2e18d7728250d0e30483a907460d241a182170cb20c2c349824307d21e4c3d2879d07ee0f8c1f7895b05d635dc5178a3113de1f643248a328c130e8c1a1844705f60c0c1f48239016e013ca91817908061e946bb43e9888e1a4c3d28d2e87475d2c1a480bd074612bc68d43a3816a19641a480bd0166288c1a1974b00660e8c2e183e903aa07443048305087a22841079657095e504c0ca818d18d9228618393cf09320d8423d8b9917462e945cf9559173518261838267050a09ec18191cd04721ba424c83610f3a11ec5d343e9ae66328a1d1c0b506861a4c6ad86930f3a1e9405a8659069202f40598a2306865d2c142827b060649441d1842903aa07746518c8d194a326c2d785a50f6a48ea1d1c6930f3a494413387a5060e025c1d1849908f618348eb92310046074411b804707d206c41fd44998e8604cc1b043a383720c1c0198c89174e4cfa1a4c44705de0d2405b804f2a4612bc6bb434985de1af41a1834907460c144e486930486204466c43a385de1af421480b326c20c1c142830323ae48c409391d30d26243c117823700450d2617786bd085256dc9b08343017a12bc1a48305087a228428e86930b860e8c0e8975b28250e8e1838361041e595c9888d34869312bc17786bd085202ccadb9361068602f41429231114214748e98692868702f432c974b24860d0c6538d6d069235d42e192fd2e2612645e18d2304de32ba1a4d74b0cb20d0c6b68ca7248602f401980b314460d2434985c32e66075c3048305088212bc1d146098cb2490c1a180bd0166288c019974b1ada329c1a486930b865ccc0e881d7089a099c18191cd0dd21cbc3048703159e126601997131786348c24d8cf4874700cc65c8099109a211c44b88f717ca521a1a4cd6d00661e943ce8cb901322134423889711ee521caae8be503ae32721a1d243088e0d24641834924861af49b086950cb22f241a18347068a0c2c184844d016610a45098305074616ec30486ef0e4e1c8439783a116122bc45838b0b151a126417288a312dd0e8e18583090d260e8cb5f8b05160e2adc63f8a8c94275d2c181825905320ddc1c0890f0d2627262e189c5895e4834a09490f88520c2c184892d23b22bfc4e481fb16050d269218447095e34bc25792430d7a56dc9b080bd0cb210a41a48305087a1104450851d0fb61a4c37786fd2da922860dc830703ae076cb3d8c888693490c35e842926c21964ba5830304b2) (q (ReplayFast.packedGroup 6 0xb9c17782eb2982002c10393e7200a011caf692c500460cb4a6f58b180660ae404d884711ee5b8c941806b0fb2258422698b125fa42d431097a90d7e161485758b185de42d2c57c38d2afe003c0af58ad90324fdac55c441060962a6c3088d527fd629e25e88f711ea23e442391e910824d6c9a881e92851629631086bf102a197ab04c77b2c11628e36997e0b143345c4ba5283812e03124c1c033097a4a0c4c1809aa69f19a42e886c3269d627e3619172993b1b1c64e489191223222c4ec77107f95e563bd9794b1370b1456758998b866182c4bc5df129162562cc84ccab6718849d395b30d7247dc29286ff0fb5624e3bc9794b1230b5c4bc588fa34638ccab79154b11b0b14182588b837205cac44d1ef25c5621e9559848b10b1cbca4c58838b8648c2961d4450a4611ea36ec4ef0f0219bc96186dd12ae22a4193838f11dd620636895c0b0ff19a43628686b0fb19a43618686aa4f0144a93587b92da61e62ef85d1216159eeb3d96eab0ef0c1432f82d70c1e5f6abe1c3312f8561d61f181748037008400d8114a8471204a114dfb8a5a37eac39cdbb194638a2be1d7c32cad61c66dc8ca31c3d61be1b4916ea8d300cca34586d8da66162c35c32d288961a60198f8b1eea3c843bd86d3033219bc961586799463e02bcac6c52f2961964b090a2a8d3130ca34586385c64b8ac30c2c52e2d617e47b928f309150562e19414b0bb177c858585b8e7a1cfc41340b1837202c2c2cc4bd1935615e2a58686b0ab0ae497142e389920144422884923d2210405580ad05c601dac29d6d706c1614615c95d8b09f066407583ab00ee002ca2c584d8572026ac25d16f09ee3fc24c7c621131e56ccc1891cab09319a4363868ab08f19a43638688b08b0b5c1825829904e19943d99828b0871324c20c2e112f325e404d53dd897a026c4268845112e47a49ee94c0aaf355e4268583f806612f404d8c9b12da213442288490cf6225c8f488d72a6e02b2c1ec7d91c6160ee49691db10490da60ce8368b07360bc3938666b06f25847a048ed854a0a9c005820b071e01dc03c837104ea22347c084ef188a23b2c1ac5f90e56090ac19c7d91f114a0e0288033097a55ac98386852505539e27694e6931f18844c786652b6601bc3a9836130630bb43e586beb05f199c33285bb0c150b8e08e841105c625d29e6c033279960b625f9468b0570e340c396ab27a560a630786b4b04f0b5c0dc80a8b04b0654c11c779264d608639b87390d59607e7218893237d51fe198947eb03b4a6c5f2581ba5264d6abadc6c72eb55e7601984532b42170cbce55bf8d8e12ecadf47d98d8e1f62b79c01d2de56066ab79176b02f5c2c823550b8b2e542ac0ac389291d51d63cf9474b0270e34b55581183465382c07d19f301b1764859580b84ce602618c8242b00f19a43619222a8e714cca39580585ae5d72c01c9050282223413a58019fea2e647d657ff840e0a92bd0c0d52f415ff643088f0a6ab0e2c8fe40e581ca01da7fbcff7230a4d5482b57fb8a6e20eabfcd47725f958760be961d28f95fde1088022afeb0c4408957f3831a05f47fa81d71f595fc633985371165297e3238a5ea8fb05f4a3e57db89765f6abf7c0cd019623aa64ec4bb19395fb60199638afd7237cb8253cd896e51a22c3c6b70b0d19c633893cc86eb0dd41b057e991aa4862bf3c15911ed5f9625c91c0a5031b4494057e38b8625b2bf0c5a509a95f7e00594c0973313145cc57dd8d6e197abedc6690d5d5df6363977cafb326241d357d789da58b2beac32d02215f4e289858eafa35314be8458d8e861cfc2c657d191ee5be2bcfc057005a5e7c03c4907961a241c4af579faaf611a4b83811f2f3d5f3e9778d94af9b24c4217885e9293114c4a4868c872313944a7810c81a305fca3e8a8d07220344a3857cb827a3fc2be4d4271fe15f1e22388df299222cabe2c1ab0662591cbe1c0212b5d5f0633484c111655efe33484c1116d480627a84ef240121a6016813d27b613dc0c88868af7b0cc40d580430222045409c802100fa099cb2357bb883a1f72af6c07700f204e413395ecaf73011c98453d5856e4f52475c8eb11e15ede0169638af6b23dc95757b3a98a23dabd8c52d2989491e4af824f0282491ab9bc66f056e5cdabd7c2d70d7d5eb61c58510af5725644889544a51b1b4494657a988ea11ec3108492af4f18a423d57a582fe5e8e1c68a8caf43035c0f1579f92b224444af5233a4e2045408783792465520ea418708839307242bd579d89da57b29ccc4e127315e6e310847aaf33136cbcbd46f16195e56334868aa703065c9c052f3a5e61c22bc9c7cf0edd5e4608e8142af1b010c168978caf1f1adc23d578d83560cc4bc5c11500420922072c0e5105552360cf948ca7df16d49f7861aaf1324c449c895eaf0f509c7395785aa0a5b8a483c907127d536e06394daa9db53b4bae5763828e5d8abc1c5332b4d5e062ef94d8a76719bc9d9577f8f92169c413577d8bbe5d6abbdd20929815de606d8022a4cb49943a4577786220c541235775800658d2bb9c0372c715dc611a837707e60ce2bb7d51523215db69ed9190aed700ec0a280d5021d57860a3832b2bc15da6145827d06c14bd606392f4aecf0e24155553780160004a9b82a4a3ff23dc46a92191d411d960d081748adf11a423286ad00be) (ReplayFast.packedGroup 6 0x4a0c15c896d013621244208e4503b61ccc31a82890856222497e8867109a225c42285c90bb656e44b084470d2a19a446888b309ba0c6c0c6813d27ce5b0c580807d0016015c02a8367055233e413a876710d90c6eadc84470066026c42286690d2a234445984dd1092235c4338841109a225c4b685c90bb6170c4b0973d12065b74bf8831b18c651c218dcb992dba237cc3090e11742598c39c831a9743605c8a149038066451402b92ed027601da444c0330136213444b896d0bb6170cadc8961088e0b5c177890311123feca608047158b081c5624903813621244338841031a2c0418c82f70485222633482d701362124420884d112e2114a60800b040e082c9688077028209d4444890317423fd426296dd116614d427e4ba1808e2b1617b824488574a0c0ed82b91c8a1ccc14480330136212446b8841108a213444b95b912da176c2e189610c6a111c2b18ac525fa02dc00b801f009e01a4033931f2eee091c9f38077058a0c0409d90e11abe064ca91914125da45dcbe4832d06c210143ea8d17085625d41c4820b2afd2b1601992830572026c72281db0e66213444b82d705de2b148708ba10cde60aca6082a720b6002c1c483e927ce3fea5d0c1db0572391456290e105ae00cc04d88491082213444b89610c6a19a47d64ac585ae0a24019809b10922104426889712da170cc3094c100165f22399c2890066026c425921d10fa212443388412b7213b44b685c30c6a06e46308de3158a438439986951abe613c5d091712c6637c47f880472eee4504984916e9743064c019809b108a479c42688972b2d1cce0dc80330136212c90e887d1092219c420884d112e2114adc84ed12da17242ed8961088e323c3379729309e1ccc6998d31230e3fecb198df123025ee48a4473391be13b44b08033088e45c4b19831b1a3e1ccc39c8ba118c65ee4b318cf8958b0a244248867108221344a888450c6a00cc22382c530c2626cc5591b104860c4418c98b31fea3ff45628df11ff63f9431098bd0cbd2b166328ff50cde60043629477158a183c9b34de38066026c4248841109a225c4b685c312c2111c16b8de321c219bc7d6d72929820a9c005820b071601dc09d98a0991f064c04d884910ce210442291e7109a225c3379729315e416c647831b20a9378e17782e705ae026c4268897108a0b14c30989b048619bca60831100164f9c7fd8c6528ee6002630c1b9051200cc04d884910ce210442291e7109a225c4b685c303ae318417795252f513186019896d0b8656e404d884523ce2124420886703ae06e442688970b92176c223982d2e22075c2b18289058a6184a6f91b104865fccb3e8319160231846318fad1ff6378c7f2582d806625b42e1809b108a479c424884110ce0a240eb81b9109a225c17397a9a9be5c4687081932b2d4bb646f96630e724bb2acbd8af20a1537e2b182c530c2626c12197f306220c64a498b0118c94bb646f866909822f54be394669c8b25840ed90a29be300ccc164de380ae5f049f394728637064c26296dd11665fc429a89311076222448084fd027a4f9c580807d00aa0c6c13a4bb991be21120edd2830066537cb8882b912c2026c42388f731465b8cacb81db05120a0c1498bb9176e378c6f88deb2e1a1f24a4992ed1bd1076ea6f971103b612dc70a41dba506537cb8882b912da170c019809b2b2e0bbc0ed80b7009e211446f844d1c2a377e23481e58c1e4cda0edc2b903725ea40ed8495096e32e46db81d70306373a0edd7a92b2e258415c896d0b8600cc04d884711ee628cb718de7108a479c4268897253216445e582ef2a4a357c7228e2b0372076c0eb949303ca377c3e4932592864c926efcddf315e43b2722c2c531360c14a4984411c895ea60dc8961057200cc04d8de7108a479c42688972f5260f425b8cb91bea075cc5c8dceb07b0ae44b680330136211c47b96e301c6211446f884d112e176cadc87d90c6a111c64d95150cf622cc26e84fd120224dc70a954508ca11a402f9466af535f8cc305711a9be4a0c019844d1ada01ac4b0959705de188405b97a90d7e04cc2148585244e078c292870723960ae44b6809b0b86211c32f88f70ea65b8cb888deaab2f00cc15c983ca9bf4a0c31a803305721f6404d93cd29be62c41779597316e02dc02798bfa7ce3f9ac5bd283057225b42e1863500661f6404d93cd29be211c47b98a312c2427414498b105de5494c5b584f831a04f4580984f03f962de1448d5f089a12343338cff316d62f61628243060a62ee22093f6ab2f0ae44b685c32506258401987d90c6a026c9e694df213a0a24c5882ef30c225b42e180472eee357ca9280330136211c47b96e33146212c90e884911ae2104226848d0cce62dc05b801f2de6091c0bc93f721b2453c977914d2b2e54c2c5bc0330136211c47b96e322aa453cc5ac753292562c6019809b0c6a1f649e69152aa4b01a4a9254df857225b42e19283089a35b403598b10512537cb3e92fd316a1884bd486bf0cbe04cc2148585244e1d4c292870706c162d6a6f92fd0066026c42388f72dc621148f3884d112e25b42e187d9316a06e487598b73173064cc5758b7a336075c83258b5851200cc04d884910ce2104162986104860c6480298b3831a2c02a6fc033013601ac6b688491082213444b95b909da25b42e187d905ae))) (q (ReplayFast.packedGroup 6 0x32de176836099675b7c64fd2932b15076ea1781da993b1b840a74711831a064c6d9427788a611442e184ed0e21076e0ed80bd04ed2bd619893f284ef0b8c13b8e2c958b47c434e930e938f130c02e930f2bd252dcb34943f2f55060e0de81828e23011c1628331035a5e2a13bc2b905c61c444b685c304ee61ca1dec195031a36f213bc277008e0ae4388828903b60b8c01998611b4a026c4268845112e47a48f388df18ea37dc3b183bd0cc2183c9878ac5138e0b8471894231c29271e02394c1142a2ad40058207060202a41238af5020607bc4e34ac585ae2b14a6043bd8066026c42688970cde5ca442288df23d225b42e485db2b72025c2238481077a0b5c1708e311c2a130ca66930f2bd222cc0dc860f0e72551426d86bf1272476c49890ef0a625b646ea4c75832606546fc4763837a62ba388c4a303b50ef62408da523e2385213bd42f05c600cc15c866f18ea177c90c820929da252446d88dd2f02483c44b884f049a0d9cabf809f04ee103c1de876302fa1c444434c759bce0b8ea1782e298e709bca8042e383b602f417146dd83ae0fa2171c6dd05c63e1402893e720010b8e15c82e30dba076c019809b10922104adc84ed12da170c584884523d22134463896121ce3e1469f8d3b03260144c31943f2bda46848cb83192d3258248d187c90b52209c40f842d0ee20f5a476c0d726051b760ed80bd05c60a240ed80330572026c42288df12da170c64f86610c1e1b744768cb300a24c3cc5f48ed83b60ae41718c9f051225b42e186610dba00cc04d884523d21884476805127ce4f2480248ed85c60a2415c896d0b86076c64f86610c42187c36e86671abe3c840a58c43027a26f416288ec8dbb0b8c14482b912da170c0ed8c9f0cc2183c333803301362124420884511be56e427685c90bb625840718b090dba31cc028930f2bda21148f4884d118e132c01993f7279243646808cfd0fc2064c64e4c738dba25b42e180330136212442095b909da2c2463a4c45823e519a36ec0330136212442095b909da25b42e18b0901c60a2464f86670cc221148f4884d118e17242ed89610c42311402895ed099600cc9fb87e109464f248758d4b1a9e464c0c986dc988b0a244b685c3193e1984310861f008e5ddc019809b10922104adc84ed1612199c6af88ed8066026c425921d1092210442291e7109a225c95595b909da25b42e485db12c2111c6208c451ea63e2433797951f161d442518f8111da58cc9638c730d423e0c3518f350b5222ccb0f85430e121f145ab4c9f8066026c42291e90902327c659805127ce4f24a348fe699673c84a848f6a993f12044b685c30066026c4248841108a47a442688c72b7213b42e485db12c2132c0718b0918ea0144af68319279251a486c8d0119fa064cb048c9d89461b748a64c7581c600cc04d884911ae210442688c7108a56e4276896d0b92176c2e18961099631047b58f53188a19bc02b819300ee57b409d831918ea582425186dd1f010b8e4b090b103b602f41714c7591be111c26097c117aa4bb4be384dd161a5fc4a3742e383b600cc15c809b12da170c4248841108a237c8f48961306e0144968826705c61984307930f213a4f2431090b485c732cc171437586220dd2171c033090232dc84e82e328d1260e01998610662595c2e1802108a656bc46e8139108650a2436c86d04e9076ea17898303b645ca639d8b9071a10440dd957f0016082c4ba4b09858a2c22444c13d1111260e0ed89830572258c716498383b600cc15c8c9d12c656e404d884d108a21244258847279a225c8f3884110ce21f490e88f730f6260c94198a32dc634cc63982c519aa06e463a90e7309e327a63ac963193a00cc04d93cd1096487442388f731465b8cc3d8c73058a31d466ad2fd22d6457c86e92ef0326345c8ac4c75b0f6011c019809b108e23dcb71884b243a21148f3884d112e32744b193cd2b7213b40dc8c75032662e468b8cd522be358c6b09073261246aa66ac1b93172075c8304c75858a439a639c0330136211c47b96e330f62124420884523ce213444b8c9d12c64f34adc84ed12da170c8d88903016e06e46398c751fa2327e80898b903ae3eca63ac1b9008e47649068c7521ee457c6b198b91a6251dc8394c758372075c63a98b9193e378c8254c75a1ba33546f14c73b1362c246398c751fd640446f1cd31292534ce019809b108e23dcb71987b1092235c420884523ce213444b8c9d12c64f34adc84ed12da170c8b4981f25fa075c0dc9079317243ec1628b091206405a698c06b04f618a49b34d178b4231263c08a329307076c15c987b006625b42e18963193a258416b898318920bbc8d04c4981362124420884d112e3124626866f054e0a94005820b27ce4a4403b8f2704ce04ecc30897507163d5a647c09b108e23dc42291e9097a5a44632d35118c307c4af34ba1808e0cc4c3096570042084491c8114920700cc0c6813d2566504c42485c31082219c444c07d30162c02399d8a72b81196e16281a9246205c2215d861291e13fc28285eb06370e6c38441db83b638740ed92830c6a0ae472282890e6610ac444831b1206196c9f349038c6a00cc04d8733051222244b685c310922104425921d11ae21148f389031be245c2481d2fd1fca451405b804730c25bcc87081792c665e8c5d0431b8066) (q (ReplayFast.packedGroup 6 0x49fc333865f0906183c98791409a5b0ab401984af1a5a504c04c85c3108e1a4c47b879d2dbe4b5caf34d2d80660ab425784bd052a289c01d817d032a34a469688d311ae47a447c95e70b4a07b405782d731564652696c0d708a611442e184ed0d2605d41f181149a530ac48114c5192c600cc6288179035a02644238d0191ee33568ba84bd2edd314614a803b055a258c6288d291a5a0ac4854833130c2595cac785c30042504cac1810d02fa06540a2905919aa45fa628c29512c600cc25e8c511a02504c04c85c3108e618447b96df1a930ac485d4d0192c600cc0ca82b1217661842e1845325365dba628c4bd052a258c019844d088e3144a1d817d24f6504c04c84ed0b865644af098610f3e45242418d0098a312f414a803b055a258c7a396e32d520cc469f96572b1e008483191991a92560cb8581d318a13d1e14a803b12c600cc47b88f511aa47a422984510b8613b4c30976b1e8e035cb85948f022a06e41cb83e3015653340f385610b02452402791b1890611d28a4c2b1213d3d1e15890249a2f2b144884ca3850e34ea625c96321d110ae94182ad006610ac7bd8f571896313c1588f47050e0cc4c3096572b1e170c0108ba328263e5c0bc817d032a560cad78f391f1e0514b858c5183b20d82215cf53052a0ab44b1842b1a2e289e2fa986088570a544b1842b2826170cc308ca28857314c628817902fa065479d8f91194610ac51349c99392114a87bd7431465421e15890a8a02307dca934ffd8b86212c4238693243a23dc3b88a329a2f3ff4a098d170b8632927fec195056212bc7a14f4d8562421a796c0331306099cada4d3b85624312699c2b121491bee37d85089a2f00cc04c884711ee212c90e85c3055a328c34987710f3a0ac479f8f431e9a167c5194ca385623d2261ec6cd2c7525b60e394cc92c7076c06183268cf747a469d432783b602ec15c83271e5a00cc33d90e10326027c42488d708a617448b9467b85720c9c019809b108e23dcc5196e30fb2258c8d08f8527ba0b5c2b3d1a32602465a1e8c2d726010c9e0ed80c303b602ec19381db1e5a30f41e890e105823ff478f8ca31eed0f4661e81db0c6a00cc15c83d10ace064c34a956f013e2114425884712da56e48f488df243a23dc68b867b2bce24448a64c3d83b63cb461e90e11a663ff61608ffc9a673dd461ec2b907a2159c33d896d0066026c422884711ee18d434a95b923d2237caf389110b22628cb7181db052a170c6af8961007a5ddc8f3884d112e064cab79155229e60fc9d892ef0f921d8c16b813320921afc0ec8623264a126233dc2b90ace00cc04d884711ee5b8c42488d7108a237c426889712da076cab783d1064e61a47b584b729f6133c33d85911f061f249d8851308ce1194a9b89c78c1e5eba488d30f2bd253348f8825312ba2444b64456792c20ae419381db052a00cc04d896d0fb2211c47b96e30ace616433d80330136211446f91e9109a225c2e195b90c6a466c4e391530906019461e8667070a11d4291814c8acf0ae4019983287a30ae40ed86351e5a00cc04d896d2b721f644268845112e47a446f8567031a34ccb07867b138e3d4a193c1db0176076c06181db07a255bc19382b90c6a3cb401990e10326027c42688451092225c8f488df11ae114c228866f1eea271c8a043d1864e0ae480881da837762bc1c6853d03765f341e85011818645dc06186691c8a3dd261ec48300ca512241cc41d0d791a0e019940e864f0ae40ed89611e5a02ec019809b108e23dcb71884b243a211442688c712da176cadc80e3042e111c2b381931a2e30f425b94fb0cf61a0c45984dd09fa24044848839064e1d9c1c6853e987b038c10b90112ade4bac4b680330136212c90e884711ee064c68b96e3108a479c42688c7112e17242ed95b9088e326c33d86831166137427e8901121220e4193830b0ece20ec29f87631879404601987d9042e404425e8f88a02300cc3ec8d4b12da026c425921d108e23dc0c98d172dc621148f3884d118e225c2e485db2b72111c64d867b0d0622cc26e84fd1202242441c83270ece20ec29f876318a9159e019809b108e23dc42288df23d225b42ed87d92b72111c69984b729f6133c33d88b30ace3d4a699d0eb2ade43622b3c543299a57a42b395f492c3258405d81da92c3258469998649fcb064c8704cb785d232da7d6c3172fe93cb60ed80bb0572076c7f28f2d018656aa796cfad03b60a1c16282b91e5a25b42e182430066026c42388f712c63f94b71986d2dbe1f64b4c918f232e468c8d084412efd3f967d681db05723cb40618fe51ffb00cc04d884511be47a442688972b7225b431a866f138e3914c0c91409fcb076c01e8287058a0ae44b685c3048a081c019809b108a237c8f4884d112e56e4038985930da1f6433d8635138e530416b98ab311e46a2796c2b92fc6076c0618f750572076c7d68287058a00f412282070066026c4268897108e23dcc5194c105ae62ac7c54df19be23cb27e8c1a125c93eb60ed80c31f593ece3a0873d0cc93eb615c987b30ca258615c80330136211446f91e9109a225cadc896d12c218d40ed87d91e82616433d90b52ade271c84e4e458066610a6f8c2d73155353e1d383fc9a7f0c4418a82409a775c2c0dc94cc9a67030c0ed4d01a40660e267ec2d7015d33561b08397291d) (ReplayFast.packedGroup 6 0x56d404c817d1bb65c2c64e947e8f070a1c5d040d38f1e1e0c0698c5087b70f6c0bb4c51a0024f948c7478f895e1e3a5b8c4530b861a4a3c7cc510f0756bc06195af0f1e034c3c195e11ff92dbe5b887f516dd3ff683893dd27ca45bc9f28ffd2b2d4f767f88cb31ffd41c683893e522de4f940c692b32826211c2e188f72bce4b5c9ac82b521c541c67f882ad052a56ac2fa9623048648c4933830505ae41c465993dca0e300cc9ac83f707c605d49298099108a211c8f488f720e156ae65982b11f813ee60c98fb89ffb55bc72291928f0756bc3c780d32bc21e0cc3387832b564f94a9347839e3e3c8c7fe85a1055a4a643c184b72ade3c72afac4b7099d56ae16695ab1ffb3c7c79185a1032a562c7fe9412abc312bc3c7425f84b6097c1b055afa50612943c755aba7ca3e02ac1c227001201cc0775527856a3d52a17c3512a4d4f7615a8fcea3df090c91898749b670ad46d9478fa7ba030c06993dd1946258c18d942f22ea0a544b18033097a026c94c91ef1092164446b84530b86357c2d2859b1a8a45448cc91a709060194333866108ea1d4430f86250a46147c38489430f8a20943c7976ca85f258ca179174aa8b0ad4870542f81a60c6c4b193e528ea50bc8c8547592c6503aa17c0d327ba328c25e82ad052a258c0198447282a49ec04c84ed108a211c8f488f72bce16442d291a7315651d416b9063037a02baa0ac18d0635503e15a90e8a7bb258c71780d319464bae02893e7063534b615a8dfe8637258c80140d381a6503c18d942f01864baa50fc38d28450c6ea1780c3285e034ca07831b0066560ca0a8d2d143e0a5401d8033012e026cadc884509da47a446f9597228247c498782d70c1e198432f809127ba06cc06b81132d2e0b24aa29622ab2f00cc04d884711ee47bcb6f914c9a5b287c14a82cd26b21a4c019809b108a47a446f8d2d228247c498782d70c1e0c1445d865e9a5b47bcacb4a1f852a00ec019956f090601943308667012a187c312809b1092235cad58d2d143e39148bb4a1f8066026c42488d708a6025c81781b313e228241649697143e089465990ac9a5b0a5401d80d7004608541648243020634b2ad5c2cd26b249fc34955978066026c42388f72bce16948aa5583895e034aaa2c8bb060954de0c38dd2aa4f0d3c17a54df80663754c158df8a8e338cc2cf8e28a81f034c18d942f281e3e12a11c495092e4c8aa07c0c3095e3dd4019809b108e23dc7c0940f284551a61049670a86b082468d48efa5f61ddc47789570dad50be06984a52505508eb868f6aa81f00cc04d884911ae114c2e1884711ee212c90e884d112e54542d08195092e12ec5198f890ee2188435d869305ae0b249d48f40a5f7167c3be8a328d2f1df497d45b792ca12dcb82979f0d2e5f1a067c1892b7213bc019809b1092235c2298719108221148f3884d112e60acb2c838d001e00240679389055201dc94884110cee16dc1b8824d23f94fce2d29298a7db074c1b04c3f987630fc38453dda7da0444b4b93f726b30b34b09411b89763e6a069c31b12c6034c651919f0186046a680c5c326b1046e4b18033013656e4423811b1a0147be019809b1092235c229884711ee211446f91e92b72616468b95e68237258c8ba80330136212446b84530e32170c42388f7108a237c8f4854101c6258c25e95e72dc659a42c885a528ce57a48a882951abe00ec24180650cce198404a82970c3e18946a29199234e05141b087cd1286046a722c6751c89046e3a88475104a147cb3a40d38636258c019844727ba085c0698d711ae63e74723969125c6014442288492b72210446b95b508a60dc438c9541105647bc08d82d927e5034e9ee831b19464f341448047042e038c4b18033088e025cb4892e300a204e44268845109256e444b884111ae13b4ada84532f3a0dc438c83312a8220ac06384df0236043ca0784fd0a8206cc0a980d3111a09d412691eea81f0dc4aa08905126a22342f182750b6e093415253f385ba25d29eec963233e0c6c65193dd279a038c4b18033088e5a449718051108a2124adc884111ae56d42298371094604ec9f995230b86099c8f480510066111c8598d47232209a410d84ef1056503c26184c922a2508c8d2540fa94258fca8653f3832a46429eecca30636258c71789630066323c8ba53cd92c638ba992cb510ffa2caa862c77d0ab90c6e15a93250636312a215c4c72a4d0c6e21580c30635260e0bc96a2863710ac252831b0856258c7238f9d1306099ca458195094646ca4c1c9631306522ca0982230b8661848624983855a258c0bc89831a750c6e21584a506360a24b54431b86364c96252842a86370ab44b18ca32d52011c1988d3f2cae618401085bd0b8617e4a09817902fa06544c181151bb638e45ed84ff0636523a981c17d20d9328e4b18f8698a3258c8cf442ba50610ac62890e719464bae9759172a5db06f4b1a52eb895e32cc8c74ca392c6462c6518963196646cc0d682ad089a2e8469d4c5192c631448709203a1d232cc7a3c4af21c534b606b84530b861a4ca1a92e498a30a5401d82ad0066111c6288d2d02f206840d6927b2826026427685c3108a211c34991e911be23dc3ce83f107ee0c1416b91f120e23d1c089801d012a120c8a05071897a5b7caf380af0b4a06f48384d2d852a289c6968b9e9e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x5324416939d05be217a6dcd71121c23b8c2608449244a2c0cb2097af1dca3a24699c38903ae43bca7046a581c61a94339c34300ae038c01c84c1089234cca968195108a2124a09927b11be245c42088d70bc21734277962b17aa01dc03c87390ce52c162cb8b049a670d0c68fcd1f00ae00e426084490d2a34cc33a82092b72026c42688451092225c46f88b31056210446b90352f5e58ac5ea84dd024201dc22982df05b61d9c30b81410bc247f2352c057007213042248d271a5645fca968195282649ec42288490bc2173427788df122e210446b962b17aa01dc03c8673af8e5324352813b043619cc900882b0dd6165c42e8b05837e15ea571c0390176361c70f819515c6130422486750562027c4268845112e22ccbd78533071261a46e84ae38176361c70f819521c257944268845112e0aec2248695160a50d4bd78dd107121b720fec0c9221650dc0fe84af00ae00e4774890989821124843809b0cea08244268845112e20ac45997af02ba0e24a47905889bf150407184df21c215040718ee101a3015c01c84c108920d0c0c9927b2aea504c42288490bc217348f388df108258ac5ea807700f21ce406844dfa1c2015c01c84491a4e34ac7748fe52bca2114424927b2826479c46f88410bc217345ea807700f2034626d8b0d0276086c48494671056034442e41fda86e02ec2578e248193442c06481fd09be25ee73888691dc5137ea848ff0871f1dc499341fd8176361c1589870827f075c0b840c9a21650dc0648057019a04fc1668ee10f4a015c5b8883f2f9104fe77090e1055e082402b84491fca0d0c9eb96311a36504c93d950909be213442285e10b9a318c44b88df2f5e2f541c781212ff9033677493e71ff1032601c80bb1c4a36e46c380c9059a0ac4a79884911ae4ffc65240c9817606345e18bc50072112487082bb063a579442688491096221444b886710fa082468d97af191206641138dd107120e2c1c782db0bc2173406493d715c603d402f813f12f5032606380cd019205dc498885f03720db41b881fc893700ac24d586d8176379ac34c0d70ec950de05e9436b0cf37e46ea9865871a5ebac31c5330302608aa1bd43730c5532e02b84c12995126e137849ab0c702f4885584f8176381a9dec893277a2bc2c21c77930fd60fe00782aa80f7015c137807b26e560f616b8c88acc71e042ae54378176428c70e85df2432236c46994ed05664aac46f94372cc560e6581891b2a1560dea848fd6b0670b2477a582d8482090c10385c305561a1c1c4989cb03f035ca5f4987885e261ac0cc5d3308d58be159866f0ba61b44b1784ccb02f00fc962580d830e5792c05c539037e05f4262961d013200444228847122e2e6c47b857b0d32284ac00c2b10135579601895e4afeb169426957f38d965f8e25d8c9b00022594a82937295c700d40c797e2957b2af4541822515c55f8e18e80eeaf9b04ac29457af84125ceabd5ca1322355ea616082bf20fd3eee15a82b120fd26861c689a0910700c40178fba8333066418e8883013d5e8e4a39846af3f151c227425b85d6096abcec2b7315d4cf699e815e98fb31f463c8360af1700e451255bfab7e4862bbec0392ef934fe01e8d3eaedf0abc758576d8b423bf2ba1c2af1d695c4615790e0ade739cc9ed8eeead9302fc7505691ae823bcaaaac6cd2aa959f60bf8eb8aceb05fc7595303832a4c0ab04c4030dd206c2af0c6cd234d56be36a9894a4db1bcc93655ab856a420aacbc17d031a3ed2ac2c2b1198134a60be81951a512dc601988d516e151d62e19693282550560c6819503263f3a9eec17d032a414a64fcc9f2e194bae15890a6a5070654697526f824e078a448c8912e811e8e2c085248f2b1e543d1514985724522843c2b9210d0d1e2d083469f5706340be8faaa49f06347fec1951fe5281e37b924e9407280c1cf8ab89407280c0ba8a07125a0f0c5084cfdab0a026a3c1c2b90f0533560ca81931ea932761988c9c96cb06540be8dd4953b2a745b28b610c822a6a651ce1f27ca36e264ec0471939136626c80c306352bce0af8163001e1274154431b99460c6c06980330136211c47b896319aa258c019809b1c8a469442388f7108a47a48ba84bd30b21b54b7191a723324bbc0dc8cfd26011366651831b01a64a0c26c89631ff913664b18af31c5e00cc04d884911ae114c2e188412b7213b402895b52bda099c31a969909b22d72819c17d032640ca8e3c051284d41c6521864513e13d363c7923095e7258c019809b1092235cba090b28f070ad47a6431b8f060ab4069896320e2328ca0a940f12c60c6c9f2919115e6258c061917495e7504c2e1896300660264422884711ee603414382430632626c424886723d218d425e95c12bce191432191c707da0c1416b80af015a07c457951c7ab2227f43cf926ea0e31e0c4b18ca31ffb4bac717478f850a09ec1b04783ad52034c31a89630f1e0a1c3c194130b866184a3a4783889a0ab40bc8783281d1e3eb548ca3055a034c31a878e9e5b06f48e396348f1f1e3ca3a4dff832606548794b09832637fa3c7c9630066111c3c78f2d2826026493d85c3109213b44208b091c5d3cb6198804712c600cc0bc8c511e5a20fc46a8c9d88a611442e184ed2f1531460ca8e388f1f0cc44b18033089a06b413b8ba111ba099c142884f1086) (q (ReplayFast.packedGroup 6 0x38c993924ea7e7176c2e49472a64f19d401684c108921b1cbad96eb0bb6172447b88fd11ea4a3c90488d52f7e254446f98492e7a58b4c108bd50ec21374bcb524f92c63b8203dc0b900f53fe647b88f511f2235442097c69fcb1b1c2d0878130be13327e0c05712ca5444a134fbd8bc21734a39490faf5e243cb714fa7856e612273dce092f0637326e3c1fd2119318e05d81fd1bc92fb61449231048606a45f6817505ce0f64182486da4ce0c12066c36710d901ee03d80cd1dc1076e0eb80b6819b01ec05d81db019a318c651c4af12c63892631c0bb194503360ed807b098202ec02b82e3019a0d0c33a84af2a12318c224924f1fe655d46d9c8451092329646f88b31082235ca6441db80f61eec013805700f654247ea84ab1ff20ae404d884910825f2203dc1db00f632946064ca78b4260749ed4ca5aab23bca03dc1db00f630325f6d89b28ee196a3dcc5370a2d15be46f86c70cd21304224856e80f718d40ed8fbd00f6085c02b802d0f7215049938ef50d8e5bacb2e88f711ea23e446a88df108258b4229970517aa509cb8387190c32600c58647b980ae130422493270f722fa45f68e7b1cea320eb7588f711ea23e446a88df10822e9ea6494c48f735664a1387b91dfd1c460eb858883b73ef403d80bb0066076c64193ff05922e9c3888dc10d965f8cb908ca71b651c465d387111c592e9e64f84c1077a3f0471b47118d965574b0788f7174e1c42641d5592a1240025d3c7a516e1076e7de80bb03b601ec2608fa7193e2e9c6e18dbd059217d4b118ca50f3636cc9f98dc6974f1a542608c9f0176076c0c6934928261b342e18e2f051202ec1649623048648c4933830505ae02d45d3879b19052e9e71e9359036e2e9c0b894de9f4f00cc05d81db00ae327c9f3953b108e23549ad809b08a605e40c9817d055a170c80182892462090cb119267060a02d40b88fa7194a3ec2074c8f711f2211c46a884126b658b407497069f7b01ec05d8fbd1fca3624aa88ec9295239baaa8d5512ab239e2aa8c057098252a4a13884111f25454b758c3d1dfa3c34788879b059217fc3494fe59f7a3f94606554f91f659e27f2cfbd00f63f947398057284e2104a37c8f9173d3f9602b84c10592588c2558e6f284e210447c9515187a3b143cd8ece8bcb20ec49785e49f7b3ef47f254358b42592a9ffd3e312ca23dc42392b31b82370c15c97e2a7c71b1c3658e469fcb02ec7f28dba8e271c4c4754fe581764acc42388f71fca4d56b758e2e9fcb02ec2558e069f7b130401395092a623ef47dc90029f7b12ac2578fd89f730ae43ec407b817601ec7f28fb91f7a3794a848e9e9f733a8405d8fb89f831b2c9a44fb983b63f047dc8c9f133d3f066f695091f893ee664f80332a1254ec7e0884711aa4d6c2298fb9194f170c6534fe580f611340fe8fe500f656fc77a9327898239ccacc84af1ddd47f602b88f711ea23e446a88df1082114cb8280790b86183c133865e9fcb01ec05d81db193e23a44cfce2f095e38a2474cc9f0072112402b95092a76211c46a809b277258b4229883d1082178410e88df11f220ac5ea96e306730484a33407b80f602ec19c8de68d4b170cb1443399d4254247df407b8d4a23a419c807a928f099cc55482daaa2251cc4947b9aa225baa19cc3390562267c42088f92dd630f4260951509362e7c77987b9105a17cc9ac8f02973f5bac77a47b9855a3bd42f986930f721e6cba147b9855e43b219cc7b9133e20fc904884111f220f446f9705067225924cfc0572f0d1ee601584c10136326c4268845112e237cb8283398d3a322210cc2fb016d01ee47486a504323b8401597cb00f602ec0a5869506721ee4166916f22e617cc9ac8b9f0b6645e42d189c08f7311248b791752a5a19a415f884d108a5f0444b96dd0a6645c482881d70f710ce692797cb08c643840db8ff122e60c7419c899e843323a401597cb00f61a9410c8ee11fca20b48b9421984323b8219cc3410e5e0ce210ccfe52f9600ac02b844922ea3fc415f809b031a2114424884110ce01d410c80c7001e032c82881a902ea0e24a2c4fe5af9600ac02b90e11fca0aec9f1809e9aeb2f9447b88fd11ea254446f94170a261304224867528022c0c35685331b1a1ecc6be81d70b1d13eea3784fa981b02ec6c44339ad2e0d0419c83770cbe1bc41a8863291d31a943dd84ab11d13026955957695c759e471448e98176362405d8e2f09821b1c15f8031193521861c48176905b0b342f98ca48f7702ec70e47b984125d74abf82d7071235d2352d84f306e3b0a1c7c5a52a9d07f605c80c883930abcc3240c9a21650dc06481fd15c61a947748db9059a3b8c01c84c1089219d40e48533030222cc469891b08a6170c9ac8693071e3bb20e4c2090cea0b3402b8ee3181a302407180390982112434a8e8901ae0684a708ee50b2e14b4581940111d2234c47089251062114cb158bd50242138c43085c30bc2173430c93590d2623c40e485af2c163bb43b287b908660f7459c41c989c620b4486885f0a2e1eec2cb852d039136e68708ee301c6130422497110cea36e441e88d323fa14cc1c688f311325eba8fecc0d181240d601c845109de114c2e685e1041219d402b84c1089201dc03c8141027609a481a889511d25ebc2989354a06b1144277867500ae130422488e31062) (ReplayFast.packedGroup 6 0xb7c1c684e32a1907f687082171dc2034633a80570982009c15a9631109a2114424889711be2104b948af12c5601dc39c8619027625d416f838b054d032605c80d10cea00b403d84c10d2a0324aac81fd0a2a19e416684af0ade14fc4748caf2a76211c46a809908a605e469485c329c24d6485c960b0b5e0d1caaa90be8adf00b402b84492a2a243c47b88f511f2082446a801511be210418797050e725f1a29fc2cd005a015c2608ea30a7e114c5d188d311ba235c77d88df108623e45ea8079187a133c28982671e061644c5580b50b1114feaac8efd059a00b42e1869326b21dc478185a50d9a30f465f88f711fa23d48fe82232412246446f874519125c1435588068a2b19d40fe80bb0a2a14fc64f88e905c642ea29fc675098211242b7951511ee23d447c928f116e210446a88df2e0a1ce433a84c12c5a151c29f984905662fcca64456f9d4656fc77f45158cea07f4aac802d01c6130422480bb0a82145447482e32a76211c46a88b7013258b4229817d09ba1c6481284fd3022241486089352dc6178c47a85b52fd5145628a88d728dd14562a0802d01c658b422985151dea1c64aac8675005a130422482b30d8e5bac2e48bf517e6597447b88fd11ea23e445b8951108213742b7970709fa1864c014515ac5a00b422987190a8219d407184c108924c9c7548c251852082437185cd1d2651cca00939d11c223dcb82869d09a107f6aac82c50ce621740fe8a27095e3bf20fec2c510ba556401681fd0a29217602b953b11aa2252339c2172ab200b4260890f2a2a1b1c47b965d11aa099cc4c84528a2b3bfc77e96eb051262a447b41fd805a150413b88d711aa23e4a9d8b9e8193034433a844d00f6130422480bb0a2a032442e82e303fa23b4a9683430ce621144248cb11949217603d80d10a2a12bc42e40c981923a7a42ec02d089a015c03d80bb10ba0b8c48490a890bb50dc77445158cea02ec28a885d144e0b1402b8b0d174a54b493c8894974b00b426084491dce2bc447088d5116e327429981a11d11289e1448a26961b0b1402b8ee3112a234c46e88df10862bc4968917d04ce289a44ac331005a114c2288c9d0b8613b40bc95ed266255d242ec2c50cea00b402b80e30982112444a88ed12c64ef477382892cae618410385c308a6234c46f88b3160620ac5ea852f0a66048442e94f491db11247748d271a5636cca9648959dc60b8c8bf4515858a14543d29623005a09dc46988df15e245ca28ad24f22e9034605c80d089bf0adc7f241fd83fa4292068c07b01a2137c5868515193e23a465782b52109145633a84c10a2a3ad45fb8bfb1ff2545228ac0e311da19e4aac867509821454a8a890f11ee23d447c82af2412235446f964110825cf4b8287392069145607184c108923a8c60e8c19055e225474685151df6075c1f4838923b65ebc2c588970b2223f42674895855e19d401688948a2b082433a802d00ae13042248ba32dc617842e688f711ea235445b801511be5fc4b1684dd17aa1bac28a885c961b19d402b84c1089243845869545032658c4a9188451092237c459884111ae58ac39c94c91a3e4292586cdb91d3d137e068802d00f602ec26f9559161a327c1718caf2a760ab415a884721e643c404c962302f22e948174b0daab2085c33a80e3098223b433c8eef121f00b402b84492a2a23dc47a88f911aa237c420962d08a65c14b83807909ea1ce40a097c72a825522476c675098223b475d8eb517ee2fec7fc96ea91db19d4260844911da545447b88f511f24a3c46a88b7108258b42a38fa70a7d23b65868efe8a7f309461497c689bf085c33a805700f6038c26084490176438477082e30326548c93d957528262114424871911be210446b8af12c562f5439c86172f8e51aa068c07b0a82034426f853f11da23a4ad58cae91db01ec26f80d10a7e12bc2a080e311da3aec74c82b3264d23b62a08675005a038c2608449161a3aa46128c29055e1b8c7498895871a5ebc44a889711ae22d4b168fbd08a51b8ea4798110712243c783453faab2150433a802d01c6130422480bb042e23b4171953b108e235445b80992c5a114c0be871909ba13f44808905126a178c37185b50a7e5e14b8248edaab2113423180bb11da1234a0e8ef291db038c2a0805711da4fcc77a53ff808e4764122931f2462083c12d9494a7e700b422496eb161a23dc5fb8bfb1d062354bdf962d27e6114a476c047095e3bd4b7588f711f2235442088ec961b0adc99344df8a8219d4016805700f6038c260844921c24ffc26f81932a4649ecaba9413108a212438c88df11662104b158bd509ba01dc39c8617161a04ec48097fb28cd137e226807b1d3e50dc26f53ffa49e085c87080d10a8201ec07184c108924ffc98e8ee124f655d4a0988450e32237c578962b17aa185ca35d46b1619507614496230bea199c8ec941ca7ff438422684630176068c7708193056a123450440d1a7fe0344adc8541055a60cc657c02d0136211ca9d40d1a1c24ffc15685410cea01ec07184c1089255dc98e94df05920344aa88e9f196232bca54557780f655dcadcc4af05a955de87082ad00ae011c77096311092210446b88ecaaa311340fe40d19d12034480f54df8cea13042248ee91a4e34ac82c94a9ac62346c93d9413108a083438c947311654ffe156854100f6))) (q (ReplayFast.packedGroup 6 0x217618c96768fb34294b6e90a6872702ec1c98e1c8ca301ac16295f708f619445f6453b8a1626fa1c9cee1221602ec171432f865e17e412141bba8ee0d8417580b681a3009c3ec405f8172017a064d78311e901ee2558e2e80bf017c064807b017603440dd83930a7612a442e955d11ee23d442388df26e6000404c84ab18a121762558e468a771b1cb7588f7108e12a415c97e32d0638da1c9c0bb1b1e185436584a90726362a0ddc4c1017612a40dd880b095638e4628951511ee211c29d8099006237b428a8d2c90175bac371c8f7108e0ae429dc09b2d0602740188c750a2a37a20ddc0bb037612ac6c841bb817613042548d8b0b421b1c26688f70376137c6c041bb817614ea068c0c90f75017e0dd80d1019201ec05d805f0dc6202c7068e092aba065447b88f5108e237cab0480b8982327c19380331c6e38e451286cb2aba37a49a488f7059205e43398c748dc702ec6c78d8b0c2a1b2c1c9c5a11ae9017e23180bb0376123c06880c900f6130422486951b0e2f145e18e1f18c638147118195008e0c9c01986151c4a0b24271867515aa290415a90e1034237442999401116623cc47088d310ee4dcca0b95a108a6002402f85c528fa05941c992008bcb1df4218880a83770344064807b098202ec3dd81bb0bca360c6f08e090c5700c4aa945e580f6032406887bb0376130405d85e5193e0c9c6f482b1017638e401992990136166ca38884d109238d444b88d708a6170c9ac98671a665eba29dc67508925004aca85331b1a59546be41bb898202ec0dd8d831c120654a8a88f7108e027415c8e0f144e0ad46f941bb8512011c260844908c61a5405d81bb193e0c9c29d8e3883770a2405d8d8b0b4218ac6c886c70376133447b88f511aa5e0c6be82b71b02618451186598b865d4a315c0bb0512011c34a853b859217d412282110a7506ee2d08289008e19a43638fe5105a13346c08d9511ee0b1419898ab08824a3c90482d73059034606480bb01a206ec31586e31b06378415886588dc7362419384af27c6391c6f685d92ea118ae03d804708c602ec0dd848f01a2032434a862b0cb20ab427186e31c1a18543658b608dc701ec15680c901760c9c257803309824f8c268934911ee05e4584867391aa327232cc4c10cb25fcc70646598066326c25793e28c57011c23180bb091e1a546c18d8f0c2a1b2c31582ad09c62d82315cd8f0c2a118c34a862b1b220b242718ad48c574d3cc0380012ec225120ddc07b019206ec06845e58192303229dc20f0c664cda0ddc1bb05b702ec2a0899e837713040dd80bb05b614ec4b082bf1bc114ee05d82b31afd0b6e36382db12c2326c0188de085b7360cbbe8d7e83771b1c23180bb03760b142468ad7057236220ddc0bb037637cc1938d8083770adc05d862b1b062eb45d48289008e1b1c26084490bca35f40bf838d29e2134429d88f711ea4a3c438920911865aacc23957f05b60b7c2e185db0b92081c96981ba8c571b1c0c986590139179636384c108c602eca4798110712363450988f711ea4a3c90488df308e55fc2e1800b1bbd034606480bb1b0e034470244e3a3a218ac306824481a302ec65140c98172130406884e3019254c4aac85e50c3312a48c745e589c612ac26080d10192009ca9884e300f619cc2f28515232242b430bc2bf0fb1179601391910dc6438a064c4e30956138c06880c900f6130422486190952225447b88f5123a4a3c46f970515e21ce430b8f0d18463bf4bb697831d22179475c81a129c22c0c78245e58d8e19a40cb87811fca1564343855d057a14bc29887190bc9186627180d100f619cc42e85150c3123a606b81b2912b5454b758efe90bb13047778ef509be3aca339c4a909c518660718c111dea305430c8ea089c7034406484e32ab24472271c07b0192034433984c11d8654c427182cd144e12bc848802700ae0ac4a7d809b25221b344268267225a225cc1e98aa89c70344260807b019219cc761953101c612bc8678ce909c519ce3398ec2900f05f481e46e385821f62339c0271f72447a30cd6eb11ea237c5ea88f709821124a6284e12e0a186447c884124121b1c02b802b04120accbae97af2cba01dc41582df04da04ec0ae950c8adf011c1628289066219ca0fec0d902290346064807b03fa03442558dc681a3085c164853f01a2438451384ab22222bc447088e7108e210ca96856f035a443229fc4ab1d8107f633a80c900ae01ec260844903fa14fc6e38ee1210e1b8c85484a922fe54b40ca884d108a4f5c44b88b3018e5ebc29983890eca4162371c0270cea015c2608449309a21344228897116612a437181950a66015c22490a32f5e4f5c1c480c70eca4142371d0a504125ebc4158389018e05743b290528a7f14fc3718807222645fc28a952d2316211446f8af0900f009c33a84c10892613442288df11662bc4403851522e5201e8868b030a66443cb2a90388dc7009c371984d0952444a371c1ad058a2124420856e8ce7045401096568adf009c198804700ae4d0403b82670272458cb2b453f9d823ba42548ee30a2a3b9ca65852d0a663b94b2a8e888a2b0a242fd986083fb01ec87081fd1dc2038c15a9631109a225ca4384e3856a58c44248841108a237c4268897004e015c260844901a22f54234934100ee082464497af0e761864136813b1056) (q (ReplayFast.packedGroup 6 0x2134955806b08fa11dc30f86252bee147c2918049258a19a40dd8515004e4f7404c884b243a21349558d6d120a1f6452b9179133e0afc3448ae505fe0fcc5528225162d267e80f90a50a66608a3ecd1790b4645ba0ddc66921c206ec3ec4995804e12a436193dd01322134955806b08fa11dc30f86252bee147c2918049258a35b433486790d8a26542d985810afe250c97e821905d60d843a986671042170c2fd87710f321e0c3464995804e1b0c9ee8099109a4aac035847d08ee187c31295f70a3e148c02492c51ada1f648bc8905888222263cc89748fb34384160917900d611f423b86252bee148c9628d6d0cf2250c4ba87710d1a170c230923d0f8a22242c546c380d611f423b861f0c4a57dc2918049258a35b406b81d70dca008c10c82150bf64ffa205c0cd004e264425480490cd216b4487840b120a4f744cf80990d8653fc4228995121e19a44cc87d9058a0ae457249958366295a482c02701766134035869501ae008c306847b0cd221148b986c329fe24140ca916e920b243c2d68669115a43840d09233132a48fca3f87d8915b009cc37440b819a009c4c884a9121e16b4024806b08fa57dc23b92710c4a187c01188ad27ba26ac20548ad80d60124011847d08ee187c31289ab21c2064c04c806b08fa11dc312861f0092008c4d590e10d2a213442592ab243a06ec48288ac9357145410a440b8b5a012405d90e103660b049198a0d0a020bdc205490580d60124011847d08ee187c31295f7258a24141ae813325fa0bf410a8515307605da4cfd057230a05f429c961d098a026400894049323258c8854975905220943a987cd06c125861629732915b460cb19918883770b04bca40cd80be03340dd8ed3115a3f9a49ad6d12a59230e2718a12819b06ec05d80cd1186362248cc0072f05230e05d8dbb0cf202ec959884711ee4d52452c00701311ad615c809c8ae31b1c5098e2a819b06ec06689091ce513e647b884730a913c6b1e84e391ee03c6423984c819b06ec36380cd017604f445684e3029612a495b80f1032205ec22581d71d19138e0dd88ad0176052c1a080f103221ad4777444ba5fa0bf44d781eb13a5102eb1292fc81e312ec36386692c7a23f44a8982111fe21fc47c884111ee01fc9478029027a5b0c0ff82050372102c97e82f7284e03c403e8b0113860154029836d0e3a230c1df91fa86d312a477743418b363bc212dc5a10b363bea0ddcff10f7606ec066866900be1a54014857119f23b4467a9147031a1b0c95994ff108a426c02584a922860da487082c509c6112c8a2825b0682086415c92ad15da18ec5434341809e4f9a12dd1e70682096a225d2b31096487443e884910ce2104422818d005204f43348c7f0b2e5b74a8584f109f20814225800d00221dcc41d807501de22941b683228ae33b8435a813d037602ec0c68919029624d497e82f70ae245ca49ac0bb029606ec0eb81b122e61b0c4d54919a566212c43e818d027a02ec0a585ad121e07fc0dc92fd05ee24d2487c90f22e11ad625480cc8ae31b0c15c89c2837702ec70e8ff103763b82279c72f0e1106ee02f81bb22810d060dc81d7250e411a12dc1b903ae4dd482341bba566212c43e818d027a033433c80bb08fa35b403595f7037613140a5834109e607fc0dc80b704320bdc4e18919210e0b04291804b0bf648c48708acf04b513ce24a92b3109648740c6917109e6608c254916e89e702ec0a5813d095245e44d581b7036211040eb89d303e626ba1a0c0cd0376131436286a30d3e02ec0a5806b08fa11dc30f86252bee35b4959884d112e063409e91710a46147c25484f3016e086417582fd22f234541b083412eba1d4c3e290a326fa199a279c58503ae06c44d641bb80d6033423e84770c1e0634959884910ce5b0c425887d108221144268951005204f431a866901764f9c03e80f1001a015402988b3029613cc0dd89da89e719a40ff81b9016e0b5c17b86b5137a1cdc15f84f283771b140c680cd08fa02ec0a589a500d611dc31295f71ada4acc42689510cd216442a185710a4612a48c181b11a3a06ea1a0c3610ea6199c41083870bf617dc3cc8340926b0ae44e041bb9286075c0dd80b704321d4c16b98288ae315c48b849198572270425485ac8ae301ac23e84770c1e4acc425887d108a21344a8818d0cd212a42d6890f03fe26440dc88b3016e15c416b86b4921f165c8b7490580d635b44a181bb0ea64f4441382eb072710a497e42e3869e4f42066c0bb072603341718e07017624144b18d7a920b12ec05d80372c7238b2171c39305c624147378909804e3ee2482c2e3120a0e4a171c393019a12ec05d802d05c62256b1c8ef2819b02ec0668e0712c63032066c3930d8e12ec02f80cd12123f4c44a8ebe921302ec1718ed2819b03347eb8905915a3b0a476c1911d89230e1128221308d22b636384bb112b57449594889b16a209a066c0bb05c6033473944f3840a07fc1b6840b1159033601686c70976134447b88d508a617242ed962d11ea56fc05d82e3088e19a427988b32de63a8447c8841027a01f413385c311ee01fc6b680cd055a090c4448311031e05ec44a8eb2819b19a447e8951304223e442088f700fe4a3c6b686350d161dc43b080cd02f2063c0bd8eb3058a28c444acbed1d150336a138055027a01f458096c30199) (ReplayFast.packedGroup 6 0xb3414485f52c460fdc12141bb858a1e94b1140cd80be03340dd82eb071e3b4c36384bb0cd202ec22584590952385c0ca92c72cf237d447b88f52caa211c6e789190131116622586c7097624d4254914c88af0afcab191e1308d112e05d844b0d8e12ec49a896321fe604481b817d26990e3e17581bb00be3b4c363866901760e3c70c8a1311ee211c22b84a91c2e0654452959488af02ec1c7844b92c6380a1c7c6c7097624d4013838f0952230c8ab438f92c6009c36388c322010bae2258c0d08960e3c175806b0376033434a865100924b1422b92b72c7a23d447c88410aee1a9422c8ef31dde14cc27192131d411a9695b963d11ee24747778eb30a661e04b3a85588aef012474592b72c7a23dc904806b0cd2035c0eb83e900464bf4278c389040e586222bc0cd03760e3c22584a90ca1112e1c782eb00d606ec06686950176112c02492c50952115c3dd88f711ea211cab1857716ca026404e8007058213c4bc18df908b237a22bbc04900d602ec06b965503ae0fa40118c750d4913c60358049258a02ec6e484591b95115e254806b00924b142b186c709761a5449a802709a2185c47b884726b605e40be8d2f29c21164811444b8cf2242425a86790176604419393551b9a23dc0be840b908e1ad21c7c2eb019a06ec1c7840b095216b4778844b0952115c1a0806b0dc611ea22bc44b068258f447a89170976144c2bb8e8a889712a434a83412c7a23fc43f88f72412012403586c70cd2035c01196650c1a11ec225845709e215c60d08a5689e30d04b1e88f7251e247425d84f11d4a3bec75b82bd1fc913c627885711d651936137807c8ae358cc15e98191df913c675196331d31115e22b806b0092035c01196d7040e4b146b689ad25fa586c0bb440b9ada1b1c33480bb0816360c5d58d8d1b1e111c2e88a1311ee23d446a8b992432113c6be8d7f09da5ee4aca8d8a88171b1c25d869501765bac47b88fd11aa20d40358493081611dc023860f09e23a6c76495d304de1932278c679005a58e47538452871f02ec1c784f10ae223dc42384a90b5a202c5b286b490171a5405d84a9257e15c447b8847009201ac36380d70046183423d844b0d691b0e6fd8df889e30e3c01384a9257e13c2225c179009202ec9198501247e1494099844b03d229fa1c7c69501762424b7588f7108e558c1c78047081701ac24995f72cca5cd21c7c9631bc10bae0dd80cd05d611f4254838f08161b0c03592b708ee1b8e30786c7097619a4b1e88fd12a25f6c16b92fd03723a2c77786558302585a205c0cd03760bac1c784a904b611f425486c70b5a2d421c7c06b08fa11dc312861f2bee12a402492c51ada02ec20586c30a46147c40585630d8e12ec49a838f11ee211c9ad956302fa34bc28a9022871f1b1c25d89352c7a0e3c2c891952d26250c482935b12ea438c42687710582621a205c4a90176102c37189aa881701ac23e84770c1e57dc25480490d8e02ec95f963d11ee23f4423895126b65f6c0bc82d724664bf4280962485d706ec06680bb08160bac6c486518cf212d476198110d8e12ec0718669088e00b426888f711fa23d446a89512c5a114cc1085c90bb6304474594732b4d0bae06681bb081602ec6c480cd0376102cb7586510b5a0bac76144e3801a569a175c25b11fe21fc47e895111ee2354071802d2c5a56fc22984ed0b863a842718e8b00d6011c96282891ada1b1c06b96d7135a4bf453f82fd05d60bdc5998b5130ee47640f7865506c2278c095847a935b035c02381b928ee0cb408a811302f25202328d6eb1d8623dc46a806b1ada038cb1695bf09da3a8402392c526123a2c271c8f711aa00b422985db0b9258b422384bb0d8e19a447e8951304223d45cd95a7183e51ca205c0bb0816138c32887bb11ee23d442389ad2caa61344d780071cf526b663a89ac8f771b1c25d8ae28ca3138c05d98112dd623dc42395630f7626bc5df86511bc126beaba817d1ba51eee4d6819302fa372a271c6c7097624d44b1911909c659544b186c72c7623dc423935b2ac605f464386512039138e4b186c7097624d488c98112c7623dc423935b032605f4815440b81761eec4d588f711ea211c4d7840b137a6132205c9ab11ee211cab188f500d602ec2718007004a00ccad392c51c16378429c840b1b99138e27189aa937b001c01995a71c1614b470449af8f7626ac47b8847017626b40c98df6935b55d404e82c11be526ae05d85708f77258c01386c709c65eaa0ddc1bb00be45020ddc1bb0f7511661628458933f2114ac5445980d60864b2b96650c1a11ec10c8d6d0a4611649ff421980d635b413d82850431264643c81fe915b170c27684608ecb035c1cd8764837706ec77047d9832e598a328c1ad1ada02ec023828930c20b14198856f0bd6595c27f80210f2a0434201931505fa4bf2205cd6d28fe288c91f8650837703343348991009212a420581bb0fb2627c45690e1133e009c9ee8099109a4aac15c82c500d64b146b68689141e170ca6b98613136083c10cd4930431267e8b994ff21452656300922a8fb301ac06b81d729c20fa401181790d4b0e2410394588377009c254806b00924b146b6866908fa57dc23b85230c4a1b0c9ee8099109a4aac4ca81bb0b6616042bf894325fa086417583610ea6199c35288208377009c36193dd0132)))) (q (q (ReplayFast.packedGroup 6 0x212446b8cd308a9069e64c942118ad029602784cb1a22605c1938cda808b304c05f8557182615dc18e87bb097a0c5418b8903033e06944d7804f00a22ecc5ec8bbd0046011402180a5177e069c5db49afa3d20c4c18b89a1815606e40bb49038aae324a18ec89f19322ed42568c8710d60c723ddc5771826155c41e88f50f76240cb6f8c99179e067c028942718dd1eee05f8c128aef304c2ab85771925155e3dd8c13037a12f46a2855702f6032c4d785a10a66517cb1a800d10e6479c47d849f12362684b3c49afa88602fc5e745579a8a02fc2ab49ad923a12f42d081810a6659e445b89a18cfa15622abc55718de26ac5d94557837a12f402089ad179e16840c08533134221e448d81ff0aae04e42768fac935b34dc4d5c4bd037a4d448f488f510a6247402885a1030214cca2f96790ab2004433e88b68f7712c46094299817e053a041c04d09660a64609808318851b8e032981681071eec0be835506b2054c0ef84bd037a24d404182ad059a027442291e923ce02ac004815f071a333a041c111037a12f40be86e3108a47a48f380af015600240af829b010629d2371d2b30132027401882b518b232a40d686e2926b132c06247bb988612f43dd8934934347a48f38f2c8f7700040018025006600c4a2f8ceb19760b243dd4935897a05f404c884523d2479c7968d36853312cc02684af0531241664981b910170c4c18b81768533304c40582989207227c649480b895634dc9f28ce28e0b1ff41004701856a391214cc4af05311176a74884485330d5c22e8299175e30cc6238be7011630ec25b951511ee211cb4182ad0562044461c42998e0234dc25e96df032a23dc47a884723d2026404e8001004a00c415680ab03720a643dd870518b11eee18a83110bfe0922382c31307d23202380c4bd06262eac5f88beb18362ff4b6f981711ea013c8f4870488bb0c4c22e84bd0e022eac5f88beb18365b7c04588f5180647a402e8705815606e41f44701897a034c0198cb3179e31bc0458d0500ba1c040888cbb0562082404d822930b11c0602e84bd055a0b2404d985919760824114445d8e0a1c0437a8707175e30cc6238be70076327c3288c3e86af132c1a6c07101890c762d0802d186e315cb6f9601008223dc09c88d52fae3eb214cc313062e06e40de8177190d069e33c87050dea0c4410b831d057a177c3058abe82230a1c69f40cf908e235442193b8809b02ec05c804d17960c5418b80cf00d6008c0258cb501760d641a68315062e033c03580230092052426581a702224af42558d4d019a3512088cd3d00961bd41ab834d0c6a1d6c14c826f022211744d9411184de04420d3c13d18d104464dd89b70c8626e2067c0bb1796033c02492c5009e33fc60984b700920c4418b80272a6204440898115027205e49f441118a0634da067ccff1016015c0678beb284e20f446f8904819f5424634404d8172069c05d80cf009a1eec08889031756258c64f8bd9095e2f3a088c313062e300c62f8d0927ca3414b0681109207304c1ab8355069a0d644b19509193e31f42578c6e8f772efc5fe8c5b2a12336a183c6930ee21562026c0bb062a0c5c0358023009a0c1c67180bb062a0c5c0358023009a132c3dd8903064e304a481c0bb06b20d340a48313184e2f6463c818d120604f416286e5035e335c4d08ca08f7702ec1648bcb1826240c63446e38f4a28c2183cbd719da31c461086e312060b246b340cf8172069c0678ce2822302ec2a087bb095e34445ec8ca102fa5224a9d40cf819e304c3dd84af1a89033e6098ce3126a02ec5e58447060e0c4c69b85a1032a327cac5953124f6504c424884b092a12ec27685c311ae21f490e85590ee204446848b9d1a221b743498c8b055a0b340678cc882231dc418a8311062e01ac01180471a9a0bbc97e81b903fe080409c842d022226ac65e8d512ca635824d5c31306221b740d983fd059a351249ac4cb019a24d46758963183524d605d86f5069a0c4c2d08935177e33b45fe8cf12a5a1b740ca82ef108a212c64388df243a14cc83798230ee21e046798cc708821f2435f88210c1e1d6cb82862119b524d660987bb89960c9a371c9631841069e0d380b906aa0d642b181e30176132c18a8317192624d45d589ab0dc61eec0358025004526ae0be8539037e166c25c80bb05de4bf45e084490d7a1ecc2bd8925108e21c445b809d053e2a3249acc13123305f49ad8909908e23dcb7148a585624a623ddc59b17be602c5d546e381762f7c02f8bc0834f166c05d81a71a6e5be447b88f911fe211c48e807f108221fc45287bb101602e45f58191005204f4a1391f51602542c102805703720f0c3b88c030dc62fe2452c1a71a6e5be447b8847097202ec452890917b2246405c8baa9233562c2558bbe9213211c29680bb298a001c05c984d175522960d38d372df223d446f84b92a62229405c89058996300c02f9705185a230e3079360914b0c5418b806b00460104609480b81762f2a3ddd2b32a5a2eca371c31306224bf417b82fd07f9069e05d8313062e523c44f8177034e06e46098c6902f2166c0178099109621f40ff813d17951a9601789ca8ca30c5418b93a28aef069c44f408b862a0c5c01d93a28107020c04592c488b31c5cb67444b80660ad404f8d1b108a003c8f39658871f043c1bc811485d7) (q (ReplayFast.packedGroup 6 0x19045558639155d1906323864117112aa6324863d0c862aa2294c8a92d9511c6938802308e204d4294480b9016248262bc4bd14625b7a613d70f28264d244238c2718ad3166a66951b2be9315e47b95f498a30fa47e891ec988f2354a9f4c3b82fa30ea621c0012c7130feaf8926e9877472442295f8987301745124c37aa0a5702619d7a32c792ce602b8b38985b0acca034c27908a237c8f48b9f1a2d308617980b6983756d441f88d52ca5233e3fe83b1086a233cb664b91849a49223c5c3772d791e263c486df0f151f7e32793ce884f109c3ef4aff879a0eec57f4b0b875a0f1c1df8b0a951b2ae45c88a8d167d1e0e874878305663a625d2c35106be053a512d6e32a3650fa34ec4b700ae28947598ba510aa23e434e94cd099e239c42184ad219a07c4aed4a25944a009c25b8099174a215447c94cd03da133a34ed7050c1e215447c91f112ca0b5c34e86bb21d52e9660d8eb3174a420c51282b125c528964228847144a502c8754ba59082306c7599341004e238cb82807119a2333410b8ba5108e23dc10f8c1d8c7e259260dc8e32e0a183c46b88410996118c03884ad091a433401695b508a6099c2e1863b0cc2439a5d2cdf711c65c1446b80a7004e4d0497182b921d22e94229863b01a53066a1f951b1425300e01f847f00ca02525fed85d21a12fe60ca818d1f9d05ee0df817a95731ecc55c4459876e116213dc27b26cd09fe13f952497e31b44ad84bed889250022e0c5ed0b812fae06b94ae865f0a3419748838066220a5f3c0612ebd2f7e3918d2097b30b24b114bd7825e524210fc4c326b900d601a821e8d6713143594333aeee0cca5e7cc9f2a752f2e9928b54978b035ca578508978700fc2fd828f08c2090cb6392cc9783530c9da88452abd24468f488df12212efe06b819f037205c25dec05d0f92045e35e86b905ae183c08b486f898e47a4459800d287d05eea59859b02f604f44374bb78d8e5f6a5dac06529dd2ece22497c0975f062426481bd26ea2114a9580010006517a5d6c847175723dc26a4ba980662e9625590cc973f211442488df11ae4c3c31b8452973b11fc032828f0bf64b345ccd3a12c8528c647b8a3111e9170610886270b812e5e2e1884711ee212c90e8b958b42065487b4b87920632ba5a0c4d12a2250a259ec47d131d151647b85452c7926e602889b8967312dca9446f18e061bc42864b0d85726102584c5d10cd2111c94788d5116e5e7cc3e4b01897a58e4000956a95e349dcaf44aed8f6615d2571d879301d2b5676182b9223d2b3e5468b91157f2a3455f4ab9959e2e445468ab8959f1fa43f887e516812afe3fe8b96951b20043f68a8c95731fa43f18b3c951b1fe45ca4a879d4e17442ec8ea894eb31fc0ca94a512420004427952a94db063493092b281cb00a40724a41a3c60aaa518c87123d23cb2512c85311c223dc56295c0943b06249ad4a1b84020ec4a8545bf84ba16fc31749d1837a53324e7c09d109a212c955921d13974dfc34647078176034a37dc72329551bd61be96d28ddb1ce42da97888a13142c06b97630dda142401e93570dea05149c583608deb142c06b898928fe273a376c6ed0df5142638386f50a11270e5368a690fd6295a1dacab9076a270c50d83ad1439270e1df83b314510f2e1e58a20900b270c4028b350fe22e1a402c7ef100a2d0a4e1c8010ffe1fa459c49c1808e0cc412445958b2a46542c991788b2b16542cc916e937f46748b8859f23190f2e1d983cb145926f6bbd88529377234c46e88d723d2210c47c89b981563184a1449b78da643b24d7d21326da5d024d1c9a31dfa063480449a38322065473c49a1807a517404a497d83120262482c027097a5abcc5390112bcd240e25b9530913313a409780e0901721dc44c93228f7725f4b824157928a0014912957e82ab12f40ac88530cde0ae4c26809d000a000400380ab02aa055c9cd957e8dc7211c15c809d02f252fa0acc847309a001c0ac46518da200c415f94ff092e326a2bbc06b08ed155e25e930686af0b2414485f504850d56a8d94b6864f08a4a7d431d8016560a18dc8f711ea211c8f492a4811b023404280228333168401b959909ee1254ac34111896e5662041d1e32eb9013602681f103d228e2026c9d103da268a022c04d01060114621408b804e1b4464d4045808a022c0cc82ad02220c6c15c8cc086370afcac241a791ee560447a408b811601140be81bd0996027442291e9299a066418d8ce30dc633fa0ccc08b037a01140be96af1795022e022808b0332017464984bd06260c5c44f8179013a21148f489a08333011415680a505722f640889584814b025c1ab408b9926022c022889f02f2029415c8bcb004e323a052cbd92d5e06e4052408b808a022c4228199113e05e404c809d004a00c41568651022232b20cccca12ac6320408882c5055a4b9c642408b897a47a4045831d034e01140cc880b19250666032835506b20c4c0ef889f291e1944c0b81a9007a338c6678d45058200040058c69199e32d42ef8198863b47a402284bd06260c5c6458177037202ac027981709b2336a045d1e9097a022c0d3c90501550296189831702ee3282045c045014a3514000804f302e011425e81a719d6022c62d94350da21b1c677956f19e1069e0d385df0ca200f465a41a78116069c44f81790132) (ReplayFast.packedGroup 6 0x128c044942b06f205342d888170872207410987411abe024c32e421381020cd407c810507b20fbc1bc831104262ed4be68b8c81130de41dc84a306f202041f783ed195a2ff404487430dea0cc40828cbb07b2523c19a9699245e0faca1584b109522dec1888441086e02ec2d883750426279c3b78709290a18e424589b681130204a1583ed195a0f64044873f018602ec63089eb0b1d318622085b0811302041ec8cad18c210741f6942b102e02ec0ba93f706220a045c583eb096212a45bd80890122083c5ae89b7a16232fc4db80d302fa4102630c08106f2318419a814c98c302041f78bfd28560fac1ec837906222e34630833f020a10dc1094cbf9e1a486c7644cbd8b1e128c2d8421386220dd49ab8213004532ee12a843706e9318637e8703007a3184199427d84fa083a656c08107da0fbc5fe856098c300f4042941a98730cc410a825697fb0de4084814c96f702041f583ef0d252dd692c818120c12db677d817d20d129569348e728337066cabe941f01ed29365318a4d0a9a2952387ca4b0e1e29625acc08f029d2ca640e8666877728b41dd8a5a961b166c88643cf879e28fa37bc6f721d12b6e56d854f0aa22dd256dcb6d0aa62dea554caa9032e05fc81e4aa9a19e06048154aa19542154c5534a6ba65a43924dfc2b5305516562ca89be87770eec5064a6780de5e9a3fbc7f714d529963fa8cac946f28ac51b8707222244bc61c9102946f3b9c7828c391db128ae05d8e610e0e3d8a107c20f04891bde8198aa881032ac404043b981f2053219dc4c90cd22c320a4c19b1f9102060a486f706f20204392872f067659cc08183b9291e12c451583010606199c4db90b0945728ac3338295029d28562b981228773020439796c7067659cc0828461020603e4392872b02921bdc18183010cce1a4c85889b714ca5b644f580b90772285487c8dff15b62ff43c08c60942b2a1c76443b995a60ee43c149b793e228fc1118a088677020419b94ea81030de4040814e831743a44db90e081030c040a48379067a1bdc0c5948f25420cec05f96c7010228ac50a408186f228dc14380f90cce02049214a378eb222ec40e8560945728acb3e8e90945705f40c99030942b0bf45158a15053628220c5c379067a03e4950833b02921bdc5338a372be65b6420e8419165250ac05d80bf27ee2d640c582c90102030c2d98cb506921a4c3d5858b0dfe253c35e8569237e3c147cb9073235619d45d74cb58bea199a0c5c7ad0dee4a84af98379067a0cec05f8b5927ee2ca420e8a372db205240c589c3047b030c2d9418b8f5a4fdc05f90ed031608f433391a2995f32bc86b90e8995f1df43bd91289387270c65687fb0fca2972656ca6f0ffe296a51dca3b148e153451e4a6594ca40c40c090f096530de4594833a94cf0de419d8a67050e053a533c14914ce3ecc6a04a6786f20cec1888943041e0cf4a15808104ad29960cb817f20d5052631a969906f20c0c532833d02921cbc0488b5c94cb0c0c17e8a650c6a2d7454e85bb13ce2e2c35e862c94cb0de4afd49f994ce29944fc863d13f529963248a6494cf27f4534863f14cd27ae20d8b608317469c8ca8ef920ce062c4f54b8d89d61dbc3844b8b8e7e10741ba4b6182ea077a5acc41b2db24cca594c28728552ac60488b8e955305fc7494a53856e3aba1e7c9f10c8e29121dcc3cf07722ca24f3c25d13cd1bde1bc84170dee32bc19d46398c722ac45c68aa91715279e13182568def105c1bc831114a6279c1d086f7195a4d5c98a4a9b8d8e46d254cca9b0c762d8254bca99152e18fc5ac4a97952e2a6631b8645153132b61bc841707421bbc19e8cad04ad294e65792a093d70b043c08a1093cf32d420b92e5073d15b620b83a08ad315a42b68a510ae629722b6c56d0ad6294a2b4c9e913ce15a44f5469d9ea6436434e8df6996b0de420b833d195f1bbc1d04a0b941a28442a68a0a995b083c3d84349a4860d22654ceb31896433212bc1052df5095612b8254994b2594a8295e8994706f48e489909943071c29684bd0b42214c47b8925015e5c64b3c4c998cfa542a649d7a32dd5323e2ec826f29b12f062638bc09917216cb7b442b838e10aa61bc05d26e61b2c61b4c71a3d650fa637c033282250fa08bc05d0986045a5fdd52d032a4c4a4d6c4bd037a517c055801110a647a447a89ac97ef12f446988d723d2237c47c88eba99a57a42b584ce8f1712dc5de940b21da23d436a89648e9743843a586d10f1623ac7578bf71be602ec7a795c111ee211c637984d0dc600bc06b8fc897ef0ae4a7e48eba1c21d2c4b1878b096e5edc6c080bb0cde2fec5fb85d1096e11243688e5300ba13446388a2511ee23d40a9928f11aa531446f8687089e151c26e930f0e2a1d8430988ea8f17432c4b18eb08e9743444b18eb8846b08d43c5470d8e1a1d2a12ac25500451d2638686430e91321e337965a990b0cc4ac74c81888e2c0a63ec4f72b3931e625d86cb2cf131d629697b298e70e34002957e98e3394c7418eb1097a06f4268951b299931be4b18f4f219640ac25e95c108925f9a634c7cd084a162a631d68920be3cd2630c5df0ba6449a62fc871241262ba62dc67527552e2695d911c9397247494789ca955f00ac6394aad8cde082434692f905512aae01c9896955318fc5564641838e06f483946399552))) (q (ReplayFast.packedGroup 6 0xb0e013873284ab12ac8744161811243342548255096e436425d90eb097a3d4c25c90e5092a438c04b8089219a0bbc97e952d032a16840dc81d7108a212c427902d0366479c43e92b502c24b3c0ff84ed018e3f3409c92c884ab54c4871408985863acc625825501123f344358f4684ab0b0c75982551ea605e49ad9413108e23dc5e796e321b2439403584af21c606cc3728b9681133d1c1618eb304aa3d4c0449531205a12e4a7090e48587095405c8f5284ab00b403880a700a21a742db82550586420c3a68453114e217caeb91e911ea226a453c5b700a200b403c884111f2226eb6f84b121c5217e16b85c3058e099c32283050486439c17090eb0c426294b96474d80a212f401689ba8587014425e802d137616dc90c84b321d109562db8051097a00b403884cb19a2333412a965f09a20dc447b88f511aa47a4b168453015602b438c811d0822093445c88b110be25c4446889b114e49cc16182170bbe594c11190e90e9a0b3c577969715810b0e2e18267012e11348418275058e18d42e886470486124c161969915b116de759805127ce16dc81681bd02fa5aba2dbcfcd1966438cb8581b912090226044951f1ea502262268089017232a2044c0b9199a33448668eb30312504c50e88452e1e212442088d7108e23dc2db90d909da14cc0a9802d00e2150426581b32a2a16845cb84bb277e0bdc875877125b622bc24980888b6f5be446f85b6949b5334a8d96da948b234c46b958911f21644afa4a3b81b228ea521c51f08f528ee02381ad066213fc08a4a15805a4e7cada4a0b80de18a423b4125824a05320cdc139033527fe33782b7261927d6220882093e71b44b7249f180624fc4a1849eb857e4b8a4f3c59f2c0d26de3c093be9317124cafb49738f261c22476c38112e522be2d693010b651ea63b487ab095e1ea2406c80d2acd1c961bf87568e4704d402396968ae71094bb244e78e2e0f0c19144158e465bfa0b5c573082a2854b598913131504d6392969a81ff04d4ae640e189ce03fc0b580e0821f043c08983310365228625e84bb1cc920ce40b860519c5205e40b8d45094a122240ec63501a5205e24480c112c6304a403c669099223ca3fbc28904850ede15b82090bbe19bc90c8aab241e236c1db8c868e5f0ac472246f985c21bd601882b112f11976061848886270c4c18b960c8c1714b42c993be8c0b01142508d148b7b082415898888b1b21042e184ed2bd9154e55c8acf1689153e03588a089af02e40664489808a3452242d40923c64f2222ac05105c255aa21cc5972e390ee6013809b26624d021bac66f258d09968f195d6847b009c64d414f805a014425e868509a255ac12a965f11ea09341b891e9172202ac4438411023a22ba082c01502ba55fa07cc0512b89018e0318b8e811f116c2854081948a27c43248a4280c702041bc947b00c5021e019883308a902160428a5914ca295a042c08514de1fec53440858ffe1fda031c379010a493407c8105011e0ee40408311086e018c04886651f660dd49ab825d0045018e04083d907da0de4042924d01f20ee4043808f017627ac0488437249a1cbc0a7806305fa5b542dd85bd04c9053e39783ed07b22e2c1ba87430e82163421c8569153a358a043c37916b20de40a6854f010a1cbc0408379066208f40a7808709ae12142d984a90c1616f412b4485891212140a844d7895e135c2d944398e821be47d98a9d0872154c302423d81020de42a780850e5e0ee4198865d047a053a32ec4a9095e60bc0a845b1832a060474082b31d25154ec3484af16e9153e2208080887312cc256860a87d7201c7624335883a1f6a14cc1951e4509f61e788ed1cdd084e9298a54810b2ff40424107807a09f2044c4391475021604283790531021619a8ab129d6020407c8089010a2dec1f683d907de0de45ac8107042611049fb855307d62d7478643eb96b22d740ba8f1116ea1de4531410786f253ac082808106622d6419a8ab108c202245bd83eb07da0fbc2a78e9b1d96574c2a981068a9f2dec04094eb066202242a78a868aa72ca4b7a41078126088c083454f86f22d6455883b90ccd0cd60428b7b23220cd406183350a9e02240428081088202fc78185b31dc616943698b78866b153c04094eb06622ac40428b7b07d604e42208ad3066a0acc569454f956253ac082846101020cc40428b7b223246442ef90ac887310e42a9854f16a910e65a48551168d02261bc808902990f3e0ca818d1fb102261bc8b591562020407c83cf0772025c04283eb07da0f641bc8311086e02245ae817516ea28221e7c3b915622dec0408379087253ac198830305720fb41e78311086e022469d419b805e066a21cc195057202145bd8081031a402c1988d48877362ec04043359bd242ec85f82b91d4612b406080b9212242947a1802d0da6095625e8b4084272b6c52640939416084c0498ae88427154c2a88ade820f084c08385510a9a27ca109caa3154e153c4ff4107954227d2049c54f15c102360de81a68113199c8eb865c810b02041ec8379010a61a40a64085810232b4a1583790426169c0a6810501f20cc41dc8089010a024c12a808d171632f461c949f0e06041a044c081195a084c1bc942b0b4e0ee496f814d27ee022421b837513ce0cd21dcc41b0176077a19ac0910cc5084e0408cad17fa) (q (ReplayFast.packedGroup 6 0x856ae5821481ef05fc3b140f381ee000c0794c7180ba130ca2f800328751f7e9a38c3c86430d9c322953c84c72004190425d84ba098c011426184c21f7a5dec4b7177a259254ecb5d246e2a72637c17d18c34f644e84c1d983a4c3a623c6d1255d2ee6b828bb925c530e617d86ba984f064c160809c94f7065453d4c1b817e3b0a5fec0bb1eb91a6e0e3869a97f302ec7c34bc3896e57d45ded50508d12ea6b7c8c8111e9179e3e285e6902b10741bf8815088918568d9915b0c2a46e24d1c9a328263bf477381991cf12e5e09e900292ff376c71c8c571b551e1629c963686cb1c5c1b2897f0f092e4617c86bc96d71da438f93ca92b3242c4ac4b2991be58aa203c407119d106e093841a86b30d645944aff80ca11d255fc3c715fd1fc63f88abe96d300cc2294b678bd64fe2178c041293509ee034827a84ff0bc413f4b5f80de59fa5adc4952991087e013821e94070ea45014975b0b625d25acc4c317790c76000831c8ec70adc3b14b4b861e5fba597c6c72d7d029605380a496530d4c9614b23896e4d2258ac4871785112e0c3844a833306440cc4afb80525a5230bc0310c2d2b7e26297f095bb065c99f472d856a346a287c72d0a1d2b161f291da94a70fbc9104839883220e220bc19f0342068c222969d082e43ba273d0d30572294a1b2c36509cd2a7e2d185a522192a6625b8bc909a129ee0e39438949321c4904979c93bf0e3457949b9a3d2237c562498180ba31ba4b8c853188e21524b7c8d311ba235c8f4884311f226e24b5c841238d25a62d08ade9267502c47a4373898600cc613957484f30dcc13c490f89ee56ea472d3f70225232e1378c1a91630a04bac48aba57e243a454c0652361226e47a888da3d2208e17095c28fa342c415f82bd1d711efe18b943c8f4717d47794697832e1a5a3c4c7d10d790c5e18b80df2c991dae25c95ae87870f0c0c98197031e39d23a7cb45246e1ae23a4c89b12c91c36c25910a8e17063480046df8b464efa21ac6d10f750c963f88365086a233446588a913020c9436f87be8c6318c4323c7d50d79154654c8b5a89830194131862e87e70bb498043e798e24aca1f0c47d274d0f7e6bf89631bd90de626088e486df1fec1bc432186de1d244b58b8e84e70d9c13988ab06410f263b587ae878b53e4010976287872fe45948eb484f3499413c406180c25de21e0cf85017638b21d7cf87070302ec71743238f1225fc19143798a9a1e221b5c1330f4508d69fe857a83f30e045ac416996d22cbc1b78169162a0dac4b7888d07860de40fc8add07820ea4a638b5f046a2dac1e483b114922c8c08192a12ee222c43778a9f042e191cb60949715f508d61bc83a9298e2d7c1b7956d046a5af45248a9f042e0ebc32383e6878305a458a83c3165e2d5c1e081f915ba2da40b48b1506d625a44948b2f16ae200c5b588230e1643b41ef83f3164629242a896ce83f30f0c5b48169162a0dac4b8925b165e2d5c401836f078a0f0441190ed03f229241f08b23080e10d21e0d56d07810f161e383c516d655b452443c396ae0f0c597436b965e2d5c1b583c383f6277a1b5cb2f16ae200c1b58a9f0e9e2d9a1b5cb2f06de200caef8b4b02125a943868b5e82d32da45ab8b2f10060dac5978b5702d20f060fc8a4882d325c492d8b6903f6277c1e0880306de2e3c0f9843512662bec53d84051646049c0b480b503bd0f061d483c107860eac5248b6b164656340f98a7a846b0fd411a4b8f881210d21f3d6c116460f9c57d4b59824e2d625c6d2570d252deeae8809c8a37511423d434b8e760d2c489851a96f351e405b4b4fa15a408485190b3135a3d025a4cfaf1d852d1e3a0826106c12d1635c82610d792d065a88a950c7e2d3a594c191032e39b2577c0310576026a570c5bf00451a6e29684bd0b423284aca869b0d3224ae057892b0af52b7e25e8a3109a50db6204824d06da516a56dc5a321892b662d286d509a52b4e01c866f05664a02567c66f29fd23ce01c88f29583064c12a4ab18662006c5314aab8b864d62553c4bd19f91fe65bf8b810ff22cca551c7430e8211ca550c353069e079a537c66f05661a22532c02d2e71298e16989c094ab12743434a1d805a53724ddc72b06792416158945091e71764a8048b1820659ca20dc41b03cd229e25e80ab2a365b7a2aac8d911ae487447c96ef0aa9226e016805700f218fcb8240ed8b2614b407646b585c20acca5142559136058687080891bee058405f8eb282c3226c87080891bee02ec04b816121ce229c86688b121d655bc86c86b504a922c644d90e1011237dc05d88a7219a12ac8748f5304cb19a425e82b905c225e4002800104ca5302453c89b21c202246fb80bb012e0584383489b8942433425280c1017a136475946b5a1c2226c7a98c9f0d6a433244dd0e10112217e05d8df68f17211cbda46b5895643a487084c30b4206543c590e50d6a211442391e911ee47c4b1e967905ae43ac369930121d91e2e0ca805d09861124a1f8c190a5a214c42d88f3108e19fc04e474d8af60b5c399c7b30d791a760328483012916de3c590e482c33acc7a98161219a12f4bf6920282c33d4c0b082558952438a0b0ceb3097a06540b09679286a23dc0d38fcd108e06e40de952b205a001406b817717520e24a2c90e882c31b4412a408982c23acc04484ad2199) (ReplayFast.packedGroup 6 0x547c2658ea9177e3f1c7e18d3b138d3aa6a05902683d35c3447a91e923e2237cb8282530e7212dcabd88f9108223dc48e95190382071402e8a250b42112401595b528520c3c13681e928c53a9e7e2953320493a4e7ef95332085250648a8941017236926d8c78125d1119639c873b08c922fe29788be9883075c70549418892132c02b970d11ee23d447c920911be2104b828739128236c4015807900ee09b4134813b1d26017c06486c718820b7a749c0b918821d9a716c4ed0fb136c605c8f4097670c2c154494181723e1a48ace7b215a38a402e9191144a2454c5196eb232646345ac9194922b0174512802b096e112447a88f923d2237c187884123e259a4b1f97052af656d439c825304da22e44a089150a2e1b9c2708bb30c35331602e88f511f247a442089d1299a509c83681b92a66402a49dc0b91b4d123625b893b0b420444b8688f711ea23548f488df091a029c02e8a2518ae229c8f89669261e57a40dc81c504a61ce40918db124322e9e6e1953312fd123649d970d11ee23545d39219091a330e05c8daa891b5c3422684b7099611a624684688cef19dc45b4ba7ae1a23e442088f511be23dc46a85a1174e1a5460d80b91b35306e02b802d16725c1403c924708a52e9eb8688f9108223d446f88f711aa04442d084b70892132c716805f218e37bc6618cc5174d24ee73d805d144a42b460d95f51276177c90c8965148a38d24b2d4e303e203e249dc05d144a306cafa85a512ca00e425b8e39127620f446994272e0e1144229813b03e21784746d4cd28ce2bc273dc0b91f0136c66d895331b91048e224802d167258b41879455024538b62248f4b1b363d2478c80c9005a2ce4b168f2f1b7304e46dc4c1b91ee311446a92191c711a9e7168e7b0d4e306a1f2c3e50609306e2558c1a8d4f02ec05f970d11ea1a9ca058e5a8d4f5c3447a88df23d223dc46a80bb017e12dc2248e8d1cea00e42e68451182a304472d86a71ded3a36b8688f523d23a347554e7b9c5a12cc73d8d8f2e1a23d446f97050c1e3a4c787936128163982749d70d11ea47a4265805f296e398273dc4b31cf6371a746d4b71ca139ee71684b3096e132c226970d091a11a46c446a780ba28948f89669261e57a490086a70a6222da234c8f91082015c01693fb08d139d6b8680392e61340605f8eee88d323dc47a88d511be114c68084689c5b12cc7774dfb9bf63974a058a2511ea3becafa8b590b4a3c0a6fdd3610c1e2f0c2d2859b1e062eec77d493ba3d2237c4dc91f12cd24c3caf48253127531160168057096e23dc47a88f911aa237c420962d08a655ecb8394270bc231126efcda72dda3c8a6e3c4ab1d8536e627682f09b670024b2c4adb832e2b6a6cac4ab2231320e47c8841089a015c01693fb190535fea258adc9aeb04f459c4d678c1e2f0a6b1c1970302372a58ac05716725c1403c81410b6a093c4914339867220aa283c50705ee187698f8b148a0f121cb2186610a02141c30e92f29ac30afc682437980ba0de26a6c2b50139352616298aa864f00c425b820905620c9c04d4d45a4125d726a0c4b701364a5c42285912b1134fe30596e90cfa5922699c6d31a6534f6220843d197e495269dc7c90b66562269bc487052a00fc2fd82452c86091c16296c69a67167c451473d8e821cf433145458cd21b1c01882bf2ac64b0442288470a8a2eca697c66f2eba4be46824d2d8f9216b2695c3db02e1349eba088dd109e347e15895d89a3b0b4cb114d1b81ba593268bd1e92a71345647088d516d1344616485f51a210de6170867506f134465ec92312865342649989649a0b1b448ee49ffa3ca4f824aec6d113fd032606496ea8cb3618432c856e8eeb33f433782b700ba12dc22489652ad623dc47a82d9251e531446f86890d16488c98795e90b92176c4ae8775273133f6a5b951b2dd533e62c893b099eb291490c49ff89a223dc94789fe99e74eb49c44cf1a67a55fa677c52d0b261562676c0132ead033e47080cf11cd33ae3e489c699d30ac4a7e40e5805623dc47a88f911aa2104229845100f2086c0724cdb8ad655ea66bd4570b1d334e4089566938f015c8f488df2bae271cb824cd18c6e5c124afc7c90e9d24fe97798b52efd1ee625b844912ca1eecb9c95792cba23dc47a88f90b6a176c4af94c511be210449c893f09ba55ecb8389311226047c3dc4cbfa9262de2436c2c906ae2f641448cbf05de21b2641c02d00e2132c47b88f511aa237c2299705091a34025f6c4b72e7255e44b28a990f7659742da871911f2093c420892306e25c1a5eac66f056e1a2256fcadf2f312566b9c95790e324fba3b3c209056619bca6a975c85bf482494782b319125ebc5f689ff05be1d9ca5a492f896e112464145e3896e2594b9c95790f7623d447c87190b6a093c46f88410bc64fbc5ea9707125e047c4ac4ccfaa225be2666c19d2685332636987790b3e4b842694cc794c6194cb2b42dd80a212f447a88f923d2210405680ab2b6a50a416e82d9023a4d4a660c14500c532fe1ab82ef05920a2435e83050ed2289c408925e997b091412182110e621c2265dc0d70092008a213c6b7084d0c3e186830f10550dde3988377067d0fd61fa96bc8ca709643299236995b2ff47034ca98daa5f82643c0891bed07ae0608eee809b01340f981ef03d626a23b1c533259d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306c72a491191ea237c47b85a1096e11241778ebb1b0604443378d7b29ee56546be8d8d03ae35dcb2a80b723b6013c6b386be914f020c0e084f11cb6020c0e084f110da3bd2432c08303823bbc278c86509e21ad6499970c89e3219435a80bf095a168434a8217096e13c4a8a88f711ea23e446a88df108202e47b18c1b1b5113c605c970d042e1a5433782890b4212dc22488f711ea23e447f891d24122354a7b88df108221fc4538057284e306cb828f1b1e66183ca4684f10d720ea48ed48a79b3e2ec40888fc31b2d13c634a821700ae509c60d97051e363d3c799860f2c8e61a427886ba90cb1ad473d84ad00ba085c4538d531aaa449c51291ab1f8e1a5425b802d05ba133c52289652c5a176c4888864914f02fc4538e2922321a546228ffe935b1eec7e087391fb231b43dc48a780ba28944538bd11c122f3471a8a45125e37e43ba86d316b238f2497c1ab0cb1229e02e8a250d2a12dc45386d3125e41744e8885523d2238c47a95e9099e144c8c68cf9232924be0cf80d702ea502c08b91db11a6196488c48a7896e13443dd88f50e7247a44e894cd037254cc81e8c970f7300b43dc4865907a3a3235ac4ad096621947de8217017e01740538ba7096e545447c88410b421ad4a1388a690cb02e42598f8690375c3447c884111ea237c47b88d50b42306a1aac865288107060418cf51036070472d8eef1dee16841aa41c1838212b4497805d165e16844d683550b4244dc7e790790222316480b81b925c92cbe67e91b4925f12dc2248f9f1f1e3d8c6268b2f02225c3479388f711ea23e448e88d511be210461a80bf1b510706256892f186216840e0835586aa58f25e1cdcd1f823ea20e0c92f186201744d680bf024701740918e11208a5c34a8c88f903722104a1395331fc1048e2d0805d02225c345e18c59144a23dc47a8739037207040e288d523d2237c8f895e904a6048c6ee95331b8930c64978cfd232524be7c08d17017e1b1c33484b70b4258f447f887f11f2210447b891d08922cbc4978d9f1e66015ca138f1b2a6606e46188db91e9d30c6144928f30c25f142e181390d0e53142a581fe925f1b1c33484b70b4258f447e8951304223fc43f88f9108223d446f88f711aa24742248b2f02223f0c6cb8c31125d3f0e2d08c351b32067ca9981b90cb236746dcc1970fb236e40ff46598512196261ac5a100ae58b4aed84ed02725ef41788c351e622d6c6d84d179ece345c05f8dac9a2f5c3447c884111ea237c47b88d50b42085c60d481b810633d47e18d1710363bf47878fcd1cc1345e7898eff1f9a398a40dc08319ea3f0c25b87a31dde396c49a828f05922f641ab96bb020e0844319865f27ee206ca8a83051a2e23d27e6c3552e193f0e2568fc31f9a3ef27e7d1371f3e044462b9017033e41e27e6c4b3017e2e9e2d08dab1c1e316408881b9174d3f1e05f8e369f87085c02b8fbd0b425c3435a88f91082509c25988a7914e3d927dec4b323213ee60168ba292b300b425b965d049e25627a3d65528c933d605c84cb00be3bda59cc67529ed29563c08a551b612c5625984ad22511ad6afa88f9108223d446f88f711aa00b40f4962d08a613d458a457d83721ecc2be408381062ce435a8cf51e8d3ebe5128ef09f5b1b4c77c4f4789523b0a0bdc17b1cf133d67a38fad0b363a847d78ef119ea396a7d7c0bb1b12029c90c88dd1086234c46f88db112e00e434a84b70892015cb8380792af6050409d82690e762efa7d6d1ff2be93a362cd8c45285207c409d8e8c9f2f02ec72d46b596721ad47cb4fa7856630ca35acef71d421ad477b84cb019a396a735c1b91cd53e5e59c8f47010539ae740970b1cd53d1e2578ef49e1716942cd8f0a9e5f289488d4f19b0da3d0216fc2df1c1d3ade438920915e53aa651290ae8bc700b42f1965c9d2756fc7a04c45806e0174a13813d107e20f4ae2960111aa2444ade4b398962020a483c4ab1eb91a9e0158057096e2ce45e195f5027a23dc47a88f9188a235446f8841174658b4abd80790bc2241a0f4c057096e00b4afa8bc3167223dc47a813d11aa237cb16845308ce1c64a3640838d4e07a475b8e931d523c640418ef10cde3a9a041cea101060b5c98084b71df20acc3378ed09e333adc74986a703d23c6475049cb857a1e040cb89ca9e331ad477b4ed18da61de4b4596789a7734ec2c74083810647c275bc6a703d2396c05d86a703d2396c7548e930d4e07a475b8d891d8b5c3447a88df1d77230cb824eb78b42132c02f8d9318563aac61780572e1a00ac47b88f511f22ce490488df1082050409d970500f2093c3b34ea98d4e07a477741058cde482408288b69d271a9c0f48ef49ceb036c09b4e478f021684b3c88f7123a4a3c9c0494191ee23d490491e92afe53341c4988a914f315c45381b91d25245680c81b92a6641ea246c5010eca4d9216fc0bb1ec907a605f848d2162245416f81e91c8e25042568e0c85bf42c416f80b91b512506c3c8e7485bf168425b844900ae5c3401588f711ea23e459c88df1082050409d970500f21ce413489411d522cbc3638449061e0b7a754c73924122efe1878766928302e47ce448d891a24544a08bbf095a381a753c4b7089214b4a72896c977f0174b8695192a3e23e40dc8841284e07a47538cfd03d20174b8688f91082509c47a9519144a) (q (ReplayFast.packedGroup 6 0xc404d884711ee5c3201ac0350526463a3b0c7710c150a4e01a82930ec225944e2c031135b185ca95496580620ac4052c0a500ba12dc04d8e29109a211442384ab052a121c955895123d2237c47b919123e253344b684f105ae06e48c6919506f2464cc23963d0d8e19a42e185910cc24dc42c5493b840a04e4ad449398b3e1b4c5534761806a0a4c15891190062026c30bc8472e290e06b8086ba852700d43b082930702240c30b89098956464230bc031096e0afc5dc861719364a5c30791930a8b1b4c17791950d7e1f2495f438192063e02149c29307a2151425583808a8b02ec01884b72ac61514422884711ee38c4177819509e234fc71993011c550f4605d8e2885270a4c2558f8685273e0401884b72ac60a4c4268845108e225c47b819509e234fc7c58f8307a25d72149c5451f110a0e1418293197d1d8601a9119120632b201ac2b1095e12a4018809b108e23dc4248867108a47a442692ab0a8212dc224911f19c2339427891230ec20174a1d896d299a40ec88d81b92e164bbc7eb9121031a00d23b0c031096e026c42388f7223e13c4891884511be24243b08cad22362ec4abd49099212026a2b5c4b7252e026c42288df2bd247a4a66856b1a82465a3b0d11f0c2e44822eec07f1de9172e03f8ef88acb42fcb09908489f756544e244dd8aca22ca01ad5a7308e61243b085cb0bba13745a5803489bb137427d49338f1a2082389c5a1032a228a286c7310a19185603f8ef68b73211ca95453d80fe396a278c6d32fe913862898aec88db4a4cb7c442b80fe3bca1bcc7c90d7e183c9c8858e86ab0e2406381768383592c7e2415380fe3622091cea100ff12c403f41118d121d84270871280ff02fc091811106aa259403f84b3201638e45d3912880ff048c08880b900fe12ac7c8407f895601744b2812302220d548058e3900fe00a4a138cc5027a20f4654842b237633ac8d64123817e048c04b846302de5b6c47c884102220d5405c8dde8247025c231816f02220d5425b81232f6e5dcc4e34123817e025c231816f2db623d446f966f0da204441aa84ad135a3822088c0bf095a04440e084b3126504462568097096e1124231846d2db61b4408888f711aa048c2788153127602e46cf415386aa02e478d412382a65b6c47a88df2cde048a18fc52d0b2659acb24425181763d220e0c4b3223d01fe31a8463237218543658378802b05fc02b84b70892032c7e09427038200a436886c7107e20f4187801500fe237c57d957b2e0a0c7c39d84db04a216e430d8939126214f4b1b4bc38cde0acc6824bb18a2654d2597c02d1195217e47a8ca8822312b4088474990be3672088c4b30222025c231816f0e92410c1aa86d1017e2f0a3a4cc570a6612dca8a88f706aa11243a4893b298a0b7a49dc0290b4235d23a4d4c51fbd044604b846302de04443a48ba7165e02fc49d4b2f817e025c231816f014e12dc0888749006e58e45d384b312fd1d261aa8fb1165e0d544e8885523d2210447188f50e92271a5d3cba71531044604b846302de0d5425b951502222f245d880bf0172365a5d8c35518ae02fc6d74ba780ae509c09e883d2b8a237c6684b2f81723c8a58acf8f017638da562c9371216551a4ffc05d13fd271e05f8dbc86ab12c41aa4715837a0e340bf8af28c774f6c7904355895a1c544e3896506aa02e47af4355817e12b456280b9096e545447f887f11f2210447b928f0b42085c25984491eca367c368843512ba19bca628f4f29ee06ac799835525ca04e40dc807d03fe18ecc2b4ac5896602e47b28d9f2a263cf24e3c715138e25945628a4d037206f4a9984ad20792b164e387151629271e05f8965095a12dca8a805d11ea315caab8123a816048a4b2c09708c605ba38ac0bf01c6025c25b844908c605bc56289652f6e1b44b6d85d12c722f445e688f711ea000494788d511be2ef422784670c2619bca6286870ec21c54bcc4965958a025c231816f096612dc71c8a991792556436a96e3237246ec8d687c912ca02e47c84965896e2f24afa8a99005a015c4b289c7107a4e5a562c09708c605bc25984b70892545447b88d51266291636884f18ba2113c94784f09267025c231816f096e54545e48cc3096e025c231816f2a2a2f2422680a7174d2196bea95ac89e319bcb8f94c488d312dc265846308d10d5679e8f3328fe3d3a0e0c057005204f41aa942682df11b44328083038213c40b78ef29223595436e81d728c9108e169971682df5c347cb88f523d253340dc91f105ae12dc4b688df14620a3c02295e9261e144c30786bf0e7e3a2c0b785f9122224cc162988d315610dc21e87590846199492096031cea0d82499d1db036e05ca488c0d702ee3f448ed416f851e00f432f98bd23b60fa40db81352bd605ba211c73f003a4d5c3ea842302ee3a3a453c4290d7911b604181c109e211b4265881b814e0312236c865010607042788695042e12dc224846d1cc2363c02b970d11ee23d447c88df108255eca1385131cf2206c76484ab1e1a0bbc337959529ee3c1474881d71e8e35da236c8652e1a020c0e084f11cb6020c0e084f110ca229c48885fb11ea237c47b84b708920a2417793610c1e5c14337959529ee36346be81d71aee02dc00e804f263e05c42368ac52fa5244647c884111ea237c47b88d50b421a5410b89111af2) (ReplayFast.packedGroup 6 0x1a9478d427ba9ee0a7c9e141e58eca4e1c511416f833a35320a9c195032643d200ac153002a33f45fb4015802a18520a9c07f1cb633d400ac16f0952005403f815300ba3eba0a9c01500fe12dc0a98e551d8e02ecb718bb31b05054e00a827b085601fc23188eb02a6320cb718ef0802b2d2c00a816f0c5617740f286d30b950796684801597ee01fc00a8e5b04f605bc022812300fe07943698ef304fe119c5ff87751d9d119e03f816f024602ec0f2804504f63bcc6c4827f169611a4afa859125ba119c3bad2ef127e110ca4941e582de604405d8123008a01fc25b84d111ee23d446f846503ca14f43ba88c30f751dd69478d811afa19bc15b817f18be1a2c0dc877b2f9d079613d869500fe308c76487b91b1d005603f8e5b0eea2fdc0b7807f01762bc43698be903ca39bc7578d831d9e005497781d71d0907960918289017601fc25b84cb08c639cc6c48057284e04f441e95c511be170c0f2962a97d309ec0b7807f1d7239e46c78f11002a4bbc0eb8e9095e302ec5fb807f096e134447a88df08ca2bc461a8e6e95e301fc05d869515e23f046c44af180fe2fa43dc8d7a8eeb01fc72d827b008a048c03f8ef30a7b0bbc13f8289311a10f421b95c7197d09ee0b784a904f601745a5816f00fe12dc29e8775149a28940dc81bd1d8e3a3cbb9970b1ced1dd65128f068a7b09ec31a8b4b02de01fc25b84cb08c618ac57885dd149a32940dc81bd0e76306c3a5853d18625c2c7428bef0ee930c603f8e6f17d21dd260dc12300fe2d2c13d816f0c562bc42ee8a4d03723294289858f0faa1f3cb6d88f7251e06f41628c1b2e1606b41988e85074e19bc2e896290801306e03f84b71ce614f6bb98ec284f709ec29e4435acae06b4198801a84f705bc13d84a908692f566c697a51af9139e2e88bd4886b2d2c05d84352db612dc03f84e717923b0a273c07f017631346c1443580fe12dc7658f071b222f24b71427b82de12a413d80bb0c6a2d2c0b7807f096e132c2318bf72db631143a588f718624824c08843509ce360c7428c732a0510d6bdb96391afa00149ea43fb856e55fa13dc16f09522fdc09184b700fe02ec6228c31066205bc0d682ef18360b140228c4d17fe360c21a860f0d8209ec3e787d5197e0e9c21e83fa989b1b4425b96390002230c5de4c458da201fc25b9773186b3f046c14c319cde5edc6bd4c1b83ae06a405b801d02e12fde2ee8b4b895e05be5a5805d08c605bcaab8bf70c29303656288f497ef2fdc5a5805d00fe37ea5fbc6b5169701fc5a58e5a97a36184511876528c12d2e03f8eef08c605bc03f8b4b2ab23b1477b4bb391ea237c5c3c8c32c552d2e03f8c0c95e31b4436a8f148b9f1dfc2e78686861b0c345d946778a6e19da576c2d32c25248e311955a89371f3c08b4327a9ee3a2a10ec0192bd5048e01a8327024500d610e8035124650c441e849b096e210447c832700fe133c2c895891de1087601a8923286220f424d84b7108223e410e84ce8937126c01a8923286212dc41e88df2c56183c193807f26c2396a24dc0351246126c57645318a6219da576c3270c29248e193807f1b12248c57680350d960174193807f1dee28945784aed924601745768c1915e30c9c01a807f1de22d6477c940b10bd2bb601a892300ba0c9c03f95571ded248e19388eb80fe3e5a464cd9301763992315d2ef2a6a06e42898af129990c9e3158903064e248c31580352d5253f2315c62b119201741938ea88c5718ac46488eb064e00d45ac940b11ea279c85b462b806a232461b862a958b237caf4851323d253340dc8d3a91d723ac1938923895e42b2475c8c9064e00d425b90b32d521b44b6d8c9b16f623dc002817902b2250481048e1896e214c47088f711d523261938f1884a309446f6467f9bde02ec7a5462ba16a0c9e01a8ce9064e12dc31543d187a23e02193c67f095600d419380350ca20eba33fc031006a19fc35384af22311a9eba088dd109e600233fc03500621944c00884911ae5d0488f45e1ac262fdc2e18b68864f017419344679f5a3bd216dcd4511ed08768f488df19b65332041c6c70d9a3c5201ac463010612dc265803512c600cc069821d05b6015c5f683392aea5764ac5805f179e07a446a85a503ee56845b486d72bb6255c41e88c911be473cb154339896e211442488df1082235cb1593412e0e56845b4824f06e216d438c892285b7087401a986d01a5087601a80d3006612dc2658449193e017c16d8057170e033c5e786a72a12119c42388d50b3656845b493b90bc2087419c883c85b700d468f84cb006a034c02f8c9f12c61c1c42388f72bea5b8c2d282db052738d471d8bbb1c7900d601a908f0526240c33f84a915d919fe149802700ae00d425b9855108a2124423867f11be210447b85632c5655ec03b92d12dd6047c0a0824f04ea2b14443467f908e23dcb7190ae852700d48478293095219fc78c90ad0b422d2c5d8c2b92d052d2e02e84b7108a211c8f488df11ee47c4a6684f12c7a0b5c0dc90b706f242d233fcb4b215e01742548c1912da214c42390ad1d4e19fcb414b4b89522d2c5d88ba6979b065425b88451096211cb74921d11ee542c33e9678976319bc15c96e9108a5a0a5d3cf45017637aa5a5cf43017637a2576c4ab2175271e2558fc492cb099485a4293895642ca01ac2b1006a))) (q (ReplayFast.packedGroup 6 0x63402e802f287206e4a1d83e701e6258c03f8463036e446c81d817102e62f5ca324299802a01344b18fd684f703cc08884a90176013400a84b71f0202ec2b58f5281e7006c0918287009a005416280f302f20a6413d84a90bf648c49298171081606e442994cc84f70054026896304f603ca186c015096e25e48f8800524150a6607980bb002a0444254818d053103ce091828700360dcc24382c50bf64c7c96681390fee0c6401e8245040e48c4b2184ed061a013400a84b70572516404e8c61071221344228849108e225c8f4886711ee5304a6680f309e20b5c0dc98ab02ee3eda1b9c30d02460b1400a804d12c60a1c25b82b9013a211442391e911ee47c427882d73156448a186c123058a006c05d8287009a00f400a84b70222121c2fd9643263e09143fb84ed259a081c18c8139057202744268849108e225c43388f7298203cc2788df082230054026896317f9006e00a801b15820dca00dc11106e6107c32e8123050e005403f98610a0617bc0ca801b16ea355c0f2401b86e6118c0888123050e05e416297c32cae107cc3083310036116c300922b2b1e2a72088c11106e6107c00a84a92829044608883730e160052088c3af00ba0dcc0268015096e112436896db194a2ef447b873b0c264a3c904819502fa306415c866f061a491408894c4875f0dcc05d8015075e063479343af82460b141b9817901760a1c0268015096e1b44b6d88f7108e4a3c15c866f02b253cc3448f170b8648c4a5f4373875e0dcc2128015009a12dc315809d108a211c8f488f7299a25b40dc874b0d8e2dea3a5c4f12a2a46848cb91a325de463a315c373084a013433c90f9002910960268015096e1b445bd82c104a90dce1d78373009a005421282b918c2027442291e9299a06e47e890608ad754bc61345038a0610d21b9c3af002a013415c842506e5107e00a804d02460a1c33c807f0996118c20f856b02f218740c9874a8c3b0b145d045dda472006a20fc56b083e0054026896302460a1c03f827d169206340c98fdd1f921b44b6d8a4d11ee06e415c866f251e4c6c32d456b802a01344b182b9013a211c47b96db2239107e00a804d12c602ec03f84b714563c6c368802f083d10960268015096e1b4415c8b7a875f0134038801505720ebc04e441f8572326a205c179002a52fc92943c1881623da1d7c84711ee5b6c1e04373802a4004017856a84f706347eb404d802a048c022804d050e109420f827b0f721dea13dc41f084a048c143804d04f601c400a83730a2a0ebc2e582ad2a9a02722e5c5fb0c390dce13d8373009a467a212c41f0952013413d801517f24644801954d2af9107e00a862b009b12bc09182c901760a1c2e5827b0d2a005403f84630bba18d425585f506ae2f6451387072d7647649188107066e084431986610cbe0244c56875911760c1417a8425083e31a40bb90ef257e2aa402689e88bbb12ac2e5827b0bba02ec00a8775186e0dcc0ca8f5e8eeb01fc5158fcd224d177605d80150e0e30dc1b981790bba33522e5c4af04f61a54091801508c61dd42e5818d017600548008c3705311dd613d8695002a048c23183730176172c800802f2c1e026442289b91f09172e16480bb050e00f42fa835717b20914083983524ce0844182863305ea197c1a7813526b21d621b9c0152aae5574000934684f7005409180bb06e6136413d87750b96447c3dcc2870a0610d40c990e88b9702ec26c8287008a172c3bdc1951bfe4c0c6ac8bd08eeb0dcc00a827b031a400a35ac195031a402a2e5c195225109ee1b991a504f612a42e54435858a10d2315c0bb08d109ee13d8373232109ee31585cb024601141b980bb050e005425b84492aa65454000800311ee23d4423809d04f62894638940f008a0dcc0918287099661842f78ac520ea35ac0f2427b90e2314c15a90e930c217bc0f2827b1e7518ae05d83730c5601741b98015096e289435a92b30d4a21142c8958923311ad602e8a2506e612dc265900b20263034a8a462b802a12dc7c88f290c2b168435245cb802a02ec1b9846989b2447a1b9c4ab095e0dcc234817902460a1c00a85cb0c2a289c6888d5a8c2b0dcc23480150c2a065489546158b9605e400a81530bbb005438381230996118c21545cb802a16de0ca818d201911a6257812302f20a1c00a84cb08c606540c9818d0b9617742348a271a2240ba234c05d08c6048c00a84cb08d21c1c51285b708570b241e2828730c20cc421545dd88c6132c0918015032a06342e5805d079e1c1c5128d09200e1b545ac900e8b9705e416480bb050e01c466a8f23144e618419883c5162a10ae2fe958f09161d6c54e4373895e10ac00a85cb06e644822e5c0bb002a3d9c64f8f92885712bc00a842b06e61ad46ca446980ba289435a9125224e2d64a05885f2259119ea058844885702ec00a842b08ce118c09182c901760a1c01e801508d23d7c7c78b2328265a842e1863730c209147aa85bf056a2a12234c123059202ec143803d002a12dc2658463193e3d8ca8a88f7108e027415a8f4f30c20cc4b2b85fd2b1e007c245809524562a72215c123059202ec143803d002a10ac233c63508ce1c1c7af4467802a327c483442b802a048c25b846308563d7c7c78f231646504c35286d50b86166c7ca82451f1a1f242df86b88857005425b8c9f0b42) (q (ReplayFast.packedGroup 6 0x5405d8f5b1e7e1764074427b859a0054231833105260a7c9b08f5b1b46015c13d429f8b7e331a149c01508c602ec143842b1eb6260cc30427b80660654ac5970f28261634424425d8cf201e400a8ff1002a4f947ad80bb2a123812113c529044d093e99586bb260202dcbd08ae0843f0b4c198933881d33ddcba78f5a81a3203cab3407980f23e1c25980791cb5029654b855080ff12fc5824079814a03a403f80bb017a01e416482cf002a361c7738e9f04de50c441f888111e614fa03cc01501a201e20f4c047022623a4432415593f627dc32189fc81fb005477040e9802a01fc07e80e90966396a07ec2ad002a034403c80a5802a029203cc0bd0176005405c8ec11dce361c02b8079135e3a7a03cc0bd002a02e476080bb1b0e00b402b8ee31dce118c24782ef0d7a4d842df8047198e43840cb80f3048a092434982670ee21da492f8079177620fc772891d2a1503ce02385bf0ca648dc182824104ba205407e808080ff005403f84ab01d2034625580a480ff01fc06840e99cc603047be40d1802a396c06080bf1eee3d6c78f88691b45029605c80bd1dd101fe05d8015017a02e4760897b1b0d013601694d308a5006e1ad923723ed005600a801b00fe013425480e9014a006c00a80f3057203448c941238da22a6a079c015003603a40528027096e0ae45dc8c9b252e3e04307854480ff03a403f985481d3013425480e92322029600a89030037013425481e901e6006c00a84b7049e133c091821f014a0ae40aa809d10a607b4a6641558572055404e8179303e374a091c4b7049e133c2c880f30036211442395890245093e0f480f3002a006c47b88f5108e47a4a6681b9043e093c42382b902aa02740bc92e51ba5093e47b884703d203cc00d8015096e11246de8165057261346d7809d000a05e44a041e9809a12ac0f4421f805e61320f4c01b1c5d048e4708e2a81e703cc254804c81e703cc47b884703d2006c00a8123043e309c6fc421f908e2ec400a4123824623dc0f4804d0036005425b821f108e2f4c15c815929e637540f28dbc843f23dc4238015176207a602684a903d107deb718e4083d307a447b80f3896e133c00d970d01e6369a0f4c04d0246006c00a84b7089203a471c88472afa370c5ed81651bb607940b790e883cb035c302804b058a0cc40f297f70bde55c20b2c871108e062429994f712fa027414f800302c903a6255804c814b006c6dd404d814a0054074804d004e015c0918217096e11244228849108e237c42088f72af658ac96880772dd65b6c2678371049e047c13a8887126e242c30d86e70cd6137428b40a5802a03a4c2a804c80ff005401380570246085c25b8449108a212442388df061e210447b84652c564b44268863f043d0136052911f002a258c0748015179e005402688472bb20294a07404d802a03a40f4804d01d20054013812300fe12bc26c82770996017ca84901883d323545e7404d802a01fc25784d901d2013425b81e92bea4d84307962b11ce210c13d41e981d2013403f854103d104462e189c081d303a4052801b279a0052052c4af00ff044405281f72232005405384d9014e005425b8679068601fc0698bc905264d0450a883d0c6e2ca2149c015183a191468a41f7814a240c00a40a582220174053801b002a048c0528e090066136406982c92aae38ec6848b9f0daa576471e82b516b237e42f08e34814b006c0528e068223044488c8015120632b4088c0150246258c088804d03ee05e44b180331bfe1ad45e782c50ce507de00a8963022201340198123042e2fb402b80a5096e0a4c06986d529fa2f247ca95f5056a3d549ac85c303ee5712149c01512c601340bc81232a122f3c46a95a116d213b42e181e92bea5b8c2d2928315624d6480741e98246085c25b88f9179221040f4827b83ee5c1a088c0a5002a258c00d81231b4e38e408888f7108e2354aba95d92b422da40bc82b509da170c6fc8ab10779044600d95f501e7132c02f859b0b4a0a4a074c01b1c0d029664f801480ff015c00a80330246085c25b844909a255e4ba887bb153223d407487190e7225642da88df0bc62b7caff404d802a55d4091821712ce0ce200dc0150246013400d80a500fe14540798c2704a903ce00d807f0246029428a84a9009a01c400a84b7108a211c8f488f709e209542b583d1232a47c44b6826505ae4634980919280ff0054026896300fe03cc0c990cc81e701fc0528015009a258c079811104aa0b046138c61108a19ec81d40f3802a01344b184b702220174079827b05720274b7e8845179a1b1c8f488df23e2533416b81b92246446c1bc912084f700540268963223103ce03f8015009a258c33c84cb0fc21b4c2d28caf0b661eb45c0407f814a006c32e8015009a258c091828700fe0b14c3083310bd617e4ac780f302f206542b797c3078a051413d8a3b19ce0a663ca870906c20e64200427b82f20facc3483970a1103ce00a804d12c601c425b80f3195a048c14382c5002a01344b19123057219bcc5582d7061903ce1e084f0814b006c0918287009a005425b80f304f60a6425485cb055a0dcc01782550ad602921b9c4a904aa15ac7ff429984f6017400a804d12c612dc14c802f256606341f39439108e06e447b84f106e6446c89192ef075f09948904373896e0054026829904f6) (ReplayFast.packedGroup 6 0x56d4277826d04d2086ca874465999e484a10aca670429116e3c5958a8817015c7694381817612bc05f840b22de102c1c0956f22e6102c851840b08b60654770445b88b61764a09840b1dc1116e255840b221510962d08f80881702fc25783812ade102c22d84250066118c7a186a71f1d118e019952b10923d047c288d72775116e2058906884b102c72d44118972554a205c3812ade102c2088eef231e349c85644119966104220fc03b25451046b6f88f711aa5a44750440b9b2a12ac6e389c5211d0ee601d949f25450e0613580bf00ae427402b84af1ed60ee425e914d0b420e021f3c5c321ed01fe27b807f28410f062ec9738877b225c8f3871487730ac4769437986f23a7415a908087033b4c018929686f30ac4bb743719ef6461482b81cb1fed0ce62ec97310ed50c36b7c911a854718d4769870721f909ae02b9140849f1aec35e85bf0f9604c48eb411782620d8207ed35701ba008a04fc2d30c1101e6a83869280af12cc00a8ee100f20054257805701fa01e404f84af00ae0a24164962306ae0fbc18285f526b24fdcbee8116813f01e400a809f049e03f62558635067212bc436409f849e005487084ab095e03f4886816f18e2211481c91e9013d093e257805681fb18d4074c0a701a501feba2855c80f300547708079095e015c31a82cd095620cc00a807f019e21148f488df01fa0ce417793610176571c35e860f0c46093c6bb87d501d1093e00a837881fb12bc02b86350956130c02e94cd23e206e416b88af07020174053801504d503a669e82830609033e074908d2b16429203fc079095e015c31a82cd095620cc00a80fd06720bbc9b080bb2b8e1af431182a3095e03f42558015019e01fc88540fd802a130c02e80fd214600c4a95884523d2237ca6691f1049e06e416b88af07010a8e3ea82832c2a32fa03fc7b3059a0054019952b108a212448b884111ae01fc9a0826716d20c142e1841d02431474349407f956e374403f8e20819f005488690a51c3e033c1b840fd802a4294090905280f301e407e409fa99a47c40dc830c80f312ac257801521c2064c15180570c6a01e419c936101760dcc3079545013e211446f8379a2e212fcb158e1c86e70bbc0eb82e486e300548bd8e1f1eee12fc5c342a3895e0a8a186c2d705cb1af48ed96e0854712ac02b8015014e2074885427b8b3a4c42135c0d304f501e6135801521c212bc0d9933b05460b9474f8ee3071a0abc03c8e5905de2eec35e8eed23aa10c45028301145101e6261805d00f10b96257801521c24cec0d980570c6a19e434a9545061a0dccaa290e1267619e434a8f771e7e5a0c01889bf109a211416b889705c90c3600a954518c10a8e25781b3002a43841868e9f1dca3b8c10484bf0a720e3415785972f4a06fc43a8871112e24943a682a2861b0054870933b00ae18d433c86952a8a0c341b8837385de1af48ea84ab002a0dcc04f430d802a0c34638917a85cb1af48ea82e486e72134422889705cb479c1c6981315e628bc50284110db20bfc4a989ef113a0934172409fabb2027c018908c86e33cfc7bc80312b925e9219cce5901a63d6a186c9ff2392000c9e94293a4fa5e9213dd43f221d097648b825c84d70054828425d837202d4399857a824300c4a1d405780ae00548b740e98062600202bc4ab00ae04840748229812e206a074c121002a03cc09080e900ae097400a8c712072065411490e108ce05ba114c05d0986005423182cd034210ac84682b1041200c404d8229141d0976a05899e8243005409084b31dcd048609080570966206a127c05d002a50fc4e89054824303a402b8015017e3b04261940b11a65d0474f812121c2093c42a885711c6249c987860f04ba3b942968597038e15ec3d986b884bb502c4c6801516b2045c77687b30b4610c42f2877d0c7a2022127c015299a27440dc8e8907d2476c08b4121802a02fc760805d0986118c143842b30c206842e18e8913a2517c429800329a103ce383911081d303a402b801501e63f54233957c81e700549f28ffd08ce55d2074c05701d200542598ec11ce252c46c340e9802a02fc7704079837a33ca02bc4ab0cf201e400a846304ba03a47bd911101764d84711848f0c1e015c07990e1033a0ad4aba970f28260ee44268845109213d444b88df108258ac2359707092e12fc2898371230a2444aa1967120ad03ce00a8f7b08c64d842df80bb1c46015c30782ef1a4a348c34a8449059a331c85880cf04120ac40ca958b2c5611ac1dc8ab527ae213424b826904da048444b94d481d3097433c80790d2a005423180e921c20674079824f01760bbc9b0848f0d7a183caa291db04d642344f88e0484d7027442488d71082211446f8015068600cca0997411962379402b83b9272e5c1c235827104d62be4590811f2f59093e00a8f5b2e063cfa079c01521c220cc33c807908c60b2413d848f01e63d6c6d19413056a2b5c32283b881e7011c16482ef26c256dc35e85bf01e609243498245066e1da43d5932b049e019c3c7427b859219e403c801508c602ec1438f5b2826170c34996bb0b7e1ae45b5863881d3097433c807904f603a400a8293211a381415889f085270a4c2ec974e852700cc1a182cd002a32c46f281952b16504c42288490b86237c42088d726b21a4c5ad90ab0ee21b7a074c67900f2)))) (q (q (ReplayFast.packedGroup 6 0xe0601582c9050e0c3c032841f008e035cb6b95b710660e041e6430f85da0c3a1c0c02b09560a1c1648243069a05e434785c301ae0e021e6d5fd2ca24bda1c0d2bf09da2624067817703720eec1c084b9099e23fc43f820087030e0410043bb885a2c2c564438190f621fc46a92b5089e44921a6c0d7008e2f1408a434781ca03121a2c0e506990d0e249822a861f1af420e830484d761ac921422bab6e086c17688a684371264a22847481db035c1968beb28665114921869281cb12ac05d82ef25fa1af421480ed01ca07a617786bd25fa02ec1a14131a48626ec349412185de4bf435e802b017612ac1f3804708520b240f181310dc208cc117869319a60c12076c02b05de1af48ed92fd085234c416495b71066075ca3b81d1050a0c1422195f3102a2e2c2d7956701da04841e181b7068e0eea090c02b1a6256dc41982ef25fa51dc1648285060a110c35e84292be607445c581d70fb612ac4c481e881db0bbc97e86bd0852075cab38d31017656dc87290ed068a047c076821b1bf103b625c84cf252603b208fc3c3036e0212076c04701ae04340f4817909da03b49ad8eb481d32a0454883bf151d00ae259802a819f476cb5883a08137124c23a402b8056428c04d802b04d5026e0158ee1019e026c015838125b60b5c255863501d238142de8f5a819f354404dc4af00563b8401583811c3a0ac401580cf22e60c3c015809b05de4bf40dc826f031212ac886409b85de1af497e84290372048413780310136213442288491096221448b884110fa4874b8492130016477c2e185d70b8e047a090c2ef25fa075c2559038823f047c1668120823f1ecc02b90e1032612ac8868cdf221e165c63f811f0a5a136c2bc40cf895e00ac1c080cf1b0e3b9cb2988d9243a234c8f388db110a09bc2ec8ee3007208ac4658e588457303c605803900d64d8417780b70c521af40dc842910d228740268e71055a002c004822b2c6a0c6474481d728ee3b941e690e1087a068420543cd832e0f34a8540cf819e0e040158d271c45033e01580ce88131df456e8431037221841e940cf889a45ccb2988dd109e033a08fc52d0b2e542c2bc81ff0ee2047c28c8693121a0b34498877721c100ae257802a81cb078c099898a80570e0401580e51bcd086e29685930435039601580e52159086e17792fd0d7a06e43d984dc81cb00ac750802b00ae427401580e504363d0425e953084370bbc97e86bd03721ecc10d859305ff14b426e421baa5a3544858884711ee279c8578bbb09564262072c02b01ca119485740e58056009c0728cb31e81039607295b7008a2eec9b082ef25fa18a435e81d72926160ca95819506c6212c423921d11ee279c81485a105fe41ba072c0e9216100ae1c080e5005638a2074cd5101a500ae01580e90436102407284ab08d5137625c9275099d11ae25c8031161a5a32204c0310bb22e8a10dc0e90056039410d8d950972158c01880d305de354497e86bd0852166c5d192990b860ab415d86930a3a43c2074c02b01ca00c420484bd00a203a413792132916577442088f903da579a074c0e91b29119e8d58291224910261c0821b005603942048977231a3e041778bbb25fa075c255912d07d6606c654440b8a3a100a204c40909563d7c6a891268813113406982ef1aa24bf435e91ab07cf16144c540e581ca0c3a1c1c031097a5a32187c38101890396072859309725a3c01540e581ca086c187802a86e7161423d430f8b420bbc35e92fd085206e49b086291aa235b40188045232e2eec65f858303ae0d8c2558b752a56212c423887d243a23dc26784d5092a4efc17f870522710bfe26a941307ce0b3418091db0366285c51c8a2d0812233a072c02b0702039417f8031177612aca958849108e235c47b974113ce384a17fc0312a56212446b93bb0956382a072c5a101c906260c4853325a90396015821b09560bbc35e92fd08524d84314826f0c6a01141c08493115e57dc54a8585244e126418182ff070620a4568879d05764392015ceef06e614b42c984b901ca086c015806b2df223d448b8ef30c420c3c35c4373843600ac072838105de354435e92fd1e0a0d0e2c284ab13150c3e270847a84bb144c2ba40e58056086c1c0834305de097497e86bd095618d424995f70b0a3bc2015c21b068612ac76180e51cb600ac1878051097a3bcc77c92db0b3e0b5cab484ce861f3bc477981cb8f92188435c402b8056232c72d40e5868612ac76184b90b26133c47a8e5b088e00ac02881cb061e305407243438702362210dc21b00ae453210dc40b0702119c018867900ae1a5410d846b09ba140c1a185a12a56065422d9531109a212c423884f256a504c24b8897243a23dc27a84ef0b9a28cc1f382ad059a14245dd83730a2e4bec12a4517a1da51a482745099a1623bc872450385de1af4ae39361008a015c28186230b4254ac425921d095644045dd87d522120a0c65f850921960dcc3be906f206d142616696148a07015c255910289bb11ac10d8057095625dc8808bbb056244249719293195111ae10d8465897254c212ec52d0b2612e41778465009e5be405b825d11e9119e02b914d00ae3b4c4e28f6a8437015c70a41cf80a229ea0e6c0512425072e0e585932a390396223802b00a2164cb7c951d11ee23e407281cd039e2354420962d08a6) (q (ReplayFast.packedGroup 6 0x10f410d836102560e7c08740f381e662321e5d47f03423f445118beb0926227c91f8aa3043657dc55040e581ca2cb203cc4b300f10eae5658abb07562b1a1e3c06504d600f404a8475046203fcbb443bf905234b441041378a4204da00cc0192e950e963f18b828437282c10d4381904a20a43e5930a86e300cc9df43498b5a22bc3e480b50a2d0d0e3fc8343170a200459b43438ffa1fec3fa8b34866f167c777970f223107560ea8c2084d71d0c646422b92664f7c41040e5877e0eb458340d58a4a262a049c8290f864f7a047c065008e035468981450dc204da03cc08f21c256dc419802b059217040738093036606dc06b80472dae03940858337065a51141a4869300f2102c24c93f50e121e343b4844512b616bc77088ab22f20ad44028ae481cb024c0bc808f095608ac072422f845e504c2278ee329763b92117cec1221a3d6c53a910e81cb00ac04981b3036e011c06b96d701ce20cc16484ab23b2090c28480788127039c072809281cf0bb41e388a725f9039607383c3011e12ac072822b8b86047e090910a81cb00ac08f8287017604d4870883305921a4c1c080e513764a2c773851d056a0dc208fc02b0592047c34985fd0472498c086411f9376499c142810d860a03ce17780c48127039c1e1808f21c203cc2e1810d023e024c22241e981222bfa049c02b059212ac17e850b115e048435e910d03d22044049411fa1c20f0c07985c30956110c1bf868f05fa22bc090811f222d0436015810d050e0b2401e82410042039c04790e1078603cc2e184ab140604840f4c2b51d810486a098ee0821b20cc01584ab018a0bbc69881e925fa1af48ed834306a6078c124817481e720cc01582c90d260e0412183a506060ed2073d5b71066039c1ad834f05da0f1c97e94770241039e01595b710660b2427080e704d600ac16488332b6e1384023810d01e60f14ac7944681e700ac02382c9106656dc270811501ce17f425584931a4257dc06240e780560b2441995b709c2011c04790e10956050c8ec931d0242511407396d7004607840ef8127045621941ac86e1251208bc072849301e63b9a1cfcd21026d0d1e384852101350556402923b16fe1fb459940ed85da1af43e5925c81cb03940aa40eb94b21fa452e40e581ca192452f40e594d21914530408f811e0394419802b059212ac2e083c7073e0f9c07685fd01d60d1c01e8065050e142c1e5940d04824a2cc42926328920c1492188992f1e145a1e5d5b700421a3cbc9948281d700ac07685fd07ce023c07283c7073e06cc99982c9095603141e5828701d50f2e93192bf0b5a28e45168a0d075a0952075c1e1073e06cc99980eb01224afc2d6922b010228341e589e90c823d5a075c071042e4afc28585ad149626a451089e901d61c74bc840ed87ce0394047802b0a06143c076851d80560b24349931f04861caca4c80c52892145c3e487a88a2f1ae4237858e8a1f00ac1648693078e20cc255928b03be26ec1af82430a1308ac14384928a0707840d99333257e16b4235cc6313d10f9e047802b01ca0f1c1cf81b32b6e20cc16484ab07ce1384235802b059220ccadb83c709c24a2c5b0944524861b82270c047003a008406a878f04820cb41b08cb726dd11ae06283c501cd0f9e015804701ca0f1c04781b3266656dc41982c909564764349877107ce5b5c07383610372078424c8127021e13b44c493b726024ec416b859104aa11ac77792b509c2216cae18e5489c34ad42aa885b10ee1144ae180032c6a393a235d70f08d623fc95a95e71ebd11ae4278d4c87cf03547a640e7808e5b5c07343c780560b2418780ed850e0312073c361288a344c23a8be70925023e04795b7106600ac07681b7070217f434787bf0f9e1dbc073824902da04d493182e58b1620842d940e7805620cc07681b707020394073924300ca0312073c02b011e0b94adb80ed036e20cc1c087bf0f9e1af42e086ff0a1e1a3c07282c90956031417e81b7078609541f38a0301220ad47778ec31ce613dc07383c7149d0e06164814307020922076c02b011e0b94adb8833008e035cb6b840b04d600ac41995b7011e0b9406b80472dae102c19e84ab059203b40bc868f0b86039412080c5079a262427680cf02ee06e40e9846b085a0bf44a188af04aa1384761844f11b221f477785a104011386a09911909ba2a7c3be8ae9164e0ecc58c44dd9ed25b7c25e81a688d709541ddc3bb15922afc58783b3163503b606b804701da1efc4c481148817035c16491d908150b9617681d905c9102e9f6807887cf291c50483c714690d1655c8553151a1fc43fa8b42867b0a14a2291d2849356dc16480190042036c06f824104925934142878f196e1e22047c0e52b6e00ac2558345078606dc04783810bfa0cf43df835315421bfc0b9852523b616b42b483e687030b24349814313760a149184143a8661a4a047c345036e0f0c072883300560b2410b80c500e200f4143958f04820c3c12180210bfa05c4550822b03ce023c08c8127257e16b43ad870f149626a451080eb02850d1612a80e52b6e20cc01582c90956170402380d72dae0d141a38065050e4afc1878381066e0cb4076924306c205e4085869300f21dc40dc813327ea1c243b486bd05ae0f9c25c84cf11ee23d448e91e919de570c1e843e79de246347c18cb32235) (ReplayFast.packedGroup 6 0xac04d95b70d2600843a787c3003612cc25780f30242043422180c505de4d845bc923701660d7c0f187bf062e06dc0238ae08243008409040f389661a4c0158021088203cc090c65326c2031208fd15d1dbe4424a108fee81a33b648ac910328423faa03ccc0719ba33ec68380791a19026e010802b00ae12ac1648693096612bc2e185ed0bfa1d3c92a80d1007a0a1c2d785950136047c031c2fd0d7616fc31784c104820d7c24580632891047e1a1914b22ba3b7c884807922c9026e4ad872501360ff404940d180560b240108693095e12ac02b848f0b561d542ca8b5516a22d4c3fa9154813f3b6406991028137256c39283ba8127438475890db21ca432c03cc0332e990086015802100f2122431086b90ed247dcadb85f50b82024c1ac87c90496197c9fb871f2bde290c38440938c4247dc35c95b70bea4b6c2e0956701a2203440897dd01260a3412585210a3501e60108bd900550086257809b013e00ac03c82d3061e026c010809f850e00aa010c02b013612ac0108079084600f4169920d0a16041c032826b013e0d84918811f0d261e4c2758332823f0084015807905a6026c01e920d0b821484097411981ce3d840de903e81cf071c0df8f32811f1e4c1cc83fc804300ac2fe80790d1e023c2d980210eb6037622083be8043008404d808f005601e4347803d00ca4b142d987c905a60d4c1a78329087e0efc1c283c70a2e0d24096408f80f2026c010802b0232039c41c803d00ca4b1425985c304d612ac1d480bb08820bf435d86bd0c521f3c1b0964d0a4603742c4924309d606e40e984ed0a16023c0bc811f02420494a098e971cce315c78141259d9e1374896411f81c600ac14384b30b8601c410b812502d2047c36a813682d32a9458b8afd049a09ca09bc4b30f4628ac25e81a72bcd039e015803d00ca4b1425982d300ca09ac0158287060a039c65b85230b0e0d6208cc02b00f2026c010803d00ca4b1434784b30bfa09ac25582d30b820d441a79681065210f408c41218242445a092c33702422a7a08cc3fd080604641e681a12fb1046620183fd0a1658240d8858b2c3e492a010c5ad03d204dc41c802b013600f403292c50bfa09ac255807905a602ec143802106621384b2b958f06c20f340a2839f28fe0782010c02b00f2026c0f481370882165405d85fd0eb600f434784b309560b4c2858119083604940a68021046604ac1ed840102e2495410989c314a2297452589e902d6296a08cc02b013612ac03c81e90a1604dc2208595050e02ec2fe875b107200f403292c50d1e12cc1358057012a0bf435d86bd047218a4237925506c204640f781691df23e2c8918cb3232905a60b486d516fe2a945bb8b2515fa1cd43a384db0a320c2c207824d28a507be7f8916f221652f48b841e9826e10f403c41df96fe0e945c0416996de2dca09bc5ad0056026c143802b00f2026c0b4868f0bfa1d6c4148595007a019496284b304d60b4c18280e7196e04dc09581e8826f0b4c18282e9017600f403292c50d1e09ac255813706622584a3f84e12fb2044a09bc03d00ca4b1434784b3026e08cc08b80610362084c235413785a600641fe84032c1206c409b839b2c9905a62d680790056026c05d8aa105160b4c182868f0652100c0bc83fd06c60d3c1a88353007a019496284b30b8609ac25583a9042e19e434a81690fc220941c0876d0d6e0e9ca3f823903be07bc95f822f047607ec4f289cd0e2e1534191423b93a607c453b41ef966629fc0f789e283bf077c95f86db045e2554494836f047607cc0fd89b0847727540f88a788473170c4d1911c83bf077c11c863f14e607bc4da423993c207bc53e41df952618fc598416980f200ac04d82d30d1e0ca41fe828b075219e492a86b902d22bfc0488755070d05a6032821708de5124916859506ca05a43af8b54825f56dc34987a112e504b637481de822f0ca4119823f022d026e01584b3013601e40968aed0b6504b6259809b00f21a3c09684410b6504b607395b7106600ac16980f3066a08e42708403049206c204dc02b00f204bc41980e72b6e12ac16985c1025a1a4cc4d87a10f265114384851f013504b60158079025e56dc096843d10660bf40628de325f904b6015883301ce56dc0798335047608c43c7812d01fe162219ec02d006e00cc6bd4335ab6e20cc01580e7067a03ca097c079025e1e7419a95670966039a19ac12f0d7a2d14adb80790d1e1e4c3d084ab00561704c4d82ed106651141a383608623144c5e0412f895600ac03c82d32b6e1a4c1e58311065208cc11f840b07b220e4a22802309ca56dc41c944508820cd437f809b025e1492272d5b7168a1dbc68d8360881700ac03c82d30d260f2c11f823304720ca418895b70956102cc46436596562d545888bcb06c90f9e5c18b810fce2cca1e5c02b00f20b4c34995b7079612cc41983e701ce0cf43c7824901ba06c4b26840108061db45c8440b89260bb465b944501fe11d21f3c4ab092600ac03c82d300320c3c41995b7079612cc07985ad087a110410d859507b605c41098a3c87b70f6c0d843cb80f200ac198804709560b4c2e095b707961e843c9868f08464834ab887090136139491a821e879712ac2498079005612ac1e582d30d26282c01585fd2b6e011c25584b305a6039c41984e1067a595c00f847501e6))) (q (ReplayFast.packedGroup 6 0x3f4482d4137898e071cb8d9574823f16743da87e523023bac29680332c41043601284b301cf006c88687e10b5e3b040ca852d222a13143da859d0fc219d407380bb1c0a047ca9693bf108a1ff4459899b2f76265a073c4c51eb6071c170892a8123394ca038e98804b12bc01287e1003616bc08680910b321f84073814e812316643f0809101cf1ed409b40918b3205a405f80e7012105a625c859909a623d48f488f7123a26647808e6502d213ec0e395c3059a0a74572410d804a006c08686cd029d05a678086971d79053e05c8ef6821b1b342cc80e7012202fc77b40e78972133c47a91e92dee12cc73240918966364a047c06b0f6a12e42cc88f5029e1acc48b82d70c1e4bf4ad1847a804b12bc2cc87e1003616bc01287b50d9a2e0c09787dd0be25eec3eb926b2d6a0d741ad840508522c941a186ff0dfa2e0457e8a7f061604341d8808f25fa14ac3198433038606fc5bb8b7d2d6e1cec129949c811f18d42cc86cd0f6a2e0c2148a7f012e2f6404780d301cd023e377834f02e605dc87780d7059a0cfc04740258972166400d8025012205a401984b90b32134c45188f702f2054c2db8195108e235416695d9193a0ac485e4169a25602ec0ca8e11004e228a048c01b224212e42cc801b0122054c94a957481231b5425c8599003602448da9299099e23dc42392b30562403451390bc812300cc20840258fc216bc25c8599003600940b480330122054c451409181a600cc04b859900361dac19c8b5111ee23545b495a10b8613b41d1845b201a42f40628091043d05a625c8f67225659240e38195034d009636a801b01a63d9c8959137002a071c0ca91072d5e384414a89ad00020094a2681390d39055624a93be829f01ac3668599098a1ed447e88f50d66254448b860f26c611ec24e825c826f04bc5c1842d24d655cc1a1413580363e22097cb832f762cca096c051024b0b84aeb4121900a055409088030fe62e4a090c155100a2cfc3f58b3a823f009c0198e0481d703ac3ff87ef14e1043e0b8817307c60062086c7dd0fae0d3c37787568203450487e914d03323f9a07ec2f30c8d006e257801a81e735b4bfc40ed8e360c82074c17d194503963688b00819f158c45540b3851e172a052c2b31a5d00d610b8034813f011c087409b8ba2053a049c40d064902166b697b880f30d6c318405785662ab2015c4c918b50086c3c8b8880370084015801b17b20d5c1f780ed14a6006c0158bd910220bf435e40218956006c02b802100f212cc15140798056006c25982c905120432031d071147d006e259802b0592015c01080630036026c3cb879d00f2204422180850d721af42df82f926bd021604d807900ae0084031801b10221d3a03cc02b059212ac02b802100c6006c04d878d0f3a1e6c06795b700f24cac05d82ef26c2043412c828516f2093ca3b809280f3026c01582c900f212ac02b802100c6006c3ce80a526021f2435c85bf2d76123c04f82fb0109029604d802b059201e425580570042018c00d879d0f361dc406282872d7616fc35c8b6b0c72039486e4093846e011c0da83b5016502161219231263e2d743918ae1014901e601582c9013600844af8079017603ca03cc02b00ae0084031801b0b860b24255809b0f1a1e743cd8771018a0a1c18282ed05d224b403c80932c9a03942459237153a048404240e5a28e457c8818ed922b214b40198593033a4efa04dc09b00ae0084031801b00560b2441c8a5306061a3c121409b896612ac04d40d183660ed204dc09b00ae008401582c901a202ec14396bb048616fc4ad8639013d034606895b700560b2402b802100c603141779361021a09643188285197d034625984ab095e015c010806300360344928809b00560b24143848f01ca0bbc2d7859515ee1af45a88ad116a62d34595925504c60eb458e40e5804203440158287091e026c02b80630036494404f85ab0b2a2d445a986431699034604d80570042018c00d802b05920c14918931f09660bb4ab386b9021a00f4570409b80ae0084031868f003502161d580e901ca18fc58f83b31625018e0228cf680370084015801b01fa00ac06c802b003600843a787d50e7e02143e7964d0136034434885ed095600f4031408580560364080802b0042006c068874f0faa1cfc34885c3095e12cc255875d00ae0bbc9b085b3246e0d442228b79053e075c0d8811f04260212080c4b30189034600d80210056034407ec7c90e9e036206ec21d02021432068c02b01b2008401585ff0916037405d80d081bb00ac06c80dd09661a44079c02126c2194c08640dd8042124401580d901a3034401086531871034601580d101b30b2434940d180560b243aa84b30956008402b809f060a0ba454e40b39d62436c86593e51f95006e01582c90035026e01e828b046203f4bb4401b8056026cadb869300421d3c3e1964d003602cc01e828701ba034422182fd26ae1aec57085bf01b25032068c02b0042026c349874f01ba476cadb80b3050e1f0cb26801b0966170c25584af00ae0c1435b80930776048406880d9065a03ca068c3c3036e27e40684121826a0dec06c80f3a6ae490a06ec02b013602cc143869300421d3c3e1801b096612ac257844131561adc07980dd024228dc0d0842a8243204c51b848b16824afc0f740f3874e0ffc4b081b08167) (q (ReplayFast.packedGroup 6 0x5b8c4f3812100360bbc8829131227a0864c554121858a132c8839645043204842a741b1a54618342a740cb9d8620cc06584bb036254c46da41b18976150413e8614819724d400a821d019606c47e98fe100d634c417780b703aa51dc0e8878f087a62320d8c0cb0a8209f400a82c5099600bc890801b05de06c47018d3125fa03cc0eb843d0652382c3b09608836355f442388f7109621f44248841005e168400a91f5027a06e497e80b7220a013c15c8cc900ea251c88440ef85d60c2a065c54104fa168400a82c5099606c40658fe11b6a3ea400d952d12323f7c4238fdb11ee14f46238fdc819755f442288491096479c433921d01de006c17781850372032a0c2d57d109621f43b191f51b99032e01792fd016e441481b804f0572032c0c2899314020a8441840ef805e3844822813d019641bc5fd80ef0ee2217218bc2b901150c3e42291e927923d72185c2c517b217d414491ee860f132c181c01b22410c060d0833106990be619883c51fa22facac786e106c107ee0fd8fd085e7120cb30806507710ba6a6788452d0d0b4e00a8ed48547225c8f39422823712e408d429f802a3b6214ec495093a25e2147c487051e17ec954866727ee10544d0428d802a4272145c4bd0972397a142c5d1139109ee3d687650f4d09ce00a8f6a84c7005487e425d802a3db212cd85b1111094e00a914c849f005476e424b802a454a08dc4bd0235092647b955c847f564caae4149833a052211dc0151dbd08e622e809c80b7131c2cb852d2c66016c48d866910dd016e0e3852d2c66065c48d892123d2245c437887f287e59a4057857b0cda080402d87bd0826261a11bc52d09725f4211ac2e101c908ce9cb868c846306542cd84b92dfa228c18f868103bd08be3a0847883df12e436881ee844714b42c981b2844304f47eb410d821a23da10fc06b0c424bf423d86bf08525d5210ecd6d19b907ee5f5972528fd07d6147869c83cf4b945f5976b03cd07be6218c18822b188408a847a83d320a420e881e83c7005475f41cf898e009c0e741c1838242ea0f0d0ad0ba6463a0efc00709f506fe00a8ed2836b20a42138826822b49c41c8811483670674b278ccc82d314b40ca85972b3504de0139620825f5f2c70e411f890e047c6018129247e22a2094c03f08c24de4965411f80ca121c32b8476812b04a41bb8094823b1f1c413410d801620ba075d66508e10096257802481cf0ad44ef407f80661f7a012c4b30fc216bc2ca802501ce03ac887917b1dca0654ac5884d1096231c43e921d00fe439456d84f71fea035c15a840880ff065400d9187059a01fc7fa81a1021a295c364918480ff0654ac5921f00fd043616681a1144e4bac50640eb81ce1f842d78595004a006c8cd86cd01d643942188b33025e043477d8c1f032e1df452b8b81036e49b4366819714ae1edc2188b330fc2005461e88ff06060bf443f8aa515fa105c56e8205049a0d4c1b1811d0a4a0d2c5bb410d86020ad457240eb803600943f085950b5e039c8cd86cd09760b3408f80eb026e3bec0b48a571df61ecc36687e10b5e16545728999097630f447a810d05fa2bf4354829b11662c942a583dd170105a636682cd15ca068473b886b194e3634782829505d62a947528223187a4a6c9bd4137804a1f842ca85af01ce006c8cd84bb0d9a03ac166811f0f662b9401987df031a0654803810d06060bf457e86ab05622df485c8a2702431834b2b410d8fc22ccc1f3812103ea49fc4f140eb9d8e4494a1a81950ae23f6a073c7e10b5e1654012801b01ce439453581b30862295c51c97bb01d629741bf84450832285c350919a81cf006c01287e10b5e165416680e7221e461c8bd8ee5088e2adc0ca8033026e5eec0da86c9021a461452e816915d506d63f0801b2f760b345728a5707e20fb434981df162e1c8492b8725154a0bac11090a6826f065400d9187059a04dc08f86c9230a06d43fe93be836b0b3451c8acd02d30bac9754137832a043459987e7277d04363f286990d3e4bc2073d19b0d9a12ec073810d1df63a3c0c0853312d2397c05d8d8d005a133cb9c88f70b862474183410d80661f7c0ca8b6c81cf1b347639125207e06544b487df1ec2009c05d8e0a804b12bc25980e7004a0434870916f026e111c0cb877d307104de2ce801b23023bac29681970efa0dc2073c025021a438421887e10b5e167400d9115221a1ed40cb812f01ce02fc702813701723d6a09bc1c72dee512c13d410d8fc216bc2ce802500360b34086811f0f6a460488a813709663baa09bc52d0f6a1674019819514ae04dc7bf80bb1c4e54b463e93bf10963fec3f3887d034208040df905a826f14b461d8c7d20b606847fd411f8fc204bc5c1842d24d65ad41a18b8d06090436259810d0fc216bc012801b023e04dc364816900be3b84364859d0fc2006c0b5917d228606d43ee96b5072506d61668aeb0562429451382eb1fe6063452e416b9902267a0b4c59d098a111c33a81691dc6396429681c7046905a6223803302d205ac7bb8f3f1902065415893d282d713140e382e10e5e02bc8528853108e562a0b4c1691eee3dec0ca8d1d0ee260e20b4c4c5038e0b840578853108e4acca958ff3144e45f209bc01b023e16748c08eeb0a5a00cc0ca81371efe02ec713952d18fa4efc4258ffb0ffa21f410081b9037e) (ReplayFast.packedGroup 6 0xc7a04fc06f061a01dc23282ef004e06540aa8015229e4c048aa40778996006c05c8ef505de0c8497e952d08da062419185a10996006c2a0930305de02e4a968849108221148f3884f004e4bf40dc8263256a14cc967959f09da031c00480770272027c8014189a5fa06e414883250996006c1318189233e09bc8594325a5fa0c8e265801b03ae4662190c0150363132c0d8430f8972164cb8e430d857601ba185cb670bf60a2423e873d25520b1428a87f7263e181c23a873126410c1e42388f72df2466a17ec30708fa2a8c17e430788fa0f843108aa30a46147c35c91f70f9e472c9b2866085fb11f459e95b285b70b040d941558b3e1de40aa8d32857b09bc9d242bb895a24d2157ce8b1ce6305c0f2895d1d65036e06d8db085431e043ec88ad139d098e265821f8036418a0fcc4b31f4506c600d91508243132c00d8f8680df01bc70340138a6619d40e482af112e004c45a408b8976137a037c08b00de02e425d81211eb904b625d8121825a47a447a9514822b0af4723406f80de381a050c52d10dd01be0509121011602e47ae806f00a23cba037c06f002a045487e84bd0c4219bc1598ed12246556c16b82db2dbd045603789f32239036e1c6880a80df01bc050d12109960482037c833011602e400a81b1224201bc05090fc803305c40b980df003248c41cd84f28143423c7ae80db022a188405081cda91a476c35c40a18b420b1c110814b039a3f240cb82b7014226720e6c0292c01045633c8115058e010c06b819f25ca52345f596d703a60e8437786fd140e180c8ec4115a23a12f433c811512ba23e44b58fc881b70b1c0218f5d034a036c00fc2890c424c6496d95b7003d036e33c81170cde036a08bd2e5022e51fa06dc5a101b63f74014813d2c01036e33c811517e21b44a8c88f711f20b5c0dc928f1082571c980817102e6471c7f180db072e1de43c798830d0d007e00f91f70d7211ec1ac87cf0a3e32dc1978708822f07e430e406f9eba26ac81d401f803a007c037931f02e205d41208421022d06c605c911b1eba01445124149856e33b2090c01b223d022e0458ec2819718841b986be8117032c090808b1be6378401881491c22061625d955282930674af2884b243a213444b92ab00620aec265801b1c1e1e046778e0b04c6367c49c80151c26380c337975d1ac20b5c70686212ab5022e13e81210196132c0c28303211e022c890911f002a5ea4ab18845108e47a447b90fd19923d740d885568117022c874814926622bba045d7a92ac6213495581cd011644720c2c1210196132c18182fd22420bbc10f911f05de54b4425921d032a168400a82a1030a432a150d52d108e23dc425921d032a168403592fd0c421afc23d95312dc616149a290e4843f54b442388f7002a087c882913525fa09bc0dc96e303120a8217ec015004e132c84b908b20fe006c177819d212a4bf4bd487810b42088c9df90930a66075c80e41218242381a131c0151c0601ac265801b05de383c97e9563108e23dc1138e0d0c421afc23d96f90b0a382a113d563108e23dc42692ab0da2174cb1396788243048449a41b185ae06c20e6c497097a35847b141b1a2461884aad830c82933d940e691348243032c13e83072242447c13182ef2a5a211c47b884b10fa213444b8885032a168405380270752048497e80e3037208040ff81410276423c6728ce131460afc104975d0ece2e3c12688cd044e4a7a065c0cb0362052216fc2d72ab506c67618e07099606c406241df861e4d6a0d8c27d2a5a212c90e884d118e065401384cb0362077c00d835717b2435418c8771056a0f54462950b0712411436e913283bf150426584b4836354b442388f7002a132c0d891072206006c6239104836354b442291e7109a225c0ca8047099601ac0d8801b21aa54c415a854f0c1a4a8c50f9044836354b442388f7108a479c4268897032a06c417780b70372077c10f80e72dc60a8682181d72261087e623911c83bf43a462390d0836354b4425921d032a168486a913b030b4d14a9841499d86132c06280cb0292061425d85a104fa1a946da4185802a132c2d081b11b6a37cc7018e112afa01ac00d82ef109602dc707921d037258cc62081848363052400a952d109621f489082ef21fa04862d092fd037208840ff40cb8996032c0624115988e5b7c7b240cb899620cc06585a1002a011c0908ebf00d6045476684bb019a19d47658a271d9231e447b88f5123a077c0d88e8483bf14cc0c0937526ee15640dc83890ee24bf417e8960822b005475f806b0662011c17781df0a7a087c0d0811483bf005475f806b05de02dc0dc84cb00363b2c2d08331008e3b2462381651d0a51fc0d081d1254e18720b2c8ff10fe23dc438891d03025cbcb1a81ff09da536a090c0a7099620cc06585a1032a048425d80cd04fa0b7c33a8a271c1a31e436588f71146001c0ef81651c1659546e6427d897654c20ead665254504860ca85a1002a0cc402384cb0242380c708806b00360bbc05b8e0f03720ae404e88451096479c43e921d03fe04e4a3f8dcd2e5e4bd4acf4121832a1684162952d109a212c423889710fa23dc0908289144e595c103801f03aa0bbc05b96673119075689d82b92982332416b98ab227d048609091370996150400d84b4824354b442388f7002a0b142658c472a62))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c01684bb002a113426584931da63bcc0cc95150aee01acbc597211ce623d43068ea10b86298c19996411d650c9e31a802d097600542238c11182a3b4c2d081992a2a39cc47b88f5123a2354228845309ea13bc2e1835b06b2085c513867106a60c9a1adcc811de10d661ac82cd2caa1a4c74587710a6606042ac43599d66053c1a9c06b03ae1b94b7092fd27d61a4a1a6c1791562549a1a5c1b9027221421a3c963037d0c86001832306410cde449929b188d0c8600189631dee000c4b188a1005a58e419082170cd21b1cb7588fd12a260840168e5b18220b72199ce731d16011c951432d802a3b74adf8e9c8643000c190832392c60c8a190c00312c6228477b802d088e56fc33486c72dd63a8c7288bf317ea5ce4abc88f701364a3c45b85470d15008660c8001154d000e00180211c0d0c5e6c282651b4107260e4980c86130b5cbff40038042000c2548e288587225c8f380e682b70b843638669097a5bacab588f711ea002c90491e909c60aac0ad80ae847b35e419b8d92811b05f40464221937a02b210ec4cb003646420ddc17f037a545c52488528043008400184ad096244620a8d193047a3e02010c321002a43f419081bb0996006c88f82c30642008488d84b90b360cca010c1bb058624d419082ef25fa01ac26580cb092657dc28f836b062e4a14010814b0442275a010c2ef25fa01ac0659747002a0874419821b06c657dc28f836b0b0a158c05380270d2a2d5c57b87370826008410c832d152a2c4412683090a221f04029813b2696628a010c4cb003605440108b4c862f0c5c88e4333804e0cca190c0030686000c0dd83210996006c2549190864306ec49a883300060b0c19084a9257e0d1c36884f909a90d1e95f802708ce12e4199432189520bbc97e81d703720a441908495092e463c36886512d264174856935b12964b3c10c82b9109a21143448fff112e479c2e1979d30c2438a190c317231d0b0e00183691d850a86b9b8eb283bf39b4b9b8e7e8377000c19081bb2242446425782a1223d06ee19080031d86009c89081bb03be3d7c7b1955d11ee211cc2684af1ec9077e890911d0d960b0a0ddcf5d03be3b0c1a391190376121484741df9d8609540c981de839347cc0e443499f7619d4c20434784ca447a1a1c4a904a50c8649a800306410cfe25d97e48673169c4a18974864312a4190433385724a5a191c2a11ded0c861908908813f42b425d809f231d0c86150919284db09b43b3422f8e8608ba15dd5e123490abe7d186cd1f4909867d186cb1f39089e86386cb216105ee748817b1e09088e6af936b0cc1085624b80db830214cc15b80da811f30f4366808e83134df419940778afe1b02001c077000601ba0b7cd811afa05246c8405b832e062402d407ba3d20aba037c0151c29000e03782bb017201bc03b82bb00d6132c03d801b05de0a4405b81b902de000c7178d89042a1b446ec87631b81000e0b782bb05de0a440018d89066a085436886d32602392210ac5a100d60bbc05b81b91ba62eac0b2c84710e25dd4a954003809205bc15d806b05de02dc0dc82910996006c34a80a71066168466c821500060b6c19082231bae38fc3688227174e0cc40b284d4844711b45d8400380d602dc0dc84cb003639046ed846d2a56000cacf887311f65b8a10ac06b05de02dc0dc84cb00361a546c68d7d1b220c8c25c866f0ca905be15d806b05de02dc14884cb003620cc0eb816f1b1238bc715846d046255f43688dc082df01ac17780b703ae07440dc82910996006c34a8d6d197608540b781a103ca527c130847a82df15040b7849d0d8614b47208223258d05be2d0816f05b60c86190823121c905be72090e908da05ba10accbb0b42132c00d86951b1a364419184b909a623dc47a891d122e58cc1878d810a26079410a4337819a364203dc06f00ee0aec71882a100f50cd6265832f803638ba192cc9901410c8e6c982fd063d0c868748e010da20bf46fe422385821b441118e3e863f36443688d8e855f071c15780a084bf50bc12f430d8cea1be2185d40311e9069e25d81c7135a069c15ec0070d365922157d66d2b8501de03782bb017201bc03b84cb0576033425d84ab2a623bd2150c4cb019909be2558f0c84c3012491985010a490966b1e93170fb108f63638454829f3a840098e8a813f1b2c158823c80ef01bc1868077013e053c137952d108e23dc62391a104de20cca96846d109648742d0854108fa096418592a91c5a321a12cd52d1096487443e884d112e009c0ca81550b4242d412c900523ea06e4c0292fc84b3012423e85770c4a57dc0ca85a11ada466c8d490b50a46250c15f82590542321a12cc47d2bee147c29180490aee187c3128d6d2caa1e6412c90650b0215fcb9792fd104213b4130846084df12ac8d2409f849601de037830d10660bbc03b809f1ada0a4497e80b9037209bc2d082af057a0c7c0258d311de6311c47f887f23ea06e47788e8b1ce6524c1968164863f3bcc62388f711f221c44208e8b1d4258d40049212857b075c77842af85de4bf40dc806b01720a4425c951511ee23f447a891d106a245cb1984390a2611ec3078ef30da20af4750804b0b4223fc43f91f51d6639cc157833102c909be1778291004e54b40ca884708da055447b8c470acd027e186809f017206fa0c4c7790da6) (q (ReplayFast.packedGroup 6 0x4b40d5892f003e15bc46c8f3509da4874b97412d8cde07347a980db1e6903e690c88d911ae487447c85a12a2a12546d881631ea5026e08284cb0112006c01280030136054407c84cb18ae087a04dc003020a0224012812d0136085c25e802d2c720664b6f8c6b18ce0b7204dc09b29623efa096c12d01f2085c25e802d2c72315cb6f8c9519220b72082c089004a000c0828f8082c70b2c0d5921a820b014408281630996006c8c884bd005a58e404d8253231e188469c8d351ffe0b7409e98a32baa0b7c8ca4163944a4632082c4cb0036464407c8041097a00b409682c7020a06ac4b78c9c820b00b425e963900a2058c144810520b9058e87881bb20d5041602884bd005a111ca50885323d2235447a845309a2170c3428245040e0412096c0f900a2132c00d809b169d03e625e802d2a6606e442893510272214ca7382f0813712f42ef921901f2234c46b91e911f23192044c089004a000c419809b02c6046c0968f9b0b2614b4b7c88f703f223549ed8f2b005a58e490c8f9f04263d2a096c4b30236111c13e812d1e4a3ca463a9514825b0bfc131802d088e032436396eb2af223dc47c84ed123a2104bde812d1e6e58cc798412dadd623fc43f88f9108223dc46a84ed11ea067c09682f109c604e42a18549295a4b9217fd51511ea098c22395bf0cd25b747a2427d805a13dc9ed957911ae1b1c47c96f91f31098e5d48f9882c7058c7c44213923a23546d8892f1eb1083e0cc8f2082c712cc25d820f02c61b1c4358f2882c700b40b1420f889a083c10985c316c60b1c8ec8f87008212ec00a802d088e58e40648f71189e3ce4a9980d703a60764c294213897600b4b9097390d8e3e72107c2131f0e0a241638041005a12ec22380c90d8e55e453284ed0b865e348ec820f1e6a54cca4681d303b21ec2109ce931f0d058e9979578825b0104b78409b80060094044809b025a12cc0cc8c57122a5462096c12d011105460cc90028137026c0a893db200a00b422884ed13564194a99834b05e1054646b88f92dbd026e25e802d088e19a436396eb2cf655e4532883711ee23f42a3928f12a26124c10809a81b3602457d409fa84e13f2044c02502a23ef2012c003004a02244b1809f01b2132c00d84652331036626580250006006c044801512c64544265883300060094044809f0036136406c82ef12c600b42268d6d25fa153c0dc81d70c524c0ca95949328262114425884706c6479c43e921d11ee168422d9531040228cc24a840702c6098a06cc4cb0036136400a89630196454204fc96304390226001802501120bbc265801b005a111c00a809f1dde084c97e85a10372036413e8c2518523c3478384b92e9a5be42ea85c511ee23d447c88d5122e2104228830f0cee13bc47889130a32014c09d95da84fb00b413e82858da20a1213ec447046e3c1206cc21305de0362109c0150996006c76b84b90a5a5be447b8edb01df111ca6240d98b424bf431081b90d7e1ecc17f8ef0813f132c00d8ef5013e03640168ef30da217442d089c881b306fc065c2ef00d6032c97e409f802a0bbc265801b005a113477f8ed500d64bf40658efd0a9e5edc44986d10ba2183c24b88db13924aac41a85910b4a1a1c3258f030ee21d1495c40898996000c012801b1dde022477a8003013e0cdc730409f805a12f444a40898996006c77a86351cb600b46088c152dbe23dcbf482dc804b24d4190800310660c9c012809f011209f410980ef032a55d4a09884b108e170c90e88f72df246fc2ec85a1218603645194213802a16848b481952a5a54c4a09884b092a170c2ec921d0ab2428406cc77101b103be9f2900501de00b4a9588491096211c46b921d11ee114c2e18213059a2e52109c02d2a56212446b84530b86211c47b884b243a210442291e7109a225c0a995310b42116c51987710d260ab416482132ca64e5c8448db3204d084e83c8a1f21f5050e1c682b5284502269f28015005a132c13e9005011216840ca952d2a62504c4268495092e23442e18897277e1dc45ec869321420ab416682090552437c1c4838d0dba4132044c27d01120c1cac54089a7ca09f4802808901df59540a980ee811300b4a95884d108a212444b91e711ae114c2e1969320ca1684a988533277e1dc434982ad059a508c1c6808881df5a8c1a9409f804a09f48d24025a322464c129802d004a027c19982c901de084c2e188f7108e2354aba92b302f20d6c0a18c9d26b2401c047900e828705e4a0a80d702850d6e0bc9333193a494a199c4bb01de170c10988f7108e576415882b5210a42e49ac808f06b5084eaae96e3235503be01697211f7246aa04fc025089a132c2a7860d01de027c1648219048648c41228319008e0ccc10995751092211c43388f72aba4024982906a8667075c0b8869307ee0d4a077c02d0b8648a4b90941325fa075c5ba4025897603bc265844d004a0cca1adc4cb0b2a229485f4333805a4afc26788f7108e2354aba84530b86064c8ca935921c503be19985f506b603bc1a9435b97b21dc41ab83190bea00b41ad8a2726b2084c3ef919486b700b482e88c521c50cce33a833303ae4bf416b90ad06b30ac410493c72bb10cce1999475059a0ea425d802d26b20d641588d290fbe15921acd2d725310cce856905d0392438a193c9350642000c7778ef51dee) (ReplayFast.packedGroup 6 0x6ec005800919e1036633a82e11046214c4389209307e057a009c0ef004a132c05c8013003625fc12a8dd30b42026a009c0251ba6000c223802501de02e40098c5701a9004e001802501de02e404f82550026315c6d64013859e14cc2d08447097603649e29641002619d4004891b29ee156442987712a2e1a4c6d485f51b3503be26580c5004a000c26580ef003603e4082cd8b12c638e207cc003004a03bc265801b013e03e46be89631bb503e62d080f91b0205bc10a8d9081f300ccaba89632aa6213442290e9112e479c0a140ef813e00540778df91baa362c70b8e3b006655d4035838d0e5a26fc422800f05ae27b2077c0ef1afa3774079c033030903be2d080ed1b2638040199575071a0ad4aa9884d05462112076c4470976133c59c88f681cf1b1c34d8e4081ab36646d580c91b5902d64b195751c7211b4720409f9ac637e40bf8dd4810b013c71d8cb31b5901f636384bb088e03244878dae80e714b46c884472f66133a02ac4d91b11014e71887011b49013e11f80d2804b041405c8025095e04140128541000600b44198073002a01f402791611db612e4b71859b11ee4a6442388d5055a55d4959817903263fb48748c9d2291013e00a802d0996258c0668ed7180e30146008edd09723ee4b7182ef2f6e170c2ef85db0b9223dc47c8ed91d3a482446a80ef108209fc22885350a7214dc41d86eb1d0e240404f800b009e015402980b728ee0d8cc4d88b91d620e2c1fd407d9066000c012810500e603b477a80b500fa24647dc96e30b8623dc42395752566064c87480851f6a40542ec8fc53136035480c82ef1a6203ca06ac44709725b8c47b86771f7240542e28c7b18ee43a401688d508a21c642a0844d0996023c06c901b0a6a1e7c3c38b970926052c4ee4085805a235413b8ae280fb04140538025000620cc6b28d69237a25dc860808520264f9c959813d031a002c004805500a6213442488472826225c420886711ee170c03e8afb2aba099c3228271063213441218497055a5842042d1bd12ee4304016844d0996048417792fd0372039c83a808503a213fc06a40e7abf205f442688451092225c8f388d701ce03e2090c977218200b419f91c10d96557464d88f7056a235407cc27721c902d677a8d6d233212e47dc96e30b36170c47b9299108e55d4959819321d202d4acb82b11f8a0a24c4d865b28ee0b9c5af40b59dea4664b7188f7108e55d40c990e902f2235425c859b253224646b68d510cb202d404796c4816b0ab4831970b17d607448e582b1219202d4c5540ed805a132c4198963019a03b4090812d09723ee4b71859b2f6e03e42e1987911fe39e40bd82ef1a6221fc09e92fd01e606e4c4d81ff031e3ae2096c4cb019a258c6b68e771e0a3c2409e88932f6e4a3409682ef11a623741568f0b25fa479c42181b9250e193403e8e8f1d4a099c0e88d312eb104864b1806b1de212e4b71859b11ea245c19182ef2f36188497e85130afa1afa076c963005a111c0768d51024212e47dc96e32f6e61e447b88f511aa114433784ed17360214748412192c63c141a0812c81db132c0668963005a111c7848fb92dc6177c47b88f51d5623543378451173613b40428e9481b3111c185955c80e7000c00a8073068e4542039c073020a00940018833027605440a080d9089a132c0e6854f0432052c5cb8493136603b40eb92fd05de48a44ed91c50c8a2762076c1cd099611342498b97029635b4acb91a5134a06bc162812081b320cc10c806b01da1b9480193e72566063400488492826219c2e180d881db2e5cacb94132aea2124423884110ce23dc03e95db2c76002c00480552006418c57d872d01d9054609d810500e60094001814102a2000c0128105302200b48d282ef25fa06e483195f902fa21344228849112e479c46b80e704ee43a20e6c0cb23490546c0884bb01c600b4223867520c6351c6a195f902fa2114424970f282622cc46b871928e609dc106872d21d1050677a813b820a132c4198073004a000c4b180cd1dee032c4b18d6d089a132c779928d055a0adc0908eb281130e3415b942280e700540828003027602240398fed1db6427c9f392b3027a0502044c0030276022477a8b97200642cc9f392b302830634158884d1092504c442884110ce0c74112807c82770054082800302764544039c015014e00b422384cb12c6033474e8c05180201ca09dc025020a000c22684cb02a2022477a813b234a0bbc06592fd1316161435e413b835a12ec34a802d2d52576464d95910f3e0aea044c4cb000604140538963019a07340168447185e3aac61580738566082490c80892f02236c469813b028201cc1348897177d0546c08815121d21bdc77a82b52bb2504c4268845112e07e410780cb15c5083e8f3907b30264e3407341f9a166072483141518996258c0668151039b032c0b1cef315a63a820a8cebd076e3aaa090c06b05de34c4065971325fa32fc2a781d731360ca421e893d0b76578c3778d4e820b0094258893481f33c4cb1c8f0e81b7006c77b40898bbe486415994ed2b8a236c50e824d00a6225c1364025804a02e4044409b8cde036a044c0890136048400181050136083c04d810501120094001883301f2000c2d08f85025b00b414240f981f2111c11b8f8281f300547b580410c4203e47a082c70b42))) (q (ReplayFast.packedGroup 6 0x4adcb1e88fd12a21ab43d986af11fe21fc47b928f08fe019423a851f00a619e401f84cb293e024420f807d00465ae42d998430b16170c0dc816702da590c56e8729012a10043c140918cd212ecb1e88f50cf216c4048829b26ed02461708e4e80fb000c965949f00de0ab430786690d8e12ec25692b72c7a23f44a886af05ae23dc947891d08fe019423a851f0a4619e401f841f004601f4b2185c3239a2954c55878280fb0ab433c800309da1ca404a80f30f061104064406f897619a436380032596183c25692b72c7a23f44a886ad0d5e104c2b1882d11ee4a3cc2496b3130a22f423f8c330b86590c27687810ee61dc43d99209123a019423a80532e5e0e540378091293e01f420f86fb13ea024a064c3fd01c2100a049ce67280e3ab203ece4f280e3a02037c47f2c86019423a851f007e0a1c06e8023040e0aa2029c0bb0005010e5d69682804b0b44b2381ab066208442ee8242803f1bec33140138b36446a001c003004a032c00a801f0026029c04984d90962361200fc0130962014a009c0251c52036406584bd004a007c06484cf11ee235490c93db11ea004c0378447014e19bca6280a119b236fc6f581a503f5007e00980d900de032c25e80250126113422385a1099e23dc46a93db2432007c33794f700fa010c039c8d5088e2912021cdd91b82069408b401f81b2032c25e80250b42133c47b88d524324f6c00a8073002601bc165804518ae01f449780431b5e069400f8db680fb00946f34073802601bc02280d90196009403e8093089a2f8cb6f8c57033223dc6ee8dc511aa069406b92191bde24bc30e947f17d605c4093878e80df0094039806e8197032c05c80d481970054012805301260482051c4d111ee235431d8f8080fb028c25880251c52032c051801300fa069406c86c70cd212ecb3c88f711ea48248f482e11046575c0dc800b2ece05ca065c0cb01ab00946d2407d8196035406c802500fa056c6ea407d81b21b1cb1d88f711aa23d4adf8013004a028c25d84472f0601f45848dc9035619646ec40d5804a1a54049844701aa369a06cc093004a38ba065c0b9014503262cd85a11c69028e00a80250126132c0298e1b019a0c5a04fc1a301ae011c5f596d7071e4ac4b9583608127024c012806e812712cc029408f8036464a042c4cb01b5014e00980250006014c0398d89095e00cc4b1809f1c8223dc25c859b108e235494b957525660ab40bc8dc3193a0ac41ef407f81a62dc41244073804a362400180250026014c0398e290006014c01280d92b1501ce26580c51b1200cc265801b01ce38d471d808f1c6a38f45558ba280a700940018053095e4f346c44055897a3cb2029c003004a014c0518d8912c60cd2029c0250006004c03f81050b42014c02a80e30ac6004c1d48003089a132c4198d6d00d65d1c17780b70196124cafb821b0a3e16141b5843d06562cac5ab8b1101262d42029c10500a6595404240538996014c0538072810b36240ca808480ff132c00d80c500fe5954051c33d1c6212ec71495531b1101fe03f8b651b1606046be407f8996006c71880a31b1601fca098aab1c79028e25d85a101da50646be4053888e13646e98d9301923642009c0130962005401280030996014c00d812100a6028c012800304aa362407784cb00361362077c06b05de076c6c484cb0036064caba80d9908e23dc04fc96303ed014e0098025000637dc04f80528147004c25880a2816b0e340de8eb710a6545c0058009267a0aa2051c0b50146009400182551b12132ca9b8dd3065e55d4160884d108a0ef46d240b58006009405180b51b9636046ce8e012bf206f44468844816b02d46be8d931af205fc1c681bd01b102d6a9b9575108a479c42688971ba6013c15a87151b59028e00a80250006111c26580a3003603e405a8dcf1b0a38646fa8cb91c36061c3c240b58996006c05a84cb0036111c0778d7d17aa36346c8853910e619bc25c849e81df0bbc97e81b90996006c07740f98996006c00a80f9024336144b18e1a81f30bbc265801b25fa032c0dc80b501de35f46c78d91063e0e3433785d1056e4a040ab868881df54dcaba8963109a21141618dda816b312c6c040a380260094001809f814e132c2578073a79a08f2009c0251c52000c012801300e6027c05a8c8701ae067ca198197066a1e04051409f80e6009400180b901de048408d809f1c9638045f08bdd1c86016c6d6409f888e027cb3c88f501f21d2403d90e481f303e403d808b1c81027e363809e824303bc0018025002601cc0908e4b1c021e040cb812d01ae067ca1980a3856e028c508412d83323712090c0ef000600940098073024209540cc808b1b850486a99948d03b20e84a99819f01ae01042268989285903e60458daa81e7168412c40ef896601ca05ac1991b7501ce0128e290026009400184cb01de006c03980b509b2360205acd89032e1684265801b2b16212c423921d11ee31247174073802a0bbc0398d811bea562c035846d03b64392039c2ef0996006c00a85a1016a361403581db1b1a12e403940b5832e168417784cb0036562c4258847243a23dc05a84cb003600540eb92fd1892386a029c0531b1103be01280031b12039e0798e30813f039c6d54013804a03bc0098dd51bf20e3404f84cb0172369c25e81bd01b238ec00d8e39056e) (q (ReplayFast.packedGroup 6 0x1f408d805500ca11fc03884cb173a0a549668139012a3e6412880312a561c4c305884b055e1dc443e921d040a4f0421684ed025216b44144095800601f423f8065052a4b340378139173a168404980bb02360154022822f007e132c04a8297028a16b408f92cb0c4a035436680d101ba470c074907c81bb0d842fb85e9128607a40da811d060a0fd49c393650f5e0fe40fe40d1800602ec08d8b9d01aa11fc0328297045e0a549668145259618941b080d100dd0356b3c871311ea00c403d90c081a3193c00180bb007e0344a4f89430046047406f9364812b015400180bb00fa046c0498b9d012a1b3423f8065052a4b3426585ad023e199431280d5129e22a206ac195008a000c032822f08ea069c29091c312860b8c0a640958b421c4c01881c08127000c05f8ef700fa000c05f80550956000c05d8f071cc601ec47a964918f21a6c786800d276a144c454407d895601548d2809500fa020c25d80030176015425580931f220ab4162867505c237fcad240cb800a4f1a04ac07d0106000c05d8055095612ec85d830d1f21020e680800280fb000c05d807d01260ab402a80bf01060b142558dff013a211c47b884b10fa21148f391e9109a225c23f8065289204e425d85a12dfa07fc63c81b9012a098406a867505c2552cb704095895602ec69b8f87040e19d49c9408389563bd203ec0830976000c23f806508ea148c96580bb00aa025436580cb239a4b3403e966521624f3c01883512a560534422841f23d2479c25580d584c23cb483b407d800611fc03292cb0976020c04a86cb0196473496684750a3e011411785f30bee4d9432780032596189423f806508ea148c05f80bb00aa0114117807d01a31b3425d82af061a4322065c00300aa12ac8cf847f2c86019423a92cb052a199c96686fb293e03ea04ac5a1032a000c23f8065259602ec02a84d3286a5bf438988f711fe0ab4018891d10fe02548e692cd0272081421680cb24520c12065c0030be6271c1798f4912d2409204ac47f00ca00fcb2184ab09da3f14b97902505e60752041c003017e4adc05d8055012a1b2c137800308fe019496580550196473496684750a3e148c05f80bb008a08bc2f985f70c4a4d94327808300fb250c3e2807d104205343c883c905e643a416a96bd01a1032e36580032596527c23f806508ea02fc05d80452c8612ac0418f0d052a01f496680fb2da5025625d80032596183c26988fd12a212ac73186750129015602a8053000602fc06e80cb235e3c047c980d5217a2e740918a13183223dc00080f081ab037402a80cb235e014c7c981c70b36357400180bf1e02352c08d806508fe01c4ab18031057e21144258aa723d221f436881232cd250fcae1829500164b3409c806f0406170c1b691de8197037400180bf00aa014c23f80650196512403785c301aa1b1c33480e705724e12073c2651f19035636380e6819703ac06e805500a60354001847f00ca0a54966806f0b86115c06540eb8d8e037400180bf00aa014c073cefb1cba071c44d8a1281bb014c02a80e70236037400180eb173a0ae407740eb80062e7405f80710b423c244648f0f0a5a03aa06ec0dd01da03bc15f90c321621b4411840ef832a5a0c021884510961b4490e91bf064a3e7a076c635000611fc0328295259a04e403785c30b4206546a5811b000601c415c96830086273c4268845109619f444b91e910fa07fc10280ed038e070c62a867f253e0db4bae40ed9a963e6c6b790c32cd24a7c1b686f481bb000c05f811b00e2168478488c90a5a037478780eb8da2134c60c88f5001a533a073c0e70006015402980bf0b4258f447a8ef100f6396a073c6c701c30ae402140dd8b42352c08d8045000611fc032822f00e20a5405f92cd1e122324617813900de071c02d8ebd01ba07fc43d887910fa2474192954e81bb05e40c881811cfa3a5424681e681ab000c064c06508fe00fc96580eb08e901be032847f17310156037919300aa014c04982ad019201bc1628153013a212c90e80430da203547cf90fb01b312f42b540d58b42000c23f92a909da1f6406a4055819201bc15c84ad00a65a0c42291e923ce010c36880d901ba41e402a8f9e81bb014c0018045095a01bc06482b92d06010c06c884b10fa16840ca92cb293e11fc03284750a3e148c33c822f09960a54966813903fe08140dc842d01ba2ed407080fb0251038633385c326ca273c3e9877105c90376001847f00ca4b2ca4f8475007e226401140d980061b4436980450cf24684965949f00ca107c23f84750a460a54966814d00fa46a2021c5a100850326256806f1ded01f614a92cb0c3e189423f806508ea147c291822f069e50bc3a988b10cce0b549b287990f8a27d2037c0c900de014c03e82ad057e024c065407d80a601bc064800308fe019423a851f095a01f4619963d0b8623dcb2188472ac602740bc80cb050e035406e94bf2651035604982c504a9032e1328f42819301bc36384bb0cd2000c965860f095a014c95b8e5d2c7a23f44a8809585c21aba03ec265084901be363806f09760ae4b7e406f80de0ab403e8093800611fc03284750a464b2c022803f050e512404885bb0bf65994316824106a2095c0a6409188fe019423a851f045e00fcb218cbd04860424303407d80de0ab425d86690d8e000c965860f095a) (ReplayFast.packedGroup 6 0x1c0528287058a02cc23f80652ade11d41178c03259612a403786270b86180433782b92456022c36991b70882352402bc6b7104e015c1df408b81161a22059c003014a0a1c01a8015097a01f402d866f057212a48ac8515051e3fa46a4802f3121029601a84bd00fa000c003803f068611fc032956f08ea12a485892cb00620afcab1866f293e25e442382d711ee13c407f8023236e13a404ad3010a490246104929f2afe08b41b3888b08b101f601a86d101c201f4001807109520f4203ec035057219bc001807d00ca11fc04a944900b60b1414386d10cba12a404586890b8601be048806e812b00d436880e1095200d4368866f29fe42b203ec07d000602ec139408b897a2534955884f11fa216404e81ed09a501f602d807d058a000c1438035002a12f4368988111ee4a3c33782b90d122dec2e1986124621b8c7d5407d806a1944146407b805e25e202dc035000602ec26580070036016cab7807d011643e404a807b1ead025604580350006001c02d956f00fa12f42b590e681171b4403e803506ea095203ec07d000e016c001956f0c3101f6001800700b655bc032847f006a02ec368807d0572022c1439449095202547aa91e1184d025633786890b86590cb428b5c81171b440018035017612a45678f4280fb0954001805b00ca11fc0038475006a282c03e9449025612f4368822f0cba12a4613884d108e4aac47b84d309e216448ca924512861dc41c0407d806a1b4400180072ade12a4613884d2556078453790ac80b700d400180bb0686005402d8f51057201ee2d0856b092a06ca02dc07d002a0d0c01a8003000e016c03d90dd090e0a3c05992a905ee13b453a930121c901ee01a84bd0ad60d0a02dc035097a01f400a8343012e000c265865d000e006c01f82b905aa016c04a90dd1996420403d818b090e0a54018884b0cde16844bc887d032a022cc22409581b200d203ec6d1002a0d0c86c83750069016e25e84cb003601f201ac4cb000e006c00180bf1dea000c0038035017e197417e81be806b000c05f80351de5015e3cc851f0b5900d600180bf0176396c36884bd0952000c01a80bf256e015c04a84d311ee4a3c47a806508fe11d41438c03025608bc02d82c50cba00fc33789692dce3a2c77881e50a3e02440a681890b860ca41be839b313a1a1a02bc003006a02fc25484cb0cba02ec003803f00ae11fc0328a0b08ea08bc96586271dde527c07f802308e213a405290b11cc20acc25e866f1da23c4422083f30f320a041b083bf070a300a052c003017e02ec72d86d1097a3a846048bc280af000c05f84a9256e02ec14f80a500ae395a052c4bd002a58bc74e405b800602fc1b44035800602fc00384cb00363bd40018035017e12a432e80bb000e029417e80b305a60a3c17b8015260230046028e571d62016c76b40a584aa000c05d80bf1cb6000c05f84a91dde12f44ae8ef2806b015401a40579ca212dcb1740358996001c00d8ef509524adc265800700360b54001865d007e029417e8487052a0b4c01a8fb30f02032c00a8e9d06f2015c06485c30cce5a5c40c8abc819319bc3c0819713961a3443d894501164894c02830480af1e040cb800314222a240db80570b860894b21810b1585015e3c081970006132c32e8007007e272c02b887b0712022c1dd9697077d029612a8003017612a495b8eef0996001c00d80a500ca11fc23a803f2596527c23880ff05aa19743c0819701a21eb42d98ae901921f42068c47f00ca08bc98083f3196e0a046018147070a06dc0408ef281970b4c2d084cb0f5a16cc5c086d3047503263688e5b1d4212f408a40a5800602ec1698035002a395c76c8e9d097a1b4408a40359d3200d475840078952014c003401f8bf64cd2003c007003e094a04ac015000602fc769401f8956007a049c4bb0619020e17080a480f73ac4ab19080803f007c003824a803f001c00f8055002a020c8b08f731db601ec0ca884511ea0af404c40838d8e020c00a8f6f0462395a041c5a12c7a23d400a807b04ca3b5a00fc003017e007c36586c70d9a12ec0038003002a3b6c7b9916d0106459a045c42d0876110c49d4083852a121c33a82e1061a427c2fd92a90cc2020c05982ad2d06032c4bc40838a2a35243788ab2803f007c02ac0bf0005007e003801f002a024c25d85a109a623d48f4808312d212ec2d084d311ea47a447e895111ee48249478015180a300476d8ed90cd2022c17088230b9e2edcaeb81c50c22002c00684e3055614c445f401f802a015400f80939ee6038472b401f8976168426988f523d2007c041c7130002485200fc003090e17ec95484ed052a12ec2d084d311ea47a447e895111ee247400a8edb0cd21f6417088230d5e1ac475881b90c1e1ecc28a801f0b1d015625d85a109a623dc904801500fa395c02a8e9c80fb4524b7e405585c20c34bae8eda800f12ac0418007000601f402a91b90192000c05d8f91235a071c5ce89052175020e041800780fa01540498007000602ec255819500ca11fc7d191c1062211d2003c4ab0126000c05d807d0236015404a80d11f320984b3c871311ea001c58140d1832a168400180bb0236019423f80d1289204e406a86cb237a01ec0e3899081ab59e438988f5000247a409240d181aa1b2c11391bd006216e46504095812606542d080030176)))) (q (q (ReplayFast.packedGroup 6 0x132c181802080e712f41868080806f132c06d8020803306a400c4021806e000c05d84d90041018e1988a3b035a0a6202ac1a10c39008600180bf00423bd201bc021000e447a010c03712c6008400180bb00b1008601b89630006015401b800700f6008401b8003050e12f4003911d0da219bc15c96fd22326164002802f1fae018c12a8193016a5164c0a903a804300dc010807d000601c425e97ed0bbe01ca03ec00300aa00dc010807d2ade259203ec4bd2fda000c0389879216201ceab1884711ee13c4ab1884d112e22149558845057e021c01984470cde0d6416c94cf0d1a151c048402180aa00dc03e8021000655bc0409563108e23dc037963d0027001c009402180e601f401b8083000e424c858859b0da20082041d563108e23dc003911b223a1b445094081800e423a03ec00300aa019432e8037097a001c135807300fa55bc24188a908ee148c312908f224200c433486c725825bf455387712232169419c912280fb00dc003908f0ca2447203dd56f075d01ce01b8097000e2b5202ac03712c6016a01bc003017e000c05d80370102396c03981bf00aa000a039c1c70b36226cb1e4055aade3bda01cc1a105f100de02a807b000602ec01c828b006e096c26688f71de600e401a8ef1000602ec145807303de397201bc003017600e41458ef10b36133447b928f11aa3bcc001807d050e00d405d80072b9e000401b808300c6139c60c8e52810707bc726408180723bc203ec163006b015401a4079800e132c00a81008073015401c407785da01e4c1840398072132c00384b480b3001c7ae4039800602fc00180bb1cb6016400181bf2ade3bcc25e803900b200d400181bf2ade01941358287008a001c36885d101ca58e4bb984d105ae000447b88f5251e23548f4844f2a2e02ac27681b925de01f416280631cd206a432d810f00321584ae585bb00ed01f60ef809f09ce3a0a01cc00300b200d40df956f150e00e403dc6d11de500e600180bb1cb612f4b9c84d1000200dc01c807b11e901be003912080b7005400390fc80b312c477b805b00b20b14001803d008a06fc032826b00de07d424188a92cc2147c29186250c3e1e5403e814d06c206b41988437080501f614380bb087a50bcc46406f80b6016400180bb114200d4143800700c63bccbb982351c99018e0d6861c80b33bdc001805b008a018c02c8065090622a413596610a3e148c312861f0f2a0ce401a8ea10bbe3be42d28fa680c7000c05d80631de65e2c7504063800e3a6c72a80831d91016e00180bf1dee000c05d806f00ca09ac02286c700b6120c45496610a46189412a8e5b056e0b8403189450542612477c87710671016e01a80030176020403e85d100b63982040ceb9046a394a03ec2b7192501ee8f480ab2a2e39aa037c003017e000c05d824f002a395c758805b856e016a031d1e9244a5f7caeb405b85c21b1c33496eb021a55aa02cc32d000e078a02bc35d2d4d00d60038ec28047075c66b8710803f05e45f59332800f000c26580070036008c05d801f1f0d008e02d8541003e00d400184cb0cba001c00d803f004611fc032956f08ea08bc965851300f60a1ca248139032a16845e08059058a01bc300922b00ae16cc03191bd0a3e06243e7858b037229b40ff901510f607940b2907680c7000c011847f006a0194265807b2892001c23a805b0a82197402c8287045e4b2c162956f00de18049158057032a168425e801f00361a9480181e520c6469c5188ad880b3016c2d08035032a000c011847f00ca132c03d94490272001cab784bd003e006c34a90e900c635cc6b890f92d065bf4422884b23d221f4b3481ff040a0714218842f0dae255c02c886305b202b2031c4cb000e006c00f803500b60654001802300ca11fc23a8513178201eca24812b045e282c32e806325b232dc1b086472331018e003803500b60654001802308fe025c032807b28920a1cab78541036e0204b56806280f7001c02d801f0996006c2d090b3070600d202dc4a9003e08740034043835205ca011c015000e06c400fc0350006197405d800700b601ec0118287058a022c02182fd090e14542fd92a9003e4c7c2768319002a51240cd8f1c8087000c003865d006a016c03d802301161504162828700fa02ec62782b9002a010c7b886d308fe019423a8c031f424b2c037899500ad022e001807b00fa02ec003808b2ade12a47c7408b800601ec05d84a904b9008e03d807d006a000c05d8007007e0ae4045847f00ca55bc23a84a921624b2c7c780310cde0824ab1949f032a05544268fa1112e0a9401180ff05ae13a404a408b800602ec139807b80fa016c01a8003099619740038071097a022c2a080a5042e0a1c162807b08fe0194ab78475045e300c965806f0b861804915866f0572015c2d981950b423b444e78ae715061dfc13c40578c4e132c2208057315501ee02d80a5058a000c143808b006a005425e807d0cde0ae47689683109a211444b91e923ce3cb403d828f0bf662ac18496ba80f70b14687916b209662ac0f282d700f63faa052c08b006a005403e8003000e00fc03880a508fe0194ab7847521624b2c01882bf2ac6527c49c884d112e008c07f84e92eba0b5cc47809588fe019404a8474814b022c01a84cb000e006c00a91490c2e5a0a045c07d00b600d400184cb0cba) (q (ReplayFast.packedGroup 6 0x1d6a96884b243a2124420884523d2213446392ab032a009c02882c10f02032424b849d275e58fcb3482db0ab607cc0f883d700ea1c748fc40f9b046127406c40d5933e245c8f480d481ef130c02e9424811302240a4402584ce03dc012816081e701444b894cc81e3052401e40e58f020392077c72704f503b6223938e81d3453c61d904881bb02340748fd701ba5814074805901823b0a074c0e9200603a406e805101da4f9c77a40ed818203b2074c0ed01d203044b18e7281db03a402b40df81be1142074c0e101ba52c407484a303d503a6074801281d7176c37640e98962001a073c0c300b1035626381c70b2e14b406a40e5856e2522070c0a709b1037e48f94b881bb037c06180dd014e136470340df81ba029c26c805881bb037c06e801e81bf030c0608d8881bb02fc00340db8cde0ae43bc86cf258103663bc86cf0d0d0326013878104664b1a03bc2870f9201dc06440d58e9a02ba069c4a30f9216a49d8858b25fe04cc9ca40d18b521f2498098270b15018e0d6843506620b14be18505078a563c0a280628197174c1598aae81931ae42df8ae12706091a002c2870009019623f806508ea148c965930107e62d1c1408147180500fe143803f090e4aa42fd828f0cce1f2437d875307e6163cba495a8816b51fc7e888ed00a902ce15c8980815705c40bb8d2b07c9001628a85fb0a0e0a3a000c4c905c20cec15c800500020882052c2e11431028ea7b88532a2d027e2558300812b06840fd409389920c32048c1970811023e18a83cc810f1324043408d894a006a045c4c90cea0b841048a41015d02160428eee810f0b849038c2c810b128c003400380061c32041c003025d02060018bc680ff000c828407d8006346203dc0031c4901e6001917480e3000c8b8406f8006388202dc00322250166001910a80af000c7f84053800645da027c00322f101160019058807b000c80f403b8006374201bc00322e500d600191408043000c851401f8006387200cc003214d00560018f748027000c8b740079dc2000e00180bb003e005440e80530996001c00981350041001e25d80130042001c00180bb017e00d4212801914562f9436588f711aa5d0401b801f0066116c5b495a11936228c05185c309da0d3201bc0131e86118c72840358006008405f80bb0026006401a82c91cb601fc02787a503263d4a01ac003017e004c0038a2b00e25e2c78c401f800602fc0098f968033000c05d801580b2004e00a80130996008400d80191966021c8c940198042004c0374015800602fc265802100363bdc009c0a7003e006431a80d3006e000c01080bf003e0064257807b059217d41438d5f263e041c1ab8bd9007a029c0228007002a289c8ec805b090607d401d86672e4655b4660973f1a220c142b98c69002604644f44015806e000c01080bf003e0064257807b050e0b242fa9231263e0d5c5ec8015007a12f405384cb0036001c933830505ae015ca178035029a04c461e81f526b2442200cc01f0032029c069801f003200cc01080370592000c14384cb00365c842e196bb04861834b4c86388033001c88e8037000602fc00f801900f612f403c82e1006901ee0038003032a064c1f583cf0602433a03cc00718f2446201ac8f711ea211c8f4921101310066003911d0d960064ae0801f004200dc16484bd000e23dc47a920923d2023433a82e110460c6c05681b9056a002cb85902b05561e940d68af480331b2c01b8021006a17b4ae0801f004200dc1648003050e011400388f711ea211c8f492b318ba0b84411831b037206f415a8fa900323f2201ac01f0d96008401b82c900060a1c00396bb2462081cae088f711ea211c90491e9256619d41708823055606e40de838902ee3ea200fc035004200dc16485f517b2000c1438d5f020e0d5c25780bf007a4adc03c8a27037e120c0fa803b196a040c00f973f147901e6010803705922f64001828706ae12bc01e80a70996006c933830500ae50bc0a681f500f100d600180bf1de600d4aae88f523d201ec2e197210002049203dd55d11ea47a447b9209004200dc1648003017e0a1cb5d9231040e19d41708823055606e40de838902ee3a2a039c5c3301100de0398037196601ea01bc087006e132c047802080e7000c01080bf010a00de03e84bd061a01cc01b84470102021c857869b2159020601b86cb014e01f4069807d012601f400380870006008401b86cd0d96005425e8045212242c484590991956120c03288a908ee148c28f861f0c4a19d44a18081175e1f3480e822b05e6193c4419359069101f60438003017e00dc01a844700fa3bc434d8eee80fb000c01080bf010e06fc03280370d9a1b2c25e804504d63bcc14a8483115211dc291851f0c3e3be4312894301021f34115864f0ea24d64111878d0ede0e74777814f04a901be265801b00dd00de01b808300f601f42658021003642d201bc003017e00dc041c4bd01060c3403d8083010e000c05f84bd256e134c47b88fd11aa25440df80652d22120c33a82e10d5e183c23b4083810e020c25e807b00661c4c8564087895e0082041d6c9000501ee03d807380e600d201dc00309060194022803b052e511c34e408180060a5424180650042011445484770a46147c30f894306c21d4c33385e7045501f601984bd014e0f04069407b800e) (ReplayFast.packedGroup 6 0xfc02c92b3108a47a442688970062014c264870105c219d40b080ad015e002c0dc81bd055601fc1c48042807f12ac03c80310002014a019c05300630014026402faaea2124433802f09ee508403980f4804b06744db4003802a014c01284af00a6000c012c4d700f1000e00180178172001a001c03100420b24029805f006a004c05d801f032a005c25580590006124c43494132cca044402b4003944e0bac28580030296020c4d34017817600c401082c900a6017c01a806b02c212ac15a801f002654b4426889700b2005c012844b008e01fc0eb83e925460e24103973a806302e402980070062033403c403180a600c42558058806302ec00f805f006a01ac009952d109621f490e82b1109a225cbd78c8905ae4bf40dc803102c20b341048675108a0654244807d191e05ac01b807103ae077403f828326ea62ac351804f0b66168c5724031802606540e4807f03b601c44558a1a804b052c04180030a75005e038805902d6004a002c06d004a005c302800500ea0ae4010801f0cde00c44f5820900a221344228885112e47a406582a9006e0bf401a84490986533441594cf03720574019807e804b005c061866f0136004c002802100ea0ae43029683004a06544268845109600d495588970142487417e93a900e200dc16b85d301f24c04027402580ba130c22480312ac631bc426884500fe225c8f4944f006500160368075012e029c062866f00ea0ae4244807d002e026c0099683108a0284038803f000a00dc15c96831096487442291e7109a225c95581950cde122403e804b004a0584963878101121b3c346807f009e170c06b806500ed0096143807d058a61841988c852cae170c22f808f004a0fcc027403f8cde004c15c9683108a0284038848900fa005c02b803f005e00dc06d804f260200bc337801305725a0c42291e9109a225c244807d002e012c04b82d7053a530415381830016081c1c4807f015201840dc8cb705ee5a04b70409b8952005a03ac06d002e12b4003406d8942005a02ac4b1002500ce104882b06aa55fa012d825093a1de415c868c802f0234012911f00b2026c02a8ec300da381c0288027002e40ec0be81bd01324ebc422884b092a47a490e8033223260940689122806700942518058802f009488f80551d8601b47038ce719ca338c02c803301ba038c2519119002e065488e8075219a61a41c49459041202d4847409b804a016488d80551d8601b470381cf09464462036c02501cd015601280c100b10096074802501d6013600d8078804b027440b80250186111c01980dd0182305c6c480510cde013474595651de2128c77780171de6224c2e888db11a64aac8f480d901a23be200bd69f003a005a026c0dd0182128c77780d71b1200b40288c170cf200cc33780171de62cbc2e8804d1d42099c02a80e51d65005eb4f862125b6120400b806d08e632dc4c782fb0cca2f7c1c288e4804b001c059807f017e007c0288679088e00cc06e866f2aca01c4258809b039600dc59788930ba2008446d88d3009a225c8f380248137004c0c081bd009e16cc2d198630136246c0b091e923ce06ac16580a9240a0a6c50640b381ba12c40cf80d7017e007c02086792a6650b4a468beb13120e840598037016a2cbc01040b381ba067c020803301ae02fc00f9533285a13b40dc802d00a2114446991e925b60b5c0544091898e322c07640338192037c04880b3006602348a8403381e600cca1d808d20c502ce04880df0192029c33c80b309b243f2059c4a3013a4464638903a813b19e4070409181be023404880e1223d024606e80c90946027406b808d01be02cc87e8d03229a33fc0ca958b109a212c463887d01a64364160809122aa16a43e493b10b1604cc29381d90de61bfc3d792ff103e0dfc24c875b196e248a069ccff1a0661a47e883890842074ca2c820704124274162878f2cad02ce06f80dd0192128c074911901aa43343c082c1219a037c06e80c9094644640ca809d01ae023405996830372213442583e9118e21f41c4809107a6448c21680d281d3023407040d59fa206e415c80b2813b027406f80c9094603a487e914f01aa4532074c0c901e600cc04680e881e7129488f40e980ba130c8cc8a7b23210276053809d18c6037c07980e921f903ce26194cd10a6211cc288159207502ce11c94cd032a214c3419118813b037c0648679094602cc12a819305820274422884b23d2487407981c72c6653348a640f3814e136488d40b381ba032425180df016603cc87e80d5229d03ce0ca805d098619e404b8fd1037208e4a1c803315a902ce88c918d0166453206fc0df019203ae04684a71de9037e06480c11da601742618ec3088e03242518eef01be03cc74540df81f6037406b80c91da6128c7778ec30cf203ac7598197018636245ac849b076e00b477c87ad1d42037c02384ed01ee06e41f491db074215b4af888e5068903de6bf94cc81d73bbc76984c31d86111c60880c901ba1a547e881b9299a214ca6285310a5e030c6c480f7005a538c07595dc81f7032406080fb094a3bd207dc0c901823bc40e38ed3299a030476184c7088e214c25197b11ddd03260648059000e006c07040c9806a0174261801b00f2016422380dd0962004c064807f01e719bc05140c98082016405f819f01ae54cc00f81b901e5))) (q (ReplayFast.packedGroup 5 0xb40008029000a3bdc77a800900173a8422384c90cd20b849d982090566014a004c0010052001477b800b1df20b8400885a9006239cc0238217005a13bc27a844709923bd43348c171822305460980a700123acc3c08149056e3a2c06b8c51018606e40ec81d31b124d4412f878f00a200cc429802b128a21e445b85310416083400685430dd60804545888f085e09d2005c001006239cc01684ed088e00a40028ef709923bd4334802f1d16288c005402f8a66529cc31400b800200a40028ef705c23bd43bc86c5099219a42a08eb3054210c415b8149128a00bc74591e9244a0e24a6096e1001602c2016c0110002030c6c4802d0066234c2284033a3d20004014800527923bda004c0110b52000460b8029000a3bdc77a8c13014e110401980091d1500ce162947f034200e46288beb174a074c3c782f5311900c60008011018652c46c440058002001477a4029894a004600880198002001a008c01100ae00cc26482e1017e007c041805100524a72008c033096600440b081ab017e006401880d702ea54cc1c481b9008500c60198079001200f401d8051010d006605f84ad096600cc264801900be011403d805b00a2111c33a80a2803300440b0804103560b2c19880bf095a12cc41980310a82029c06b80952a662faca3f81d300fa02d4953931504be1fdcc5580ef080500460cb8011008200cc264805d0cd21e04031805100320b8415b8087015a03c442982c7251e4824500868d29820bec9b4401980220174031804101ae0144019866900961e041d488330062029c00c817103b2074ca19807d00c100661d482b7010e006416394331421018e019866900961e041d48041106600c4053805f01ae02fc040806f02e207640e9943300c3097c052405f8066002403f405d896601e2008c4b300f200cc0cf84c9029201fa006c5d130f90026004800d09920044004c5330cd213240518807001221dc97640538a8e4e72025d6330142246a008c01128bd00be46082a6800300bc11484a5014e017423484a9005e014c025805300be00048c8405f80a65484a96405d8002014e019806d0066128489084a501c100be01780c3006500be01780c300b200042558078807f12a4009402f807e00bc061805700021cbc38080790042289c0b0403f818619d4170865d005e015c03e8037007e008414380010e0201e40b084230bda018c009809f175e01fa021c08b004100be02980432c0a38c402584a5005d014e036802e809700047174043818600ba01fc2b1112100be01f8059256621148f4803100a613240c6804300264f2417080931c8a007c0568021055a0024143802e8087) (q (ReplayFast.packedGroup 4 0x1e0008005000e02e42548022800f002c0028071000200140038595017600240018013002214b409b8016800f000400c8005003e000c177801b001602ec004807900e2001c00980cf0a5a009ca96819512c60094426884500b24efc0b088850ee211041df866f2dd200d414892fd2d3200dc37480cb058a008200fc4a9003d008e003800500b2258c00a401d800a001c00cc0b90001005602680028017000400a800b00ce01ac00280030046149c3818069003218bc00093610005006600080150016019c03580050006008c29386ff05de007407e8018803f000400280030172023402c800712c601e200cc00103ae05dc96f8313050602ac1d040158002001400a81db05de000a00ac001003a04fc0d481d702ee476c2af858a801700040ed82ef0029001605e80018032001400580050182000200cc4a50009000626c80008013007c05e8008802b02f40014011809e1de4026400b8942002a006c01302d201c2000c0011cb5002e0008f5c801300046d240038002000a002c0150003000400c800500a90006060800500020212002c00501820042002c00100123bc401480051dee3bd433480110942030c76180911b1100260088001001212847614009800200a40028ef71dea00c4739802d09da00240cb81811d663a2c511800a8013) (ReplayFast.packedGroup 3 0x2800700fe00040028013003a258c02c80bb0012009c0be8099109648740058071000600340279863007d00365dd80008017000400e80130176002401380150a72002c22484bf02fa0ba2005c00b000a00d2005c0050006000403580150ac6001400e801301760024013800705de258c05b8059187e0a4401b817d2c3a0264007884d110a003401082bf001500360008005002a14e4177806b016e06e400e8013259e015c02480bb0012009cb0e80c70ac60ae40088161066212a408984ed00190056002800700fd004e00080bd00290046000801d0176002414997268017000405d92170011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41756 : (runProg 6 (evenMask 217) (s41756,get4 s41756 0) p41756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3282,(R (R Z7274 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z5088,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1551,Z6065,Z1551,Z1551⟩,⟨Z2587,Z6837,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z172 72),Z3489,Z7513,(R u72 Z172 72)⟩,⟨(R u88 Z1021 88),(R Z5317 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,Z6238,Z1850,Z1850⟩,⟨Z2762,Z6918,Z2762,Z2762⟩⟩,⟨⟨Z495,Z3707,Z7736,Z495⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5590,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2152,(R (R Z6575 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2941 121),Z7025,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z675 16),Z3880,Z7806,(R u16 Z675 16)⟩,⟨(R u91 Z1428 91),(R Z5848 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6720,Z2415,Z2415⟩,⟨Z3178,(R (R Z7152 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3312 u120 120),(R (R Z7313 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z894,Z5120,Z894,Z894⟩,⟨(R u91 Z1591 91),Z6082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,Z6858,Z2626,Z2626⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3539,Z7537,(R u102 (R u72 Z288 72) 102)⟩,⟨(R u21 Z1053 21),Z5383,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6282,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2815,(R (R Z6952 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z528 27),Z3749,(R (R Z7752 u44 44) u108 108),(R u27 Z528 27)⟩,⟨Z1328,(R (R Z5668 u36 36) u120 120),Z1328,Z1328⟩,⟨Z2211,Z6609,Z2211,Z2211⟩,⟨(R u121 Z2974 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z703,Z4909,(R (R Z7828 u44 44) u108 108),Z703⟩,⟨(R Z1495 u85 85),Z5923,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u16 Z2450 16),Z6739,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3202,Z7169,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z7358,(R u65 Z66 65)⟩,⟨Z930,(R Z5152 u36 36),Z930,Z930⟩,⟨(R u88 Z1647 88),(R (R Z6141 u44 44) u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2656,Z6875,Z2656,Z2656⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3598,Z7558,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1115,(R Z5439 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1970 37),Z6390,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2858 u103 103) u117 117),Z6993,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u16 Z582 16),Z3792,(R (R Z7769 u44 44) u108 108),(R u16 Z582 16)⟩,⟨Z1358,Z5750,Z1358,Z1358⟩,⟨Z2329,(R (R Z6640 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7088 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4959,Z7846,(R u16 Z729 16)⟩,⟨Z1512,Z5994,Z1512,Z1512⟩,⟨(R (R Z2537 u97 97) u117 117),Z6760,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3236,Z7209,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3408,(R (R Z7379 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z5180,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u97 97),Z6201,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2696 u120 120),Z6897,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z455,Z3644,(R (R Z7705 u44 44) u108 108),Z455⟩,⟨(R u21 Z1164 21),Z5479,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2076 57),(R (R Z6541 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2918 57),(R (R Z7009 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z640 u5 5),Z3839,Z7788,(R Z640 u5 5)⟩,⟨(R u91 Z1393 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2378 u109 109),Z6674,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R u57 Z3111 57),Z7132,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z772 u80 80),Z5037,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1532,Z6023,Z1532,Z1532⟩,⟨Z2561,Z6796,Z2561,Z2561⟩,⟨Z3264,Z7255,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3287,Z7279,(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z5092 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1558 27),Z6069,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2591,Z6842,Z2591,Z2591⟩⟩,⟨⟨(R u72 Z178 72),Z3509,Z7520,(R u72 Z178 72)⟩,⟨(R u88 Z1028 88),Z5325,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1863,Z6257,Z1863,Z1863⟩,⟨(R Z2776 u38 38),Z6924,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z501,Z3715,Z7740,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5595,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2164 u108 108),Z6582,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z7029,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z3884,Z7811,Z680⟩,⟨Z1447,(R Z5853 u120 120),Z1447,Z1447⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6724 u44 44) u108 108),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3182,(R (R Z7156 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3316 u120 120),Z7319,(R u1 Z37 1)⟩,⟨Z906,Z5127,Z906,Z906⟩,⟨(R u91 Z1598 91),Z6091,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R (R Z6863 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3566,Z7543,(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5403,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6358,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2821,Z6956,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z546 91),Z3756,Z7756,(R u91 Z546 91)⟩,⟨Z1344,Z5696,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z6618,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z7050,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z707,Z4914,(R (R Z7832 u44 44) u108 108),Z707⟩,⟨Z1500,Z5953,Z1500,Z1500⟩,⟨Z2469,Z6744,Z2469,Z2469⟩,⟨Z3206,Z7178,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R (R Z7363 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z934,(R Z5156 u36 36),Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6153,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2665,Z6880,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z408 1),Z3613,Z7565,(R u1 Z408 1)⟩,⟨(R u88 Z1134 88),Z5452,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1974 37),Z6498,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2864,Z6997,Z2864,Z2864⟩⟩,⟨⟨(R Z612 u80 80),Z3813,Z7774,(R Z612 u80 80)⟩,⟨(R u27 Z1369 27),(R Z5759 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2336,(R (R Z6644 u44 44) u108 108),Z2336,Z2336⟩,⟨Z3074,Z7092,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z734 16),Z4979,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1516,(R (R Z6001 u44 44) u108 108),Z1516,Z1516⟩,⟨Z2547,Z6765,Z2547,Z2547⟩,⟨Z3245,Z7238,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z7383,(R u65 Z126 65)⟩,⟨Z992,(R Z5187 u120 120),Z992,Z992⟩,⟨(R Z1788 u36 36),(R (R Z6206 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2703 37),Z6901,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z472,Z3661,(R (R Z7715 u44 44) u108 108),Z472⟩,⟨(R u88 Z1181 88),Z5492,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2106 121),Z6545,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2928 57),Z7013,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z647,Z3859,Z7792,Z647⟩,⟨(R u27 Z1397 27),(R Z5787 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z6679,Z2388,Z2388⟩,⟨(R u121 Z3132 121),Z7136,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z778 16),Z5066,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1536,Z6033,Z1536,Z1536⟩,⟨Z2570,Z6800,Z2570,Z2570⟩,⟨Z3269,Z7259,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3294,Z7283,(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z5100,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),(R (R Z6073 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2595,Z6846,Z2595,Z2595⟩⟩,⟨⟨(R u72 Z185 72),Z3517,Z7525,(R u72 Z185 72)⟩,⟨(R u88 Z1032 88),(R Z5363 u36 36),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1869 u108 108),(R (R Z6265 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2798 102),Z6928,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z508,Z3721,Z7744,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5610 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2169 u108 108),Z6590,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2950 57),Z7033,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4095,(R (R Z7820 u44 44) u108 108),(R u16 Z684 16)⟩,⟨Z1457,(R Z5869 u120 120),Z1457,Z1457⟩,⟨Z2435,Z6728,Z2435,Z2435⟩,⟨Z3188,Z7160,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7349,(R u1 Z41 1)⟩,⟨Z913,Z5135,Z913,Z913⟩,⟨(R u16 Z1622 16),Z6101,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2645,(R (R Z6867 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R Z326 u5 5),Z3574,(R (R Z7548 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u21 Z1101 21),Z5409,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6371,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2830,Z6983,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z555 91),Z3776,Z7760,(R u91 Z555 91)⟩,⟨Z1350,Z5733,Z1350,Z1350⟩,⟨(R u37 Z2284 37),Z6622,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z7057,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4935,Z7836,(R Z719 u80 80)⟩,⟨Z1504,Z5959,Z1504,Z1504⟩,⟨(R (R Z2486 u80 80) u108 108),Z6750,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3210,Z7182,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R (R Z7370 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u27 Z951 27),Z5165,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6158,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2676,Z6887,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z424 1),Z3620,Z7693,(R u1 Z424 1)⟩,⟨Z1138,(R Z5466 u36 36),Z1138,Z1138⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6507 u44 44) u108 108),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2871,Z7001,Z2871,Z2871⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3824,(R (R Z7779 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z6653,Z2345,Z2345⟩,⟨Z3089,Z7119,Z3089,Z3089⟩⟩,⟨⟨Z761,Z5005,Z761,Z761⟩,⟨Z1521,Z6007,Z1521,Z1521⟩,⟨Z2553,Z6771,Z2553,Z2553⟩,⟨Z3252,Z7244,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7387,Z141⟩,⟨Z1009,Z5191,Z1009,Z1009⟩,⟨Z1811,Z6214,Z1811,Z1811⟩,⟨(R u37 Z2712 37),Z6909,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z481,Z3668,Z7719,Z481⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨Z2124,Z6562,Z2124,Z2124⟩,⟨(R u121 Z2932 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3864,(R (R Z7798 u44 44) u108 108),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1402 27),Z5799,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2398,Z6689,Z2398,Z2398⟩,⟨Z3158,Z7141,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z784 16),(R Z5078 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1542,Z6038,Z1542,Z1542⟩,⟨Z2578,Z6805,Z2578,Z2578⟩,⟨Z3273,(R (R Z7265 u44 44) u108 108),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,Z7290,(R u65 Z21 65)⟩,⟨Z885,Z5113,Z885,Z885⟩,⟨(R u91 Z1584 91),Z6077,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,Z6851,Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3525,Z7530,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1039,(R Z5377 u36 36),Z1039,Z1039⟩,⟨(R u37 Z1882 37),Z6270,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2808,Z6948,Z2808,Z2808⟩⟩,⟨⟨Z512,Z3739,(R (R Z7748 u44 44) u108 108),Z512⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨(R Z2194 u44 44),(R (R Z6604 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2954 57),Z7039,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z688,(R Z4659 u120 120),(R (R Z7824 u44 44) u108 108),Z688⟩,⟨Z1477,Z5874,Z1477,Z1477⟩,⟨Z2443,Z6732,Z2443,Z2443⟩,⟨Z3197,Z7164,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7354,(R u1 Z45 1)⟩,⟨Z924,Z5141,Z924,Z924⟩,⟨Z1636,Z6114,Z1636,Z1636⟩,⟨Z2649,Z6871,Z2649,Z2649⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3579,Z7552,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u21 Z1105 21),Z5432,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1960 37),Z6377,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z6988,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z565,Z3786,Z7765,Z565⟩,⟨Z1354,Z5737,Z1354,Z1354⟩,⟨(R u37 Z2291 37),(R (R Z6631 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7064,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,(R Z4948 u120 120),Z7840,Z724⟩,⟨Z1508,Z5976,Z1508,Z1508⟩,⟨(R u57 Z2503 57),Z6756,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3225,Z7204,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,Z7374,(R u1 Z99 1)⟩,⟨(R u91 Z971 91),Z5175,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 Z1750 102),Z6178,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2688,Z6893,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z441 65),Z3637,(R (R Z7698 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),(R Z5470 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u102 (R u72 Z2050 72) 102),Z6525,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,⟨(R Z2882 u24 24),Z7005,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z628,Z3830,Z7783,Z628⟩,⟨(R u91 Z1385 91),(R Z5774 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),Z6664,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3101 u108 108),Z7126,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z766,(R Z5015 u36 36),Z766,Z766⟩,⟨Z1527,Z6018,Z1527,Z1527⟩,⟨Z2557,Z6775,Z2557,Z2557⟩,⟨Z3259,Z7251,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3469,Z7393,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1015 u24 24),Z5266,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1815 u97 97),Z6222,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2753,Z6913,Z2753,Z2753⟩⟩,⟨⟨Z488,Z3691,Z7727,Z488⟩,⟨(R u88 Z1232 88),(R (R Z5547 u36 36) u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2136,Z6571,Z2136,Z2136⟩,⟨(R u121 Z2936 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,Z3874,(R (R Z7802 u44 44) u108 108),Z671⟩,⟨(R u91 Z1423 91),(R Z5839 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2405,Z6713,Z2405,Z2405⟩,⟨Z3172,Z7147,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z793 16),Z5083,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1546,Z6058,Z1546,Z1546⟩,⟨Z2582,Z6833,Z2582,Z2582⟩,⟨Z3277,Z7269,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R (R Z7275 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z5089,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1552,Z6066,Z1552,Z1552⟩,⟨Z2588,Z6839,Z2588,Z2588⟩⟩,⟨⟨(R u72 Z174 72),Z3491,(R (R Z7515 u44 44) u108 108),(R u72 Z174 72)⟩,⟨(R u88 Z1022 88),Z5320,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1854,Z6249,Z1854,Z1854⟩,⟨Z2764,Z6921,Z2764,Z2764⟩⟩,⟨⟨Z497,Z3708,Z7737,Z497⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5591,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2161,(R (R Z6576 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z7026,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z676,Z3881,Z7807,Z676⟩,⟨(R u91 Z1429 91),(R Z5849 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z6721,Z2418,Z2418⟩,⟨Z3179,(R (R Z7153 u44 44) u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3313,Z7314,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z896,Z5121,Z896,Z896⟩,⟨(R u91 Z1592 91),Z6085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,Z6859,Z2627,Z2627⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3540,(R (R Z7539 u44 44) u108 108),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5388,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6285,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2816,Z6953,Z2816,Z2816⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R (R Z7753 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1329,(R Z5671 u36 36),Z1329,Z1329⟩,⟨Z2214,Z6613,Z2214,Z2214⟩,⟨(R u121 Z2975 121),Z7047,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z704,Z4910,(R (R Z7829 u44 44) u108 108),Z704⟩,⟨Z1496,Z5938,Z1496,Z1496⟩,⟨(R u16 Z2451 16),Z6740,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3203,Z7170,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,Z7359,(R u65 Z67 65)⟩,⟨Z931,(R (R Z5153 u36 36) u120 120),Z931,Z931⟩,⟨(R u88 Z1650 88),(R (R Z6142 u44 44) u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2658,Z6876,Z2658,Z2658⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3599,Z7559,(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1121 u24 24),Z5441,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u37 Z1971 37),Z6393,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,(R (R Z6994 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z589 u44 44),Z3799,Z7770,(R Z589 u44 44)⟩,⟨(R u27 Z1362 27),Z5751,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2330,(R (R Z6641 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7089,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4962 u120 120),Z7847,(R u16 Z731 16)⟩,⟨Z1513,Z5997,Z1513,Z1513⟩,⟨Z2541,Z6761,Z2541,Z2541⟩,⟨Z3239,Z7210,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3410,(R (R Z7380 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z5181,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6203,Z1765,Z1765⟩,⟨Z2697,Z6898,Z2697,Z2697⟩⟩,⟨⟨Z459,Z3645,(R (R Z7712 u44 44) u108 108),Z459⟩,⟨Z1167,Z5488,Z1167,Z1167⟩,⟨(R u57 Z2080 57),(R (R Z6542 u44 44) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2923 57),Z7010,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u5 5),Z3840,Z7789,(R Z642 u5 5)⟩,⟨Z1394,(R Z5780 u36 36),Z1394,Z1394⟩,⟨Z2382,Z6676,Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7133,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5038 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z6024,Z1533,Z1533⟩,⟨Z2563,Z6797,Z2563,Z2563⟩,⟨Z3265,Z7256,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3288,Z7280,(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5093,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1559 27),Z6070,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,Z6843,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z180 72),Z3510,Z7522,(R u72 Z180 72)⟩,⟨Z1029,Z5333,Z1029,Z1029⟩,⟨(R Z1865 u108 108),Z6258,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2777 u38 38),(R (R Z6925 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z504,Z3716,(R (R Z7741 u44 44) u108 108),Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2165 u108 108),Z6583,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z3885,Z7812,Z681⟩,⟨(R u21 Z1449 21),Z5854,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6725,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3184,(R (R Z7157 u44 44) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7343,(R u1 Z38 1)⟩,⟨Z907,(R Z5128 u36 36),Z907,Z907⟩,⟨Z1603,Z6093,Z1603,Z1603⟩,⟨Z2641,(R (R Z6864 u44 44) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3568,Z7545,(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5404 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6364,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2824,Z6957,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z548 91),Z3757,Z7757,(R u91 Z548 91)⟩,⟨Z1345,(R Z5710 u36 36),Z1345,Z1345⟩,⟨Z2222,Z6619,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7051,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z714,(R Z4917 u120 120),Z7833,Z714⟩,⟨Z1501,Z5954,Z1501,Z1501⟩,⟨(R Z2482 u108 108),Z6745,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3207,Z7179,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,Z7366,(R u65 Z71 65)⟩,⟨Z935,Z5158,Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6154,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2668 u36 36),Z6881,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3614,Z7688,(R u1 Z411 1)⟩,⟨(R u88 Z1135 88),(R Z5454 u36 36),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2011,Z6500,Z2011,Z2011⟩,⟨Z2865,Z6998,Z2865,Z2865⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3816,Z7775,(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1377 27),(R Z5760 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,(R (R Z6645 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3075 u44 44),Z7093,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z739,Z4980,Z739,Z739⟩,⟨Z1517,(R (R Z6002 u44 44) u108 108),Z1517,Z1517⟩,⟨Z2548,Z6768,Z2548,Z2548⟩,⟨Z3246,Z7239,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,Z7384,(R u65 Z127 65)⟩,⟨Z999,(R Z5188 u120 120),Z999,Z999⟩,⟨(R Z1789 u36 36),(R (R Z6207 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2706 37),Z6903,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z475,Z3663,(R (R Z7716 u44 44) u108 108),Z475⟩,⟨(R u88 Z1182 88),Z5493,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6546,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2929 57),Z7014,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z650,Z3860,Z7793,Z650⟩,⟨(R u27 Z1398 27),(R Z5788 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z6680,Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R (R Z7138 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z780 16),Z5072,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1537,Z6034,Z1537,Z1537⟩,⟨Z2571,Z6801,Z2571,Z2571⟩,⟨Z3270,Z7261,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3296,Z7284,(R u1 Z17 1)⟩,⟨(R u65 Z872 65),Z5102,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),(R (R Z6074 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2597,Z6847,Z2597,Z2597⟩⟩,⟨⟨Z187,Z3519,Z7526,Z187⟩,⟨(R u88 Z1033 88),Z5366,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1870 u108 108),(R (R Z6266 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2801 u117 117) u120 120),Z6929,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨Z509,Z3722,Z7745,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5612 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R Z6601 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7034,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4131,(R (R Z7821 u44 44) u108 108),(R u16 Z685 16)⟩,⟨(R u21 Z1467 21),(R Z5870 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,Z6729,Z2437,Z2437⟩,⟨Z3193,Z7161,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,Z7350,(R u1 Z42 1)⟩,⟨Z918,Z5137,Z918,Z918⟩,⟨(R u16 Z1625 16),Z6102,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2646,(R (R Z6868 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z331 72),Z3575,(R (R Z7549 u44 44) u108 108),(R u72 Z331 72)⟩,⟨(R u21 Z1102 21),(R Z5412 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z6373 u44 44) u108 108),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2831,(R (R Z6985 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z557 91),Z3778,Z7761,(R u91 Z557 91)⟩,⟨Z1351,(R Z5734 u120 120),Z1351,Z1351⟩,⟨(R u37 Z2285 37),Z6624,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2999,Z7058,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),(R Z4942 u36 36),Z7837,(R Z721 u80 80)⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨(R (R Z2487 u80 80) u108 108),Z6753,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3211,Z7184,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,Z7371,(R u1 Z90 1)⟩,⟨(R u27 Z954 27),Z5171,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6160,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2677,Z6890,Z2677,Z2677⟩⟩,⟨⟨Z429,Z3632,Z7694,Z429⟩,⟨Z1139,(R Z5467 u36 36),Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),Z6509,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2873,(R (R Z7002 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z618,Z3826,(R (R Z7780 u44 44) u108 108),Z618⟩,⟨(R u91 Z1381 91),(R Z5771 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z6657,Z2348,Z2348⟩,⟨Z3096,(R (R Z7121 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z763,(R Z5008 u120 120),Z763,Z763⟩,⟨Z1524,Z6008,Z1524,Z1524⟩,⟨Z2554,(R (R Z6772 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3253,Z7248,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z149,Z3446,Z7388,Z149⟩,⟨(R Z1010 u24 24),Z5201,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6218,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u37 Z2714 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z482,Z3670,Z7720,Z482⟩,⟨Z1194,Z5510,Z1194,Z1194⟩,⟨Z2126,Z6566,Z2126,Z2126⟩,⟨(R u121 Z2933 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3866,(R (R Z7799 u44 44) u108 108),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),Z5800,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z6691,Z2401,Z2401⟩,⟨Z3166,Z7142,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z787 16),Z5079,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1543,Z6045,Z1543,Z1543⟩,⟨Z2579,Z6829,Z2579,Z2579⟩,⟨Z3274,Z7266,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,Z7291,(R u65 Z22 65)⟩,⟨Z887,Z5115,Z887,Z887⟩,⟨(R u91 Z1585 91),Z6078,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,Z6853,Z2616,Z2616⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3531,Z7531,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1044 21),(R (R Z5378 u36 36) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1883 37),Z6273,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2810,Z6949,Z2810,Z2810⟩⟩,⟨⟨(R u27 Z515 27),Z3742,(R (R Z7749 u44 44) u108 108),(R u27 Z515 27)⟩,⟨Z1319,Z5661,Z1319,Z1319⟩,⟨(R Z2195 u44 44),Z6605,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2955 57),Z7043,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,Z4671,(R (R Z7825 u44 44) u108 108),Z689⟩,⟨Z1483,Z5918,Z1483,Z1483⟩,⟨(R u16 Z2444 16),Z6734,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3198,Z7165,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R (R Z7355 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z925,(R Z5148 u36 36),Z925,Z925⟩,⟨(R u88 Z1641 88),Z6134,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2651,Z6872,Z2651,Z2651⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3589,Z7554,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1112,(R Z5433 u36 36),Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z6378,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z6989,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3787,Z7766,(R u16 Z570 16)⟩,⟨Z1355,(R Z5747 u120 120),Z1355,Z1355⟩,⟨(R u37 Z2294 37),(R (R Z6637 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7065,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4949,Z7841,(R u16 Z725 16)⟩,⟨Z1509,Z5985,Z1509,Z1509⟩,⟨(R u121 Z2516 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3231,Z7205,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,Z7375,(R u1 Z100 1)⟩,⟨(R u91 Z973 91),Z5176,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1752,Z6194,Z1752,Z1752⟩,⟨Z2689,(R (R Z6894 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z443 65),Z3639,Z7699,(R u65 Z443 65)⟩,⟨(R u21 Z1161 21),(R Z5471 u36 36),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u57 Z2067 57),Z6534,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2883 u24 24),Z7006,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z634,Z3833,Z7784,Z634⟩,⟨(R u91 Z1387 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),Z6665,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3102 u108 108),Z7129,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z768,(R (R Z5017 u36 36) u120 120),Z768,Z768⟩,⟨Z1529,Z6020,Z1529,Z1529⟩,⟨Z2558,Z6776,Z2558,Z2558⟩,⟨Z3260,Z7252,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3470,Z7395,(R Z165 u36 36)⟩,⟨(R u88 Z1016 88),(R Z5276 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6223,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2754,Z6914,Z2754,Z2754⟩⟩,⟨⟨Z489,Z3692,Z7728,Z489⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z5550 u36 36),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2138 u44 44),Z6572,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),Z7022,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z672 16),Z3875,Z7803,(R u16 Z672 16)⟩,⟨(R u91 Z1424 91),Z5841,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z6714,Z2406,Z2406⟩,⟨Z3173,Z7148,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z796 16),(R Z5084 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1547,Z6059,Z1547,Z1547⟩,⟨Z2583,Z6834,Z2583,Z2583⟩,⟨Z3278,Z7270,Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3284,(R (R Z7276 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z5090,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1553,Z6067,Z1553,Z1553⟩,⟨Z2589,Z6840,Z2589,Z2589⟩⟩,⟨⟨Z175,Z3495,Z7516,Z175⟩,⟨(R u88 Z1026 88),Z5322,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1857,Z6250,Z1857,Z1857⟩,⟨Z2766,Z6922,Z2766,Z2766⟩⟩,⟨⟨Z499,Z3712,Z7738,Z499⟩,⟨(R (R u88 Z1249 88) u120 120),Z5592,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2162,Z6578,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z7027,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z678,Z3882,Z7808,Z678⟩,⟨(R u91 Z1430 91),Z5850,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z6722,Z2427,Z2427⟩,⟨Z3180,(R (R Z7154 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z35,(R Z3314 u120 120),Z7317,Z35⟩,⟨Z898,(R Z5123 u120 120),Z898,Z898⟩,⟨(R u91 Z1596 91),Z6089,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,Z6860,Z2630,Z2630⟩⟩,⟨⟨Z290,Z3563,Z7540,Z290⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5399 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6289,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2817,Z6954,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z541 91),Z3752,Z7754,(R u91 Z541 91)⟩,⟨Z1330,(R Z5689 u120 120),Z1330,Z1330⟩,⟨(R Z2219 u108 108),Z6615,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z7048,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,(R Z4911 u36 36),(R (R Z7830 u44 44) u108 108),Z705⟩,⟨(R Z1498 u85 85),Z5946,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2455 16),(R (R Z6741 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3204,Z7171,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,Z7360,(R u65 Z68 65)⟩,⟨Z932,(R Z5154 u36 36),Z932,Z932⟩,⟨(R Z1655 u80 80),(R (R Z6143 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,Z6877,Z2660,Z2660⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3602,Z7561,(R (R u72 Z401 72) u80 80)⟩,⟨(R u88 Z1132 88),Z5443,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1972 37),Z6395,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z6995,Z2861,Z2861⟩⟩,⟨⟨Z593,Z3810,Z7771,Z593⟩,⟨(R u27 Z1367 27),Z5752,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2332,(R (R Z6642 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3052,Z7090,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z732 16),Z4966,Z7849,(R u16 Z732 16)⟩,⟨Z1514,Z5999,Z1514,Z1514⟩,⟨Z2544,Z6762,Z2544,Z2544⟩,⟨Z3240,Z7212,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R (R Z7381 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z985,(R Z5183 u120 120),Z985,Z985⟩,⟨(R Z1786 u36 36),Z6204,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u120 120),Z6899,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z463,Z3649,(R (R Z7713 u44 44) u108 108),Z463⟩,⟨(R Z1173 u24 24),(R Z5490 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),(R (R Z6543 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2925 57),Z7011,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z643 u5 5),Z3841,Z7790,(R Z643 u5 5)⟩,⟨(R u27 Z1395 27),(R (R Z5783 u36 36) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2383,Z6677,Z2383,Z2383⟩,⟨(R u57 Z3117 57),Z7134,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5052 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1534,Z6025,Z1534,Z1534⟩,⟨Z2565,Z6798,Z2565,Z2565⟩,⟨Z3266,Z7257,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,Z7281,(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5095,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),Z6071,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2593,Z6844,Z2593,Z2593⟩⟩,⟨⟨Z181,Z3512,Z7523,Z181⟩,⟨Z1030,Z5340,Z1030,Z1030⟩,⟨(R Z1866 u108 108),Z6261,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2778 u38 38),Z6926,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z506,Z3718,Z7742,Z506⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5599,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2166 u108 108),Z6584,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z682 16),Z3887,(R (R Z7818 u44 44) u108 108),(R u16 Z682 16)⟩,⟨(R u21 Z1455 21),(R Z5857 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2433 u103 103),Z6726,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3186,Z7158,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R (R Z7346 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z908,Z5131,Z908,Z908⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨Z2642,(R (R Z6865 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3570,(R (R Z7546 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6366,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2827,Z6958,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z550 91),Z3763,Z7758,(R u91 Z550 91)⟩,⟨Z1347,(R (R Z5713 u36 36) u120 120),Z1347,Z1347⟩,⟨(R u37 Z2278 37),Z6620,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7052,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,Z4920,Z7834,Z716⟩,⟨Z1502,Z5955,Z1502,Z1502⟩,⟨(R (R Z2483 u80 80) u108 108),Z6746,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3208,Z7180,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z87,Z3378,Z7368,Z87⟩,⟨(R u27 Z941 27),Z5159,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z6155,Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z6884,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3616,(R (R Z7690 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u88 Z1136 88),Z5457,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6505 u44 44) u108 108),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2867,Z6999,Z2867,Z2867⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3817,(R (R Z7776 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1378 91),(R Z5768 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R (R Z6646 u44 44) u108 108),Z2341,Z2341⟩,⟨(R Z3076 u44 44),Z7094,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z742,(R Z4987 u120 120),Z742,Z742⟩,⟨Z1518,Z6005,Z1518,Z1518⟩,⟨Z2551,Z6769,Z2551,Z2551⟩,⟨Z3247,(R (R Z7241 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,Z7385,(R u65 Z129 65)⟩,⟨Z1003,(R Z5189 u120 120),Z1003,Z1003⟩,⟨Z1791,Z6209,Z1791,Z1791⟩,⟨(R u37 Z2708 37),Z6906,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z478,Z3665,(R (R Z7717 u44 44) u108 108),Z478⟩,⟨(R u88 Z1183 88),(R Z5499 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2117,Z6550,Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7015,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z3861,Z7795,Z656⟩,⟨(R u27 Z1399 27),Z5796,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z6681,Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7139,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z781 16),Z5075,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,Z6035,Z1538,Z1538⟩,⟨Z2574,Z6803,Z2574,Z2574⟩,⟨Z3271,Z7262,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3297,Z7287,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z878 u85 85),(R Z5105 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),(R (R Z6075 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R (R Z6849 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨Z191,Z3521,Z7528,Z191⟩,⟨(R u88 Z1034 88),(R Z5375 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1879 37),(R (R Z6267 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z6930,Z2806,Z2806⟩⟩,⟨⟨Z510,Z3724,Z7746,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5616 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,(R (R Z6602 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u57 Z2952 57),Z7035,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4163,(R (R Z7822 u44 44) u108 108),(R u16 Z686 16)⟩,⟨Z1470,(R Z5871 u120 120),Z1470,Z1470⟩,⟨Z2438,Z6730,Z2438,Z2438⟩,⟨Z3194,Z7162,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7351,(R u1 Z43 1)⟩,⟨Z920,(R Z5138 u36 36),Z920,Z920⟩,⟨(R Z1628 u24 24),Z6105,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6869,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z334 72),Z3577,(R (R Z7550 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R u21 Z1103 21),(R Z5421 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u102 Z1957 102),(R (R Z6374 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2832,Z6986,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z558 91),Z3780,Z7763,(R u91 Z558 91)⟩,⟨Z1352,Z5735,Z1352,Z1352⟩,⟨(R u37 Z2287 37),(R (R Z6629 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7061 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z722,Z4945,Z7838,Z722⟩,⟨Z1506,Z5966,Z1506,Z1506⟩,⟨(R u57 Z2490 57),Z6754,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,Z7185,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,Z7372,(R u1 Z91 1)⟩,⟨(R u91 Z964 91),Z5172,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z6163,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2681,Z6891,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7695,(R u65 Z434 65)⟩,⟨(R Z1146 u85 85),(R Z5468 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6520,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2876,Z7003,Z2876,Z2876⟩⟩,⟨⟨Z621,Z3827,(R (R Z7781 u44 44) u108 108),Z621⟩,⟨(R u91 Z1383 91),(R Z5772 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),Z6659,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3099 u108 108),Z7122,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z764,Z5010,Z764,Z764⟩,⟨Z1525,Z6009,Z1525,Z1525⟩,⟨Z2555,Z6773,Z2555,Z2555⟩,⟨Z3257,Z7249,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3447,Z7389,(R Z162 u8 8)⟩,⟨(R Z1011 u24 24),(R Z5212 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6220,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6911,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z484,Z3689,Z7721,Z484⟩,⟨(R Z1200 u85 85),(R Z5532 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,Z6569,Z2134,Z2134⟩,⟨(R u121 Z2934 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3868,(R (R Z7800 u44 44) u108 108),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z5805,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2403,Z6693,Z2403,Z2403⟩,⟨Z3167,(R (R Z7145 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨(R u16 Z789 16),Z5081,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1544,Z6047,Z1544,Z1544⟩,⟨Z2580,Z6830,Z2580,Z2580⟩,⟨Z3275,Z7267,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3309,Z7310,(R u65 Z25 65)⟩,⟨Z890,Z5116,Z890,Z890⟩,⟨(R u91 Z1586 91),Z6079,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R (R Z6856 u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3536,(R (R Z7532 u44 44) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1046 21),(R Z5379 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1885 37),Z6277,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2813,Z6950,Z2813,Z2813⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R (R Z7750 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1324,(R Z5665 u36 36),Z1324,Z1324⟩,⟨Z2196,Z6606,Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z7044,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z691,Z4906,(R (R Z7826 u44 44) u108 108),Z691⟩,⟨Z1489,Z5919,Z1489,Z1489⟩,⟨(R u16 Z2445 16),Z6737,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3199,Z7167,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7356,(R u65 Z64 65)⟩,⟨Z927,(R Z5150 u36 36),Z927,Z927⟩,⟨(R u88 Z1643 88),Z6135,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2652,Z6873,Z2652,Z2652⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3591,Z7555,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1113,Z5436,Z1113,Z1113⟩,⟨(R u37 Z1962 37),Z6382,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z6990,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3789,Z7767,(R u16 Z576 16)⟩,⟨Z1356,(R Z5748 u120 120),Z1356,Z1356⟩,⟨(R u37 Z2296 37),(R (R Z6638 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7085,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4956 u36 36),Z7843,(R u16 Z726 16)⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨(R u121 Z2523 121),Z6758,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z7207,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3403,(R (R Z7377 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z5177,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1754,Z6196,Z1754,Z1754⟩,⟨(R Z2694 u120 120),Z6895,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z7701,(R u65 Z447 65)⟩,⟨(R u21 Z1162 21),(R Z5472 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2070 57),Z6536,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2884 u24 24),Z7007,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z637,Z3835,Z7786,Z637⟩,⟨(R u91 Z1388 91),(R Z5776 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),Z6667,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3103 u108 108),(R (R Z7130 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z770,(R Z5019 u36 36),Z770,Z770⟩,⟨Z1530,Z6021,Z1530,Z1530⟩,⟨Z2559,Z6777,Z2559,Z2559⟩,⟨Z3262,Z7253,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3472,Z7396,(R (R Z166 u8 8) u36 36)⟩,⟨Z1018,Z5293,Z1018,Z1018⟩,⟨Z1847,Z6224,Z1847,Z1847⟩,⟨Z2755,Z6915,Z2755,Z2755⟩⟩,⟨⟨Z491,Z3694,(R (R Z7734 u44 44) u108 108),Z491⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5568 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2140 u44 44),(R (R Z6573 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2939 121),Z7023,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z673 16),Z3876,Z7804,(R u16 Z673 16)⟩,⟨(R u91 Z1426 91),(R Z5843 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,Z6715,Z2407,Z2407⟩,⟨Z3174,Z7149,Z3174,Z3174⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5085,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1548,Z6062,Z1548,Z1548⟩,⟨Z2585,Z6835,Z2585,Z2585⟩,⟨Z3279,Z7271,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3285,Z7278,(R u1 Z7 1)⟩,⟨Z830,Z5091,Z830,Z830⟩,⟨(R u27 Z1554 27),Z6068,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2590,(R (R Z6841 u44 44) u108 108),Z2590,Z2590⟩⟩,⟨⟨Z176,Z3508,Z7519,Z176⟩,⟨(R u88 Z1027 88),(R Z5323 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1860,Z6254,Z1860,Z1860⟩,⟨(R Z2774 u38 38),Z6923,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z500,Z3713,Z7739,Z500⟩,⟨Z1254,(R Z5594 u120 120),Z1254,Z1254⟩,⟨Z2163,Z6580,Z2163,Z2163⟩,⟨(R u121 Z2944 121),Z7028,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z3883,Z7810,Z679⟩,⟨Z1446,Z5851,Z1446,Z1446⟩,⟨(R (R Z2429 u103 103) u109 109),Z6723,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3181,(R (R Z7155 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3315 u120 120),Z7318,(R u1 Z36 1)⟩,⟨Z904,Z5124,Z904,Z904⟩,⟨(R u91 Z1597 91),Z6090,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z6861,Z2632,Z2632⟩⟩,⟨⟨Z300,Z3564,Z7541,Z300⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5401,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6357,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2819,Z6955,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z544 91),Z3754,Z7755,(R u91 Z544 91)⟩,⟨Z1331,Z5691,Z1331,Z1331⟩,⟨(R Z2220 u108 108),Z6617,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z7049,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z4912,(R (R Z7831 u44 44) u108 108),Z706⟩,⟨(R Z1499 u85 85),Z5950,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2464,Z6742,Z2464,Z2464⟩,⟨Z3205,Z7177,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z7362,(R u65 Z69 65)⟩,⟨Z933,(R Z5155 u36 36),Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6146,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2662,Z6878,Z2662,Z2662⟩⟩,⟨⟨Z406,Z3603,Z7564,Z406⟩,⟨(R u88 Z1133 88),(R Z5444 u36 36),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1973 37),Z6494,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,Z6996,Z2862,Z2862⟩⟩,⟨⟨Z605,Z3811,Z7772,Z605⟩,⟨(R u27 Z1368 27),(R Z5754 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2335,(R (R Z6643 u44 44) u108 108),Z2335,Z2335⟩,⟨Z3070,Z7091,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z733 16),(R Z4969 u36 36),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1515,Z6000,Z1515,Z1515⟩,⟨Z2545,Z6763,Z2545,Z2545⟩,⟨Z3241,Z7213,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R (R Z7382 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z989,Z5184,Z989,Z989⟩,⟨(R Z1787 u36 36),(R (R Z6205 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u120 120),Z6900,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z471,Z3651,(R (R Z7714 u44 44) u108 108),Z471⟩,⟨(R u88 Z1180 88),Z5491,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2100 121),(R (R Z6544 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2926 57),Z7012,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z3854,Z7791,Z645⟩,⟨(R u27 Z1396 27),(R (R Z5785 u36 36) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2386,Z6678,Z2386,Z2386⟩,⟨(R u57 Z3124 57),Z7135,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z775 u80 80),Z5065,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1535,Z6030,Z1535,Z1535⟩,⟨Z2568,(R (R Z6799 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3268,(R (R Z7258 u44 44) u108 108),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,Z7282,(R u1 Z15 1)⟩,⟨(R u65 Z859 65),(R Z5098 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z6072,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6845,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z184 72),Z3515,(R (R Z7524 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z1031,(R Z5342 u36 36),Z1031,Z1031⟩,⟨Z1867,Z6263,Z1867,Z1867⟩,⟨(R u102 Z2796 102),Z6927,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z507,Z3719,Z7743,Z507⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5606,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z6588,Z2168,Z2168⟩,⟨(R u57 Z2949 57),Z7032,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z683 16),Z3891,(R (R Z7819 u44 44) u108 108),(R u16 Z683 16)⟩,⟨(R u21 Z1456 21),(R Z5863 u120 120),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z2434 u103 103) u109 109),Z6727,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3187,Z7159,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,Z7347,(R u1 Z40 1)⟩,⟨Z911,(R Z5134 u120 120),Z911,Z911⟩,⟨(R u16 Z1618 16),Z6095,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2644,(R (R Z6866 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3572,(R (R Z7547 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1100 21),(R Z5408 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6369,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2829,Z6982,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z554 91),Z3775,Z7759,(R u91 Z554 91)⟩,⟨Z1348,(R Z5716 u36 36),Z1348,Z1348⟩,⟨(R u37 Z2281 37),Z6621,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),Z7054,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4933 u120 120),Z7835,(R Z718 u80 80)⟩,⟨Z1503,Z5958,Z1503,Z1503⟩,⟨(R Z2485 u80 80),Z6748,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3209,(R (R Z7181 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z7369,Z88⟩,⟨(R u27 Z945 27),Z5163,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6156,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2675,Z6885,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z417 1),Z3619,Z7691,(R u1 Z417 1)⟩,⟨(R u88 Z1137 88),Z5462,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6506 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2870,Z7000,Z2870,Z2870⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3823,(R (R Z7777 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1379 91),(R Z5769 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R (R Z6647 u44 44) u108 108),Z2342,Z2342⟩,⟨(R Z3077 u44 44),Z7118,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z744,Z5003,Z744,Z744⟩,⟨Z1520,Z6006,Z1520,Z1520⟩,⟨Z2552,Z6770,Z2552,Z2552⟩,⟨Z3251,Z7242,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3441,Z7386,(R u65 Z130 65)⟩,⟨Z1005,Z5190,Z1005,Z1005⟩,⟨Z1799,Z6210,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6907,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z480,Z3666,Z7718,Z480⟩,⟨(R u88 Z1184 88),(R Z5503 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2122,Z6554,Z2122,Z2122⟩,⟨(R u121 Z2931 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u69 69),Z3862,(R (R Z7797 u44 44) u108 108),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5798 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2394,Z6683,Z2394,Z2394⟩,⟨(R (R Z3155 u109 109) u117 117),Z7140,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u16 Z783 16),Z5076,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1539,Z6037,Z1539,Z1539⟩,⟨Z2577,Z6804,Z2577,Z2577⟩,⟨Z3272,Z7264,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,Z7288,(R u65 Z19 65)⟩,⟨Z883,Z5108,Z883,Z883⟩,⟨(R u91 Z1580 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6850,Z2606,Z2606⟩⟩,⟨⟨Z247,Z3524,Z7529,Z247⟩,⟨Z1035,(R Z5376 u36 36),Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z6269,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2807,Z6931,Z2807,Z2807⟩⟩,⟨⟨Z511,Z3733,Z7747,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5634 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z6603 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),Z7037,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4527,(R (R Z7823 u44 44) u108 108),(R u16 Z687 16)⟩,⟨Z1476,Z5872,Z1476,Z1476⟩,⟨(R u16 Z2439 16),Z6731,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3195,Z7163,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z7353,(R u1 Z44 1)⟩,⟨Z923,Z5139,Z923,Z923⟩,⟨(R u88 Z1634 88),Z6106,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2648,Z6870,Z2648,Z2648⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3578,(R (R Z7551 u44 44) u108 108),(R (R Z352 u69 69) u103 103)⟩,⟨(R u21 Z1104 21),Z5431,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1959 37),(R (R Z6375 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,Z6987,Z2850,Z2850⟩⟩,⟨⟨Z560,Z3784,Z7764,Z560⟩,⟨Z1353,Z5736,Z1353,Z1353⟩,⟨(R u37 Z2290 37),(R (R Z6630 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7063,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4946,Z7839,(R Z723 u80 80)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨(R u57 Z2493 57),Z6755,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3220,Z7187,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3386,Z7373,(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R Z5174 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u102 Z1749 102),Z6170,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2682,Z6892,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z437 65),Z3635,Z7696,(R u65 Z437 65)⟩,⟨Z1148,(R (R Z5469 u36 36) u120 120),Z1148,Z1148⟩,⟨(R u102 Z2048 102),Z6522,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨(R Z2881 u24 24),Z7004,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z622,Z3828,Z7782,Z622⟩,⟨(R u91 Z1384 91),(R Z5773 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),Z6660,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3100,Z7124,Z3100,Z3100⟩⟩,⟨⟨Z765,(R Z5014 u36 36),Z765,Z765⟩,⟨Z1526,Z6010,Z1526,Z1526⟩,⟨Z2556,Z6774,Z2556,Z2556⟩,⟨Z3258,(R (R Z7250 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3449,Z7392,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1014 u24 24),(R Z5264 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6221,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6912,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z485,Z3690,Z7723,Z485⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5544 u36 36),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2135,Z6570,Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3873,(R (R Z7801 u44 44) u108 108),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),(R Z5819 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,Z6697,Z2404,Z2404⟩,⟨Z3168,Z7146,Z3168,Z3168⟩⟩,⟨⟨(R u16 Z790 16),Z5082,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1545,Z6057,Z1545,Z1545⟩,⟨Z2581,(R (R Z6832 u44 44) u108 108),Z2581,Z2581⟩,⟨Z3276,Z7268,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3311 u120 120),Z7312,(R u65 Z26 65)⟩,⟨Z892,(R Z5117 u36 36),Z892,Z892⟩,⟨(R u91 Z1590 91),Z6081,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,Z6857,Z2623,Z2623⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3538,Z7536,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1051 21),(R Z5381 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6280,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2814,Z6951,Z2814,Z2814⟩⟩,⟨⟨(R u27 Z522 27),Z3746,(R (R Z7751 u44 44) u108 108),(R u27 Z522 27)⟩,⟨Z1326,(R Z5667 u36 36),Z1326,Z1326⟩,⟨Z2207,Z6607,Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z7045,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z702,Z4908,(R (R Z7827 u44 44) u108 108),Z702⟩,⟨(R Z1494 u85 85),Z5922,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,Z6738,Z2449,Z2449⟩,⟨Z3200,Z7168,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7357,(R u65 Z65 65)⟩,⟨Z929,(R Z5151 u36 36),Z929,Z929⟩,⟨Z1645,Z6136,Z1645,Z1645⟩,⟨Z2654,Z6874,Z2654,Z2654⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3596,Z7556,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1114,Z5437,Z1114,Z1114⟩,⟨(R u37 Z1969 37),Z6385,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6992,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3791,Z7768,(R u16 Z577 16)⟩,⟨Z1357,(R Z5749 u120 120),Z1357,Z1357⟩,⟨Z2299,(R (R Z6639 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7087,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4957,Z7844,(R u16 Z728 16)⟩,⟨Z1511,Z5990,Z1511,Z1511⟩,⟨(R u121 Z2529 121),Z6759,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3234,(R (R Z7208 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3407,(R (R Z7378 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u91 Z979 91),(R Z5179 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u102 Z1755 102),Z6198,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2695 u120 120),Z6896,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3642,Z7703,(R u65 Z450 65)⟩,⟨(R u21 Z1163 21),Z5474,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u57 Z2074 57),Z6539,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2915 57),Z7008,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3837,Z7787,(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5778 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u102 Z2370 102),Z6669,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨(R u57 Z3106 57),Z7131,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5020 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,Z6022,Z1531,Z1531⟩,⟨Z2560,Z6778,Z2560,Z2560⟩,⟨Z3263,Z7254,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3475,Z7512,(R (R Z167 u8 8) u36 36)⟩,⟨Z1019,(R Z5294 u120 120),Z1019,Z1019⟩,⟨Z1848,Z6237,Z1848,Z1848⟩,⟨Z2757,Z6916,Z2757,Z2757⟩⟩,⟨⟨Z492,Z3696,Z7735,Z492⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5587,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2150,(R (R Z6574 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2940 121),Z7024,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z674 16),Z3879,Z7805,(R u16 Z674 16)⟩,⟨(R u91 Z1427 91),(R Z5847 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z6717,Z2414,Z2414⟩,⟨Z3175,Z7150,Z3175,Z3175⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5086,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1550,Z6064,Z1550,Z1550⟩,⟨Z2586,Z6836,Z2586,Z2586⟩,⟨Z3281,(R (R Z7272 u44 44) u108 108),Z3281,Z3281⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41756 ok41756)
