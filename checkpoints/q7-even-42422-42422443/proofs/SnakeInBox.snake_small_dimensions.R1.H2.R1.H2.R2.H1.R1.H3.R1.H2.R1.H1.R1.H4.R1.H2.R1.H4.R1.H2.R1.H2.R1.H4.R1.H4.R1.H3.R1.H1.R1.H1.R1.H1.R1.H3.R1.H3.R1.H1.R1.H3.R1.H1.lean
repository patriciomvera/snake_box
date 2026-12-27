import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841401) (lf 7231970441589584003104) (lf 57349)) (node (lf 88255274414894044227608610) (lf 1008913531800387648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 12013633616) (lf 12819325103) (lf 12819325103)) (node (lf 106993846205060452603936802) (lf 1071941383105658906) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 900812293645844612) (lf 3457321) (lf 1062939679261327396) (lf 900812293645844612)) (node (lf 8560118009301034123428) (lf 123156980039726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876623) (lf 1062947929356861476) (lf 876623) (lf 876623)) (node (lf 1621361843598295080) (lf 127552744915024) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 8191201142220318539824) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 8486258964412544385052) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 135805524607056) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248936113) (lf 7231970431693979353102) (lf 17248936113) (lf 17248936113))) (node (node (lf 34636831121423) (lf 13087506460) (lf 122052099571782) (lf 34636831121423)) (node (lf 138001394393243) (lf 1008916280579457088) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 122054918258696) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284712) (lf 8707655920994969059354) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1138823) (lf 17249067233) (lf 999887084515360800) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1008923970718318603) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 130851279921262) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930162274341) (lf 882795696313892900) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9961593097067773902854) (lf 3408183) (lf 122057602613296) (lf 9961593097067773902854)) (node (lf 130304812884133) (lf 138551351017536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 14764703795) (lf 1794187) (lf 1794187)) (node (lf 7315742819) (lf 1153051256375214188) (lf 7315742819) (lf 7315742819))) (node (node (lf 32437673631771) (lf 3424615) (lf 1044931877553176624) (lf 32437673631771)) (node (lf 12685058213) (lf 1008916278163537948) (lf 12685058213) (lf 12685058213)) (node (lf 5839167513) (lf 882782501905924104) (lf 5839167513) (lf 5839167513)) (node (lf 2007251) (lf 1152999578522927118) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076311) (lf 14228676692) (lf 1071986461069115462) (lf 122606218076311)) (node (lf 68723570860061) (lf 8265105231896812109908) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 8560172030501967134728) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 1062934181703106586) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122437) (lf 3318163) (lf 107763145932836) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1144050654123114616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 1112518859862933518) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134706081079461) (lf 15570403432) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161207443) (lf 3178821) (lf 120959433146436) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 139653010145376) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5302181903) (lf 990890336124108848) (lf 5302181903) (lf 5302181903)) (node (lf 1639370194860933164) (lf 7231844330904412749838) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 51129505521691) (lf 3309935) (lf 8781532987974186729532) (lf 51129505521691)) (node (lf 1368215) (lf 7896161319033439420456) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 6051225685288554807304) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 7231844337501482516506) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793625) (lf 1135014318682636312) (lf 8560289170271767347292) (lf 53328528793625)) (node (lf 103916399665309) (lf 16577003528) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338141) (lf 8560289124092278980616) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 8781695098869074690074) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4765048839) (lf 3195163) (lf 846766894597242916) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 138549069316126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7822338331541218279556) (lf 135800424103968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118569510) (lf 107761535336516) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 954862087250788484) (lf 3293515) (lf 15838576720) (lf 954862087250788484)) (node (lf 11215908654132681343016) (lf 963880281621315608) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 1112516664463523908) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182222) (lf 96766553096206) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12684894365) (lf 3391869) (lf 999906875724660804) (lf 12684894365)) (node (lf 12416622761) (lf 1008916279237279788) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 90169080578056) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 103364428267546) (lf 16443416757) (lf 16443416757))) (node (node (lf 864779649745649816) (lf 1035935128222482476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298010295745849426076) (lf 135800424595488) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838161) (lf 1044913188271620110) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726687) (lf 103364830920736) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 90119) (lf 70927023808577) (lf 882793493264105504) (lf 90119)) (node (lf 99517145063587) (lf 1135014321366990912) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 135804451127388) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 882793497290637344) (lf 15504007331) (lf 15504007331))) (node (node (lf 122891) (lf 3522863) (lf 8560280132286187012132) (lf 122891)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 1112519960850972708) (lf 1695949) (lf 1695949)) (node (lf 16712016101) (lf 999920072951316572) (lf 16712016101) (lf 16712016101))) (node (node (lf 31338296188937) (lf 3162463) (lf 8191237171017337569328) (lf 31338296188937)) (node (lf 417811) (lf 7895981168451274506268) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 1071977669606621276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886961) (lf 8781496933888400261134) (lf 17248886961) (lf 17248886961))) (node (node (lf 52228882915343) (lf 13087637548) (lf 140746078945350) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 9150593972437638709312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 140746616209416) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315186360) (lf 8560136011600552755226) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1204363) (lf 141304224751841) (lf 1153009474127659040) (lf 1204363)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 738668407637180430) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076771388835266596) (lf 999889286625738788) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 783713206178758790) (lf 3391803) (lf 140749300564016) (lf 783713206178758790)) (node (lf 1062952877965025444) (lf 15034024032) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758931085) (lf 16577708126) (lf 13758931085) (lf 13758931085)) (node (lf 13355992209000642732130) (lf 6493947546356924235790) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 85232590957989897477251082) (lf 3228009) (lf 8560280138883256778800) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 9371954881531346681884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 1044912088491556872) (lf 8120967253) (lf 8120967253)) (node (lf 2023635) (lf 8191345238716696985614) (lf 2023635) (lf 2023635))) (node (node (lf 122606218043535) (lf 15033524320) (lf 1044956066809086032) (lf 122606218043535)) (node (lf 35738221912093) (lf 8412724221582542372950) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862863) (lf 990866690986786824) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 999883785980477466) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 122056797306916) (lf 11074117765)) (node (lf 31339370061861) (lf 102264782405656) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 16577151002) (lf 680003) (lf 680003)) (node (lf 9003074085041039229092) (lf 882802293383659568) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14295474323) (lf 3293509) (lf 130855037943876) (lf 14295474323)) (node (lf 131403519221903) (lf 138553901154406) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845519) (lf 1044933531652653104) (lf 16040845519) (lf 16040845519)) (node (lf 16980484331) (lf 8781370833098833657870) (lf 16980484331) (lf 16980484331))) (node (node (lf 1279072875734867994) (lf 3424627) (lf 1044938474622861372) (lf 1279072875734867994)) (node (lf 4362543157) (lf 9150548923247225389096) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 7231817306008113594376) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 90170288537626) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293657) (lf 1144001176099864606) (lf 8707908158857985982556) (lf 53330676293657)) (node (lf 139100906021021) (lf 74772159815688) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338129) (lf 8781713103371979554824) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653501) (lf 6493992592248802672672) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 8191237164420267802660) (lf 10134610055)) (node (lf 97318121824393) (lf 13423149096) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504854511682) (lf 12013830180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266394278) (lf 1044942875085570116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2080579607) (lf 3244369) (lf 127558113624156) (lf 2080579607)) (node (lf 1369129474381430824) (lf 7896161310237346398232) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569875) (lf 120958292295750) (lf 14698569875) (lf 14698569875)) (node (lf 16040943791) (lf 9530114062) (lf 16040943791) (lf 16040943791))) (node (node (lf 121508719763613) (lf 3383707) (lf 8191345268403510935620) (lf 121508719763613)) (node (lf 12953526425) (lf 9150539918246993887276) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 738665110377365512) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974951) (lf 120956614574106) (lf 974951) (lf 974951))) (node (node (lf 1008911880453079192) (lf 109964250431534) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 135800693030948) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 720660612170121242) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711701987074490430) (lf 120957017227296) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 286739) (lf 70926889394241) (lf 8707745996286051516448) (lf 286739)) (node (lf 99517413531813) (lf 123158724870155) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356260897) (lf 127555362455656) (lf 35738356260897) (lf 35738356260897)) (node (lf 59930430972003) (lf 999887087602483232) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1269899) (lf 3309873) (lf 8707863092075386617892) (lf 1269899)) (node (lf 59927477723173) (lf 126456320278586) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679499) (lf 12617932860) (lf 1679499) (lf 1679499)) (node (lf 136904835899561) (lf 1044957168736731230) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893321) (lf 3318163) (lf 96762392526896) (lf 10268893321)) (node (lf 1466515) (lf 8264925057125391384604) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 1112519965414375528) (lf 5839052823) (lf 5839052823)) (node (lf 140753462165680) (lf 8560172033800502018062) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 105014166282395) (lf 12483387450) (lf 1071977664975962182) (lf 105014166282395)) (node (lf 35738222026797) (lf 1008922878186094676) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 8560081958509419560968) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615707) (lf 8117450182627737239578) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 8781641058972081029152) (lf 1597587)) (node (lf 11342766243) (lf 1144037459983581280) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 846754803257671694) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307497681093) (lf 1153011673956614180) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7600842271574514024582) (lf 3195197) (lf 120958896275516) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 15838666860) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943843) (lf 8117261024846317568014) (lf 16040943843) (lf 16040943843))) (node (node (lf 120407194837147) (lf 3178861) (lf 8707863098672456384560) (lf 120407194837147)) (node (lf 1515671) (lf 7822284270745919422504) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272724) (lf 5682236760618164142088) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1859795) (lf 8560289127390813863950) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104918) (lf 16644137080) (lf 1044957166320730192) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 9372063005305799114848) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 1152996279988043784) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 8191345245313766752282) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 57728185999397) (lf 138548666662936) (lf 57728185999397) (lf 57728185999397)) (node (lf 1859779) (lf 882803943590625306) (lf 1859779) (lf 1859779)) (node (lf 9003074085041038983332) (lf 1044931879969292336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14295474329) (lf 3227975) (lf 14898937926) (lf 14295474329)) (node (lf 1071961176731410598) (lf 6346382606463792283672) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 107764152582212) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906676909) (lf 7231862345302922264590) (lf 15906676909) (lf 15906676909))) (node (node (lf 121506840682651) (lf 3252619) (lf 8560280145480326545468) (lf 121506840682651)) (node (lf 4362543145) (lf 8264952087519248678956) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8559982879317617229832) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 738675005982015514) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225560) (lf 1008913530189774888) (lf 8707908159957497610334) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 78074721230862) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 9530605582) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104127525053) (lf 738678305187987488) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188963496369373188) (lf 3244321) (lf 990882084149575716) (lf 1188963496369373188)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (node (lf 15570903236) (lf 1112492473059868708) (lf 15570903236) (lf 15570903236)) (node (lf 1908841) (lf 120955675050054) (lf 1908841) (lf 1908841))) (node (node (lf 10671562903) (lf 3195219) (lf 127558247841886) (lf 10671562903)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 11879702701) (lf 11879702701)) (node (lf 5704933445) (lf 129754385449030) (lf 5704933445) (lf 5704933445)) (node (lf 17114718383) (lf 129751902421006) (lf 17114718383) (lf 17114718383))) (node (node (lf 121508719730829) (lf 3506559) (lf 9445723865418042146884) (lf 121508719730829)) (node (lf 16711622809) (lf 8486511174787770613804) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928845) (lf 8707601867903835865096) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023655) (lf 130852219371546) (lf 2023655) (lf 2023655))) (node (node (lf 1017911383462019235) (lf 1008913530995081268) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 96766418903088) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 846761401736724506) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887647) (lf 130852622024736) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138821) (lf 14167680482238152835136) (lf 1062937480237989920) (lf 1138821)) (node (lf 125906229502117) (lf 136352865214584) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 129751768293484) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971973) (lf 1153009474933358624) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 918828892453707914) (lf 3424565) (lf 107763951239216) (lf 918828892453707914)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695883) (lf 1466438) (lf 1695883) (lf 1695883)) (node (lf 136904835670185) (lf 1062977064804384872) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12416393353) (lf 3391845) (lf 1062946276331012144) (lf 12416393353)) (node (lf 11363716799950966136882) (lf 7084387479601361141788) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135254360342678) (lf 693631317556019208) (lf 135254360342678) (lf 135254360342678)) (node (lf 111830139851395718072385586) (lf 999877188910628878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282383) (lf 1638411) (lf 1071978764487606342) (lf 105014166282383)) (node (lf 33539064504349) (lf 1035953272043389028) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 8781496930589865377800) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 8781532969282489057306) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 8707908125872637149216) (lf 2483101701)) (node (lf 11745419427) (lf 1135032463510175844) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 1112510063769780238) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307766132901) (lf 1146950) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1237139) (lf 3408193) (lf 130854501072956) (lf 1237139)) (node (lf 61026184060943) (lf 125359358771296) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 16577839214) (lf 7449747535) (lf 7449747535)) (node (lf 68726792478821) (lf 6051252710184853962766) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8043618171440365453450) (lf 3309933) (lf 8781713125362212110384) (lf 8043618171440365453450)) (node (lf 1466519) (lf 963880282695057448) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 6936615357632695353352) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 8781713106670514438158) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 17046790270) (lf 1062977062656868432) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 806222407751811080) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 1071931485487497224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 8560289133987883630618) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1543626759) (lf 3260687) (lf 8191147092427720228900) (lf 1543626759)) (node (lf 57727649128457) (lf 98966650126366) (lf 57727649128457) (lf 57727649128457)) (node (lf 1459221259480481796) (lf 1112479278651703328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273252903) (lf 103363488825404) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14295670941) (lf 3162443) (lf 17180917830) (lf 14295670941)) (node (lf 26941189365801) (lf 7895981166252251250712) (lf 26941189365801) (lf 26941189365801)) (node (lf 22549364817) (lf 990899676335603763) (lf 22549364817) (lf 22549364817)) (node (lf 69826438324327) (lf 8191093037137563779086) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 103914386186381) (lf 3539321) (lf 107757508804676) (lf 103914386186381)) (node (lf 8120639529) (lf 7896071249239915102252) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 6936696422425988169736) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 8707601877799440515098) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454623) (lf 878300894926897196) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 84671790997530) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321697) (lf 78074721386510) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513899808129212) (lf 8707601881097975398432) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1188972293469052932) (lf 3195173) (lf 1153011673150832676) (lf 1188972293469052932)) (node (lf 101716705222793) (lf 105564659515436) (lf 101716705222793) (lf 101716705222793)) (node (lf 15570903176) (lf 135800692539428) (lf 15570903176) (lf 15570903176)) (node (lf 66527500738601) (lf 130851279847494) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429642899) (lf 3277145) (lf 130857453863016) (lf 14429642899)) (node (lf 106114751766697) (lf 8264852999531353325596) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327672045637) (lf 135805658841158) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248936173) (lf 8117360104038119899150) (lf 17248936173) (lf 17248936173))) (node (node (lf 18144022454287) (lf 117660831105035) (lf 9445732872617296904260) (lf 18144022454287)) (node (lf 11585104751533025091634) (lf 1026930678283665460) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 107761266884616) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131113) (lf 792718202181648410) (lf 8121131113) (lf 8121131113))) (node (node (lf 55528894275619) (lf 1135014320964337722) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575611) (lf 107764153155652) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 990876589812842522) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445881521099734106302) (lf 8117360113933724549152) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 90117) (lf 70927023841377) (lf 846764695573987360) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1035935129564659776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 9396215888) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 738678309214519328) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379454317793297612932) (lf 3522857) (lf 1071946878650286116) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 647179) (lf 1062939679999754276) (lf 647179) (lf 647179)) (node (lf 16712016103) (lf 129751768203344) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 3277149) (lf 882802288686039088) (lf 1253401)) (node (lf 434227) (lf 6641602571436743295004) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 999920075568562268) (lf 14832804037) (lf 14832804037)) (node (lf 17248919785) (lf 846754799969337358) (lf 17248919785) (lf 17248919785))) (node (node (lf 52229017165839) (lf 10604339230) (lf 127550328799302) (lf 52229017165839)) (node (lf 855787295844221082) (lf 1026930679088971840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 127552476479496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445854497302812360888) (lf 8781442897289941483546) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1204359) (lf 17249067201) (lf 1044923081460154400) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1135024766928781398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 135805659086958) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304280612) (lf 90169349292068) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593105863866925062) (lf 3424567) (lf 127555160834096) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478226382986) (lf 14765416540) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8255283307) (lf 1153052355886841966) (lf 8255283307) (lf 8255283307))) (node (node (lf 50029859659795) (lf 3457383) (lf 1062946276331094064) (lf 50029859659795)) (node (lf 16443154597) (lf 1026930676673052700) (lf 16443154597) (lf 16443154597)) (node (lf 8120967255) (lf 76974941405192) (lf 8120967255) (lf 8120967255)) (node (lf 2007219) (lf 999877188910710798) (lf 2007219) (lf 2007219))) (node (node (lf 105014032031887) (lf 14362435670) (lf 1153051255569743942) (lf 105014032031887)) (node (lf 35738221977645) (lf 9150548947436481200212) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025195679) (lf 8707745983091911983112) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 1071941381092065306) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 11006427172) (lf 11074084997)) (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 738675004706947098) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 15838838892) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10537345171) (lf 3195205) (lf 122058944790596) (lf 10537345171)) (node (lf 11142328850567594819598) (lf 126459138850916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449862223) (lf 1112510066051481648) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517228) (lf 720654010402734094) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 51131384569883) (lf 3482023) (lf 9445615774628938547260) (lf 51131384569883)) (node (lf 2023591) (lf 8265096200508301541416) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 84671522357256) (lf 6107586587) (lf 6107586587)) (node (lf 8389566565) (lf 720660608143589402) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293663) (lf 109964250300446) (lf 8707863122861712195676) (lf 53330676293663)) (node (lf 139100906021045) (lf 846751500763291656) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 8707863076682223829000) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 8781713113267584204826) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 8781496945983028166692) (lf 9597689991)) (node (lf 97318121824421) (lf 94569274638376) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 1112518861070893088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777123) (lf 107761535418436) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 954862087519223940) (lf 3342667) (lf 15972810832) (lf 954862087519223940)) (node (lf 11215908654132681343016) (lf 1008916277895102488) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 1062957276212330564) (lf 14698586323) (lf 14698586323)) (node (lf 13503516619794991923246) (lf 103363622961166) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14832378013) (lf 3416479) (lf 1044942872669454404) (lf 14832378013)) (node (lf 12416622745) (lf 1035937877001551916) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 6493992579054663139336) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298276040562678857908) (lf 107762474844186) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008894837821505688) (lf 1116999921515298860) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808193998979228) (lf 90169349136420) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510223393) (lf 1062927586781134862) (lf 6510223393) (lf 6510223393)) (node (lf 115457138711704186634747998) (lf 107762877497376) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155655) (lf 70927023611969) (lf 8117450185926272122912) (lf 155655)) (node (lf 99517413499043) (lf 1144019867797536832) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 122055186694195) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 87970326036512) (lf 15772442787) (lf 15772442787))) (node (node (lf 221195) (lf 3211569) (lf 8707854084876131860516) (lf 221195)) (node (lf 33538393350181) (lf 139650057355316) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679555) (lf 1153057305299779620) (lf 1679555) (lf 1679555)) (node (lf 15638241481) (lf 1044956069225103452) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214797321) (lf 3211615) (lf 8560172052492199690288) (lf 2214797321)) (node (lf 1482931) (lf 8264916049926136627228) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1112518865231642718) (lf 1761367) (lf 1761367)) (node (lf 140753462198504) (lf 882783596988366862) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86441664369572614550798358) (lf 13087653934) (lf 999920069864292422) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 8707709964190497603610) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 141304224751809) (lf 8191345248612301635616) (lf 1335435)) (node (lf 3154452519) (lf 1117015865977405536) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 738668412200583182) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304034852) (lf 1044925282899525668) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 927828394254614662) (lf 3440955) (lf 107764756545596) (lf 927828394254614662)) (node (lf 1062946280693858444) (lf 15302459492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906611405) (lf 15570722920) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 6936669404126758780942) (lf 16040960235) (lf 16040960235))) (node (node (lf 85232590957988797898440714) (lf 3309929) (lf 8707854091473201627184) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 8486529180390187106332) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 1062926487001071624) (lf 6510256153) (lf 6510256153)) (node (lf 2056419) (lf 8560280120191559106574) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592719) (lf 15033983072) (lf 1062970465587003472) (lf 122608365592719)) (node (lf 68723839311917) (lf 8486511197877514797142) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025097375) (lf 999873890375745544) (lf 123710025097375) (lf 123710025097375)) (node (lf 16846119099) (lf 1044919782925271066) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 127554355527716) (lf 13221601413)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 811075) (lf 792718200235491354) (lf 811075) (lf 811075)) (node (lf 8707908163813707907236) (lf 96766419058736) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14295670931) (lf 3342661) (lf 140750642741316) (lf 14295670931)) (node (lf 131403384938639) (lf 138555109113976) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 882808893070671932) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639781) (lf 90169483231246) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10805813403) (lf 3473779) (lf 1062952873400778812) (lf 10805813403)) (node (lf 3825639465) (lf 9150593959243499175976) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 693629114103578632) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 6493992588950267789338) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625612834976808796184) (lf 1144021518340046878) (lf 8781695135152958406748) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 74774777298952) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838175) (lf 693632417336082446) (lf 8657838175) (lf 8657838175)) (node (lf 141304224522429) (lf 6936714450018637217824) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 8707745998485074772004) (lf 11208351879)) (node (lf 128104447402121) (lf 123156577386536) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664488512300269574) (lf 16577232932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108013067185963174) (lf 1062957273595084868) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5838675991) (lf 3260753) (lf 129757136912476) (lf 5838675991)) (node (lf 1369129474381414440) (lf 8265096191712208519192) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8043744303020015894674) (lf 135804450734150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 120955809267726) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684861581) (lf 3408255) (lf 8560280149878373056580) (lf 12684861581)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 738665111048454152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974935) (lf 122056126218266) (lf 974935) (lf 974935))) (node (node (lf 1008911880453062808) (lf 1116999921649516590) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523358271) (lf 1146931) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 738675010679635994) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457101795695841518534718) (lf 122056528871456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 70926620958785) (lf 87966299504672) (lf 548883)) (node (lf 95119098552453) (lf 123158725681248) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222010417) (lf 135805256433768) (lf 35738222010417) (lf 35738222010417)) (node (lf 59930162520101) (lf 1044923083876270112) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 774704907278172292) (lf 3326257) (lf 8781650068370359042084) (lf 774704907278172292)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 16577429564) (lf 1695939) (lf 1695939)) (node (lf 16712016073) (lf 1062971567246245982) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520954929289) (lf 3514795) (lf 990888681219342384) (lf 88520954929289)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1071986465699643500) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753327947952) (lf 8707745986390446866446) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 122606352326811) (lf 13087752250) (lf 1153042459476590662) (lf 122606352326811)) (node (lf 35738222026781) (lf 1008923977697722454) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451415) (lf 8781442887394336833544) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615675) (lf 8191237158922709663770) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597603) (lf 17249018081) (lf 9445723845626832846880) (lf 1597603)) (node (lf 11745435815) (lf 1144037463741677664) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 1112492471583473678) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 11812306992) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1204243) (lf 3277117) (lf 122058407919676) (lf 1204243)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 16577822828) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 8559982882616152113166) (lf 16846282987) (lf 16846282987))) (node (node (lf 6862900449933387776138) (lf 3195245) (lf 8781650074967428808752) (lf 6862900449933387776138)) (node (lf 2023609) (lf 7896071247040891846696) (lf 2023609) (lf 2023609)) (node (lf 1549291054145634328) (lf 6051171642093026263048) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1859763) (lf 8707863079980758712334) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104910) (lf 16644595832) (lf 1062971565098647632) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 9372081019704308629600) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 990866690986868744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 8560280126788628873242) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1105927) (lf 3162383) (lf 792723699068698660) (lf 1105927)) (node (lf 57727112224777) (lf 105563585773596) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 990890334647713818) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1062946278478807088) (lf 1892455) (lf 1892455))) (node (node (lf 12147957893) (lf 3260743) (lf 15570108486) (lf 12147957893)) (node (lf 1071953480082833550) (lf 8264843990133075312664) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 22549241934) (lf 135802839941188) (lf 22549241934) (lf 22549241934)) (node (lf 139104127590573) (lf 738668408912248846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537361549) (lf 3408249) (lf 8707854098070271393852) (lf 10537361549)) (node (lf 4362543129) (lf 9297969755648862617644) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 8707556831907562078216) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 738675006653104154) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625756967207516209176) (lf 1116999921246863400) (lf 8781695136252470034526) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 98415821291534) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 792711609138413582) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513900345131228) (lf 8117306070738196004896) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188972292462395396) (lf 3277089) (lf 999889283538534436) (lf 1188972292462395396)) (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490487432) (lf 98417297113124) (lf 13490487432) (lf 13490487432)) (node (lf 66527500755045) (lf 122055186694214) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893319) (lf 3178841) (lf 129757271130206) (lf 10268893319)) (node (lf 106114751783081) (lf 9150593950447406153752) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 129750358917190) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773485231) (lf 130851414065166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8117414157133615939724) (lf 3539327) (lf 8560289157077627813956) (lf 8117414157133615939724)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8781388844198808289288) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 140747824168986) (lf 2023639) (lf 2023639))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 96766419460144) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095008) (lf 882790198755754010) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358756543) (lf 140748226822176) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1204357) (lf 14167680481138641207360) (lf 1071944679626948640) (lf 1204357)) (node (lf 125906229436549) (lf 138551888470140) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567457) (lf 135805524869228) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930430971941) (lf 11007000612) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7527046286980775231620) (lf 3473717) (lf 11811733552) (lf 7527046286980775231620)) (node (lf 130304812916909) (lf 117660629778496) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 2023494) (lf 1794243) (lf 1794243)) (node (lf 9150634525732254580904) (lf 1071984264059142248) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715631349897) (lf 3457381) (lf 1153018270220599344) (lf 101715631349897)) (node (lf 11363716797751741530148) (lf 8264979100320919928860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135254830145686) (lf 738667313829806088) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023669) (lf 1044913185855422478) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326799) (lf 1638539) (lf 1153043558988234822) (lf 122606352326799)) (node (lf 68723570860085) (lf 1117018065336205412) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 882780299124572168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833147) (lf 990876586591436826) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 9482770506747171569856) (lf 8781713116566119088160) (lf 4630585349)) (node (lf 15503515811) (lf 1117019164512288870) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 1112516660839645198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134705812644037) (lf 1146960) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1269907) (lf 3473729) (lf 140750105870396) (lf 1269907)) (node (lf 61026049777679) (lf 126458870415456) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465167) (lf 846775148047990832) (lf 5436465167) (lf 5436465167)) (node (lf 59930565189677) (lf 87970459942926) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 8043618172539877081226) (lf 3342701) (lf 882808885755805756) (lf 8043618172539877081226)) (node (lf 1564839) (lf 1026930677478359080) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 639585919246123016) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 6051252716781923729434) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749213) (lf 17047249022) (lf 1071986461069115472) (lf 35736342749213)) (node (lf 106115557187765) (lf 806229004821676040) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 8560280116893024223240) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68726792364093) (lf 8707863086577828479002) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 8707655926492527198244) (lf 2617368583)) (node (lf 57728185999369) (lf 102265185058846) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940565910645915652) (lf 10737836064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 1044938477039059004) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 810733705035399300) (lf 3195211) (lf 14764703824) (lf 810733705035399300)) (node (lf 35737416622125) (lf 9150359763266782461976) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 1112510067393658948) (lf 5839167571) (lf 5839167571)) (node (lf 61030076833839) (lf 8560027918612425900046) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 121506572230797) (lf 3187075) (lf 990899676335620164) (lf 121506572230797)) (node (lf 8120639513) (lf 9298023798844391161900) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 720650711867850760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8781388854094412939290) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677893785) (lf 878307491996762156) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 98416626597914) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 78074721468430) (lf 70925010313297) (lf 70925010313297)) (node (lf 9335178535360133824700) (lf 8781388857392947822624) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 990882084149657636) (lf 110512261243017)) (node (lf 128104984289417) (lf 13423181868) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839309448) (lf 990890335318802468) (lf 127556839309448) (lf 127556839309448)) (node (lf 1621361843598311524) (lf 140746884644934) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10671546503) (lf 3539291) (lf 140753058660456) (lf 10671546503)) (node (lf 11879686313) (lf 9371657643955939688476) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 140746079264838) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040960177) (lf 8191147080333092323342) (lf 16040960177) (lf 16040960177))) (node (node (lf 34636831121435) (lf 10201686040) (lf 8707908145663846449220) (lf 34636831121435)) (node (lf 94905178124558541550665754) (lf 8265105214304626065460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 9127378952) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034793) (lf 8117360110635189665818) (lf 8658034793) (lf 8658034793))) (node (node (lf 55528357437477) (lf 1144021520219095098) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 135802840514628) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 999883789067599898) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 8560136014899087638560) (lf 155653)) (node (lf 88255274414894044227608580) (lf 1116998270033264704) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 16577036368) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 10738565152) (lf 15772459235) (lf 15772459235))) (node (node (lf 900812294652502150) (lf 3440943) (lf 1153011673150914596) (lf 900812294652502150)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876635) (lf 1112518861339328548) (lf 876635) (lf 876635)) (node (lf 15638257865) (lf 130851279847504) (lf 15638257865) (lf 15638257865))) (node (node (lf 18143619768329) (lf 3293533) (lf 882802289357127728) (lf 18143619768329)) (node (lf 483379) (lf 6862963500321660567580) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 1062970470351863900) (lf 16443482325) (lf 16443482325)) (node (lf 15906709681) (lf 8117414147233648443406) (lf 15906709681) (lf 15906709681))) (node (node (lf 52231030448159) (lf 13087522846) (lf 129749620490310) (lf 52231030448159)) (node (lf 1126004373065261234) (lf 8265105220901695832128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 129751499767816) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284664) (lf 7231970438291049119770) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335431) (lf 141304358772929) (lf 1062937480238071840) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 693632411363393550) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 107598382910851810972958756) (lf 90169349373988) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 129754184122416) (lf 9961593105864873598986)) (node (lf 130304812884109) (lf 14228717652) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738501) (lf 16577691740) (lf 14832738501) (lf 14832738501)) (node (lf 7449960547) (lf 6051225688587089690638) (lf 7449960547) (lf 7449960547))) (node (node (lf 50031738740763) (lf 3539303) (lf 1071953475720052784) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272537) (lf 990868892963012616) (lf 6510272537) (lf 6510272537)) (node (lf 2056439) (lf 1062927584633421838) (lf 2056439) (lf 2056439))) (node (node (lf 122606218076303) (lf 14362894422) (lf 1153052355081388102) (lf 122606218076303)) (node (lf 35738221977629) (lf 9150593983432754987092) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 8781532959386884407304) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 1153006175592693786) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 11006509092) (lf 13221568645)) (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1112479278249050138) (lf 565315) (lf 565315)) (node (lf 134705543946405) (lf 15973056622) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12147957907) (lf 3227973) (lf 127556503011396) (lf 12147957907)) (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 999897535378866224) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 8117288046444081840142) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 51131384602653) (lf 3359091) (lf 990895278289109052) (lf 51131384602653)) (node (lf 2023575) (lf 9150539916047970631720) (lf 2023575) (lf 2023575)) (node (lf 8255135771) (lf 6493947543058389352456) (lf 8255135771) (lf 8255135771)) (node (lf 8389566549) (lf 8560009910810986151962) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342732825) (lf 1116979578335592478) (lf 8781650099156684619868) (lf 35736342732825)) (node (lf 103916399599773) (lf 846751504722788360) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 8781650052977196253192) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 9445795899922336022554) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 882795692287361060) (lf 10134560903)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1071944679626792992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 990899679557025860) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 954862087519273092) (lf 3178833) (lf 17180917840) (lf 954862087519273092)) (node (lf 1369121227842879528) (lf 1117002668952191000) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698602707) (lf 1071964475467087940) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538449985582) (lf 107761669537806) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 103914654638221) (lf 3441021) (lf 1062957271447371844) (lf 103914654638221)) (node (lf 16711622837) (lf 1117002670294368300) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 6936714436824497684488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 991351) (lf 10335338522) (lf 991351) (lf 991351))) (node (node (lf 8265006124671624773784) (lf 1144021519279570988) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 98417297686564) (lf 1564735) (lf 1564735)) (node (lf 8657838113) (lf 1071934786035892238) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634747966) (lf 10737991712) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 8191237162221244547104) (lf 286727)) (node (lf 125905692565667) (lf 116561655914580) (lf 125905692565667) (lf 125905692565667)) (node (lf 1581121) (lf 122057804316766) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 87970326118432) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3244337) (lf 8781641061171104284708) (lf 1155211)) (node (lf 59926672416805) (lf 105565599039546) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794253) (lf 12013928496) (lf 1794253) (lf 1794253)) (node (lf 15638241449) (lf 1062970467734618204) (lf 15638241449) (lf 15638241449))) (node (node (lf 3825475609) (lf 3244383) (lf 8707746005082144538672) (lf 3825475609)) (node (lf 1532083) (lf 9150359765465805717532) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 1062977067421630568) (lf 5839151175) (lf 5839151175)) (node (lf 130857723297968) (lf 8117450176030667472910) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 86441664369572064459407374) (lf 12080734260) (lf 1044956066809086022) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 792708306576998408) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849851) (lf 8781496940485470027802) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 8560280130087163756576) (lf 1597579)) (node (lf 6912548903) (lf 1135030260728823904) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 12013649934) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425541) (lf 1062939681409040420) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 927837190347636870) (lf 3506491) (lf 12617039932) (lf 927837190347636870)) (node (lf 1062952877965025420) (lf 15436677222) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832738445) (lf 15838576691) (lf 14832738445) (lf 14832738445)) (node (lf 15906726115) (lf 7231817309306648477710) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590957989897410068490) (lf 3391851) (lf 8781641067768174051376) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 7084324430306089467934) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 1071933686255829000) (lf 8120868889) (lf 8120868889)) (node (lf 2056403) (lf 8707854072781503954958) (lf 2056403) (lf 2056403))) (node (node (lf 7010483411371519295630) (lf 15302418532) (lf 1071977664975962192) (lf 7010483411371519295630)) (node (lf 68723839311901) (lf 9150593984532266614870) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 1062924286098456584) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 1062934181703188506) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1351813) (lf 3227913) (lf 129753378816036) (lf 1351813)) (node (lf 57727649128485) (lf 13423018008) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 846775146571595802) (lf 1614019) (lf 1614019)) (node (lf 9003056068993060733092) (lf 990888684440748080) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10537345157) (lf 3162439) (lf 655430) (lf 10537345157)) (node (lf 131404458745999) (lf 139654620758136) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 135802303070268) (lf 16040714383) (lf 16040714383)) (node (lf 130307900350637) (lf 6493992582353198022670) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88521223397517) (lf 3506547) (lf 1071960072789737532) (lf 88521223397517)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 693629114774667272) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 6936714446720102334490) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756950164884652056) (lf 878307491728326696) (lf 9445777921807710224476) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 990890333439754248) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338081) (lf 720654015100354574) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527069) (lf 7231862355198526914592) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3178785) (lf 8781532974780047196196) (lf 1122313)) (node (lf 101716705222821) (lf 125355600674856) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736546106338197510) (lf 792723697793630244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365787996326) (lf 1071964472849842244) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5838725143) (lf 3293521) (lf 130856648556636) (lf 5838725143)) (node (lf 97318524526761) (lf 9150539907251877609496) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 122057803939910) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 122055320911886) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832345229) (lf 3441023) (lf 8707854102468317904964) (lf 14832345229)) (node (lf 12416524441) (lf 9150548925446248644652) (lf 12416524441) (lf 12416524441)) (node (lf 123709890978005) (lf 8117306057544056471560) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 127553684439066) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 1135014320159031342) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1466508) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 10335911962) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985967) (lf 127554087092256) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14167680482238421467232) (lf 990879885126320160) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 125357748936804) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010401) (lf 129751768203315) (lf 35738222010401) (lf 35738222010401)) (node (lf 55531981545509) (lf 1062937482385784864) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918820095354028164) (lf 3375413) (lf 8781713118765142343716) (lf 918820095354028164)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 13154803780) (lf 1794255) (lf 1794255)) (node (lf 16712016041) (lf 1071978766501003358) (lf 16712016041) (lf 16712016041))) (node (node (lf 10805780617) (lf 3195235) (lf 999895880608301104) (lf 10805780617)) (node (lf 11363464596172608782372) (lf 7084360458003596869660) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135254830145746) (lf 1112519965682810988) (lf 135254830145746) (lf 135254830145746)) (node (lf 974965) (lf 8781532962685419290638) (lf 974965) (lf 974965))) (node (node (lf 88521357582479) (lf 12886040640) (lf 1044957166320730182) (lf 88521357582479)) (node (lf 68723839311931) (lf 1117010368754810966) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909938719) (lf 8191201120230085984264) (lf 52232909938719) (lf 52232909938719)) (node (lf 8523833451) (lf 8560172040397571784730) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7158066364012550996100) (lf 17249018049) (lf 8781650066171335786528) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1035953265466703883) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 1112496869630050318) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909316706469) (lf 12617613372) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812127763) (lf 3350935) (lf 127555966140476) (lf 1812127763)) (node (lf 26941189316623) (lf 136353804124246) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 15972810803) (lf 5436465223) (lf 5436465223)) (node (lf 1126030764565946594) (lf 8707556835206096961550) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043492070650799079562) (lf 3244397) (lf 8707908134668730171440) (lf 8043492070650799079562)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1549304248956272664) (lf 78074452492296) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1728691) (lf 8707908115977032499214) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843072142) (lf 16912572540) (lf 1071978764487606352) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 98415687041032) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 999873890375827464) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 8707854079378573721626) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 792723699739787300) (lf 1006706695)) (node (lf 31339370061833) (lf 13423050780) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459221260487139394) (lf 1062947928685772826) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 57731273482311) (lf 1071953477733564464) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14295441541) (lf 3293511) (lf 15838576710) (lf 14295441541)) (node (lf 1071961176731410574) (lf 8264898033328603856920) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 107764152664132) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 738668409583337486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12684861595) (lf 3449251) (lf 8707908141265799938108) (lf 12684861595)) (node (lf 8120705081) (lf 7084387488397454164012) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8781343808202534502408) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 8117306067439661121562) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357631641) (lf 1135014319756378152) (lf 8781713150650979549278) (lf 88521357631641)) (node (lf 139101174472861) (lf 78074721787918) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 846754804666957838) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131196) (lf 8191093047033168429088) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9740061028098481635332) (lf 3293473) (lf 1062939679261245476) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 95669054717996) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839309448) (lf 135800692457508) (lf 127556839309448) (lf 127556839309448)) (node (lf 57731273498665) (lf 127552744915014) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429659287) (lf 3211609) (lf 130856782774366) (lf 14429659287)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 6241820741) (lf 135805524607046) (lf 6241820741) (lf 6241820741)) (node (lf 9372022478413690945710) (lf 7231916388498450808846) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302559) (lf 3277185) (lf 8707863109667572662340) (lf 1302559)) (node (lf 34638710399003) (lf 9297996781644673400884) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890928797) (lf 96766150443016) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 7231916395095520575514) (lf 2039929) (lf 2039929))) (node (node (lf 24741763391523) (lf 1144021519816441908) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341871) (lf 135801498337328) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 84671791153178) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 140204578824415) (lf 7231916398394055458848) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1153009474127577120) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1026937276360065108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953509409) (lf 130851279847475) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731139018789) (lf 792723703766319140) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3522869) (lf 11811815472) (lf 1171471)) (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 1466448) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 1153049057351958632) (lf 1925227) (lf 1925227))) (node (node (lf 828750302635278472) (lf 3359079) (lf 990888681219424304) (lf 828750302635278472)) (node (lf 12685090997) (lf 9297996768450533867548) (lf 12685090997) (lf 12685090997)) (node (lf 6510272597) (lf 9396355080) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 1062927584633339918) (lf 2056437) (lf 2056437))) (node (node (lf 122608365609119) (lf 1638595) (lf 1062977062656868422) (lf 122608365609119)) (node (lf 33539064438813) (lf 1135032463845720164) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 8117450172732132589576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599019) (lf 999883785980395546) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 96768029491236) (lf 4630814725)) (node (lf 11745419399) (lf 1135033563021803622) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 1062927584633184270) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474179749) (lf 14765097052) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1728659) (lf 3522881) (lf 13153910852) (lf 1728659)) (node (lf 61027123585039) (lf 136354475212896) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989319) (lf 1112496871911751728) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 6493974567954688507918) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286173) (lf 3162479) (lf 8117450201319434911804) (lf 1286173)) (node (lf 1564823) (lf 1035937876733116456) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 8117206978352254140424) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 87971265249306) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793629) (lf 109964250251288) (lf 1153051255569743952) (lf 53328528793629)) (node (lf 106115557187757) (lf 1112479277041090568) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 8707854069482969071624) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419772) (lf 8781650062872800903194) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764852231) (lf 3391763) (lf 8781442902787499622436) (lf 4764852231)) (node (lf 89464347826477860678582308) (lf 123155906297886) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117111747322053) (lf 12013797408) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 1062952875548573756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 954848893111255172) (lf 3244363) (lf 14898937936) (lf 954848893111255172)) (node (lf 35737416622121) (lf 8265006119719660945432) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 999906881429028932) (lf 6107619411) (lf 6107619411)) (node (lf 69826438324271) (lf 8707601871202370748430) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121508719730843) (lf 3219847) (lf 1044942872669372484) (lf 121508719730843)) (node (lf 94300641436780481642561560) (lf 9371810775139363586092) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810525) (lf 720650712538939400) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 9445471640749164757018) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454621) (lf 1008900880973791243) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 135800021942298) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 990869992743075854) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872510601273245884) (lf 9445471644047699640352) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 756688309476966532) (lf 3375401) (lf 999889283538616356) (lf 756688309476966532)) (node (lf 128105521160329) (lf 123156845821996) (lf 128105521160329) (lf 128105521160329)) (node (lf 647235) (lf 1112510065246175268) (lf 647235) (lf 647235)) (node (lf 1621353597059760168) (lf 120955675050064) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14429708439) (lf 3178845) (lf 130857722298476) (lf 14429708439)) (node (lf 12953460909) (lf 900812294920142876) (lf 12953460909) (lf 12953460909)) (node (lf 14832804051) (lf 135805256138832) (lf 14832804051) (lf 14832804051)) (node (lf 17248936169) (lf 8560081961807954444302) (lf 17248936169) (lf 17248936169))) (node (node (lf 52229017165851) (lf 13087473688) (lf 8781713136357328388164) (lf 52229017165851)) (node (lf 105016045559963) (lf 9298023806540972556346) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053652125) (lf 9127460872) (lf 139103053652125) (lf 139103053652125)) (node (lf 8121032761) (lf 8191147086930162090010) (lf 8121032761) (lf 8121032761))) (node (node (lf 55528894308389) (lf 109964250579008) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 12013633606) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 1044919785341386778) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 8560081971703559094304) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 286725) (lf 70927023808609) (lf 8781496943784004911136) (lf 286725)) (node (lf 95119098552483) (lf 1135012668542779456) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 120958292688988) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 792721504743063584) (lf 15369789603) (lf 15369789603))) (node (node (lf 900812294652502148) (lf 3457327) (lf 8191345250811324891172) (lf 900812294652502148)) (node (lf 8560118009301034107016) (lf 123157382692916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12175328519692063621130) (lf 1071955128611618852) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15638257833) (lf 140746884644944) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214797335) (lf 3342685) (lf 8117450194722365145136) (lf 2214797335)) (node (lf 417827) (lf 7084324429206577840156) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 1112518865097424988) (lf 16443416773) (lf 16443416773)) (node (lf 17248919729) (lf 8560136005003482988558) (lf 17248919729) (lf 17248919729))) (node (node (lf 17044242358287) (lf 13087604776) (lf 130849266335814) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 9298122889031309770816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 130851011411976) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1121531563521933496) (lf 846761397039104026) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 1071944679627030560) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1026943873429831776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 806229005224329230) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678058756990325784612) (lf 990882087370981412) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 113811198828687) (lf 3309881) (lf 130853695766576) (lf 113811198828687)) (node (lf 846773498580074636) (lf 14362935382) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480325) (lf 14899634270) (lf 15906480325) (lf 15906480325)) (node (lf 8255299691) (lf 84671925010446) (lf 8255299691) (lf 8255299691))) (node (node (lf 85232590831888008332066826) (lf 3211625) (lf 8191345257408394657840) (lf 85232590831888008332066826)) (node (lf 417831) (lf 9371909845535072895004) (lf 417831) (lf 417831)) (node (lf 8120885273) (lf 999876092217769992) (lf 8120885273) (lf 8120885273)) (node (lf 2023651) (lf 1071934784022380558) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592731) (lf 15033171979) (lf 999920069864292432) (lf 122608365592731)) (node (lf 68723839311925) (lf 9298167936022699835476) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025162911) (lf 74772159971336) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 990876586591518746) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1155205) (lf 3383707) (lf 120957285662756) (lf 1155205)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 12013748250) (lf 581699) (lf 581699)) (node (lf 9003074085041039229124) (lf 17181016192) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14295441555) (lf 3260741) (lf 129755526299716) (lf 14295441555)) (node (lf 105015240155279) (lf 136354877866086) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 1112511165563125808) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399468076) (lf 8707583856803861233678) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1279055281669775386) (lf 3391859) (lf 999902477678067772) (lf 1279055281669775386)) (node (lf 9076653869361316282518) (lf 8265105207707556298792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 104576584825608357357961242) (lf 6936669400828223897608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 8707583863400931000346) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293661) (lf 1134993976845107230) (lf 9445732885811436437596) (lf 53330676293661)) (node (lf 139100906021037) (lf 1112492471180820488) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051105) (lf 8707908112678497615880) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 90170691190816) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 8117450188125295378468) (lf 11208302727)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 1071944680231256096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365787996386) (lf 999906878811783236) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1237015) (lf 3211601) (lf 122060555403356) (lf 1237015)) (node (lf 1369129474381430828) (lf 1135017067461705752) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 1112519962998456388) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 9530032142) (lf 17114718443) (lf 17114718443))) (node (node (lf 121506840682637) (lf 3359103) (lf 1071964470836330564) (lf 121506840682637)) (node (lf 12953526441) (lf 7896161321232462676012) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 7231862342004387381256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1040503) (lf 10335420442) (lf 1040503) (lf 1040503))) (node (node (lf 1008911880453079196) (lf 878307492130979886) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 90169349693476) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 1152999579328708622) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634616894) (lf 10738073632) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 8560172043696106668064) (lf 548871)) (node (lf 125906229436579) (lf 117661167542358) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356260913) (lf 135804585345118) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 990879888347725856) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3260721) (lf 9445723847825856102436) (lf 1171595)) (node (lf 59927477755949) (lf 125356808634426) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 16577331248) (lf 1925325) (lf 1925325)) (node (lf 136904835899593) (lf 1071977666989375580) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805780631) (lf 3277151) (lf 8781532981377116962864) (lf 10805780631)) (node (lf 1466531) (lf 9297933718055750565916) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 1112518865902731368) (lf 6376054855) (lf 6376054855)) (node (lf 140753462198448) (lf 8191237152325639897102) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 88521357615247) (lf 13087703092) (lf 1062970465587003462) (lf 88521357615247)) (node (lf 35738222026805) (lf 9298276011418640646208) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 8117360100739585015816) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615723) (lf 882790194729222170) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335443) (lf 17249050817) (lf 8707854082677108604960) (lf 1335443)) (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 16577052686) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425509) (lf 1071946880663797796) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 927837191354310794) (lf 3522875) (lf 12617121852) (lf 927837191354310794)) (node (lf 1062952877763625100) (lf 16644636792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 15839158380) (lf 15906480269) (lf 15906480269)) (node (lf 16846266603) (lf 693632412638461966) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008792731) (lf 3441003) (lf 8560289146082511536176) (lf 102815008792731)) (node (lf 1515687) (lf 8264916056523206393896) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 1152998479548645384) (lf 8120967193) (lf 8120967193)) (node (lf 2056371) (lf 8781641049076476379150) (lf 2056371) (lf 2056371))) (node (node (lf 8191075032088930599054) (lf 15436636262) (lf 1153042459476590672) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 9298185957018279116896) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612319) (lf 1071931485487415304) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 1071941381092147226) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3260681) (lf 130852890460196) (lf 1613957)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 1112492472388780058) (lf 1728707) (lf 1728707)) (node (lf 9003074083391570215076) (lf 999895883695505456) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12147990681) (lf 3211591) (lf 14764703814) (lf 12147990681)) (node (lf 855780697969049742) (lf 139654889193596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 990895284127760444) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980484325) (lf 6936714440123032567822) (lf 16980484325) (lf 16980484325))) (node (node (lf 103914654638235) (lf 3539315) (lf 1153024867290366012) (lf 103914654638235)) (node (lf 8120639541) (lf 7084360466799689891884) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 8191047997842755108872) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 7231862351899992031258) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756967207516225564) (lf 109964250382376) (lf 8781713149551467921500) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 999897532694511624) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 738668413609869326) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 738678304516898848) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 90165322760228) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 126455112319016) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 846775147242684452) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365720846502) (lf 9395896390) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268893331) (lf 3342673) (lf 140752253354076) (lf 10268893331)) (node (lf 106114751783085) (lf 8265105198911463276568) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820755) (lf 129749620408371) (lf 6241820755) (lf 6241820755)) (node (lf 17114718415) (lf 127552879132686) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832607389) (lf 3473791) (lf 8781641078763290329156) (lf 14832607389)) (node (lf 16711622825) (lf 8412724198492798189612) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 8191093033839028895752) (lf 121510733455517) (lf 121510733455517)) (node (lf 2089207) (lf 129752707727386) (lf 2089207) (lf 2089207))) (node (node (lf 15235063971) (lf 109964250480692) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 2023564) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 792718206208180250) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985951) (lf 129753110380576) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1106053) (lf 14167680482238421270592) (lf 999887084515278880) (lf 1106053)) (node (lf 99517413499013) (lf 126457260564582) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 129754385711212) (lf 35738221944865) (lf 35738221944865)) (node (lf 64328745951333) (lf 1071944681640542240) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 918828891447050372) (lf 3391797) (lf 103365904662576) (lf 918828891447050372)) (node (lf 130304007577765) (lf 13423345728) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 16577495108) (lf 1925327) (lf 1925327)) (node (lf 15638012073) (lf 1153043559793819742) (lf 15638012073) (lf 15638012073))) (node (node (lf 12416458905) (lf 3375461) (lf 1044931877553094704) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 639588122027474952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 990869989521670158) (lf 958563) (lf 958563))) (node (node (lf 122606352326807) (lf 13087801408) (lf 1062971565098647622) (lf 122606352326807)) (node (lf 33539064504365) (lf 1117015866312949856) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451359) (lf 8560136001704948105224) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833435) (lf 8707745992987516633114) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1089541) (lf 141303956119745) (lf 9445732852826087604256) (lf 1089541)) (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 135799216144398) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132933) (lf 13154484292) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10109185075051814371347) (lf 3375425) (lf 129754989428796) (lf 10109185075051814371347)) (node (lf 34637904994319) (lf 139652339056726) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 15973376110) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 8781343811501069385742) (lf 1941613) (lf 1941613))) (node (node (lf 8043618172539944263818) (lf 3260781) (lf 8781695110963702595632) (lf 8043618172539944263818)) (node (lf 1466535) (lf 9150449844055423057960) (lf 1466535) (lf 1466535)) (node (lf 1549304248956256280) (lf 6493893499862860808200) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9224480056518695862450) (lf 8781695092272004923406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 1153043558988234832) (lf 8191210140077751713934)) (node (lf 95509714830349899919622172) (lf 135799082385416) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 1062924286098538504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 8781641055673546145818) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 8117360116132747804708) (lf 4764803079)) (node (lf 57728186064937) (lf 125354795368476) (lf 57728186064937) (lf 57728186064937)) (node (lf 1459212463387459588) (lf 1112518860668239898) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029942616135) (lf 1153018271026380848) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14295670937) (lf 3342663) (lf 15972810822) (lf 14295670937)) (node (lf 1450033) (lf 7822194189957278826520) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 135802840023108) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 8117306060842591354894) (lf 1957999) (lf 1957999))) (node (node (lf 14832345243) (lf 3473785) (lf 8781695117560772362300) (lf 14832345243)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 87970057289736) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8191093043734633545754) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677910169) (lf 878297596391964716) (lf 8781713156148537688168) (lf 106113677910169)) (node (lf 103915996946589) (lf 135799216635918) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 882783601685987342) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345000124) (lf 8560027928508030550048) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1188972293469052934) (lf 3326241) (lf 1071946878650204196) (lf 1188972293469052934)) (node (lf 128104447385737) (lf 102266124582956) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556839309448) (lf 98417297195044) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500754985) (lf 129751768203334) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671546515) (lf 3227993) (lf 129757942218856) (lf 10671546515)) (node (lf 12953460911) (lf 7895918118056491204636) (lf 12953460911) (lf 12953460911)) (node (lf 7852499029) (lf 130853897093190) (lf 7852499029) (lf 7852499029)) (node (lf 16040960233) (lf 792711604440793102) (lf 16040960233) (lf 16040960233))) (node (node (lf 18144022454295) (lf 3309953) (lf 8781650085962545086532) (lf 18144022454295)) (node (lf 67624059232283) (lf 9298023803242437673012) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890863261) (lf 103363220307976) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034805) (lf 792718201510559770) (lf 8658034805) (lf 8658034805))) (node (node (lf 55528088969251) (lf 109964250529850) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 135802303643708) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668512) (lf 84671791235098) (lf 140752589668512) (lf 140752589668512)) (node (lf 140203773386943) (lf 792721500716531744) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 990879885126402080) (lf 1597573)) (node (lf 8412526040113757855906) (lf 1135023667417153620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534705) (lf 130853897338990) (lf 70922862534705) (lf 70922862534705)) (node (lf 64328745918533) (lf 846766899294863396) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 120958090969136) (lf 9961448981879698046982)) (node (lf 103915460010125) (lf 136352327729216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 2023504) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 1071986463082397804) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3408231) (lf 999895880608383024) (lf 1269787)) (node (lf 12416622757) (lf 8265006121918684200988) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 792710509358350344) (lf 8120885333) (lf 8120885333)) (node (lf 2007267) (lf 1071934784022298638) (lf 2007267) (lf 2007267))) (node (node (lf 87421577519247) (lf 14228217940) (lf 1071984262045827142) (lf 87421577519247)) (node (lf 68723570860077) (lf 1117019164847833190) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 8191237149027105013768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599003) (lf 1044919782925189146) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 103365099356196) (lf 9463472261)) (node (lf 15503515783) (lf 1135043458626453624) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 1062927585371848718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081079493) (lf 14899314782) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10403111059) (lf 3547567) (lf 13153992772) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 138553498501216) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731143) (lf 135801497845808) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517284) (lf 6936696425724523053070) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 33537319477275) (lf 3285391) (lf 8191237177614407335996) (lf 33537319477275)) (node (lf 2023615) (lf 1117002670025932840) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 8707502788712033533960) (lf 6241869851) (lf 6241869851)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342749209) (lf 1134990678310223896) (lf 1153052355081388112) (lf 35736342749209)) (node (lf 103916399665325) (lf 12013600776) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 8781641045777941495816) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 8707908122574102265882) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764917767) (lf 3162395) (lf 7231970443788607258660) (lf 4764917767)) (node (lf 89464347826474012186542088) (lf 125354929586206) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125908377215173) (lf 16577200160) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1071960074803331132) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087519273106) (lf 3260747) (lf 15570108496) (lf 954862087519273106)) (node (lf 35737416605737) (lf 9298023787849274884120) (lf 35737416605737) (lf 35737416605737)) (node (lf 102157552558725185994768402) (lf 1112511166905303108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438291503) (lf 8781388847497343172622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805813389) (lf 3375485) (lf 990899676335702084) (lf 10805813389)) (node (lf 12953526453) (lf 963880282963492908) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 8707583853505326350344) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 96767358402586) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454617) (lf 1026927928967725100) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 98417029251104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 999877191997833230) (lf 70925010313249) (lf 70925010313249)) (node (lf 2089087) (lf 96767761055776) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900803497552822404) (lf 3408169) (lf 1044925280483409956) (lf 900803497552822404)) (node (lf 6789194545579406164104) (lf 125355869110316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 1112516662316040228) (lf 745551) (lf 745551)) (node (lf 1621361843598311464) (lf 122055186694224) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 14429642887) (lf 3195229) (lf 846773491667009584) (lf 14429642887)) (node (lf 12953460905) (lf 8412471988117571960860) (lf 12953460905) (lf 12953460905)) (node (lf 14295916741) (lf 129754385449040) (lf 14295916741) (lf 14295916741)) (node (lf 16040927409) (lf 8707655914397899292686) (lf 16040927409) (lf 16040927409))) (node (node (lf 18144022421519) (lf 10470121500) (lf 120952453726278) (lf 18144022421519)) (node (lf 138001528627387) (lf 1026930678686318650) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344076) (lf 120955406614536) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643749955258445950943288) (lf 8560081968405024210970) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88253503491431971867082756) (lf 1008911878976176192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 16577036358) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 1062934183850901530) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8707655924293503942688) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p39190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2444e41bb838a26d40dd81b3012206e404781af0b4e28a401083e9215220a44d8926912f50fa63ff924f07931db48fc41bb804226e40d981b90122023c07881ad080626443cc8767038a26d41f2833f035e162c0dd90a90fce17a44b3926312d225fc45b925683771ffc932924e836700840d989952152071425084990376497c2de89b910121dcc92989b124ca26d20ddc9c9138e20244e2876d24ca494a0d9c021094212644d1899524a61ffc0e281b9012202349308983037626d42f483e902e60f2441480d1019e0e344c889b1133e26341aa873f23b622e418c4021838a06e4048808f004220744108a07145a070c4df81b3138d00860dc8021249207144da81b90d0e17e2010d0a90bca00844ff526586e247e24d1c5b924c120de048808f07fa03f40d6455f87fe208c22041c5838a26a441b855f134625ea2afd26501a2157a930c1b90122023c0d792609347023c0dc80910382260c1fe81ad01fa14944d15265838a1ebc92ac4a1092225fc2c292628abf07144d487af094212442bf899f0abe178c88e4837838a06e44d489951022008492a81c9038e25ec932897e838b20dc0e28994906f128493381b9106e11041ff833f21521ebc248926b027a498c2c385050f0a26c440089b8a4d7499c0dc843f0bf205bc4bf4837a4ce42a41b58369106e497c4d8897b100226e42d292698a4e268a41bc8371305499e0e288391329498e048808d24ce37ba1bdc30502420dea92ec30506f520de0e281b90122023c0d785a724ba268c4ca83fd106e06b44d880f10a4e25ea92ec1b9038a108c4ca4a298122023c454c331065a06b2211c091011e28a20e2c1b9038a42a44028423249226e2211d263130507163ff926324ba06e4048808d011e260c92481af0b1626e43b3878d11520fac3f3897b12ce07141a9896912fe22dc0b9838d084522a64dc878d0ece02440dc808f035e162c04680f1035a0f94201899124ca1f9c182839512fe25ac4b188a906f6499e0a08e4ca4cb024404780f1035a0f940d7858b1372495c3b3878d0fce22dc4b48966a4c7497420681b9012202340ba83e924c61ffc92981bb02e60e3406780d1131a267c1a4874d063222e42115263a4ba06e42fc525da4ba498c2f490a924a6201440789b913621dbc5a186931335498e92e92619306497e048808f24be3df40bc8efaa4bf0244047817d03063aa292ec1b90122023c92481af0bd242a440289b8a4b715040c48126a4b30cf422052578122023c07880cf035a263420183fd1322476c4ca48c392ba230a514c3fd08820cc40d646998d3228a2576c0fd0b63138428c402d91a2254442b402b9212256c472402183720244016802b0032008424c808f24aa06bc2d8840b035a2bb44d481c912f549564c181c31351494e4c181bf12f549464aa8898937f28b40e489be8d0f15e40ddc97f0376260a11bc687046d493e4ca89b1101226e211bc2370cd5492e1fd924aa49b490c18c524b84660bcc16752478eda1a443c14a0b8eda0dbc3a786950f0528161b383ff05fe10ea44eca05248e282a422c84511390c661818318837706ec4ca523b8af20774048808d247522064a18880a493024404785ad035d28c618687a70715282e50588131461491e403880913fd4916440894312ad490e44b8952836703c420581ac835f06bc19e81b2a483257443748bd908a22f2491c943124525163b6875506ca1e0a423c847128a1c6291fc6030cd522e645c889792c6225a91ec7a70ff5227e423889f065148ee1ea8172a4730c2c19252378f260de61828378a46b07ec12e491d923a25a443e42d58f361fe2169c2d306760b52919c1ed04811f762a781348fb31f7438e87d895e31db43a88af0a4631d5c3ed8b418e56192259bc30d07052cce3b6923096631d643ed46698eda2d02328c77104761824334464b966e2ccc28f8b308887192c38f8650887f110c196843ea4630dbc3a98786a45f058c2818580a45b02ec09a522b82ce012c04a4825904a0ffc3fd522982be4892913c0d1244b02340238094a44704740ce83469257232433e8841908224aa910c08d054612bc0248096a43f24d490ec9511189486e256804702da025290cc36b0f1123d6461895d11e9477602591dc96970ca45a4c88512aa228a5a3c76d14512906046804b0952025a514c36f0f1128165208a29101628125a2c71d0e5a1422579c295012d221e4b7866d9286221a143c2370cd90a0e141832f050d2bc61b7878695db03c407785b5094200d2575caeb15da2bc428e8af296870dc43c44b4186e21e1a577caef16922d2c28e8b4495df2bbc5a3851f16852bbe291852916812bae5748aef0a3e2baa574c5230a522ba290bc08f015948563a88780a427111430c803b08b1484630c86c0a41f24fc481520d888a188401e8458a4171aac2515209822a036a903c8c910f7244443d520580ba480e15c80a2a403155425151ff807a47f612591fb80ae01ca8fcc74f0f09028e04480a2a3ef09ec04051f5810201fc8f9c36d050147c61b48440a3df258c4a348cd92b623328f6c329112a25a444f51eb84de02028f4c05d0145479e13b8080a3cb256c429411382260d1a8f1c95b10bd478630d86c0819b030c0668034870f10143d38386a3bf133405851dd8952118a8edc349071e108a8ecc5fb0cbd084e10382130069) (ReplayFast.packedGroup 6 0x4fc7d08fa5138a1b0a12ac417090209547d08fa50d86179c49b81cf06eb24fc4394255882e120412a86c31266257443781cf0bce436212ac417096e12e4241847f234633cc67785e7039e21bc43a895d12222184458889112ee04a409383b905ce0bac40b837506ee02d4115825504961fac93d8714945b27fc67b901d24be28b24ffd26d0cc205d40d28fe5082e352c09f89fe9a97023c25984811f42352c3618063126602b44ae82b31f47222c17349ff890248ec20b89fe99ef33dc7f2926d09023e8c91d525792ba23fa7d1c937127e240c50390ce99ef19840d28e39097612e4936817519ee12047d1923b8d8643527d1c4ad0fe212cc2a485e90b661dcc0d48175126624dc4ae893f10de222c4598fe5082e0b9c175822b04aa092c7d181cb076e0ee4082830507da226638a8955110a0b0a38ac8a311320ca438a831a9f4704f42c08db189fa146267dc017004a495a67bc4b90902468480d8fa30d86105c09f89ff9266257443785e3039d198625d84b924da12dc259848108fe27fc3308f1f1e3a3c647908f0324de1fc43618f17126e24fc4818a071d8617b42dc85551d5e050c2ea85669593183c2334a0788fe49fa330c4b924da27fc25b84b30902023c3309147229e452c8a68ccd24761b0c9378937228a24fc4818ac9200617b45034ac9896e451c23f85dd0ace04f40a0924f1f0d281e2dc85b70aa202ac03485188cc3281c25b866119ee4342330c4b9096e49b44ff8db1011e0b5c2598481234a468c67d87d90d8624cc057895d05661c4c37686f1111619c45648acf05ce0b94116866107d61fa493ec92124f725544b64cf78972281c04784b30bda38e4055806b00d233dc3f885b9249316dc2a88cf98ee6146267bccf919ee10ac0af81e69b6312cc6ad8e791cf649bc7394d5b811e47e400b80aa940f12ec25c926d13fe12dc259848108fe281c92992491ab636b46d886c324f636a2924c4b71fca4924514893312ba239c93ac5e309b149267f2926d13fe120423f927524921b0c49b893f120649f493f9192a4fb120493692490d864a0493e5249a31e17749245281882e11fc499893712ba24fc445890305d6096437e918d24ff17749345249a492463a93ec4b9090211fc8d091910d8649ee2ee814524f324dc93bd20f0acd49d67f284b924da27fc50390d9096615244df84ad082e023c24092710fde1fc43f991a119ee1b0c499895d11160b9c17582b30486092c12c80b120ee467c00b8025004e01ac03484a3068e0c7c111862f0d69382e2a485b8940f023c2598e0b082e281c939c95d11160b9c15980ae9b6336ac6d78db124df15243f8926ea4e31524937c5e90b7149b6856828f21a9356e7618e0b24a6356a4e2c93312ba2712935c5e709b11f563ac87d4a4a702349295269828a159a4e2c5e71389499e22684a9009618f423152658122498e05d87dca4c3023c92949ff890227fc361925f92662574473925493ff12ec2598f1d011e39dc4ff80ab002e47e48c785db249127fe8a5841913fe1ffc16b843f2032179c54e525787720c4c156821ca4ab178426c525380c602aa4ffd14b096e465c3ff82d70b7e49248c785eb087e27fc80c524989763c74047914b096e465c924813d02863e84927c0bb0aaa04d2924c47f0ace240c49f88eb09b127fe4ff8e76a47b22d447784d893ff10642409249247a00fc02489fea49315e4550523d895a12ec78e808f012948ee8a787f1229928a624091971452451a8fcc4ad011e476e0b38094945b120480c900314530a3c3614a07926612043618e7693ff10842f389c512ba24cc3618dad20ea092c4e4c4d905d6271e47188ec938b239c26c49bf8ee61dbc2de49b98ee61dbc2d949b584e6020a495c92b08b126c60b481ea9347186c8c64863927e218a4cfc7f10b7126460228082859f0b3c37a498d85260c02482c6c3086b1e24482442b885610d41a34491891612444c1c311061e00d24bfc5d50bc640aa4bdc11b00fd25a62ea8e8892cf1ebc36149398de220ea471c911112122e60cd85b4916f22dc45c85c90baa471a45cc8b7235e17048db48b78b9617842eb91a6913b09f408c808290a7013c252850308c120de0ca8199068d20a611691d88ff7177426c4789922224e23c2c4a9013516ee02884648b6f16ec24a85b68ddf125c24f85b48dcf1bbc37384a28e7f1dbc202923c8d331dbc3fd4383878e1e843ea4325861a0efc1928383009a082c05d80348d0f1b4410c82a8879f0c341e7449990a6256c42441b786620cb40db44238bd616121f4c8e3090d0f9646188e687ab0d9406d43cf88060e0a1e4c76d0f09071e3b68698838b254442641bd8eda0dac349878883771dec4d840298eda1e22010c36700f900660e289b5003200840dc83d5037610fa00cc019004206e40e38029037706f401081b9103e06ec93041c7a4aa06f60e289b5003200840dc88310053108c4c14019804207140dc80190052497c0e3897f037a498c4da89a90bd215cc21f83cf01c5071e92f8021038a071c0dc81bb136a0f5440f843e838f00840e2923b136906ee25084990b7220dc2d94021838a00844da41b392ba24ca010c021037206cc51481bb079206e4048808f094206bc24c85b301fa06b420183e50b1626a44ca89b91322071c0e487670f3225fc4bd87e712e622f492b43c98ffe)) (q (ReplayFast.packedGroup 6 0x1e46d94577804a088203cc28f096a1bf403c91a8870b12cc20b828f011a12048d687bb0e2a1b0a0e0c9db04a9063612a84bd096a39fc12a84c1096a376c12a84b51d06095425a83771c1a15dc20b848108fe0a3c0c68175034a05cc73e87bb0d8624c4499893712b6257449f885f10de22cc48188752529063612a84b5097e0ddc2608e0d1d0a0a3c0478577082e12f416b84b324be0b3415681c1031a10fc3ec8b5b0f6a1eec8d7418d8ffe1fc40c68839160d06360b9811f0aaa02ec4df85bd02760c341c2872d0f161464073833108722cb45ae83f70ece1f8c0c689710907244c43541c185ae12d425f8e0d1d0a12cc92f82ad059a0a3c2bb8417038205cc2aa899f090515de0a28e7c83832c1c57a8b0b087207041b48ad086ef09541bb921b0aed276e25a8fe68aef130425a8ddb096a3a0c25a85bf253217a470684170a920b5c2598481051e15dc0ba81a51d0e1ed4361893312ba21bc917813f1bed15de047843f24be15dc09e813f24c637da2bbc08f0e1e0ab44ed8b070dd215dc2514b4982ea497a1bbc25506ee2d2261bc4b509823ba2601c4b521c12d2690d84c1096a4a646ed84b50a9238347418483882e12d4240828f169205d40d28e870f6a1b0c4988933126e256c4ae893f10be222c45982eb05ce300c6fb813f016b08ac25f84c1090611fc1db83b9060a0d2c1f68127016a22325a4c28f082e12fc25a84b30902497c2dc82b316921ed4361893312ba3e8a5a4c6f1237d11f6226846f10a50dde12a84bf098212f425a84b308fa34048d98f25237649bc0d483771d0522361948b49058511f612a84bf098212f425a84b308fa4a5c4468c371e463c9c2a487f124de16cc07e8376911b2234240828f0d8624dc49f88b312662574445886f1262256c42f84bf096a12cc2a48c6125361fc493785b303521dcc1bb529b882e12cc241847f05ce0bac15983831b72092c8418049253605d40d28faf027e049c1dc81cb01660c4c081816d01b54a6e04680ae98c312fc25a84b318c2409c93781a906ed4a6625e84b51cfd4a5e12a84b51c754a56241847f1bee04fc09383b9039602cc189810301bd21de25f84b51d0911f623e87af04aa21dc446514b8c1e1b02446c4bd096a437223ec7af04aa12fc26084bd096a12cc23e888d186e3c8c79385492295223612a847d0f5e12fc25e84b51cfe12cc4468e8488fb130425a8ddb097a12d473f84a5051e12fc25a84b30906120423f847d1c1a3a14731926f02ea069437e8df71d0204fc30c9211126224d44ad895110be2314093800508b14a4e49f884ea52317642b2528f8fea1cda946c10b00ed4a2e23f84f509b24a262b29281a4ae239a8d1c93312ba239a446d26f03524a0212ac2552159213625291a280f3096420b810b05d622344a8884d00ef01e40008076a4f70cf421c5273909a254444651a3889a468c2bf523b8a0213ec93f522d889a013c23351a38a0213ec9414aed8ee62bb28c9c85f12b623026d6c23305a136a6461886e99d30c341c2425584aa433256ec85f12b621b243bc4ad0a9249ea12ace3904aa12cc25d84b9096e4a3491d8add10ee49cc04687af033602bc055806b00d233a43dd8cf519e246846d491a299d3066c6748ceb2322464c6d4c42b059a17b43f8883b03d20dc41a34adda3161eec8cb487784aa12ec946923b15ba05d40d290d50f7640547cd813f0bc621da56ec25509764a3491d92731c720234259925315ba40648c78dad082e17740a2810b25121fea56ec4b909661eec8c89193202a36a43f8841715ba3e6c2aa85b9251604f49164adda02a105c25c91910fe20b5c259813f251616e42db8551202a33ac28c85e302160cc419e80f508722b72211c54908454a3690d8e38a47b018c01f8080a437023490d4877a45e48f443b528b8b7e042c26c928983a64a1e4779285916a21da941d27f09454a062a485e90fe215fc2d985b18ee616c293fc6b30d621cda93dc16d0b0933de0cd8cf6a4e71ed43db918ea4db1774867525f811e02ba91dcf1d0f763c5a917c417039d453e37885b8a29749bc3f8857f15da16ca839c223063e0d1a80ed017230e130c8c05017897212dc8cc4fa58dfa434a6d8c5d70ac536ae0468193029a48b26a5c10301b933de2f6899e99e71fdc2dc4cef8dd2128a666c5eb094a48ba516c7a1070928a6228873693ff05344ff8094916325744584a0986d210e2503c119068d27fe246813484ab095486649c5822a01fa448c117068e1cd428c487589da15a238ad2731265198649f88b284ab095425d8ee684ab198425b82550336434212ac66102ea49b425b8255228e452c80181a503523e1c24086c3126e24fc481893312ba239c4378ccd0972453425b91470966396438a8141228a0ddc935914e8e2b333425c914d096e451c2598715228a0ddc8a785e70842073a1bbc7f106ed1c5623f85dd0acd0dde2a484ad02da17a42c08db10b65095693684b70966095480b8a29082e24cc4ae888b05ce0acc1bb8dab0707018c90b437784aa12dc80b8a29126e24fc4818a072316105c25c926d1266257444582eb10de33b48cc808f0cc205d416b84b3049609647399073232a12b40248377027a04fc04d8f9d034602ec2a78139070a1c743d486fd0706128c21f8a0886ef042c0e542558cc205d49368481034a27fc67b8a2d04aa) (q (ReplayFast.packedGroup 6 0x121e46f8486914f237424348a391b6121a450c8e1090d217646c848686bb229c1ae432991460ca241fc8a1065102de42e80b6802b20fc00a48439086005241ec83d00294a4e0a68095091a04d28f4c4c1011247a2931c04508c51e160468784837b20d40de42378ee208da16ac76f05a9491e1b792468b7711342dd523f8ee248fa502c823140920963b788248fbb02443ee4b438eda2d0a90ac76d242948663b69218850f1dc41434137812204da099c091026504e604881388277024409d40a9811e02a28efc08f23bd02c604780b087170c341c54389861a0e223fcc76f0ff104d6048813489d7113c2754099811a026204dc08d0135024e04680928f0f1db43c347838eda1e0a3c0c76d0f01118622684608ffb1dbc3fe466b8ee219aa337c7710cdd199e3b886668c1b11443064467889a119a232c44d08c9118e226846283e30c3c0f840ab811e02aa04bc08d012d025604680948a2b1dcc28a45178ee6145a28dc7730a352bc62269262815b13340564a0b904e282a348c69115e1477622691dc921f24fc487527d868e045c18f80daa4f3230c425526380a21294280864508cd29962a68a6485e70454376827904d220dc17981e09077023c41d524f8a1e121c23588db12ba233a924c489092a1602920c08f031e1f740f38023017e10a421980a924570b141a34941922225028f7c62d0c761cda8edc4a5237f113423c846290a7113442948b9899615242f588b885e720dc047842905e60d1c03480a8a37b058c08a81eaa2870acc3714cf3822a33ca89ec4331e85407602682209f470224425885500e20284081817503c53d0e0328f4290a711e44294f4380ce0d1a679ccf301b93c9e04684ad23b53a1e34f86e49bb7195c33d4cfb899215242f585b499e7008c03e491d923a0972630c459186f487c3604c03811a12b40b3803f01292d762908070965b11344294851916a214257ac4a5011a48aa043c27b010b021400b808695931eec2b34a95821617640e94a9180ae1462547c3290e3247bc450422784ea0d1a10fc227003a087a056c08f00d60b2c0564a8386c2036a53bc19f068d29962a5873693ff407425e84bf2369276e21a86c4933f09f41a348a5865222fc452486192ba2182439d29310e525c64b88143028a3d0a4b8d01f027e3e9a4a3c1d311ff490447f42e18566090c1704933808609dc113486b811e15540d2886a924f096403b4921884242ea481c44d00a2118a462d13d0f66450a459c091249d0e1e18683869133240c49f88c690d704d401180aa9077063c93147a58f4a1a623f4c7bb0d851c5619682d08ddb018c343c04100f9146608580708383120423f87bb0381103e2ef856684ab1cdc93f8451094502be20b82e680f3095425a90af04aa130425a8ee900f2095425e84b510d6095425e84b50966498486e8d7d04aa12d425f90e3081e095425a8899011e20ec03c84b3015e0acc6ad848105ce222c4ae893321c21b0c3da87bb0d0e46ba207c08f107601e425980ab002e008c4ff80af059a095425a8899097e12f420c840f0a311a1e04780ab00d217b43f8924919ed103e2078419166e0acc16b84810d0e1bb43614519811e02ac0348d01237a17b43f88cf70b6e154428c46ed883224cc4ae888b05ca096438a90e48d0f0e541d38a7715060aa437886ed04221a1c54a8a9114ca2a3c3b387e90cea08b493e91d890ef2554490483b80f2095425e84b5107621ae0cd90dc9077095403c8877011e12f425a84b324c220ec459886b1a4522ce73f813d1cfa050c9278df690d721ac73f8e83096617ac2a4926f137e33cc7438899096612043da86c3127622cc449c8b5112522ce6008899011e0b5c17382eb0566090c12580b11c4a005c012806b00d20d1c1568875863e0872435c419096639fc4358e7d1d0e050c67b85551bed20ee259926104aa12d46918255096a3a0c12a883b10ea12d444c808f05ae12cc24088b3096a0e1243ac4b5097a39fc25a8877096649bc74184b51132023c16b84b3090221d4459c6c3126624dc4ae893f111622cc17382eb0566090c12580b119f6389243ac4b50f6a3a1a41dc4b324c2095425a8d2304aa12d425e8e7f04aa21dc25a889910ea1064206894721c201e412a84b50966120423f86c3126624d449b895d12a224fc4258927118a240c73e856909da3a1c2f687f119ee126c246855310761f6c3ab86fd1d02096490991fb1cc600dc233483b90761bf43ba8e8104b2484c8fd86811cc600dc5644947896a251c3dd8e82928f12d473e4899851e438243ac4bd096a39fc20c84b510d712cc9378e8690bf09cc1f6c11900f90dde3078680838349e4361407984aa12d403c90ae831b251c38c407984aa12f425a90dd04aa300c0c6837704aa070403c8c36816b011c0a980bb01c501e603c84b5034a02d409f81451f4d02d603c81a502ea0a3c25a8481070a1b0c4988933126e256c4ae893f10be21bc44588b3082e0ee41db84bf098212d425982e705d6072c159838307da2f2c05a8d4c87db0d2c1f6822b060604141258898870b1eec86d4079811a130425a838500f23ba21c2c13d027e05149278fa680f312cc929828f097e12d4240847f070a01e43618933126e257449f888b1206436c2b385df21ca105c6be82eb04b21c5637e90de80f312d425f83850966494c3da87bb235e) (ReplayFast.packedGroup 6 0x4ed62018138a767132c0d29252a7630a7404b53af91f2234a9d6c6310c7e1cda9d5d2f326aa241e42d8906a753147423553a782f228b29afc05526bd4a4627a9290a74b18849a9539780c648ac4ad9396a74701042818cf701ba038c3af811924714e8629c885ca73f143c5b5539d82ea44f29cdc19f0346256c9ccc347272f0464376539581fa146a9c9c50f11eb115c47a8532933f09ac4cf52b78a7e4dcc2e391e3256d4e46261885ca70b018c9c29388a71f02ec01a81ed068e068c16380a8a71b002c235522b815648ac90b538b89fa4cb29c4c06323b14e1e29081cca70b02ac90b8119022248ae203922aa3d7010c03191ea89cf139c67c52f38b8e4bca9c1c157270302ec09c537f9522015c960c4bd0a1e4b029bec4a302721ea4674537b8c7a33da9bcc697043d4dde08181cc841f083c01a53758166352a457c8af0e314dce0be8541024d4dc626680aaa6df01a40358346a6db014424685590aae4a64233526f897e49ba53bc1a314ed24a609c81a312514dae4b185bc95bb14fc0bc812715ba07329b4c4ff2531218e29f817910c6049a9b3c1191e854d96012822284c3227c43e8260a6c749fc90053618fe217e29afc1830b9a4d769aa935b839a0dd442c5359909247949aa535782220d1a9aac4c5030602829a9c69f0d811f3625587cd0a0a161a9a8c6ab24030244900534f8b0e04e49a6c40312514d2e12991faa693042c9115347807e02529a2c4af24514d0e25782a30092026a9a0c4af053a026298bc755262d4cfe253863724c54b7602192dca67b143c997533b86ce0a0299cc0db0ec2037299bc19b0996498299ac4cd015a20dc93053338bde1612998c36124712bce2668af2a65f12fc32b8468a65b1abc3568736a657036c06e876124714ca608a91d8a64f1ebc2b152e9808a190c14b826f04420094974532591a22402991c50f08d54c8631b8cf6a63f228c485531d889a129c25152eb897e4baa98dc77b10294c6612180729207129c481406fa55e1264037530b898a4c2a98bc36507914c5605e84eaa62700bc11049038c86240a072c1ff0626037e072801b01bd1b2e25386310c7e117c53285870d96128a988c5570e6d4c3e2fd822d0cbe1d24986c91f1222188a985c18901414c263218cf6a60f133492953058aa61cda354c8b50d514aee0ba92ba9673143c59c53038a1e2a9a0eac06303aa06640ca930192b601f297fc29d14814bf6028864308cd4bee31188db9236236a97cc2b305c94bde0558069068d4bd612180d9043d4abe26392ae825714fc09552f38a761592089c11b02254b3e29d92cea5e34bbc22b52eb8c3a4baa977c8cd11814bb630e8458a5d7116432b88c1119a11b2974c11500f94b9e2ce92e5921e234a3ebc7590fad4b8e4668848a5c3011c07152df80920a5404952dd84ee01f296dc7f10b654b6607b80fb00694b5e8f280a090c7218c42c80a0a5ab12a491452d38f661b1a968c02300fd4b3e2e08564a403132490052cd8eba1922965c60f09da119a964c7b30d854b1e93c8458a58b03743af821925870d8c91c52c190924afe466846aa57b122404a52bb856602a295cc4450c42318295bc8fd0ac94ad67a1807ca56712a40258094a563057c04952af80aa480a317c1ef0c5d4ab63fb8346a557063448f52a9829644f2953c72d19f14a9627a8456a54707b401a52a18a7e04a294fc4ff0e6d25ce4578972a53b1b0c94dc4850acd25d60a58974a53318d43228736917b22f438c529788de119293ec04d24f9004e8f1853f0026049a94ac53909da1592945d1e30a7e04ac009c01310b949be32b846ca4b711b4371894111a9476602191d8a447015403851d984de01f289ec0bb0269405e214913c8d0f04543434cf7894a013c281846695e70b2490b4ae98a1e2552516c0550141198e164925e821f043c08b83468c5f18bc331860c93ff0b244bbc4cd24bd25d605d80dc92c71e9c2028ce892c30ae48f4493f831224fc4aec00b01411b9634f82b90dc9256e1348279068d255602e846a92a31294931492b888a24aa4a7c0f1244525362ea928a912303d4448494b896a134a4a4c28f1c692276020889c9287133467b493f8116496a414c769105124f60468af2925f14bc574492d8ed2476232fc7690cbd115e222845688b7111422d4455888a115222cc44508b11dfe3b2877e8fcf1d9c3f347e38ece1f8a3f5c7670fd51f963b387e4825b022c096412b811604aa094c08b025111a6223846888db111c23641278116049a052c08901490c561818314862f0c0c18b431b86060c6a04fc089013d028604480a088d7111c235483b829620ea494c30d1459244e46e89fe90d7132c43548dd896a405a45fc4c924dd22be45f88ae911322fc4444883917e220a45ac95511b90ca64aa8328908722d4421485b916a216a300c95d0c01137e4ae84de91472574451401592ba005243cc95d10f1219e48988669237250c48d418d92c6063246cc96311b102de4b180b69233258c4b0491192c62462432c96310c90d76488835c922b24444bb4909927e25d247cc93f11f123ee4a8892891ef254447b48d192a2234242ec95b10b920f64ad883c91e3256c49e48e192b6242238cc94f0e31237e4a6871891bb252438c48db92961c62354c92f0d51236649686a88c032454300454791f6151a26fc8f109bd)))) (q (q (ReplayFast.packedGroup 6 0x1b26255849f0d92161aa88c05708d9543e12580728c6318c431f8a650afd226622b88990ac507a605581e900d201ac21555018bc6042ca8084d8aa1b240490e8454a82315242f49410aa1712a423044d78bc2135aa84c04b08cd541e017801d01c1541601d9348aa0733a409c5501a82601daa7fc0f519f153f619e832d023953ee02a84bb287350e40385365802e4d92a7cc5e3039953de2528466a9eb11b4a0784d2a9e705d48ef54f1896a53be2f184d0a9db174426854eb894a53a60228466a9cf142ca72c4c112a9538e2df94e189761342a6fc189145953760b780de9db715cc3ac87d28ecb1d947688edb0c323b723b2c7650c3a188479a47659e26186c788435b895a05c404d40d58eca0d6c0748328818f03540638034a9b701ec34b8478894307b424d84a10086019c01a54d9a532535e0288466a9ab0ea41d7839d16e52d365a6839916060e3c5834399969a0e4c1cc8b4e969b2c145a683a516a952aea558e4a96af53545ad8b53071e2d5aa6ad4d516aa0e6c5a754d5872a0e9c5a654d3851e0a3481f48bb8cda22ea963c03b258e5332a68c0f301de00d2a67c3e509a1533601d8070a5c30c2c18892e0a99705a43e58582a9932394269493fa3c64794262893ea98f186422c54c580ba51b2a61c0f900692e5624f849517271dc43b786f495cb38ac3108e9895c71efc48c896a95c32b845c98ae30a462b925c9c5270a4a2e5a570cb9315c214bc5ca54c189760292a5fc61b167552f62e494bb896e135aa5cc4bb09a552de1f284d2a96b0f9422a54b384b209346b853bd8e824ef2a58c4bb1ded52be02a8072a28f0154a364ba5809a036a5d1c8c311152bae173807911c6451a497caeb125e2e8c292852117492e8e5d1852b175924be296892f0a4e2e829f9c04d01be037418593f2a95b3d0c04154ab8a1e393aa54c69f09722172a12d42509a9529e0ba85b4a94b257409354a3807e01faa50c4f50ac5527e29d84b71145527629f81412521162602e846c8b07160c2468588a9371754268549981f603c403f51f380fe020411991f2a92f483c2b55495807e4ec2a49c8fd0acd52460b882990131523e3dd8568a91b1334930548b913215a2a44c4f50867115c44c8564885304540208429085e10cc9958f4301724c02a43c4af2449521608c831d01b5520e02b846aa9031754a3fc4f509a251f61f28456a57b00fc95e8382a8f74a0426a53b1895e4ec2a3cc4cd070551de116867504bd51d610e82210d122512412c79b0b4a209209bc555026d1e7e01a898304720d1a3cec79d0f3e128aa39c2cd0332497a5cfc44d094a128a5cdc4ad02ce1602599c691166611925ccc7450ac21efa40ec81d08121bc416a4b3f8dd61ff2373c6e70ff12cf65cc8b3f167a19cc59d4b99973619e433b8b9897372e7c33a8b9aa8e312dc267802b0b3551be24088e909a551b625d84d3284e028aa35c5490992128a8edc05123b551a625c84d2a7a7111c9e954678cae2352a32c05728c7518493748d58cfa210446a5461a81e252aa2fc295013551762ed84cea8b71ebc2bf545982b60262a2bc85d12621b0a49ec0491279515624b86ef0b66102c3fc48819102226a9dad3b52279513e12e944f0c45514e0cd81e8a483054492054518a92502aa27c91110fd513624f8580a84350846bb544b8bd24b6aa10d42108e55126023816d0135511ea1384d0a88b141c94f542188f238d4a1090ad215e425ca1d8039287e40faa21c5552883054c89e543f809618f41388467052a087c06c809aa87b0714548543b896a178c5489439a8261342a10d4211c694b6e26492daa5af4b5c4245437890e483c2b154358296064c89e54338996066c05554318336079aa17c0510c7a119aa16c6af0d5a140427d8736a8574b5c47254298bba05e425d942309a1509e42d88eea84b2174472542391ca47945165421a4523f82a0fc179014150762ee84d0a7a749bc34f93d2a837239426754198072505e9a594159296504e42888eea7ff4ffc23654118f8e15fa8edc64323b5400e25d9002a81f2344474540da50215aaa05c4cb0b6950263609407a346252aa02d31524fd451e47684d2a1ff14fc4515003896a12dc25c9003229a43fc78191472807066c4ff540193fe0b2441b843304da0c029ffc67523f526d608c89b4a7fb17a42c24c61888a186463053fb8046020a9fcc5550369086610c80dea54b00ec95253f79186115a962c04b25894fd6139826504264fce05c834690f7116446488cb10f6214410193f1801a01ca9f7c47923b94fb667487a909454fae01e93c189ea4f029f4c7af0da9228614688a0a7cf00e49bf53e58a1e1672450c69f11424e92903d20704054f8e01d84f52522226422b53e190a201ca9efd22b27bb06a4055537981b24de29edc5530aa24eb2450c78911414f6611c81f088b700f4310845aa7af14fc94853d580ba130405052b7a782001495b53d391a2229a6a5c03b08ae352c03853d18d7a159a6a5c4ed1a954f3e98284a2a79b216c9aa52c5817602d49628784a6bf042c9af533f88de4cfa9e5d253080e0e0a9e4c4cb0356494a9e3c2b901494f1609c934d02694f069e08456a407131c90153c3895a056c04a53c191324bca9dfc7b30bbe15aa9dec34f0efd4eee1a082d0a77316142c087590f3a1cda3d3c7a7080a1fe29dbc1751459) (q (ReplayFast.packedGroup 6 0x14fc29d8fa8ac7b132c03193de825315040be8128a3ef018c02091f6a1df17742f390eeac7717742e890e6ac730c441868138ac6f03dc0788ba4a38f17442f391c6ac6b02ac0cf922aac67132c0d280aaac63008c055562f84e601f29cec155273958b605d8155009a0c8407153118ab24c42b15c063138958a647494ecac4f0694932562588ae588e1f284d8ac43158cb0fc4ed01bd5876246849f0da9586e47394ba8347023c932815703455866265819b24bd585e26580b0ac2b4cb436a56138912125c36a56118ebe48e297bc83725ed583e47494baac1b1dcc07e8346ac17058408781e0ac130d7c21e55ef8c3a57bab03c4ab0fa205a4211560582221bb2ad1d5a311c9545e22c83e529751b7624086dca40f00f490347dd82961f72431c14110c52b760a08adca517022c94540138116004aa6ac4bd2a2d235e26088d6873353541cc5603896a5072962d2c52a11517625c945ca5d700f4975560180761462448c7731121490e1a792428fe717b43f94ae989822ba2a42c041290950fe254943ea5db00f497646018896180226fc44909bd02de18480b6ab9f12bcae7464180821902a91c0432a4516262608588a99717bca655491895a5242a39c4cd28e520a633a8828986f30dc22c55ff899606ac20480b0a89312b4a245569895a55a2a85c04b2a1554262549508abfb03d42d8462f8d6218ba923c751248d57ee190821e959b12ecafc4aa3959a2a8c4078aceabf357dc26951e78086479aafbc3e508b157d62a781510b0957ce2f194e0abe31f44aea55ef88b257b61f29468abd709dc04255e98a76167236ec53b0b861b74a5d802b0b3d579e020811512e9579618483050255578e2f58580abc312eca405529809a54a2aefc63d0b75210e25d844501120c2418380550076134c42188eeabbb12a449e55db8bba15923c2c04b0f0949960ab9264abb3015ca6655d7896a54429d2c28d274957562a7815d0b0d574e25c94cf25d957460c98555029e04d2ae7c2a5012d57360b59346a40b173428784bd0b39271602089c4968f01742608b472409572e1b883c8ab93195c49555c7808a11bc8fb55c5808233caae1c4bb293557061548a40ab7f52a4a0d55bd826a12540554b5d96ba11aaaddc3790b3d56e627a92ce9f4701547d155b7818a00d2a76c4b729d956d602a9354ab6714ec2b355b1855a29ea514c44f14514d6602a93590a314e4612c939124254d3e256816d0176153c9a79440ab5f00eca4053e98ace1a749f455ad85461b52ad5c15310d556a601c824b2a69293e527852715611e063a98780a507495c0d98565090a1b022b6c44d09f615b494155a78c1e4d4aad2c6571559568e223853b097a21728dfc04f237d50d62aa9434ab43129c916559f838a23a4a4d559d80ae4c8aa3dc565096e51ea97ec4a725f9566e12980392a6d508e25d94232839481e9038458ab2b02ec09d53e1897650729c8d3e111954d76270851492e714ec9c8479980c62bca1f8c18326b90de61f8879906f225cc3f25243ab2a490c9de5599895e026a564c5c3295223f45645597817604ca991c4bd2645494639e867906b21dfa4b2c32104491efe3df925112c95646048808d011e56423a3c747063156563a08316ab271d6c91c45798af217e2ac8cdcf02f237aa928d25106314c06200838a832f065c0ce930086cb050404f405b8eaa0d9202cc05900b60ca221ec3fd08790d961b28786ab1f0d943aa923887b30f642c3558d86522214160558ba3461b0a453d21d114d562622794feab0f26ac4d48034ab0b03fc2d85583831e05349498095004612240555581880e01fc0409499023208cc1a3557f8ef62af2abec7df0a1616caabdc7530cd11fce3f9819d0b712d1e016926e96872abc5a18b4701090db61b68346aaf3071c5a1807caaef495c2b3557592aa2392ab9c4192ae31edc40b53e58a764f928bad44322e955be01f952caadb0b941a882e6aad70a2c057556982e25562ab3c07f0d2e01f2ab2c1532449558e14593cca9bf1314a6f555980925562ab0d28503a5557e024829f012d557624e86f48347068c05d937caab7105c0a28a94aab30a7c04d5557882e074aaaac039152154d602b9535129555462659550aaa720bc0f555518336356a4dac0431369553e0f88034aa9b0174937554ba502159aaa4c68b0885551e2e895458a1e2ac2aa1c05902fe028296bd2d700e1550608181e48fbb02ec95485570fba4ce428480dcaa7f005c0495401815a50022bbc0170aed4d2e01c934aaa7b12fca88553b8c06199aa9cc10303c154de25d805509a654d6a098072a3f7015c8fd92e324dd54ce0b081ea936310bc4d8553182ca0a64049552f895a056c9a3409f82f2073c437886d10c24794052809f08fe002c093552d82ca024aa95c145245d54a6190821caa4f0554435552582c210c41f1552384ca07b410e46418172044407046338c8218cc39b5521899602aaa5dc5c32975547e0228464a7ff00ec47388e511d2230c46681c527fe1162a8ec4b909a925562608954aa37178c08594faaa3325b43f354c7a96e531a04cc4af054a02629e6c41705d5235e574805d279a235aa8bc0570a1e4b9c23555158a7e05040935513828a171c564c53b1591529e01d8456a4c711bc93152ab8bf6186435192ab1259255646691e500ba2554050850b294d) (ReplayFast.packedGroup 6 0x3d2ca76869f2ce54aee25a84b72229454e1c188dd04660cc41404f8b853e5ae2682c69f214d3326188830b01c132ee26794ed12af17748934623807e018c229808f2d76188c391872f0e66260c6648cc11976191c3ed86190f7628e2479d6b3099a1c3246ed3cb0362494a311c03f00c65aec248955e82933fbc91996b51f16052488c9131096a174446e827720b600f4a40862291bb00fc031807d0206143c90d912b09ea14cc47a88f300024afa311d21b225505269198f8b2d6a0524121803f00c649d447688ef11c64a14432810300f65acc2449347012e04f4144862325760b92432c03f00c6559a0a4d2331f16341446e8063007e01f408196b524ea23b447788e3250a05242449347012e04f4144862302ea02a415982e7082e219448dd5cd0551219614f90b68c4753e4b4981cc8293018c01f807d020648f433893cb24a605d407894f903625a4c2f9811f039a0744535868b0d0a1a4c20b842115722aec55e85fb0e7a49444ab89531236219431196c1029134167c584cd27964c1c031803f00fa03c40d880ad1a0a217e01f806310be054c24892249f174294b5a84cb2d665af434b8f8b22a55b0e25c84b5234153e62569347027a53e28a9d6bf22a6468483a918f09725b028a9c4b5209a00f4a4090ea9f17018c01f807d0206132c1c182b324a605d49e493b305a208e490d967b00f2134c47688ef11c64a14a7c813d01260a24173841722a605047c556bd89965acc9ee93c9007e018c229808f2d7a09dc4cf807b2d7e1cd4391898319f214244d2897d0a422682b5ec4cb015a4f749e4803f00c601f4b5e8d05ad7e341425a8cf1140d341608c834719023414b60c03d29015afe01f84ad268e025c0b882a8ad7b132c0569253279200fc0318453011e486cb0f8d050e6a1c8c4c184f50a122682b5dc4cb27924f7413956b7899a5adab5ad6b50e195ae60b58092ad6f11c4ac042098412084401a848b012d5ad6266845308e25ace01f8063011e56044ce8982ad5f0c2c18787230e66191c11156ab8082044405c80dca9bb046418e94dcad4f252cb52c3e525d95a763c88a8ead2b52047465665a4ca37fa139c27304ca0d1a919d2331c854d5e906921d11d253c28a5c1ed0086548c1118289229548ce7198e39096a134c47388c3241a48cc70d527182aa04e2919ce05246609dc0218e39096a134c47381b32d564d5c93896652d39587eb46885f2d2949c622292331c7212d4b55827726ae07b4b538e4505a25abc2048401099656546f6967f1c7a49c43875357856612d426988e71186495c02182cb059a2fb4b5983212d4a4d5c01780b904460d1c30781192c3e1152b59c9491c6a105c575535797da0c84b528ba5290a4d5ab55ce3928f25aac92f84cb2d5d5ac6287966cad5f12d426988e5119a11147228e3f0d3e4c8cb2180011bda52049328e3cad5751e471c84b509a6239c0d9923304ee010cb5396ab2d395ab644f887d04bd5a767228e35055a0a3cb4e56ab896a134c47381b32ccb391419095292cca088ab53c175096a134c477928511d223dc4739257005e0c3c0f685e32d4e38d420b968b245e07446f6813d02065a8c53b56a9801a4c8ab53c04306425a94b1b9485174a038c1a3810309da06ac299850f1c7d5a9609e815502de37b49eb8e3cad470c7c5d240af851e02bab4dc03d298d48ce71992332d3638ac73a94b7a41a12d4a5b5233a466390422984711c7212d44a594c711ca0004466926f096a11ac285806317da391499189b505960b3471f83470352040608880b9020148ce720861908a611c471c84b5298e00044a588e5119a12d4236865311ce230c22a846b24de23b4420806317da3914991851f136a477c71f8681035206ac1219233068d5a861908640ad3f05f4b45569dab4e0882b4dce1b0c3200f414694c7090230dab4cc3e5241951be906803d0c420a3490e946f186d5a5e34f8c36ad2b58140d856938ba225fab48c4ed08a95a3e20082d0ad1b010c03181a92d19217e021806310be29da43ac04304e621d2b46c85f068d5a2e09f922e8fd30a3c3f4563189960694b18813aad0f14fcb4356898c4226b2a2bc1d311fe15aa9a7c69f28ad0f6605a8153095a153ca2483d9269d5a1e0a08564ad0b02ec024808f0916123401a944103da29dab41c2cd0356477a450c44511415a0621085d3039d59fe045853f283a59f6a5488e4acf70a7ca94422784ce089ab3cc0bf027559de0ad96758a9e161ab39d64311c959c60ac82a88ccb1994919566f8f121b12b36c17d0a821672445c88b05d52416a8987bb1209222e0d9888aacd702ec0a980dcacd302ec0aa8ba4ac87022cb2155958aaa5652b33c621051a1b029dcd3b909455996307828926a55606031803f24a656041c1566382a6565ab30cfe1152242b20d1c54f03454e0e2a79382acbf407c8bf8a911b65086e04780630086260a107c21b041d4c4e00d9312acbb09b418f821ea633014c98c8576a7bb01a49ee565b8ede1dcc0cd85bcacb310bc1f146c989561b2436a565789c21422b2ac4b909ad594e16381990151594625c84b7238936be25c84b51b5d593e08a86eca03712e425a901aa06f170c2ed9036ac9b018c02084710101592e25f9482ac9312d49ffc05727fd24a605d89292279591eafb94ecac8b12dcb21c54110b9590602b926eac7f))) (q (ReplayFast.packedGroup 6 0x42bc1f690e281ef018c96e827704ca486c04793b327920b4411c967b215e10e407b8417132e033224bcfe707061224aaf90af007e025c14484cb0022438c90d83ed8d3e437448290da85c7438c0d490448413004438641a98d3e256207bd0af0872105c4b88a528023114c00881a9099a4f2c0569307007e018c047921b04120b8c245849101ee32ec4cf83ec81ef00fc19880f71fae553a171c03f12350826031849702224b720d4cfe7193a00440569307099a00fc0d4820902a602ec53b8093290a0aa2104c8dd22a658120d4d21b28f20acc64e84cd279602b4983803f00c6023c42f84972c3e03dc12182090c8258dc276813d02d642bc14784170352186422a8ba305c506a68d891a9256e3eaa008cfe7276613349e580ad260e00fc90d81a902ea018c64e968d068e046403e8243208a3d9c86d828d0ec614fc0a08011024e464c9064fcf81163f3a81ac1192d453f3e2a0931f2cd92b260618e3a90cb00148f1951482934384061d2330292030c4328fde92f314fca544865818611145648865203625e495f90351f9e3f547ed92b90a1e1724a5e869f2a5e044447385f31fa6146c9ddca21293d40d69068959243a1a7c47494bd20694afe22293b324364afc4ac869f1fe14afe7ed8f3b1fa6022c2ea853f2b7d4ae67ea8fdb1e76494634f9643248b2394a5e497980c600fc03e845300fe11c413588651592491416889792795491601f838312f3122448d48659592030c2669307015a4f2c43280f118ba281a432d6bf260e13349e58979015a00fc0318453011e01f413e8865197603dc7eb81f1006a122c48d4fd78e621c7c28486412d5605ac91c4cbb807e06c41a3815309224d1a432c063007e01f4b5f845310ca0c4418587350e4614240704ac9818600fc0318453088a23cc65d901b1fae0314132894d2436452c2448495014e4d1caaf9441027a2b228a5c063279623741688153066e5a149a3494d867a4eea062c063011e132c9d993c927ba494c6d6921b018a05d41689523066e0a2414f894d0c1e3fc479e8fe11fd21a7c9a98143002624c27ebc445257a0e0c09e84890996557c90d815315933fac7f88f3d1fc23fa429d808b159132ee983845300c600fc47980f1099a4f2c0568cbb18ba0d1a65dc45300c600fc08c88f298df23243c486c692f31334229847118ba5602479c07f25ba11c23b1c621240d1c5631086191fad188ea67920c892f133498380ad10be2372114c4f51439030e9228229007e018c222808f0c464ae495d80c311e6125c38a8cbb11ce239408c88c3241a41648298c6f20ae41740a980bb0a76044428792bd0f3e52a428d89788e2b00fc256952f012e0a2495f4497807e018c0479479260e03c40d8815301760464b5d40c380c651dc061833d068203c492840c3a57651dc13b84450186486c65d88e711ca06cc24b93cb080e1254a208d052142590c7af449780c6023c06282d11a0a452a132c32f0e29030e28d92bb28ee099401f8063011e4af41c180a90912124c24a8497012e260c1448d052436054c06780c301a2033465d81b109d608340f788e70806102c0d986c30f5e1eb439b86930ec551de2669307015a4f2c0789476a57308a49228623007e018c04784cb27924f741c194f92ce20b44682823925720a2404980970916033295cd03d007a4ae2b59c3a724855a5e3109696ace300fc03180ad02320d1c248891b9236025aa7cc277247a00fc3459673129b132c1c1925327ba4f2401f8063011e2534b464623807e018c22984710c4609948f994d3a8f21c32132d23d007e018c04782650912124c9a380970186084a132d23d04ca00fc9e59253293251de42f81b08c4748f401f806309960e0c8f9921b0c45491601f806308a601fcab3847098df4aec82c90531e962a262e894ed0a1e2394470966c91e700fc9e58489099a4d1c04b82892ce24afa432c4cb27924f744cf422980c6114c479822910ca49d4a6988e7118648344779285020619c454493cb0912486c9a396930be604f406781d318de2aa2544c8ef250a040c01f8063011e49142448493268e2a24054811901861e7a922c10324a60e0cb5982b300f605d4338803f00da239c47688ef1186238c942920d15125b14a7c80930d165a4c2f98289157229ac34286932ada187c55d8abd28ee49143bf54d3867a0d04078930724a30b440544c6f950e1a4c20b842124862af2544c13d02ea06c40e6815b2d252536062823904452196229886511e508a622988f3007e4ecc1148481096a01e47c589591ea2253490d9070929b05044a64959807a18841468c368453023c031803f2792132c9ee956702060e0c159925302ea5acc03684d311ce23b447788c311c64a1490680af2d8a5ad4b5e94f9018a08a422a887f89ea411a18ac03f18dd08a615982d104520c5414496b929a50c5633882e52ada097c43f8883112e256418a92510d262a22b5ec4d311ce230c906803f00c602b408c834718df1244ae68c6ead6b132cb598063007e4f249ee956700f61a2c1c196b52d795b1621085e703a15af601f8063011e031411181ed05a1031608c803f019e0314b5dd34709161e7ab5ac4cb2d66018c01f93c92ace01ec929868b015a00fcb0f967386160c3c11148f388e223ca95fc445257e483401e8621243a30dc474869f29da44ca95fd05920ba) (q (ReplayFast.packedGroup 6 0x1eeca2b412daad217cc085816b06420a7ca4e800b0076246c46091e3118e0dd446588512c3e13b402b9559230204b447c848d071a481c03b82590b9a14dcb4681d108420b7c9218b50ad1b05d4a208f66825b05f42a0812d06e6042c2e683dd081a0742b38c13f2ce15a160ba9264a6eb05f409f937526e5251e2e39513028a251ab38c17d00e2072c005886f2cbf21849b95375a6ea072a424c8491fcd527601d891b24f201cc038824302065982424c8492b563d9a424cd7d21c221249039044909335f490d803b1092231c465920f10a25274b2f48498076115c48d90af00f2105c09f92a52cbe45fc424884f0216015c46683752752074ab30c16b064259ecb22c02f1749589634f84bf10b94fc634f84bf1145481e01d920d0c420a3412588cb240e21449f853e38a7e4f8ab0fc32102d6012406f80e3020600bc03b82432cf5246e22c84570c1e246aadfc839087d4d3e14787bb269d569e1ff87fca79f49fc9e751938bbe464a1b8c0e51c7503de08e8371155d039600880e501ed560625c90a6aa9f142ca4154f98076531a48ec829045a042448e54f3a902427a072d4f301ca3f7c062909aa9e703946ba5497828a2c82a3bd497118d0e263d48388a61f15042cf4ba380ae12d401d88e711ca23a4b2488c3119a0714a5384592a224c3c03943b989ea1754b1240e587722e8c072946f1f8d40569c0894a877303941dc94771296134c26c80792ad2175480a54779fca4e0647388c3294e23a40e288e5119a12d4a4185212bb14c7e473930d91864a9294ec03b1b2b12d4a404ba39fde03961dc8d9501ca2e8c93a88e711864a94a379046a51b00ec548519388421ecc40d4ba3a63e23a40e2919311ce230c952908a81cb039493a4967a8922e8c144896681cb0ee447481c501ca51bc6ca803b1522410a072cd95077249d401d88e711d221e446181c5294e13b4826824b00ee01cc081800d289205b414480e4a327092c9464d9587724a746ca9193261a51a43fd90eca61b239c47492570366230c0e29381261950f60048972923713b448d53818076116430794a709da012448d84b9088a4e042ee967f24663d848568d4b82a602ec02b8d4aa70300ec54890cea61b00ec47388c308b2183ca5384ed123606cc92b90ed270242e28c9d19324e918360f7860ca327365494e83b911ce23a447781b31186071494294a709da55a401d930d0d3e51241ec82890d8659843d78ba30a922a448c9530d818a435a6cad29d077249d4986803b11ce230ca53845909da183c48d92a511da238c6ca90b0a7fb1bf42fc53818bba48ca986d275018a55a401d88ed11c642b46cac4171b2a02ba8c9d0d123263d9294ec3b9253a4c3498fd4ed29de11fc25a919700f2463c9f1816b028221ac7d0530d91ce230c95290eaa53b0ee4ab4929d0bc601e4268529daad2239c47788c3250a529c27690b7082e0f6408585e303a604fc7b751938ba25a7a7ebc247092d3e2e09f81d29b2b0acc477928511d2071408585e30a32074402994f297830a2417343b997820ee46ab497980923e2a458c08b12f1217e2a493fc87730ee46c2946f1ac10ee66c283b924ea36bc8c988e71162000c7eb929d0366111445185391afe527c29f930d051e365442f8d46a61b1b0c3dd8d76a57f0a3c95cc7bb256f1a7c3614fd791ce464c94e816b088a3f5c6bf48b19162464e6d784ad11ca233447381b3088a4adc000800323260a3c94e86c311461ebc3da85391b1205b42c285e91b024c8c6bd52b7895a239c46181b311ca111422b84ed23260a3c94e8d870d8605b41ec87af0b0e350c29c808b29514a7634f8d86a32755a46bb43b9a4ea36141dc84b51af52b262f4857e8773239c0d992571592000c1dc8d7f0bba464c6bb9233851e1eec8d8c1452539464e2ee844502d63f5c27a9153890a230c92b914b88aa1ae42b14fd79146527c29f8d8110d6350a1dccac9177e001447688e311ce230c2668453088a023c2569569289235dc1448417015e4f3415982431fae1a741dc84ed0a0a115430c8d830c5e299425186fd08e610fc4fe43b9a8920a24ab48d7711ce21840d983b907b21b1c6a187af027e2e8c9b985491b013f5ea2482892ad235dc47381b30d8648443da8d8319771bf46c44ac991da238c47388c3088a115c22c84ed0c1e246c6bb828f082e02bc9e682b304860ee4458d4811afd0ee6307891b1aee239c458804907b205b46a1808b027e2b2435c83b906262e865d08222959323bc94288e703661b0c45187af0a722b225d1c4ad02da161a5d0c02f01c52d26290846895931334256857f0b7e2d240e74a538c1e115248dc049053e05ac19088dd81c600bc112485f834a51023b1c1532701125e2fd930d0cbd0996045964484130a3cad340f781ee38120a4c18d123e20a207bc0111a3a38e4062c03b2875030ea1e88e88023004464f80110186323c65980c506860cfc1a282d100c64af41c180a90996054c0d840c598be031407b8481096a256463a40f789a6239c461920d18d50316a3c82b3007e03147c58078818b134c47688e3015e3e2c64940c397de0046061909d01860524564801105c60824008806325ba125c4a68265243603dc8139013203e12fc27a80c50a36452c2f990210912143c2e083eda44e2e8207bc94d007e099490d80f72296122404b955f0512) (ReplayFast.packedGroup 6 0x3948fc8ca9032a04b403a81a90a7e0b8c4794075a3f2436c84e853f260e13d466088c7119635f49078851007601d48578143291d01d626680ab00a602b4a398165193e327482292f7049610b4a9c8074863b13d4661419599520044072819b025a06541718890832b00440728943195204b48fc819b21b613d429f84cd023e114c0ca815f01260aa466088c7241e327c64e90dd063a17049934cc1a41a4a946b5419581ca00444a1812d0332065466082a92561330603180ad08a6059404a8491138a327cb388470825b0044654894301ca54b4857812d1afa330427a853f02861eec661d48b254933068fc90da995303948704c378986590a4a1c0e51c7523ce2229055224a44449069625118106a683d91ad03524472448c445223e415489284c3112110d6265819b01610ee634f86e286e310d436340e580220dc407280470771224604585410d3e39ea1dcc8f307722244222958323f249448fc88f307722244265943327ba008c0358943254a175490e88e92b02133a4a1c03b225a330c660869f2452057c2468093051230dc310905724fa1fcc3874891808e22444a1881f23f2427a4a1d1f92b0613342299127198e33147be92a509ea175429f88c7241e158c2b287af0f7604f418e91009123066c44892a509ea1754463921d241e23a4914848d1286133c23f84b50ac61ecc88d4891a3f202b4a3984cd1986330497b815f021e36ba1dcc04700760ee444888f3263e22448fc88f328de01b4b5e946911da23944a08ca921cd5af6846897900f253348c84ca98972114c22284cb0336586423982b313323a1ca54870f0fbe14e42f685b8912300ec1dc91f9112212dc26988e71186529c276815f01264b840569473099a329497b810f1952037a448c89123f2439a448c0ad28e613340cd943327ba586401186f12452057c24685bd19f2224427080dc91e723cc852431da8e602b497b810f063a10b406f83df168a0e2a479c04723f223ccb5e803b2d865202b5ed1cf28d24e048c748f3a3f223ccb5dc03b077123ce36b88f3231d5a3627694a6a63f12dc26988e5088a560c8fc931f21da1a7cb218f68ab7b005c00d818f029a56f2b28d20d0c420a44b46531fa63e52ea6d7c0ab0046036c1af81e099530c7c18e82a897470c7c06f48f3807654d44a5824b174503960088371008e32a447980e51b5e59428a9c81f1b0136beac18daf22a55a6667c85bcaca347e465488f31afe03962229337007e300cac180e524a3494440f8f7d2266583e2ea960ea4a3449cb288f7b24a244b2072c03f2b06039499b8445103e17547b590f52c1f22c46b4c4b92835039601f9583180635a42298445297a239c47288c3241a03940458541295243b2072c0e51ea935a6601933708a6471434f895901ca421a654cd8518064cdc22990eb21e613d4a5d88e71186115c01e80e5209923ce47990a51aea300c654881f213d32a699b90a091e7583c4798ca9002e0124a198d811ac25a64a5e4ca991e635a465456b5a97a503c9914ca9ab0632a48a9c4451a86175427a808b0a7e133c473915311455aa68d184ce9ad3120425a89591ad132a68fc8d7e91e732a440f8c03194632a46018ca5096e02b4a398453022623cc2e484cf11ce230c9069046995351cc0568063266e00fc98381952d5232a46539670ad47133c47388c3241a4122b38c113133e01f2b07cd8500c600fc601930702ea0654b38960f2d46170c25b9473099e239447095e90a1e5aa467a899f2c9d5aa6229806308e22712b51d33721e5583e0319337015a51cc2298d072386044c1a388f300fa422c13e960f239135a603c8d692a5b0a7ca9656958ee61dbc2db568d8f7631bab38c4912451583e976921d2c1e43aaa4ec99f0226021292ad4811c990dc61b88e32a29f195c33e4e7b914e48321b8c371007639ec1dc8e3c9cf70dc40089671097212d425b8e731cf2066c8a788bf293a495473d567186e238e4a66d38109a5527647388c3294e13b447481c50046005c02994cd0206058c06e514f899a39cc0cd85eb0a92453c8ef52438f76050c2b348f9917238fa1b8c3711a39207e27a85d5088a52f447388c322a6115c001949e85ab207c16a437180224cdc47c924306e25272b17c8c308a9527671f8e3d1c3652f42e484f512b2454c473537591d252f2921c01100c6114c0b1964f138a045402088f326ea490c188830b01b54dd619983430d2e0a02921c011022a018c4e2964f02c64cdc921827d04d620dc05481e107f6267c080935d2d55490e229847091e7018c02188f296a3010c08d962e928f468c363491b87f610ea47cc011266e3a4c25b83711c5a00f4b4a83711c5a00f400893371d2623e472e828b1236239c47288791186233422b84ed02c6593c08a80df04860c4c0ff96a91ced246e99b94bd1d2523e601e93371d26305c60d8169297a239c46192ed08ae3a64276964f022a5aac13e826b133e20dc21381e086e30044096c45301cb010c031811511e5004600880e506e204b484e484f88b2212690f86c4825b04b47f343d9919a5672096c8491afa4384903904507b2437409690af082e042c4a390da87b3437409690af082e011c01d816d11f2212c427886111860dd422b84ed07b24dd47b348f98216437409690af082e00ecb3885cd1ece49941ec817509da07446d4845685bf))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c51b803d04860b8c90d8aef16f6343cae98d06946f343467889830c3a195c51b4b7b84f20bd4b1e971895df5c3481c48f585c6486c17a806304f61bb4b02811911ea321464090752df6422c7ec90812c7a48ac2ee909107db146c2f984890a1e0fb247ac27b0dda046408182e324360bd401e88f5230a33fc6809025235658f427a85d9272646ca47ac03d05c6486c17a84b9195e23d46318d070bba51fa47ac03d04f61bb408c96052436010417a80632c7a48ac2f98489012a489c09e80cf11ea465c80c93c1231d23d613d96050a3647dc90d82f50d2643cc01e88f529da174447388c308b224a62878aef03fa2dea47ad02f0b8614eca4442e38f323914171964f00c62714229971085c70bd422988f52c9a090c4948e251d063a041718e6f007a5722494c45311ea593413c8243125233045f48be51c46380c715963d0cae18647148e5d8cfa53b447dc8fb11d13306b8984cb27ba5c8a494c45311ea593413c82f51c5a305c60d963d2c5123d617a844504f61bb4b028103023233047128c0518023a0c73793971c1a00f4b1e869f241a122424a8e7f11821734287894311ea37dc27684f51cfa055c92896e51251330613d86ed0232040cb0282f50082111425c8e5d1c5a2fa45f28e231c065c9434f963d0bc6122424a8e29099e143c40f88e91f9e389c47b8deb0a6602ec0ab84ed01c6161c66095929cbb12e413d9605007a3974b9184cb2e25397613d86ed0232040cb0282f500c6305c60d8e151cee58f491585e31d26122428788f509da13d474696e51cba1e7c9a68dfe8f3f143c0be966d0a8204fc485890d10c223443cf812692570e0c01f8063048609e4176809720961244b38922b1256195c63a5729852a1a2c10f57279fe253b487a571f9fc23fa40ac88b11e795c7626593dcabdf00f4af75719807a3fbc87b971d21e548e62f19238abdb57b490656299c2a3a4cb148e98ad2f00f4b4b5713a41a48744748e0529da38fa17ac06305ea114cb8c89c4a9332f745ed8346a61f2fbc5f6834685eb0bd4a4a84532e2609ec238804100c602aca4c97229c332f942cfc0432db90bd6a4a845300c61e6425984cb0e0a593470c826f1c5e38947018e2929da1c1c17a88ed11ca02a44a088e102ea167a70cc4530e0a593413482790486018c04784930082260ca4a84cb09661e6438382f5015200f470c8e851d0239bc30e95c89c3305d470c88e711ca230c47092ed1c26304c74d8e911d3a174453b87e1261e5c7a2cfce2b1c46380c7148e310cae17443f086e1090a167a9cbc383058e30146009396ae4b0e0c1638be917ca4e5ab91c383058e2fbc5f69396ae43143c7e755d38bba574ab63c36b125d58a6976921d2c5138662678e1929da179c74b4e199c325b1c708571f807a37f46f48e011bf637dcb8ec5d12ba55c6e72d813f1c255c66b88964eae2f10dc2f781eaae2b143c2345399ac0a4e62053c495014e04eab89c4530e0a5932b88c27b08e15c3e267903720565b1c819570d9fb2187481d95c920315c2e09d8135029e33a2b84c11100fd5c1e229964c82bb1f440ae51c78bba471ab82c5df234d5c0e1d38b0eadcf42bcb7386210d821b1c34f87bb2359237619088dcae034794a6448dd809a2372b7fd3f902715bf61eb80e0a5d70174975426d898e4b5a131c26d04c60d1a4aec17912ba545246ec45908ae183c27688dcadf713d484543e587ca4bb2364c45908ae183c27686c8adf312d4268479f80164c8a11ec79f047a0d1a961d2c301b9578e2a481632bc55af624f858688530454b5e8428adef1edc2b556f58176052c06d43c38786038aa96c1152a590f961f294e0ac47588c22c45199196214428c56f38fa212ac36a56f18e521422b77c7d10d915bb60c193d4a6cf0104040936701095bae2358061107d5b3eb6791a32ca95ba628e94e4adcf1c2484190af2d9e4212b72c16f19815b8eb1e84cb06620cb49cb56e182ea04cab6fc15522795b76185830f04395b6e9eb8eeaadb305d49ea5073809a59cc012806920e54d369329383269a4942072c30b01c95b5e25d94c68ccb01ac33256d5986e2392630c69f18c15b4e2ad84a2ada3412461b8f48ac9359244a556cf8f6a4adab66c8ed28d15b2e310884e931b10bc4c656c9a86658641788576ad8f173c26756c5a70251a2b61c7b3256d121e243920f0ad15afe4588930ad7b405c8ec567d8d3e1afa96bc05525ad59d629d8562ace3188430c904aacd309e49955645acfa51a2ac0c3212b0156f6017801d01c556ce2768cf3808233caac1c4850ac55606b22952899e7058c6795539822a021a637c62118de4832a96c4710109523e14995fa92eb01344ba547da8fa134a9c3c85711a22ba2993c4f521b5103e3d9840ea63f1d9c3b486e082bb153c0ae8584a5f30c84b344b5d80ae2d72928c1572ce948e697683e52a39449608085150e421384b55864102c248e288dc16f2d5544062e696b09983122424a84cb249233042c3507f8a3a4e1a73dc24325f1331e2e395b2998b018c8f34cc380c62d4499a437986f22b02660c7cb0bed32a60b18582928712f4b2148f384b247ea448c42103a50ee622881ef00690b8e310861920fd06a615984b9077106560b4858281cb0d7c1a34075809254b2008c07501ca00444a18f67025b56f4ac140759286011c00889430116) (ReplayFast.packedGroup 6 0x173485781530f3e3eba179c8eb2979029e179806305da5b8c0ea80a70dda046407a9635180217cc2e4954485e71e6413490e285db09a4162c2290f324322134c22900c6023c1348c9504f31134022898284d308a403180412dc6075413c921b292a0fb413490bd2566571c520813d05120b1486890d51fca53b4473925703664d4c307950909da4bcc4d19070858b404c8c0917f230a42bc34f890484d309e4a4a921b03aa5b8c031826909524accae38a412b9a054c14482c5015205d417682f312fe124487984bf088e133c47388e5036622c49a991c10c36421a248cfb91eae3eeca8e861b14390bce03192b302a6571c25f8447292a0bcc25990391e8a1a7c0458aee85e7018c25495cd2b8e12fca4a921b2d260bcc0458541092212cc3cf91548923111ca76962511c90bce959815300c6571ca4a82f309663efa179ca41051212a4a7688e703664d4c3079509244e0bec37642eda1ba3f9c25f849112550b8e959804100fe0344a8542c5858a0b1c176939884d312fc13c949524360754b7180410452018c3cc82f316f609a495e9217015205ac2449395012e0a2439490c523ee09ec37680cf01a21c243458693218e0b8c89f96cf22f10b8e2f982e311e90bce0a98b7b257909e60ea8ba71c710756b71804100c6594cb2782f312b609e40ea9124974f2e9cb718e3e974f2e9c5ef84bf121a12cc51acdf71c1a05f451a490d80c6571c7098e811bfa1744287817d0f3e59b472d890b121a2184468932300165454745850329ba2eaa630c2c5058e4e625d5c0630a0605bc5d596ab245531162f995449757140cb724ba797be018c02080bb089a023c01a80a70dda0464b02922b2b8e1e643289633174e300487886571fd617cc86e969315752e9e03195c70f321134020808f017600d43289633014e1bb4b02811901ea48ac60085f3188a195c5d384b3203e143c2e08baa974f195c2e68ba68923436c29d8490988b3fb42f9954721bd300624485032dca4d325f2c2291be6398c704806316f6485c05484cb02ea399c2a09205121e23aca764bdf845238da394c6710cae11c439448f59f9a3d3c47a905e84d312fc8b091650d3e2f7a053c26904f20104031808f017629dcb1a80a90926125405382c7006a44f40f881550e5633a25efc44720123e3c2e69720974f143c5d54b7b8082018c16282c7273209ec4ad84712e112d8e2598fea95df52f447388e5293e590c816952f1e8924ae857892b1f5528de2598e3e946b15042484929802623f2394c081050e0bec5b144b3862a4cf2248c50f240a4b94997431591a24dd217ac00128c50b8e45b850f12522ea207ac0f50a3508a60318799008208a413782f5062a32e41719706862b307c248893c85c708a417a938902320444031932904de1e64915963d05c61ca42598489291e24f472f8e851cf2385c74a88f51c010bd611491eb08a611c4114938904de47ac17a92df019e5ca217ac22900c64ca4137804105ea28d45f78314946b07cc60b8c0117be3864b3985e309720a2430784cf143b468c9a9431584524e2408c8063265209bc9c2963d09660b8c394948f062a42bc7378e0d1cfe37dc495c5cd0f3d0c5622282f500c608a49948e430d3e0c5471c8e3f1bda38d447ac5e30f3d1ca6114868b23d50c567088de92daa52f2171c229270a124c9c4811902220104031808f271d08a63cc82e30e520c54114904e87db0a64b5c422985c61ca418a8799196e32e411482e30e520c5417a87992e0e09e4b1e90fd241a4874474972721c508a61718729062a486c031879904f61bb4b0281190452420c7ed8c89190e41dc84685dd2c7a48ac27a83ed212508a647a82e30e520c5490d804105ea018c3cc808f0c4208a465c892a8453114c39a87230e6634244c185090c9e08a2495c2e311ea483490e88e911921e2413d86ed02325814394921b0082018c3cc963d2456244c24480972b9a0a2438496e7099e43bcb8748f584f61bb408c810305c61ca418a921b05ea1e6481d91bb1a2634548e7909523421774b1e803d09ea4e4c8ea47298082593c0af92bd05da024a18ac92b05c623d418a82f508a6110c394904492570b8c47a831505ea114c22187292436018c3cc84b92c9a090c13c8287143a132c9ee9633125600040018c692456311463f8c7518fa14fc9e94a1d8d3e111450e904b1f8e4124821861929da195c4738a35293d28768448fd320e2421c30c86571cb91f4e47d867c8e530104af687d3193e1ca23e9c03d00c6124404b828918c232aa394d20d1182188434f921b08a611143cc964d04f20a1cb1e90db21ba25cc86f90cd0cae28d218ac8f505c6486c17a845300c6023c50e8315146e1c6c392872918f2316463e85090bba13d438485f90fa6322c3d98ba6862b486c02084530e6a1c8c3978315130631ec284838d0f7613d43ed8a1e946f287413d86ed0232581447a869f05c6486c0208063245658f42598489012a025cae6815305121c2451b907d20f63f4448290ae946f1a7c2228a372d26133cb6888e4946f3f2cb678fdc943b23d450e8a372bda327a50ec8f50c420b8c90d804105ea114c031808f0e6a1c8c39989830a12193c50e95ed264d28de47a827b0dda0464b0282e30082018c9158489012e0a24b4b48f585ea413417a90e1011e018c17a804111ea114c22187992c9a)) (q (ReplayFast.packedGroup 6 0x32da60bcc8d014e305c5df4c1f814e2efa60bcc8d1cba328ca5d88e724ae0cdc19a832b06723cec60b9513261e011c39483ed1995305e60b81530e52521c6714c1797fa305c06186fb183d3cee72e8ca32976239c461830b294e13b405a80c517f9397618693829c57056c67f4e1982da4b826f4c06304f1344e2aa813a9a1b0cac19c811c9a13047406d4d01854a566267fc54f2c71339606e836301c5300606c8e3895df042c12980769523002400794a88ffb18d435a438181760e049384229828a08a2328d1af0b8e46da176c63d15dd036605380c31aae194402393b101863fbc32880d914820a24254804707da030c25f80a705ae1a7c7f382ed06461b0c36087bb082b183ca1091dc86471e24476949a85db486c7f440d98ca2011c9d880c301b23fbc7f682ed1fc5036632880472762030c7f784150ca2011c1f6921b0186036419187fd15221eec95b82911f8d2a468008c011f951ff690d8323088e24c43c488b111da52ec3fe95ab1e7630047a047fd9faa30048064323a01630047e940d9882a194402393b107da486c06184470dae4b7c49e829502a61224246848f1fd2317c06c860f0646400479f803b15221162191c69f0f761afcb5f8f3c81b309c4b6e808f2cba087c9898577044248ac19180d9077202ac0f6833d2c1a2cdc38484eb0fb22b2439b87fd0f59330632191be9967029c6ab4c8ba80e4ada644c7051fdd2a4645888c08ca3030c70244159fce030e32880c3082a011c9d880a71b0a12fc2238a90990f054c96f4a91808e0fb40538a910bba133c47388e524ae22c46bb95131b0256ac6a14a91a4362a42642c16f0b0d151e452854698fb1edc20d88169523029c6bf490d8c1e5a42328c0c303511056061890c88230a1ca9d865104410e1634f94088187030c02393b107da486c05382d7070a577452082890822105425f94ef11d20714aaa904c882b12a434f94692812239c474860f036607148ee92b728421eecaaa90468823438485792b3027a1ca422384110f763d9c2ec808b0a7e5894a494411a436436a1c2c0c3070a1054208904100723212208d21b008e4ec496f8153218e12fc22390c12cfe3d8a061cc7d1c7612fc0538411094e1c148df86431522321c01c872701863a2a643d4651c552a46053870510a5104671d8411109f51a447288cd2c823902208cc7d1c76321c2088c7b28d223a40e288e5119a015c2239323152200e47168e271c5222c4a938dea882351a447288cd2bae196c32e87692c9623bc94288e70366495c5f58e431c7a38d434f884f0bba05142b386bf0ad62a54288850d0a7a1d242084c8798fa38ec67b863d190a00e470d4c8595220714474946898fb0e1471b4293809a0a4c138832118f910561c290be882310542088a8e9903129c226816f0fa22cb42818cf70d9631fe24a858698fb038c017952898f709c431e948e98eb2cb467b863d08f10e160628c75008e4ec41f6921b08a6111c85790e121b60514176838521be4b7c0a98f67011614fcb1288fd081e1c248724c75818a38ea631c04707d931860e29600980312fc2239697241a0a2414888c1243a3f844749491099e5c7c7f485c3012622c47f580172c663cf25f2d49f2c352f7e14c8a408187030ca0e4bab8bba506a5d3c1a526d658c25bdc1a501612bbe02884a508c52b2626593de951315540d2940a946b1294578805129ee183c31a86bf14ca516a4d1c47912050576255815c925751748d196c2862b0c54ace48d38a922b223f0c4bf0a1e56743f088d3121e166a486c0a71af923d6257829d008e025a475c1a52b291c9e01c8726870b0e1482248d5817649c2427ce350f7638f23ccc53f0282103a1c2d0bf1fce188401e869f0f32011c90d83ed215e0a441c2884e8f33029c90688cb10a24a34691472784a647ea248c7bb21750bb690992ef2c810b163d9967c84d3195c129861b11aa54f2114c7bb0ad5075630286b483533474053c0a703520bb2053c0a703520752053c90d0352029c0318799011e08a425a826904f2577470b88eb2dc638045448e9484d306a41624229845206a43cc80a72bba3a12114c1a904521e648b341a9814e018c99484911936029c9c4826f04d2124447a8cb3097e124405382692bba018cae38c9f17c21c9c60985e3181e195c26784cb11da0e0c4a081a884d309a4248c491121b029c03193288923029c24895dd1c7228d405384912bba023c031827909725b8c51b808f00c609e4b7188eb014e5774ae3890d1d21124611480a7008609bc4958491270a268c730492badba0a545fc4491814e010c031808f270a24ac2448493015224f45f28491273528d60538aef2bba39bc0318aef2b8e023c13c80a72bba3a0447596e3146a39fa577c0a70452335473193851347122449e495b80024c8a495c0a704de318247ad2fd052e190c06b821e91d7029c9c481190222023c0318279089a010c9c7449181764a8a176c7991971029e176849117de029a393cbff00c6571c2598c128923011403195c7089a029c393871b0686023ca4a92b30c9207c4a8480c900690bb605382698452325a053c22900c61e640478269014e09e467240a7814e09a40eac79921ad029e13487992dc643d43cc826905da0114b7181d50922244c0538ff115121e647b8472982a64aca248c9131d0a409c8da83ed2566) (q (ReplayFast.packedGroup 6 0x24a84ac46f24cd4226910889a92bb239c4ae88e497fb12a45fe5081ad4a134a81dc03d0c3a588a80cc0392a1d403625786430dee46fa800c2a328913f7612c950089c313849964fcf90d2062a7e5c24b2a013ee615c946c9e8b134ca0992229e83057c96f4f3f8072546a79dc4b52871397639886489c570a341014e19a55e4c3442a4de9a42a1e049164d13898e4f1a41bc01b25a103861e480e086c30c2c1b088369a1b04540b081e0805b00b4a724d098cae1a7c25f86e29a0714fc2e08189110133fe37884090ff133c61a5825e803b009400e808099db20044038b8a95cb2b9430c861d1c59338e02087dc98c3318442b45818a9e055c2c043818ab20e0266ed32325ca4812668c0450176055c28193a307870f0caea4ccf8b921344a078ae8999b1f1c9994ccb8c1e5422369d5090f0a1b4c2c34cb789921bd43f88712995f15246664cab854a0d6a4aec86123ca2572653c0632c65328e27f84ea993305ac9124c95ac660694475806b2d1e497a648c1a50b711466952803b00aa1462639c08d2a16317691d8c0c98ab1774a0e88e724ae06cc9194c538bf2314621f8a9c8d7317f435c878f25f531369ed931c988f12e4a4d4c2d82b25562613c4ab28212d3603196168c1308ec304866a962b05e49ea46c5a5361b121e1c16f01760f0c9c14881898a143c97394e48ebb203cb59425f862e220412f434d869a0c6a0a4c7690bf60522271c0bb206a024458c8b15168a010c7a184e301ae04441a3827303da088c01a875d1451138e05d8b4526724be428484e32a052c6638d96f0962b1cd4391850887332d341cc8b1916260e4458a4b1987460e5c58c4965809a2592079c0f101e602aa550c80115412bb62a492db15da22fa606c44d094a51aa5edd20317a7509c26c45a9a42e101c05545a18b521684251486380aa05e4431800525ad22462ef8890979f0124a2f43c98ea60f225e6d4612bad049e4308126977f011c90d815f17771c8c39a830b062214240714bb980824822546c15f268106563e88194950b32bc5239345018502660b2809894cf054467f4a618d5612aca354933850201f244dc0a700211cce0a693468e5f0934534459f9246226a23fc08f1bd10c3623f941c84ff13d4b4340c38186291a13cc47f086504ee15086391265030e13f803f011a030c16b8335065609e462e8c99027630b403189832b9e10e419c8c9084f309e464a80c305ae00446168c5d193204ee25d830d0622017426988e523ca4d54050813b0b3d0ce620b899684ff09fc19c827901862efc64a8c69240e32bc327c0472b9d09fe061833905ae0cd4195843918ba324420b827e867309e464a9221177e00ec06182d700223174a8d8c2c84f309e425495cd04f2012c195833906160c440b58d0887db0964a9a427999220fb40618c5d05ae0cd419584390e5e1c8c20b864f04f21f6a327c30d06162a14546839b1541167e0508179188d0fb61f680c318ba0b5c19a832b08720cdc6348c91082e09fc99f828119560934533427f98d20b5c19b832b04fe2efc1258a6687db012c1518ca284f3140c70c40c3991a030c62e8bb904f230b209dc175027509e6399872307da29840468bdb177600fc2cf8bcd00a6017413c898319e231cc327968919a12f3625d91e5014205d49aa8bcd188d167e14a859e979b0c34188813b827615546534bbb97b647945e983ed09762eec5e68055196e28b25ddc3ed14c22f4c606815307da29845e98c0d18aa2eec6138c5100961774195833927c2239c92b816b189a04745e78228981b33246298bbb2566309c6284bdb91ca2f4c53083ed17b6054c6644bdba7c2314a5e9d21b14c30fb41868bdb17a64e0c04884bb180e1774a238c0709760284516805300022ed413c95e117f10fb625d8ccb07da301c52dcc0d14b323949f043ed866a0ce408f81ad011a05e425d872f0e460c3c186830b0622337401f898514b6296401a80530142479447293e107da1f6c5308cce99bb05e425d804719ba2f342ee81410a7e303443688fd039a15940818bce99bb05e425d8a2d23ca2394af94baba3ca2eaa530c39b14c1332e90d8a46981b47948f1895c97732ee45234bd382ea0c341888bd317b6060c09d85551819332619a8339061a0c4409993f92c71328e187830b0c8608925dccc8d18ba030c1868311053a52545dc8c2d1992311c7158ca32846054cb704cc9a85251246514cb7a6aa05d465b4c278bba00ec61393e129f6011c473810311865a346644bb9977212eca248bcd27c2239c472804710c24794acc895d02a62eea65bc30d0622314c6898d02983f00ecaf04c178a4a13425fec46f04f6542c9138084979f13b4664459f84de167a061c0c318b92926a07959c8187323460b80c31492013c0538337066a0cac19c830d06160c445fe84b5181a23aca4c811d1992036c2f184ed0a0604f4603941d0a7e4a22524cc8d192a307c0628c98948f0cdc19a832b06724c3a061cc17191a029c18680c315e6005c5238a4911d62f3c67680c519b929463dd8abe94934ec490d83ed192232bc6518c99188e17740a0853f0f76552cb014a47991a030c5798017014e2efc6468a41053212a49d8872f0e46486c3ed8d0d148e042c65b4a47861a0c2c0858a4714920e6c5284cb7a842293260bcc8d182e0cd419c858b036227fc061cc990186) (ReplayFast.packedGroup 6 0x526ca15c001285551ee2e1853b284951de2569228a8c300e4a1d545f8aaa04d2a2ec5c30a7651ea00ec26f003a0214067821ca8b70a3484b544d876a5102a23d3d5284e252a093c12710a94e2e05e804d02de0c8427e80e28f9b127c3e6938a8d731d0c35c54398b5206c25bac05516e9506e2ea9411a512133a2b6c4cd0ad950368df83778a4e0dda478c7bb254a13d4a3b46e5896a143c2e4859c89330154a5784992405016615c893112761e2402c88f1112623b437282e71016547280ec7bb18dd0bb623782ec909b15dc10f80cf23b115bea9b946d09a63d14122824f11ca479405083f301d256322b6c5750ade15ec42645018a0215b267fc4791551327637c85f88f070dac3c14ba1864201345d04bbfa03a563a5dcc7532b950f3e1e69608825f04bc1e740ff81fe530a487c4ed19951b6624285c129410bce287848509021724179890f0b361b64a5e87e1a81e11a22e5c5cb00ce0194a4e45cb80fe020413581128ae7172c3f043e9897612e46f243378ae61422195c69f098e0fa2142c33706560a14b574a7583b202aa523c4cb0bd6066c70549118cea33fa052cc9d018602945df8a46814b029406145c785a258622cbc5c72bd10fae1558a74814b4b54523405989721a7c49888f1263e24ec44991e505721b9490180a505ce55b41f58a910b2e01643cb95188623247c488862686170c2c1888bb894e31e24b6643a3869e0e8a537c4a9193129b65388a6f0ce629b2a05c89b08fe3352a03c16525654fe62f090a8a7db0fcc074889e982f015425d884b119e239c9118c1708d54e267fd93891ff11eb63d68a2891ab155446a53df8f0a193c22153dd87f60bdc2204e579cae1ecc72953d3891a12241fe83ff0b794f1e0a08dfea77b3a3473286211c4d4ed6719828d1c354e8e01f8092a73720e4389539787fa0fec0544f4589763d12975ce271cca377473892eb1d1d0d6e01f835aa72700fcacc5391808615dc040538f8916127436a4b2b894e119a580c06b015514a629489b286f70fbc1bd4aff96562bfc3398b00965719dc33c8b2aa71b124caae40a980c602a21cfc359073d4e262e385c31fed4e160ef95bea6fb01240494c7f891231fa7a3d37d216e05140a18f46a70717244bf537da16e40bc09f8fb4a46b07bc39b4b29814e3782593cded027e3812592c48f2d792beeb8d8dfc918b2bec46290b695f71edc3da916c82670ff409941ad8ede0ffc0724133835a5bfc0994af9828a0a443dd923495ef147c4d2459187f233a22c6c58d0b222c942cc8b288b2316442c78b268b1b2be457b858d15f54dd628e89a4846b083cb0840d381a656da118c23504614cceadc932526454c9e4a5940f29c9338e29294e4950704546714211810a20dc5418210a627060c2e388818a762202987c6b309454c36237806305c54bee2b2951520fe4e32979c03d2bc14bbeaf092e7800248f2972c50729b14b6e2a6854b275a33da96bc7c70bed29de02e8a7724dd4b4625d817914b302848f28a58a58b00fc04b52ab8306344a1b6c4cd00c602b403f80810b5203cc1b64231846200d2754c1531d5109e627a827929014a8e28785cb0a612d2e5a582bea417023c266920a8b0717bc3e38582a5371774a06941ca51b05e4102c4d3284e4f52100c48f2899001e10280070401337657492ef24191e7e25e879e921705f425e96b119ba242c005965e88ef113423b4d699ad2403a93bc5072a112d0638e8b408c0f181c0f845a78b4e4e52362d25703661b1238ac4530e2a35a481c524d89ea54342b55235a41a3cec463848524ed3cee01e96ca8c1700cc0f887310e56182cb69471f8e621c7c2844d699ad23f6430e90109ad3186430d8fcc99ff07f48254b7580764e4256ec14115ba05e400281cd10e64d220d3c55528821d8c0d38c2d27d9296e25d8a5a8d9b4f6c366931c96b74f54a1396f896a71aac264931c969f063c9304b1d8002531a58bd4a91ad11b2e24a86ca96270ff421d4a77a81e52e250eca1d2a3916de02b8f3a8b6b0b348ef43b58ab2155c8f743b3895e55921d7c5b50b6e154c67f43a987520ecc1da83af16ed0ece1d48b5b07662d3a1d4c3a9075a0e945a9475d859629da1d8c67903fa1d721cfc22b05b248d21cec39d072e0ec41d78b1c873b0e7458983b516e90e761cf839d162d2dce1d8839f16e50e8e3a0924d27790cbe1c883ab07462dd208ec32f06820472938c05d247b4d54a1394eca3fb00e48fe4ced849609648254cd1901233b2666c4a519a119962558ccc84cf099c3324943888e250a81bc5dd206d48ee0a992c48dcb131c3724b9b8bd62e6a916c0bb27690d363a6834c820301940804aeb802e4f0a273c4cb2cb503e607c84e68ae31adc575456d8ae215b2915c61f2555489e048937c8d97113436552138f46128a432c1790bb213d429f92910866219447e520981764ed42714991808a18f413b8465043e035c4c85205852a51225d5c4b5175625828fdd1e516292e6e2a48b9aa3ef2334b7441378e66064c0a6855509124dac09b51eb8176054c2aa81750269478e0ba9440a3bb163c8594ccf8976333a8dbc4c50112479442e800f26a9084604288372656084406d5179899a02b4a3992f6a2c3111cb1251558bda1c4a89fc4d509da4a224bdc06312f64cd2892c68d247923ee126894b0c3623ec8a750ef82a6)))) (q (q (ReplayFast.packedGroup 6 0xc4ac3812f101a070c09e81b9093600c40ec81df026a26144dd897d02420c5c4c9412181d20ffc182879307420fbc1bd81211156162c06a95a7167e1bc44d7822f1315070e0e181dd13010d361fc835f077610ea18bc3ff1461039e07389b70a5e04ba12ec49d09360cfc1fc87ac81cf0e540de8a1b087a28541ca81bd025e200c0738a1307922832073c12f10060e541b58767089e284c90c86710d061a5450b89cf045a4c5c4f78303069607f412e8a0f19f256242d380e7137a270c1a683f723d909760fe834b045a04bc4018a130e861e3426d83c5108a220c290831704ba26f41c682d727090f162fd8767124a1c644568303060a27a44f789f705ee0eec48d4395868628ac4fe4343825e0d0c3ef8805101e28ac50d4343881a04bc4548a4507aa28fc23b8a39068619c4339866707290d0e4548a45025e0f54400840d147e0d5423b8a3906861694511844d0aea1bc4284848b124a220c293851f08e2270450f869701ae0f144f981fd291115d64548a45025e0f54400840d147e0d5423b8a3906861694511844d0f4e27e4293851f08e611c44e08a1f00da1a1434b80d7072a0f142ba89f28a131b5c37886eb09160e54117892c88ef04bc20683d506861134a8a43d591521a2450d868f08ed0f2600f803117720f2428483d48d1322a43a988a9148a1a2451e89451436071c4f98a390066007c4ea822312211a2634186668aeb19d4116838f04bd10f62ba92470d1210f22bac6d114751426226844f0aea1422454ca2f115204ba23bd30f08ed278e0718bb901b5203e4f1880f10122912514c76f0f360294514473faba21cfa51dc451089a1d443448646879f00cc00f83cf044928be515899c942b2854515c44d0d2611c22d2c44f0b491d4e3498a1a8a131d4c2844a199772038a501c5ad0e7d199e228866693d7009c2498a7493cf1a4c4ce4801900228fc4098a2e866f1d6419b49e39486201451f49d39dca543c84c49cd8d2e2672454c80f1365204603e84729003203c4088a2a8ccf1bac33345a58b4a14523b8c76f0f3628a2326c9e30ce6277a2bcc49d0926157c1b393dd0de914be40089b2891727ac4f343c5878a275221ec451089a00cc00f94750ea219321e7d24704390e561ca8a3c878b273440789d2872b28ec4078a02868727f450c880f14350ce6285936a85df113c4d9852f0a4625f4a7f89a4838700cc00f80270062561a097c12f1c8d025e245801f012d04be00f833921524ec419c90a9091624f419c90a905de5554245801f012e025414c90bb038604bc1ca8993132e0f3c21e898f27860e6c3ec89b683872614aaa833921520d0c245801f012e0a6485d8095078a265c0df81c312fa0f5e067898e878b122c00f82fd012d070e4c28033003e009c01881c3074e561c2bc89b6872b122c00f8095025e264c1ca838f136e263c3ec959302b622a2177c48b003e009c24980ab242e025c04a82ef078a0a644cb899321760e544db816d0fb10d0eaaa8ff28673555419c8ff2859f1dc419f83430ede0b3a19cc33921760f5c4cb83db8916007c04b83d101290f5e9f682d70e260ce485d848b089a007c04b80952abe26741ed83d72a921a5c34989b7131e26b44c383b113650ce616b9555071a0ce29f6d55505ae193c9f64339887e0ce29f6c43f067242ea43ed3ed10fa0972adbc68b1339555624592292aaa4ebc00f80271a5e55e608a9566aadb090c081807caaab11340369554aabb1134aaac47313394ebe4ce844d08e14c3e00f80272af114a62949586a1df132c0478553261d085e02090ee8417082c10b8034a4b30cc492c4b65a75e14ca581cb032e062c1a5afcb6116be148c5b24bb382de2eca8dec5eb2379551e90e88e92df11e7e2e6879eaa8b258c648553d8c72390292dc961284e51a244cc53b0b8a22623c1c82b0f051f5e0d992570bb61eccac192c8887b22a421e44bf897e496a193c5fb10ee22d4193892c8af715ec3eb455f86ce0bfc2af4b9990021e345cc439f8cf20e7a4f6c29f0f091e863d087da93d727b440789ea90eb21d40179034992315542658c90aa7715ec59843c5878a04ba108c041042154a60ed8a0885f30d9c17c843887970d7c1e5843895c3486457046e7a4261b9a241c515020104860908482a6df4dbc058474ba3da1d1a12fc74b03fa097aa92c03d28f954661af83cb0875545634584708e2f1824335845100690d460aa948484c312ec4ae84d484570f9c115835104c118ae2ef96f684ab13f428282548c4b189438b862aaa1f0ae486453b9a76a390a91ac39b160548562ed96a925a50dc629f814305220dc42b347c98f920c8415095248b0f15343ce858697670c84ade89648f871f0c3e792fd0c8613fc91a896486ff1cdc1bf83de957f2afc55e880f15391e0690a878129ed003e8f2869f10ba003c9014bb189f629949dc4b8d97622ecc4078b8caa1b2994a81c4fb24fe2e7aa7dc331065a06d2a77d6fd01b90f0e02784a50a060f0aa6ed3db16a55366a378eb8a9871a3404054b9807657e24b2c2a112c952a63e187cf1451527624286be90f700ec43d4499849600e424c549982e25bba92ec15905321e123eac79d0fa922b611786df1259120e1f7925d0316120c456549387fa06d2a44c22b05ba0972261c53b098650da2fec7430f1e17f438c4a5989762962a3fc4bb2bc2) (q (ReplayFast.packedGroup 6 0x1b437b85a50b4e252c12c88ed11ca23a442088cd038a520ca0680768b4f01b48068fc88b4b01b4806904a8adf145c2b78fe48af312d42bc456f8ade1bdc2d285a71b2a3fd22d3c3ed1b2a403a2d2d00b2c9240b228bcfe50a2e167e01c953504963f7a2bcd59f23f9145e2af84af1fca015c03685170af2518c660904a8af333047ed45179fd212d428b82a31f8d145e31b950909da1e1409e85d50a2e50422bad2792695157e2af856f80763f8a2afcfe31fca365425a94cd201514be3dd86c303825aa2294c055097600e42b743a78d8e001c1d382ea8a2f054c29f8f3c8a1303647f242218442087c0f787610e6d0c26484888e860f0c1c184883c893b05b4a24808d0a9e0c921b8c7bb06e1126e276951e861b1ecc24d84ed061a1b0c240848509aa4a042b1430d926e1e2490788ed061a158a24dd5090c1e251c9354493a4f24832245d10900223bea192c01f0176011c3b18135245a06d4a7d80f101f64ce419280da88ef20144048aca88db17642368ecb208a12d426888e5119a11dc7a481532b564124991800129024acc8204477803e41142ec84b509a2239447088e724ae11b47658447011a31ac634808b0a7e05041a188a32522159c2b290490d3a410427684cb0952542425193db209a1eec537903e88db411421ec43d11ae05d40bc8451a092510c7a4444f8e523d22226c1750306517c824443d80ba296221dd427255508fe25595f1269908ee00f823b047e00d21ffc01f0f4a484c34c43fb8c361f4c4a543ef896a53d21edc4470a76493a1e9c24d296618646b343c997e20ec6a239327298a03b41d843bb87ea2d2a1d8c3f32b190eb61a483c887572dc45b78675165d0e7e053910286f70a3c82f43598522516a1a5c9d323d1016634f80590d810cde25a895529910c5e2e18b5a85ff12d4b7c940f08d90bde8ce90391e6a474493891b885df00ec7a242d591ca252a12fc4d3285651f211bd41f1ead07f6198927a83bf354c6de8d5f14b634fa097c971215d025e0ac8d0081030cfc22040318696097a013c45b243e599a00fca2f004e007c4ce4027812e00c200fc44d08e2007c01384732ace56240ef4031806204bc04088270755077e4d98af7134100c601881fd132e077c4d541fd81021d3c0fe89aa844b0a3c7f741fd8062265c040880b145226ea0efc813136500ce199833f087100c6040882f0102029401887590ee226ec11280331355025e040844d089e0cda019c081089a113c19b8031934200cc00f80270062025c0ef958701021e6c3b78451089e029439b874f05dd077e0408097104a2694517851f1365025e4dd808108a2113404b87570d9e56dc323409783fa08944d58a2f1366025c22689ad133a19e40ef898b046e22b41d689ae846f077c4c58a2f1366025c4d68081124a220c1cf852d131225f417e83d32709077e0fe8a2f13660bdc1fd81df0a5a25f2112c12f0102201c4d989e7062d07f60408033003e009c0188831105614a204bc987012e020417f882f133a1a5c3884097930e020422880a5046e20bc5058579025e26cc0fe80970ee107f64dd938d100e492c4f589aa812f02043ad87570e36282c17f8451046e0294019801f05aa281440e86d7071a0f6c1e994a9044a4ee44f089d913ae277c326834f045e0dec2cf892c810326dc04b83bb003e009caae807d010201b4ac483b106b220cc41a83ef0d26016c334873908764dd44e88a2713e22804116867503fa0ffa21dc3bb003e009caae807d01020d64349957b13410ffe1d38cf086b30d644d943d7aabe425a1d8c3bb003e009caae8081135e11341d6c68508e10d661ac83bb2aba00cc018801f004e561c03e95890a4626921acc3bb003e009caae807d2b12025c040844d10725454238867107fe265c04b89b706b20eec00f80272aba01f44d289ad075a0ec41eb8980875b0eb43ff873b0efe254c48c882113762e6429389a112fa0e8c06b898e88533dec3cf912687ff0eec4c341df83be47c21f7c751003e009c040807d0d1e19a21eac66900f90f3e84e82b91dd10f261d38746878b33e407e85b8877727349d743ab8066007c013803105de561a1d0c49f28a90e6e1858428872b0a94a4c437b8e9a0c621b5c4af2b590da60538d76869b0eac5b94343897a440219ac0472cd5099e1658266862f1d3c3c142d587fe0b5208bc1171b5d097634f922a848301ac83941dd88de26420edc14110c9075e25286d2838717a457641bd83723002090c44727e1039e5339240812f26dc0978121012e00cc00f8027006226cc4069586812f070c04b81bd06d24f744ce94db004e00cc22684710d0a090423985f7089e53fc05280e713761dbc1ff85ad02020d1a0dec99d0386025c226801f004e06f42af8810837b039c4dd4121838606f44ce40e183123cf204bc1c30242025c0ee83c90062007c0ef80dc812f0484073849b089e124c04b833d066a0ffc1fe83f904ba109c51989fb139616e43aa851713ea28941cd91dc812f0384090836b0876007c018809707a254644f1409782c2039c09080e1087a4e3c04b931707c1025e04b8031069a0f3c9dc89e50e7e0c5a070c42f02420dac019801f006210f417e82ff177e0384090843d085e00cc17e82ff177e075c0ed8121003e00c450c81e283870d0c4cb41218686265c09789b3101a039c019801f004e) (ReplayFast.packedGroup 6 0x14fc2d086f91fe516863db85db0757552ca7043778c32251c26942d98a7e3f847f781430f76252c47388e524ae15a48fb856684e73cf416c801f00ba12d435584af011a030c62f8fe3062e3fac26484a30aa2154c37b8fed21024c9c1f794c51f8e142c32982b3054618cc37a86f90b5e1fdc2d08ff3020209cc2ed83aa862f062418b42d99e7a007c1449393027a017425a86ab095e02340618c5f1fc20a2c7e384d3264e0fbca6288e50a16194c15982d905b6479449f93d51fd605d426481010dea1be43fb85a1087e3fcc13985db16690b8eb608eb882631eec26988e70baa55da038c00b20363aec7f88fe51fbe5c044b0400b80e232cc90d837714de007c00584cd09ba51e4983837709524acc04682e3026233ba171c00b099a13749e58377148202b404680c305c60aa462f85ad803e018c9fa939885c7007c00583770952482c29c922109ba018c171846f099a4f2c98392b3027a02b404680c31fca317c7f484b5273217541409411066213b40d885a7a9ba54221d3c61b049a0e9a2a3c01f2a5e13349e58063007e4c1c056808d244229840d8833101e61bdc499437789ba00fc2a395cf06ed157e00f9307095e482c09893468a8f002c26e855f0a8e002c26e94790abe00fc031857588e247ca2afd0891fc5151e28b84af06ed145e96286f705510e3e30d837080170e3c00584dd1fca486c9598a410d6e3fc428b8ca702b20aa484a8b631fd9145e79e84472c1e3fa226ec0711aad0e3e00586b706ef00447f141ff89ea1754219400ba436002c1bb412b8a761b92005d2b3027a2904144804b00e2355c7f28fdf1fde3fc47f4933f2442573c7f68fc71fc209344a5946311ce23b400680010016218443c88e303fe0bac1c7812b0b710dde90d901b00e2355c7f18fe921125b047e342bb803e2bc425284cd011e118c23086350ada14045d840719fca0ddca0c8fed00e23812127cccf1fd509163da958b129507d628b81d78072015c22388e5060e048e47285ff119a1da4aeb40eb999e40aa038c1d70dfe486c2ba837700723f9402b84b5088e157c09181f528d2322c1c29535179a239c47288e90e86184c122824f0ed223340e2948300e203ac75d808928da048418382bd09ba5a720fad419096a40c46328c670c8e3b22091c03900ae12d42238ff10d3e51a4a9a8bcd11ce23944748245049e07ec0fa87690366479446681c50d7e520c03880eb1d760224a3693d50242005418382bd09ba048c2ca87910576151a2bac5750b5a38542d386fb03ad169e1bb8fe51fe21c9c7f645758b5a0ddc01c81d71fca15d497f941720710aee0448039096a111c47388e523ca23348f493d52bae520ca9a82bb0db60af4076824f114625cc2d345758b5a0ddc01c81f31fca193480890390e2a15d422c464d91ea075a323d49b0bff022401c8057096a111c47388e511d2479446681c523d24f54aeb948300e608bc1f980ed049e0ca44528869124a197c2ff88a3293e14fc0c545b98e523cf22d6cc8903ad169e194853f1f9d0dde1bb8e048b4b01b4429459fa6c216f21bbc1d71f8e57741bb425b8c1e451ca2383f3179a196402b9463129623a40e288ed10821da41d882c104b6221403b80d50d0115be23c950a8abf075c284c5091fe10d5e5e6822f2a6a3d141ab887c86ef3f8c2cf855f0ade3f9425a83771c2a531c70943778abe15bc0eb82d71fca1adc1bb459f9fc63f94b62855f03ae1bfc70b455fa436157a28bc4b529350dde25a95f928fa252cb248bcd2a6a17ec3a488e9045a0714a2783572bb1075e0eb8fde84331524a2541d79fca56a47f285170b3e12d40eb8e03129623b447288e9108223340e2948326f6384c12c807706ee33da104c5270d01075e28b8fe503ae167c10c85a52ad2015c036894b28c6239c0d985a726f6401410493ee8b4f4dec81c45a5896a3f644a5869f11ce23940d988cd2906143c28189670a923f5210ccfe50a2e167c4a588e9038a16942d3825900ee040ca24850302da086467b45a79fda145c7f2859f26f616967f2894b11ca233428b81d70b3e3f6c00f808d094a3f64ace944919ee3f54144860f28d61a74a04459fa02a3f8a0ebc1d71fbd15e620c82ea83af075cad48fe483af075c28b8fe50af24c24701457992964e0470441d78a2e3f9406185792002023462c8b2d0a0605b467b86cb03ad15e6800894b27023f3224bd5f928fa1d2424b45179c0a3f942cf8fdf1fca145c2bc85a7000616947f78fc71fd23f944a588e703662f3432984a92abe3f8414787e90f761a74363860f0c1a16b22d2c4a9096a111c4a588e711ca06cc8f28fef1f8e3fa47f8869f12c222c495f947b1e7a30b42d28ebe8b4f169c1f685791f8e3fb431e862f0b5b007ca8484a9011a030c62f83151fd6132493b84ff279d169e2bc84a9088e252c47388e5036647947f48fef1fe2258445892bf1e7a3f1c6168ebf062a1696ad590b28af33fa44a588e711864a947f145179fca145c2d28e0f0af23f7a2d2c5171c0e3f9428b85a51c1e129c03685a70dee330470145a780ae169c70b94631c25169e31b805701862f8470b8e0325fa175418a8bcd17b638443298dcd011e132c28384ff265a1834982931c8b4b145c7078fe50ade3654704456f8076382228bcfe50a2e15bc01c86f72b52505c7fe456f8ade145c2578fe5096a))) (q (ReplayFast.packedGroup 6 0x38a492b808f09da13fc28384cb2d0e4cb498e85551bd50d2e11280c30c560d2c99f904b214612d4a0e933f0bba1b343ab87291ed91d5e25a941d11ce23bc94288e5119a23b447192570bba111c0a096870da61bbc32790b48ddf105cab581d30db62d22366c8ef250a239c92b933f007e1b347e0809722ae0514a95817528824a5491d46cda67e344447288e111ce495c01f84af011a2574b4383431e6e13b48e992c51656132c366434ba082426432784b5283a23bc94288e5119a479447688e311ce17741a58bab2156051420b95632ad6074c12182b30dde054c95e8ee48ddf040c92b86ef0a425a1c3768eac8ddf00fc235805300f90d2e2579141069654ac0318175268e54840a991770f3e3e62315c2250c56412ca308d828c57089431586ef28c235d2377c225096a507447392570dde1bc40258637165613b41d985dd2d0e350a315c225096a507447392570bba18ac828804b0c6e2cac276968707663d2a315c225096a5074377804b0c6e2cac27684b5283a239c92b85dd2d0e1c0c32783b31e9a3d740a2862a8ea71d4c860933f21d11d4e823909f0bc612d426888e9038a47f46bf42e1896a0b843ab87528ee308942ee845308e63274554476789ea2e423abc6f72d82412a3a9c2e10dee43a228bc4af0a2d0b8625a82e1209600f4a4090e885c312d411282e10ea61774b0188e711ca495c466864f290213d4000803d2d0e4c8c7178e1d1bd638a492d95271b9d1d4e3278e3c8e77423482b925b1dad0b8639d84b5044a0b843a996c12c0623bc94288e5119a239c92b85dd096a38bc70e8e1f24b60514a95948109ea56e49488dcf02ea0004b438e290a7211ac6f584cb0eab0ce44754753896a5b0423642e1844a38f484f94f111de4a1447688e30bc60b843a6874fa4b63baa3a6cf2f00ba2d6c91e86d523890b8625792c5268e0a2409e90b1082e48bc0e98175020602a417086ec8e771d34327873a8e9b114c23982250e9a177455487030bf11d360628d248e7712d4112873b0e9a5b040628d628e9b089422984730e76177438187478bf210fc5c0873f882e248239dc73b0e7e03146c7473fa9e223a40e291ff1afd1cee0628d6c8e7314e429d8b53225e1bc46e04727a21645ac3788da08e331ebc94d46f1ac06504c8fe434b86963c52377d04111d207148fe8d7886db00fc1b646eb828a05046a346e7a4ae050429f86d30ace1e3c35446d582ea05e4a218fb68da7022c87f459f86fa565a110c04504de088227dc49f0b3e1bba110c4a5052e4bf432184fb285a1b543e082208ab702f4651422388de09ec022863d2a3e035c111420b8b72156a00fc01f04151b3e00f90ee8b0f007c2c346cb803e1b9a35fc01f0fa91a6600f92d8847b007c11e40ff803e03fa0d3c01f034d08c600f82308d2b007ca6840d3803e034a11ac01f04691a2600f920a8cdf007c9a84647803e2982107c01f041d086e00f821a8347007c0d14613803e260a2dcc01f0f39166600f946a89bb007c91344a3803e4d8a1bfc01f2401084e00f84a2819b007c06641ef803e084a01ac01f0069031e00f846f008a09dc041863d2a3e034444e80c70a0e13fc08880d703da07bc10f866f055a1a6c387876d106a209c1bf8346862f11bc31e8277062e57aca8f80d726c90eae21288bb05850c5e23791e685c716bc1ff4273a06e40ca127c4f508a908960058e04826312d4b6040eba9161152038c26f1099002e90d84dd001603ac5208299256604f430982e31fd21ca479e853f1fc21eec2ea83aa80173f9407584a9193203ac30984dd001601c412782731fd23f7c112813084e7093c03880eb09ba002c8178fff0b3204c2127c01f00e2184c07584a90d5616e4900824e81d73f940758c631fc6137407582e304e6085c14a94b71f8d09ce30980eb04e63fa479e853f1fc2050c2d087011fe50b8e01f93b11fdd09ce26e80eb0c263f946318fe3007e4ec41398fef1fe257b46438fc685b30a5410b4273807e4ec47f484471e7a09ccb078ff084e73cf429f8f4709ea17fa075cfe51fbe09cc03880eb0c2613747f482d90c8e3cf216cc3171fdd09ce7f28fdf01d6184c7f48fe105b20b8c79e40eb9fca3f7c7f4807109ba00fcae7861301d609ca149d48f121a0a4a342c94b0c36251a341c69d0d81199e01e95f88c9b1a7465b464782b23fbc7f1894b28de23947e391e52ab24f54246939c862f14fc02e8447097602240618fe318be0c5c4a5946d28de3fac47388e505663f1c26488a323ca233414f869d27aa1624a7281750ca6142c0b5832102021bd443a9523255916667f486131fde089600f84bb0952134c473925703663f8411287bb0fd21b1c242869d0c1e4804a8484ed0ac6170c4bf42e3844a12ec26988e711ca06cc8f288cd27aa47a42c494e502ea0ad43b48fe31fde316c3dd87e90d8e054c05d825d28be144c7f540eb85c63f9400f84af26a203ac4a58fe1003e12bc9a888ed11ca24548f288cd0df24f54a728ff3206e3fac3db84190b32205a171c00b1d863b1476084b502a64d0c1714633a3ca2394ae1461380163aea098cf3d096a04c47f08613028614fc02e84b5088e022c4a594c507de239c47282b30ca6228c49f869d196e3faa309c1430a7e11bca8584ed0bff175494495c2826314fc75f8ec7028604c22dcc00b1fd23cf475d8fe10286) (q (ReplayFast.packedGroup 6 0x1634772484d814e42622c6c6210b1920ae2ee882b1136580c76688e724ae318c767883d89ea08a2415ced1014e4142412c82528de20ac41e8ee50bba12d426a88e518aa030c3ae853b0b1617748b088458be6269a3aed0c9192e42ac983947902a602eca42875c907b430c9d98ee490572094a37882b02523d8a415d46f051a177425a84d511de4a1447688e311ce218492b88e518aa111c7b18141116214fc369840f0d3a0de61bc84891dca209e01f80630706494c159817505ca55b40e64379807e3b941bc809502d642ca1bcc08d00c6132ca90821302ea168c2d7837925412096765889b208104a622384b50bba1354473853b11de4a1447288e110c231540a088b102fa04a4b4095ba903b226c76548079d4a226c7a7463380b2091c1128807103a296c41286330e523efa319c22511ae089452d88270c664f540ba8bfd02a602eca2f9130904f2ff47c04825a1ee030c2378827175612a4931863327aa47a40ba82b31049209e2ee950b09da3dbc58a89072d0d20964129441076b2e541da48259a2a513240ec22500b2201c40592f31027017446b879b94b629640ba879a902301742ee8b5b247a296c0ba91d528863f0a405c05d0bba2d6c91e8a5b02ea1e72403c059048e201c254880b1e6a029c407d2c514de0aa2405d30d10162ff477f480b844a4c34237950b0952498c0618c4109da177425a84ff23de507447388ef24ae4a14b438eb5076a0e0440590b6901b13fc1c091ee9017478ca954807848e431c44d8ef08f273b7444d906a80b3091c112879321d21ce44038059208d1b568f286d527a9016625492630c1e01645fe909e80b312a402e828d247a3284873805921da57cc47388e5036647943608b150d3a0dfc7b448078e72411ca5b90c0900b4304401d5ed21d91ce602e923d238653c447291e5162a1ce49ea4793848e43a411287d30f2612a4931846f224a3baa3c9c79326ae43023e9ced711364c3483347939e5a226c986916c848f091c3c947bda3461f023c9d04b1b065184112462b88a659c422184751555091e11282470c561e4c3de8d611b0a35e43e987d5044a177425a8d7705221eec0a294e12536239c2768ccb0d8920063dd804b0952542c23184ed0c1e276c11447d582b24aca3e9c05d25a2350a3ded423285251847a4844d82a602ec22647a79e9e510c834479d9eb2510c848479ba2ea3e5a3c9c2250c56177412384b5088e1e4c3cd8d790f3a59fca8e88e7036635843d387bd1a6e34c492e8d390f830a4495c47bd81b235d23d3c28d1a6a08942ee951d11ce06cc9a9860f2a121a7c25a84472cfe350cad582250bba111c6c0935d0be6143c9dd479d9ac21e743d38d868f5b1eec93447a78dfe35d23cec2250bba0a34186879c8f4b1da43b584688f3b32ec6c3479b844a18ac6c28793a8c211b23c8c4ed04511e360a984dd817648b426e4789aa161e0e27696868e7347ac7da4517aa1249dc94f4245848a423a12ec4171f15091e11285172c06239c4618247013a017491e8a5b14b205d4062825d241a077ca218dc2848f089428b8247096a5b0439c477f81b2372239cd60311d2071447288cd11ce230c2ee82d70e721b5c6b0875380ae00ec2db95d700e6247422c4739ac06239c46185dd0e7203640628d728a2f145c112435780ba51a4472946d23ca0d5c9ea44f3a39e036479642478a2e1774b0188e711ca23a446681c50262091c02e923d14b629640ba80c504bb35bca218d40848f230c00884b5088e3b346998edd185630a402b803b0b6e529caeb807308b2040c27684f3048e097419a86d31d491ce62238edf1a663b74b07803b0b6e529c752872782061ce228bc7271296239c46180c50a2d1c9e80a8d6c8a2f48346de434b80223cb4a378ef885c30b841a585170e4e525472047278e4e1d4a3abc01b27f51d4e99f94951c6d1c9ea4a84b52d82386a28bc2e10696145c11287199a3a518470d4517844a177425a8705209611e4a0e88e724ae04c438c950b09da5a1ca3085168e3351846d046ef827a13b438c458dac0600f4afb4517876635421a5c2e111ea1c1474542e1844a0b841a585170b1a1bbc353c6a71c6d1bbe37b904b28c234a22c6c225018612bc37786f70ea61c9c85182250eae051425a941d11de4a1447288cd11ce495c01f808d0bba105ca9581d302ea4c1c2c688d729ca14842b2853916a643c22c6c225028a12bc04685dd01861dfc759866f2476054cb3185f31e624d744b1858c8eff30ec3cf96871e6213b4a6e8b2a8eaf12d4a0e88ef250a239446688e710c2495c25785dd0eae3c1c46b8a5b216619bc7c44757895e4acc98386890abe04f40ba853925f63e223a9c4af19c211c41b68f1111ae296c8b9866f1f291ce627683348e4f0a9496246ef811a08942ee84b50dee412c23c87270e72542ca0e84ed11ce23a492b81c50c9e15940a2909723fa365a28bc34b0a2e1a9637b8e8a8a2f18ac874864f0a2d18ae823822528c235fa1a5c2e1044a1d4c1a5862b0d4a1a9e99f8e408d4b08941708753069638da083d257088e050429f96870da6159c27784f70d4a1a9c3778847031a257c3de84211122073c083810d0a4205ecb75462b8ea618ac8258e510de234a2315c0c30c561b36a308d1c8c57177468d8e2f17d2387471080572c0650ec5d586372d6a239c01b8dcf1656) (ReplayFast.packedGroup 6 0x118431d8bd72db226fa31dc0c31336317201bc4a50bc612d426888e523ca373c58a93d51bd656441bf86b3006d18b68f28dd7162a4f54b428df286bb08942f184b500b22094092835d09a2239447088cd002a030c04784cd113a38dc25288a90d9a0114237926308c218b431d8bef2a1922a62528be91c5256741a18d1b1bd6011423792630a9e118431d9502913b133404782250bc612d426888e703661adc06185491c6e12945cf86cf0d3a00dc3669263014e183c9dc86c0806f12942a48be918ba00dc44e8d1a806f2fa42f184b509a22394466943b290600dc28594f7262a47ba1aec5e3002a030c1ae8e991cd212ac4548de111ae3a443378dfd17a62c52454c4ab18264b6c344435d802a0d72444cd2711ae345a2c0cdcf11ae38a2278ce6711ae375a1aec91d03f2518499088a883f31bdc73541f78dee390a00ac6d70bc653c447388e51186479400a86b7241a246c4554015a9e2239c46188e511c2031436b81f71d32412c694803d002a115c6f084ed1212160474883431bf907de06286d7123a243400a8dd0816f377c1a18dca802b53c447388c3007a115c278844f11ca23348f288ed0bc612d4223808900ba2d6c58a91e92a8653942c4830703021dac290851f045e24b448f8925016e2224452801503ee07e4160841d06b92436488890c923b1bdc716491badf223a40e288e5119a239c461889b0022346c48cc2d70ea5244637b889a921b1bdc6954909811e191c44d48ad9a56345c0478646824b2094720822500b2209470d812508fa1b32092c22500b2209409288ad1c6d22ee23e8d2c916355f437048ad8d6e178ca7888e711ca230c8f2920d1c5e1dfc455cdcf16b62c541c4c175071104964128059044a049445588ad1d3238b47358f3f115122b64568e411e7e38dc99f8d1c915b412c9908e20915704944128059044a178caf98b5b11ce05d40bc88c3071200f422b84ed2cca08fe11f8dec8d4f49947004389a4ca37aa092c82500b2089470d81250d4e0e2474c8e6b1d264f9c454c47d1a550e264548389115603646f08dd71bbe4cfc9f38d16915739247278e5127ce4cfc68f458189561602454c8831d2a4f9c69646a7844a016441281251c3600f43538de31bbe53b447388e51186238422b84ed068608fc6e546a7844a01644128e1b024a09544128225007a53c447388c308ae13b447288e100b238fc11f83431bd9160692892d70b01049670d81250d4e37846f193211bad1a9e3538e42913b011423784608d4f0e2435380d91c924c8472846a79d364c8473643898d4e0e22441ce9b267e39b21c4d27511d207148fe8d1c824b386c2f180c529e200f447388ef11864a1422b84ed1ba21c6468e80a71c66152404784cb0956084c34e8c27096a111cb138ded0116228c09287d1190904966f68e4708420a9c1c4843f1c6a0a2cb45812516a909563bf8e9e840313242a489b9095a02342cc86b302da0954100487d95d62bca421c5d109aa4a1cb4f4357a4b61a7c25a946911da250498f95ed0076210c1ab417182e24b12415c84d1e95209690d805882e30aa40b892248eff0364008471991361dfc008458d896a199a227c03d2bee53c2186c24b2ac50be639f90a90836425a170c5490996084a123d39705f1016611282e100b20c34123844f0e32163446b8e3e8b1b0174968858d104a13242aa87010bf255d4ae148258dfe37f22c6c05d25a2177415593b51bda29f4ae185f30bf2163452c4719861a0894123844f05c2016438c8e1a83f71ecc0fd967c901b0a443dd81450d891c6602e92d10bba37b438c85551c8a547447381b314b21f040ba96df1c691c6602e8633a47a38fa2c6c8e50fe205d42648555119a539c2de430d85c2016472082e100b2374431980a70b1a11bc112844f0bba091c17080590e320c34112846f0bba12d426a88e7014e4ed4155880d0be638fc4ee8e450a760482406c5dd096a13544768941014e132c2aa81a5169a0acc4a68e45143a3a1c30787df2a3e16c42de47198bba029c2378719061b4ed41864719896a111c722967f1bd91636227824705c2016411287191b9e16346eb471985c20164319889b1c6d18ce11282e100b21c62227c2e100b238f2186c2ab27fa2d82123c2e11c86016602c88251056091c394830c876b43ec87c90b521e205642aa84c90fe2517c07c85bc861b089452d8f6c848f089412380590c662094415844f061a12a4931846f2a160ed4061887d24ba323c406487d97fa57021dac4ed0c1e02742ee84b501860b5c5d584d5051a239c47281b325064794360813d23d21a74159878509520234154887d06fe0ed4192487d99722032186ca5b17fa3d7c52d85dd17560a341868f730dfa3dc2227ca5b089d20ae4128633044a0164123882b10fa1ca4441888f9dde029c8514883851a177425a84d511de4a1447688e3088e3bbc7b681412cfe209c26690f890fb12a411284b508de498c986950b10fa220c0618c551dc630bc406487d88de542c27684b510f9220e5fe8ee090fb177426a88e724ae5a1c753482ba0964c3476548258c66089402c824710562092432c7bb0bba50744739257036646c2426d44320b120ae02e82250bba12d426a923d11ca47949ea8175087a4bcc4159443218520ae112805d25a23d8a412c825109a20aa429c0a727664422426c58d109a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c402c821f092e16dcaee84a9044a12d4366930d226e55940948fc08d9b364c62a955f1b3116de8e990951b8913c60b589ec892f580c47288cd096a5674aee84a921423154aaf90b2843f1adc2ee8447092e087c34f951d0efe239c8618845293d087e27886cd0d6e12d4008910f043e04a414f8f9902b24df2278d1772112371224bc6b70bba111cb0188e724ae125c34f877f2186544ca4f80030b6e54d408182432cc242aa24bd60311d2071447288cd11ce230c35b85dd03e64324092c919002101660588059092e13c4092922121ed049625482250bba12d422390950c7a17cca6b935d024a370c28782f3144251ea278c49700b213c491091d689e342540928dc8892f016411280b100da125c4d190f6892f580c47288cd024a567487940598162089424b805924421c648634059844a177425a84472c06239c3b084f110a6016430790c50076591a02cd34300b222260a98f6c90a703148b947618efe431a278c4b5044a580c473925700da177422393430c7204f402c84f1198e1ebc1b587030d3a17d4a3d8473142113c606281531f25125e24b92210e3245f224bc4f11492580a116c03b096a54d4116849689e303148bb40b1816213c487490951afd13c618a90e6816302c435b822509e21dfc86044f183e647148b785d121120044b7c8dbf05ae239c472876111d102c605883afa4424722058c225075e02c484a81251b7902c691080b0875f0ebc8758125a6860a8c31e84a929ae4de493340b1824a45b201bc22509e202c400a803710a63912063c08f018d214e25a84472cfe06f47198c55104b38d4a938dec8f8717740f98e6d2c06004444d88e711ca23a416b8d2d0ec3230c46681c50ea513c600a80371c7902c600a80371c7a02c42788e41044a023c06187611d3e34ac06c80c780c6031a3b0c5dd099612d499f92fd1a5a13b406c941d11ce495cb438c951a3113c60588225002a00dc71e806d09e2268c74c44f1896a580c47288cd2906142c473925709e2390a3aad55b216d13c62ee84cb25fa13b4b4384f1071a05142b28539174e37b2278c63d0186132c09d83a1834a1554475952726d504ee97e850709fe129c6f88bdd05421f0cb0a40b1844a005401b80b11c6e005401b8e3d0e32390411283a101b20894b0188e70276495c047804d1a3a018c2788ded034a23ac05d8b4d006a18ee0f6968e89e305149eb413b9c6a0c8409d8d1c8743580c47288cd11ce495c2ee84cb096a13d4a4096870002380423581a50aaa549c3aa40b1818a38da01bc225006e02c425484f1074218ec06c86cd814e361a31dc5dd0d6e162c25a8011283a239c92b863b18aa1eb46c588530a7e3dd231dc6b7002256ac4bc862c874313c405884a9006e0e8406c80a71b7d13c605884a9006e1adc0f984b5044a13c42ee960311ce23944749257118623340e2863b18aa1eb429f86cd01b21d4cad58f988d9b0044ad58f748c7712a40f9863b0d6e0044b0188e9038a239c92b85dd2b5618b4b0f84ed2d0e3d8a31dd60311d2071447288cd11ce230c2ee82d701b21d4c63191408c5b12d42238f852cfe4502278c4a9044a0ebe06290c087431adc00890c0816300dc11283af016243a41d7893d013a12d42788c55111e3642058c93d00da252c4739257036602c41d085dd27de183c2c084f1aabe56ac27845818f7652743d644f1896a111c8ab967f1f110e8603691cb22521a7caaf91bf22a2183c1479408816324f435b80b1074245aa1d7c4b5075e18f484a94d709da178c26888e724ae13c46bf96870452557cad58d4689e312d42f184d111de4a14473925709da042c27896870452557cad58f6089e324f4aaf95ab2162427c270c25d1ed10ebe49e86b7016243041d0c6b7016212d4223955f2b56087cb3f8f8518aa3dd210fd10f18aa4502058c93d002100de26584b5044a00dc2f180b109e24314aee821f244247246e39135283a489496288ed11de04f414488e3250a209a10fc225006e02c427890c52bba178c036810b08f2240ca8591c909da0eba058c2250bc600dc26584b50162087c25784a906ba13446d188ef2766494c03192851f2e05d496e814126ed087e2f184cb011e12d42c0863d212a499ca6b84ed043e36f4a0e88e724ae5a1c0d38d52843f13b426580c305464d0c09e8d7f25361ebc1b5961d0d5e1c0c34b85f9043e26e41d0876109c1160691090c6816302c425784a9218d02c6112810b0bc6160431e95dd29ae13b405890eb075f580c47388ef24ae4a14b43955f2b563d1c85b95571f0102c631e85e305464d0c09e84d90216178c26584b511ca23a447788cd038a4a14a418077039a142c12181750aee02c438185f9075d1606112810b218e01b423982a30c724304b0188e511d223340e295d700ee194c121869b043e1c0c98b44f3a44245ea278c4af095245ea1aec4af095245b202cd257268604f4369853f0d3a159c3d7836a806f089484480370bc60314a788dbb11ce13d492b96872b56354201bd0890996023c11285e3018a53c438c88e7095e18e492b8059034e00da092c09d09e6004202cd343027a121434e836b0f5e159c6bf4037896a111c6a186d31afd00564128e41044a01644128125002a0d7401b84f10b02518423e8888806f08942f184b509a223948f280c30a92132431684a5006e518468e804508de) (ReplayFast.packedGroup 6 0x239c92b85dd05270514917817509ea4a44b43853928823ad2039d60311d2071447288cd11ce230c2ee80570ea600eca5395d708b201cc27c8fd68223089406180590bba023425a84cd052612a4aee8111075e343c89a84f31b8e4f2c96280ad0b5913ce254960311de4a14aaf8754875f12a4344934325fa14e409e913e8223133431e84b5283a239c92b862f0dee0444a8484ed0bba5a1c254808d028a1594a2e853904261acc0d3c4a9011a145c68581a718ad0a4e061822500b20a4c1d7908909e50ebe11285dd0dae07cc25a941d11ce239447488c3119a07141d786fb22f604946e343afa44202c2149c6f70dfe02c600890c680b3016479686f71e55016602c80b1212a0eba058c059016240348e440b18dee18bc31e80b1022313c485b40b1aa12341c25484cd011a49dc27f851724fe1b3c10991c30ab21e7c7da405980b212bc15192c5016101668e486ff00b102c637b80b11b750166008916c806f0054112803700b204441498dd11c7a17747228bab2a3a239c92b86331c663904028863d08de1194276822918f638d2319cbab1c6639042ee951d11ca47949ea817523d223b448a805d25a234743198ded179a1b7c63d95951c6a258c3dd8c7d15822b3c4168e468527374471e82930bba547447291e527aa05d404488e7024214e402e92d11bda5b7c2ee951d11ce495c71b883d1c691b566f983571a310a4e02e92d10bba39b4700960316b648f447381751d2a495c2aa96df107a397a088c22502220a4a270c58107af243c11442939dde022402e90e90bba4b44149951d11ce239409091e50a724f540ba94411ed90a4e2ee805d0f363f045ad923d02ea22cc8e94111896a089408884a90c7a425493394d709da0a4c02e84e10bba4b44a0e88e724ae08a436a8bab07ae2f3ca10813d24ba1c249df8f728dab12a4aaf95651f19138602e923d01121384a34946d11ce239415c812123ca14e458a93d502ea50fca208f7a89c312d48e285e309a21b5447242938c7a12a4a6b84ed096a089414985dd283a239c92b82292d0e12a4aaf95651d550a4e84a84a91e5e34f4a3485e3021623bc942943f2abe3be4782956509c10446088808900ba0a4c2ee92d10e4e547447388e50242479429c93d502ea1d34441d4411ec51d362ee951d11ca47949ea81750112239c090853900ba2eac968835711061d3244ec7b3102d220e024944111063d7a3a6d4411a851c9e08882930bba2d6c0ba805d247a4b4439380490e9a204c441c29525be0074429c68b00e1204e7c1944322651d3602e92d10e4e12d462a90b907023dc2393c05d0e4e36947cc9423247a05d4a2191768e4f177402e8b5b247a05d40628d5528863712149c111052602244a588e711ca04848f28539162a4f540ba94411ed10a4e2f1874c822312d422380c31dd63bccb3f829304ee044414a82171d4d04460888ee08703054caaf962d091a4822088c4b5088e59fc62a8ee3053e05acaaf96612cf621d46178ea7091a04440f6922d068d0a4e25a85dd2a3a23a40e288e71186495c223967f07023b9425a85dd2a3a23bc94288e71186495c223967f0bba03146988153179e1234a208175052634e40a282290e4e0732149c27105250e062ee84b50702315411484f51de90e061c0881192f23c021c0c04912f234e46a58eaa80b3005401b80591c86390400a803700b2089471e8dd11c8a1c145d58e3280b30894061805909520e04408881323ae3cd452d8bab1f7e44d4422c153179d204e25a93430c864bf409e84ed25361ebc1b590f910262eac851949527dd204e35686af1876145a408c5dd096a18f484a92212a1213b4a0e88e724ae5a1c3bb87c3175650fc85247c38e523ad23bbcdc91e723f0c02b8a59247a05d4a2191d480b301643bb822524421c6425a84472c0623948f288cd1de2022402e8a5b14b248f48f485891f7605d436d93a128811dde02c82252442470c9388f2c80b301643bb83808f373cdc52d81531f811dde11292210e321d843bb88131e251dde2ee960311ce495c3bb82950f16296c10b8f6e8f17085c13f8eb48eef17747788bab16b6296c8f58f808ec3177469f8b5b02ea510c0ef471990223ce22dbd34302a63a9a24bc1531ee10e0691090ea80b3162c112805700b2031491080c78f363c4a058c0c522d501661129221018a45b201bc015044a030c01b80590162125c35b85b707021c6406c8e41018e347238cc6b71d3634b405380c6870316dc2ee84b5088e01b472280d90d3e59fc1c0884528f50e0602885dd011e030c7488c0f1c9e37ec31e8c55017642cc2f9962d07024be455484ff0a0e1cdca7e869704820ee22dbc6b70f861dfc71b4497844a02c42ee8015006e016424b85b70d9a390c97e935d18891b367488e93267e349a312ce9f110634b22dbc497044a02c42ee8015006e016425a80572c06239447488cd11ee520caeb86530b6e196c991876b08a607cc0618e911d26303c605863d25fa13b427f85070be64cb455c810b0a1a183438186250a6e1cdc74b89170eee1e2c42345b7a6463a5224bc2250162005401b80591c7e38dc25a960311ca233412ac95b2901087e12a8e6a8163005401b8e3d00b312d422382250162177402c821f092e16dcb3f951d11ca1b3429d8a912d691b36aee84a921423154859829f185a4b146a745b7844a)) (q (ReplayFast.packedGroup 6 0x1b42398a550eaa422c0a18f588eab12d401c90eb028652047cb47538ce200c425a87530eaa3d04826803921d652048634755896a44acad7910c8ea751a447291e512c23c4c94e8f2c8e9b1b7c39e84b522fa56bc8e7473d8ce24b5401846df8ce20dae9a28030845b00ec5e69535049608b213ac0150062486c061953d0dbe02063e882a117665bcc0b7836b06421c0c1f187cd04ea020236fc22508e61c0c188c43f05f22a5a0eec0c51cd901662658b7a806f271c93a4031802a00dc02c831103ba00c2347c7010bf1077618b8e40818f4cfc15681dc80630c4411280c7002a00dc02c80311c810dae15095fa80630dacae186ff06d623948f291e9119a17742c4822f006209dc03681f30dfa17e42bb8aa914d60e34190868f150e2af43a08cf080630dac47285dd23ca47a44668589045e09dc03686fd0bf215dc5358ab9071a0c840188a868aef17e4207c43f05f22a721b5c4b5283a239c92b88c306d6103c0538dd70aee183c1274577814e09dc2ee948f107a3752207c40f1ba10dae37b8de3113639aa19cc50f1ccd0c4611280c7002a00dc02c84b506d601741888d292c06508ca14923d11ca05d46fe8e91119a13242aa94830a1615da188c015006e016468e8225018e580c472836b002a00dc02c83390bba0c4219cc05d0bba12d496886df1a32580c5ad923d11ca05d46939595119a13242aa846b2dbe0ce236fc05d096a580ca11923d11ca05d446694830a1603146f98e670aaa13242bbc5bd025304a4aca436b802a00dc02c8e41044a031c25a941d044a005401b8059018e0dac2bb8d1d044a005401b80c70bba2394188c8cd0622575a2fdc69d0da50c4631e84530dae07cc37e85f915522ae434986970bf62af4535873d062220a22bbc8e9038a239446688e71186177436b81f3096a15dc68b8dd70ea6576462a86ef0206375497c8dca8aef23a40e288e5119a239c0f98d1d0d6e230c2ee86d7024a38da207c6b7076b004471b436b802a00dc02c836b0dee378a1b5c0370dfe23bc94288e5119a08940638015006e016425a86f71a56394ca41850b0216567474986fd1d4217e44488a89278d04a6b6f8962818f005401b8e3d00b312d41128049018e17740948059052a0dac96f86ff027a24f4244848f283a0c0613788e511de479494291e905660c0420681d302064764012806500ce15dc10e923f035a1bd21b5c0c7044a04a402e92d106d6360c7b69423247a05d4a2190f086d71bfc02cc0c7044a0164094836b2146017496885dd0d6e1b5c25a8c551eda135491e88e523ca4f540ba83b50ffe1c4a1b5c40f00ba4b441b586b323ca2394b0146b3adda4f540ba90a128863d7a1b5c05d25a2177425a8c5509aa23948f288cd23d24f54159817500ba48f484a80c329ca1624285865302020dac7b08c491ed60a7c190816b2abe1324a918875091e4ab437a440f80ba4b4425a80c30d6618f49599509027a13b494d87bb081d1aceb0185dd0dae07cc25a86df18aa1acc39cc9791aed1ace0628979215504a6063822502521acc05386ff1ddd1aceaee82d70bba1b5c0f984b50dfe507447388e511d2230c46681c51b061d4c8624129844a031c02c8129095212d435990950e7231544474739a16a0a7c96246b389521acc25a90a318aa557c85a46b3896a507447392570bba030c31e950909da5a1c114840faa1212a4aaf927709fe35dc6498f6109460c548594129818e089402c86b3096a50743939099018604a21bcc8ef250a23b447184cd104d04a625a8c5511de4a1447688e311ce218492b85dd0dae111c39c81410a7e1b4c094840f0ace1a7435e83788e731b5c1c0875d1ec51c9e8448ee1211212d462a83810ddf12d4a0e88e724ae177413f43819dc60e0475346b3818e089402c84b5283a1acc2ee86d703e612d462a86df91d2071447288cd11ce230c6ba875321311ace35b89790c6742ac0088ee2818f0894063856580ba48f425a84d311ca47948738b1527aa47ac7b44517a18213e680a8d7e88b300eca9b40c7844a031c874943f212a12a4aaf84591e0a34f477c841712964acc2f1810b11de04f4ab044598c7a18bc25480c32abe11642548ca52162145c3cf86cf21cd1166266950909fe49dc254808d194a3da428b927f0ab2084a063c0c71e5645ac84490151b75031e02c8459018d13ce0538eea88b309dc06182f71e1a336c266826727964e6217bd0891dd5031e37f90c10d6e004480a8d3c80e73ac40088f9080b3031c112805900e6177404e845905ee2d6c52d817528863efa22cc0c7044a0164039934314b62222063c22500b201cc37b80c7075f296c3948f6e818f1bdc112805900e6031c37b805d096a507452c8a5b11ca05d48f288cd23d2162415986531ede0daea2083812cc6125424f89630de9031e02e809d247a031c3b08dc2818f0314063407380e64724257805d247a470433786f91f6647340bc85e716b504462a986b3042501ce37b873880b312d411280c300b2044403983af1e6a1aac9a1864325fa1bbc1b543af8bba12d437b863d2a1213b426888e724ae5a1c3e1407382220894061805900e63cd478893432c0604f4473815324ae4f5c75940738bba1b5c0f986f71e26580c473925700e634fc13b8459216e0ebc77f82950f1511660b58321070259ecade87831d690ebeb0188ef250a) (q (ReplayFast.packedGroup 6 0x12d4a0e88e5119a479447689150bba193c02e8a5b247a47a4aa685890566194c185934302a60b5624b8f6b1ec21aac26486f90dea0b547b9430b896a507447288cd0b12194c8f291e90566017491e8a5b11da24542ee864f095e413c355904909921be433786f51eba3d3416ac7df18f9039607284f884fb004469a425597464fca072c0e504aa592425a84d311ce230c6c2824f8c32093a072c07301c909569a28255006259246bf4255a68a00c411284b5283a4ffca4381530dde350a0d3c5390b41039694e8d8280e719c40189229095e4b5413e90c70ce200c40729229095e123c244827d00e6057c02384b5088e226c0d38f2d035a3ccca1a8eb50a7e175426888e711ca495c46186d3119a226c61f8c3d0ce212d427a948108aa158c000803d08d6143435c41ada976239446684b504a9069e0d682d481cb039437f807281cb01cc37b80e504fa0c7c94e8d8481cb01cc37b80e5061609f46c2827d00e619c4018815f0372431c36b81a7069512460eb94ba869719c4ae1808903ae41320d3c9ed216e069c66790f2834f18f425494d709da18bc542808d0b16132408881a70a7e050c2ff40e584fa19c40728030863f09f4875430b84fa01cc36b86710062057c1859487002219c477f822d1a7d0c2e13e867100624b549a290c684fb01cc37f867100620c7c914848f0912057c0398047096a09f4a6481ad822a479446693d523d21624ab381750566194c011806500ce078437a81ad01b509f613e834b0ce200c4185831e87031234244849086171adc00892d502be12d4770946f09a63b2c473827700ea495c0d995c50c6613b42ea812284fb19c4018831f00e64b540af830b1dca325c13e434b8ce200c418f9229091a122408a92d502be0c2c35b8073070200441a58c390fa609dc96e95c52b0a008c029806500ce49f4b5a8f2909231fdc0ce85bc8703336c786827da66a09f4b27431f80e61bfc18f435d8bb6227218fc31f06ba19c4018873d00e612441c08d74892312446bc84b509a6239c28b8ccf1b01145e92b94350dfa350c6c4853f0bb61ecca504491a53a56a425a84d311d2071447392572082124466790c2892350d437e8f63219614fc2ed87b30ac6159c27681432c3e42aa18fc35d0e7a1adc18f83811a6e00446c54381896a56bc84c431f8e7a1adc18f8380870b175427a914a870334d40088d78863f0d7439e95a9253a4104338803100e60d7494e84b509a6239c023815f0e7a2eec18f414991da238c47381b324ae1eec14787e902461b1c17286a30e92052218fc1b324ae1adc0af8c971dca0e04133917928e6430c0878075063e170c31980df09da048a1c0c4c902be011c64b8ee522f2066c08b435d8e7a145a135d5a3297509160d992d325961f5a091c7bb2b061fa2088c4c9022104862a9821280e719c40188073024248a425790fc824301cc09086710062057c25a81231e824d0496a8d85022a09ec05395c509da2c641cd81eb03c216fc0ba90c716b6549476e41238ce200c491484af0e7a01cc091824524b64292122d229095e3bc2091c4af016103961ae922880e70394338803102be4b5403986b70242048c6c3811504f6571458c839b03d607842df817516b6226c7794123a5aa4322072c0730d6e0484338803102be011c39e8bbb01ca00449148da519ce1224b2793cb04fa09ac97b40e58e7a01cc77990a7008e19c4018815f177601cc09084b509a623b447288e323ca23349ea94e502ea142c6c39229022a4e8c08081e103c60a2420682eb04861a1cae2802300ce2c6406d842b01ca4f4c2f840738ce200c40af80470e7a01cc7a08c6301260a240918a710d3e4d4c36187bb207e1884855412380e619c40188f410e7a0e12039c12100e61cf435b86710062057c023844728d2583c47688e3048a048c09680111a92024c7ba964f257a0af61448e7a848b1a7c25a946911da250498f88e5119a479447388c3088e583c0dc808900ba51b44b093d50b1253944b988a30a1a0af40ba80ed0316196c29c853d10d24aa46258f7509ea22d430f845482471cf409182451dea57b476642459dca51bc76541239dc251a447381b3088e583c39e92bf070234d2039c1210e7a19c4018869f0d6e12d4223946911ca0914091812d002201cc6ce9643266e45a2122d46911ca47944b0909e82471d3c77c41218ce200c40af804700ae1b7c3a6873d02423d0463180930512091487681232192413c310920d258e487408188e92df252ec2df81e3033643d2091c15f037212d465a90c900763bcc248920d0246230cb7c85bf1f4512467a0904e848b322c384824512561242122cc8b0d3e150caf68245207d150e4629170870b201482341218ce21b7c3a6873d0242405486441218062057c02384470ea60274096801101260a241c28c8b0e860484b0787bb1eea3e14ad48075208104865e6865b0ed251a4473807319b2441c04595a90242189c2a1854511b51d4e22380310ea6583ca3488e523ca239c46187550eba02249ea8357024205d47ba853925511d769528ef48eab51a447291e511ce06cc34f84b50fd225843aa946911ca47944b095a911d2071447388c31d96587c27694a71dc91d56ad78f008ea751a43a993811e191d4ea3488e523ca4abc1ab91068e9b1b7c338803102be1cf43a68753025a02c496f8c63216e) (ReplayFast.packedGroup 6 0x177427091e9056605d40bf88131056478432690a082ff12d4a0e88e5119a162432c876911da210447188e710f2017452c818102fe11b430d81df0d0908260ba820902a63dba104cf6f116643ca0f2c05d28c6431c4a59447264e53141f788e711da05d407683f30ed60acc329865924ae06cc43c88e3108206fc11285dd247a296c3d3861b0b020794146909883cb186c36386c10d3a077c8878cb72211077e12682eb000e1a041aa83030e9506fe0af81150b41044602e829328c6081404e80e500e6023425a81df037e0b5c7a08295044a030c2ee941d247a296c47388e524ae06cc46694e50a16079425491bf0f0a557c0a9820909c250848598c4f1f1a542c0889368841312a404687771f76315c08892990aa2156a0f2cf41044a017452c817514b607945e781531ec507962468882837f077c149820500ba039403984b503ca08942ee941d14b2296c4bc88e711ca23a492b81b3119a07142c481bf0e523dbc2708f60837f05d44bc805d044a48f423a834b06222aa49cd8833152e2abc0df867700ed07960ef8293040a0394039815f03ca12a48df89ed0f0a183c144825b12964c9c47388ed11d206cc42081c50d8e1eec84b82091aed096e03980e5040a0a4c0ef81e5095246fc307805d28c612d412d913909a612d422388e711ca479446691e90b120acc3298ccf226250d465b85fb1f01096e4a5932711da23a442081c5041236120f2d099218e252c47481c511ca233447381b300ba0fbc32994c50566511c0ba815f28c643246bc825900ee040c12d8489091e1bd438988231042079212dd55f21561fa434e8cb72b3a430a0efc20500ba039403984b504b6077c16a82250bba507491e8a5914b6239c0ba879d24ae06cc3d384a9237e138481f829902d64f7a16ad229095241020efc25b0526081402e809d01ca01cc25a82d5044a1774a0e923d14b2296ca3088e702ea0d2c25491bf0c1e0dac0a9816b1a8e20340ef436b8bba1e1414c836b101a35da1b5c1df1166370a1a5cd9f2886352216ad229095211d42218aab0c36431a12dc293040a039403982d50696358c8288c6d0952096c8df434b80ba252c99383ef11ce23b447288e90ca6495c0d9884123ca07149ea8175069608942ee923d14b61e743d392330952113464c8f4c869705d40af834b095246fc3078d6104130964104807686970a0c23a8d670886096459e871300ee20cc41a954085ab081404e80e5096a0b540af815302d608942ee941d14b651844738d491a8e077c92b81b309c10b560398283052612d416a84d3061723a40e2934b1ae90bfea0c8d8a85ab0a4c10280e500e6252c1269327298a566c47388ed11ca1dac15b82b510f2238c42091e527aa03b416a84a9237e1e143078289000e1a0417583030e820d3c41f889706320eb41c6923114e50b5623a8da3088652fa149c03101ca01cc91484a921890816072807306d60a4c9108204852701741b594630c9e12bc25a9495245208942ee941d061648f452c8a5b11da23940ba88e3122a479446691e90b120acc3298293212e204c35590a109921be437a82f921521f7cab8429380ba518c327824d2ac642cc85c84af0cde3d82102c05d28c612bc023894b298a0fbc47688e50566194c48a91e505aa5664149820520810a4eacd829285ab193c02e815f02a608942ee923d162a0b52149c4af008e56646bc82058da246fa072c0e5040a0a4c44d8eeb040a0bfc2b2822485ff01cc072820505fe0d2c229843d82be045403a853d27450d2eb53904685ff081417bc07321d10a4e10280e505260bdc82384af245200c4112861d089d0a4e07284af245200c41129495040a017491e96a705264d0c0a984b509a623948f28b151ed10a4e04e84b50e76421c269866f11ca47ec7aa420581ca01cc25a834b113608141498c6305fe3d0414a92df044a1774a0e807111ce183c92b81b31de2160477142ff9136114c221876508e22aaa149c545040a03941a5845300e612d484082ff044a20743938545040a03941a5889b00e612d484082ff044a2074a0e88ef250a239c92b85dd052625e485b429385263bfa17fc45302be04549d182890a8612d444d908108a6110c3c9876512960ddc52b88e70ac258ba102c0e50696226c0398047096a01742a29463040a318c17f82250bba507452d88e724ae06cc46192ed087a0a5496f893d042e04f4244848f00e20c0430787190b023e3221ec5dd101640fc30c858085ff057c08a93a305fe16fc0f18175288d0bfe0af8516840b01742a294630696039403984b5040a08942ee941d14b2296c91e82ff11ce23940ba86530366230c8f292ed23d20acc21e85b7091a123ca208f6b196e3dc22dbc2250d66557c112805d28c6226c03984b50b6e1c6462a90b88b6f557c11284b50b6e054c7b78c551ec116de8f482b3008e026c14485b70bfe1a7424f921128823dba2ffc6f5196e258cb318f6a8b6f023424a84c9064a3daa102c15f022a12d42db85bf03c605d410245b796b605d42d0c1e3273607822a2c0e508a601cc018815f022a4e8c098904b0a8701d429ec4710421145e5ad817509f30bf40f0434b896a0394257922900165074473803111864bb4185834b2112495c2ee827f0b6d125eaf28c24869712bc914800b096a507447388c325da11b218fd225258a04f414483788617)))) (q (q (ReplayFast.packedGroup 6 0x29a2058c5eb040101ce90d807301ca04040588293020a13cc03980e5020202c4149810502fe5774088417f80e6039408080b105264304082c4b5020a52540538c6302fe4b54112941d11ce3b8c0d99257020e3bc20bfc0a71dc904ae1488a7e820b04142549229044a23d45ef817f2bba04ac25a941d11d2071447381b324ae041c826934b1b0905fe5ef88f5096a12a49148225283a23a40e288e70366495c2ee82d702fe2f3c09e8153034e50843c48eaa834f12d4a0e88e710c2125c47288cd0366495c2ee8447020e34fc61f8eb528ca520caeb853f0da65a1c32a85670f1e1d1426d86a882ff069c083817e834f34fc9a58edc82ff40fc9a58d38820b12d447a81051e820894a0e88e724ae4b7c6318153218e42ac2ee87ad0a7e3d8a082c8f508ea110c0828aaa82570da4a0c903e820b431c074c61b208102c60588105095204ac96a80e92442557c0bf92b3027a427c85892c50512089420b90eb129615c447782b3250a0e0c05484cb02ea4e0c917417f8162427c08284a9016203a4aaf90b1020a02c417b80e924424b5411290eb1afe252c147825911da238c9e640e9820a05fc53784a925aa089405882f7213e4b141449047049a03a49e690b082ff02c408882f6825702c40808eea821300dcab1410581ca02c486040e991c623b44a540b18202039403984b50526041405884a92abe4884074909725aa0894a0e88e724ae06cc85281078bba1382074c073020a0394080829301624884254894b02124b5411285dd01d20c7c38640e9a5aa089491084a92abe03a44a588e70366495c2ee84e11fba35da074d2d5044a12a4aaf90b7129623bc94285dd028a105c0e9952b01d223b44718d85196232b412c9465020e2f32084c94b11ce06cc92b92210952557c96a82250bba3bc42708ee28163426425a894b11da238c91080b11dca05fc4bc8225218e315485540b1a442252c47481c511ce495c25a84750212177409580b118aa42ac6bc82592c3e01dc27681032d0e4be47b1412b9e2631544084109844a057c772812d12f2295431981431ec5041e08481de820b0a4c08080e500e6041c09584a9101e04120c0c61b0301041625484b5237e183c08292d5044a5074185903c820b12d4223894b11ce495c43092d5044a17740d382890f0a04f40a9816b039a06fc0828c551e9a14fc9e886d2820b252c477928511d20714476884111c652cc64190b71ae201dc8a7867d021204140efc65903bd0736146828b216d069e4a588e5119a23b442088e311ce21e40c08fdd1ac1060625a824d279a19f4003868105d60b943b4865906061d041a7831907ce225444f805f0a2211aa095c12b213212d44a588ed11c63b940bf8225030204f40a9816b034e41ac62a905e834f17744a588ed11c60934ab190b7051a0de4316418180c6011c2ba92bc82ff011c0af964f257a0af4049412b82560bfc828412b88ea0a0c2218aab14d209641e94107852604040728073096a193c0bf818125aa08942ee941d11de4a140839097028a3b842bb86f90256429c25990a08257018c26593c92a420e0c0ba8dad039a040c376410780e60394080829302fe060496a8225034e04f40a9846d096a4b54112941d11de4a1447288e1119a23b447188e70bba12bc35b8a850c9e0934ab18107258a0a2417288270566132c05490b302ea04aa083c86124ae1adc0468497186230cc75581070a7e5a1c4858f0909da169c85941a785260394959817e8303193c257808d237e4d141129487027a054c0c0903d096a507447481c511ce495c2ee934b1a8a5a1c276856e830312d4a0e88ef250a23a40e288e5119a23b447188e710c2177435b8a85088e06040d3825928ca0fb4a4195d700ee00143b58659021204140df81df20c631c47a694dd26e642ca0efc5dd082e54ac17483f3111906feaf28c42834f34cc6b28bbd1a825a7c3698d6f0d3a132c6264181896a507447288e111da210447188e724ae177430786b7150a111c12686f12ac6453c33e8bc51b322f1c5e18d470caa537429f96872166159c3a2966d0a261b9a0bfc64f096a521c0af8225283a426482088ed11c60934ab190aa8203039408090c10952159491482248223411ca0c8d7e820301740728073008e08141499463022205fc0808f41052a4b7caee893d044a085c09e894b0912123c2ee8a5b06023e62080c05d28c606044a59447264e53141f788e702ea142c3299257036604040d384a925aa557c11285dd247a296c27090b3037e054c7b041bfaabe22cc7b041a7856601740df8225018648f452d8f632cc6054c05d945f227a40d4250917719be125424f8347080a1bd20c0c05d218e4b54112923d14b2296c104417f82220a4c10280e500e612d40bf8c630302069c96a8a410e5208941448a5b10ca3d820d3c94b11ce06cc92b944702ea05fc631805d034e08942ee923d14b61e9c30d85812155069e0af811509f24e8a0c0cc6300ba0a4ca31820501ca023425a90b7218e12a496a92b30e52089409e941d247a296452d88e51f7605d47e188cd0992539428584fb09921c0410981a71f8905fe02e8047096a079425492d5044a1774a0e923d14b2296c473925703660824270817f0512026c0a9816b06b23d320bfc05d28c64b54112923d14b2296c25a941d11ca479446685890ca6082447392570366) (q (ReplayFast.packedGroup 6 0x1654a1243ff86f20fb603983151c7d0f4e37f8ea283f707ecb61437980e6386c1938379030e00f400a80f500e612d4a408e3d04f600f425a95b328f90eb60538dd08737333c188438580e6377cb5a80530d0d0de60398e41030e01cc1bc846f1c6d0de607a953900290da60398e3c8037006c9e2434b9db2029c6b742659dae029c6b6422da90a3d0a098c163073646f207ac07301ea08b400a8e1d069609940988e4c84cb01cc6e980731c3a099425584b51296549447284ed119a5394af194aa869703d411680731c3a00f47288015096a49540398e1d04ca1bdc72a894b06964e0468f434b9296239403993371c9e0bcc4a1883b1bdd099603994b71ca5092627a8ef8845b08b40fc423fa9023a22116c23f01ea51bc116824900e634ac69486f71a5909260398e4101ea099412484b5007a08fc03986f7056f520474742b580e638fc0d68e3c84cb092407a84b5007a1634229807329024ef2124c0f50b1a183c11f807304920a2414582651c8a1aac37b96f31cb5099603993b8849303d44a588e5119a479447688e3096a00f4a3e84ed0b1a185411f946f002a01cc2238265011201748f493d50b12539418382b5056e1da432f80ed124a229412482eb083e104c1a58e4729961be472f434ba16e532c750426581ea08fc00a80731c82099416ac063008255e2132c07328de046c37b8de4847f01ccad48d1d01ea005411f84b509a6239401e925b096a51f4276807304ca4cdc27a8e892bce0bcc4a18df884cb52046ee423f80e603d4a37925b0236005425a803d28fa13b426988e500e6111c16a93371c7e099411f42d5a4b60d72132c2f304c9046e0088de281eb01cc07a8e32820b058c33240f585fe03d40fc8015020a01cc252836906f2046c74c82d51a520d2c6f093371d22143c2e4837b8e220d3e2f787c715624d7428a854b0afd0d2e039834a85ab01cc02b834f09325ad42858de111723a4208dc01500e60dec92d82d5023634721bdc07300ae0d3c24c96b50a1623e46e84379894a01cc14695a928d2239c0d993530c1e061c9318e408317062c496887710d10da60398e9b2b5222ea07ac0f505ff01cc71b40f583f2005408280731c7a01cc25a85d509a2239447491e5038a47f407a862512c2066436682ff1a524cdc6f042ff85aa4cdc68e419985e6066216acd17267e378a07ac4b50baa134447481c523fa23948f2807301ea3a6c69489610d3e37840cc93371d2103d614684b50baa134447481c523fa23948f2807301ea258434f8a1d0c1e37440cc8d1d008a11fc237926300c64cdc2448c0f0b52172a0ccc4b50baa13444728447287a5ad207ac5d500e612d4696804508de0c040cc8de500c64cdc74a807f0a1e03d4553419980e63a8c6678e950bda2aa208dc04500c611bca618950820b041403984b5002a046c6eb84cd05aa34842698b4f266e49844728df31cce05d447085410dc9046e00a80730236374c7288e1d06d2347c02b803903323934b5a81d9995e393a0ccc05700e612d42ea949b2d6a239c47288e91c9e495c46681c516ba50d46f786fd0a7e158c37b8e568237005403982ff1bc2412c26683791d16046c74888b9266e142c1a78d28823701cc26683791d1612940478c111826162c28785c9069e34a4022806324c24cd44bd8199272a046c558807d0bde07640e38e9d07fe2a6c55a8809156d0de603984b50baa134447288e911c207148fe8d29266e4984748817527c90daeaa788b885ff00541ae82ff06d311bcb15435d80e637421a7c4b523fa4b8ca41434b999e32bc748432780e63902082c105199e005418cc3110a9213242f58336862301cc71f42ff80e607e4ad48d1c83f301cc70d41f58dfa42a2082c10500ba01cc25a801503f232347248e511c9a2fd499f804508de394c6678e4f0992570c47388e50366479446680a30b120acc32986fd1cae07d437a87f70b9507d634e93b50d85075e46685890ca6539428584c908de4cfc37a87df0fea20540eb852712aa07d476d8ae683f301cc71e810500e60bfc720807303f20c2e039933f1c850c062ed84d511ce48543eb860f09350bfe0398e41096a134c47288cd0b121da4a7288ed122a239c0d9805d28da0adc36b80730baa2ba42868e1b051a0bdc3d987d7242a4b2427b851f0d460c9c40a896d0fd50bde03986fd1c8d07d6237951f23de1a343ab84ea83af12342a891ef24c504160eb810500e634ac03986f71a51075e082807303ae1a9474641d7802a06e436b81f503ae412a0fac08903e9075e00a81b901121b5c039894b03ae247216ac0731c4256a47244105820a061e0398d1c820b04140dc8030820b0b5404486d700e6041470e81f51c99041602e86d700e612d4223894b2b5251b45e688e711da23946f58e2717ce412c5f182b7056a1b4c48a91e50d421a8ca6f93d50cbe061c49289230dfa22944b781051c610b5611286d7286a022403982d52b5239342488e4e85ab01cc15dcccf1c51074e26682bb03a611e215ed2c123f90a4e0a692de84b7183c34142058d860806242838483cb0d641bd41df8a76170caa594ba83a72bc4317863d2a1a119a0c0c4b509a6239446688ed1082238c4738879051a06020e6c05d247a3daa0dfcc270e21069e895922120ad05fe2ee8224822305d43724105883e1fac1ae41019e56029c6dd40e588ea) (ReplayFast.packedGroup 6 0x1cc1a793371ba10d3e0c084a7002a09341838113096a175426888e911ee239447088ed108201cc1d88ddf0df2379c3bd86812546183c1a743b180e6133434492610a7205d43728e3e86f7005408984b50baa134447288cd00e60dec03983c91ba2089400a81130baa076403983b11c6e132c0478307002a044c25a85d509a2239446688ed1282239c0c086b7150a01cc22383e717ea39541fd8657265e37bc2858555034a16f498e87df0d3a1b821f3c07307ce39121fdc4a724ae1b4cb43869d09da4c749ed94e887cf005408984b50baa134447688e3049a558c47288cd1082239c92b80730cae4cbc33f851f2d0e20921d8c3b106210f261d88307002a044c25a85d509a2239446688ed108219c403983c91bca374c6ef8657265e093433f877b0a4e379c2f68abb050e045456a43c9860e0ec403983bba66e38fa1d8c307002a044c25a85d509a2239447088cd11da238c0c086b700e614ec2878199199e5ad437284690b3630746108e551bca0024030805f02ea19541fb824d04d60eac15980a887571e5417488d912d620fc20f87e4860f044c0c0807307560c1c37d8d2c860f005425a85d509a22394466807303325534a318d271a2e014c18343ab802a01cc33884791a3e0a0c39743a78226005403985c303b238da1a4cdd7266e399a089c113030d0766aa392ec8227060408980731c7a005433884b503b2114c97684711182487446688e929ca134429185250a3a2abc526957b154907660ec86fb03b2005403982ff069208942f184d911ca479446693d5162a55340ba86a686930174b5a80450692005433880730bd61c1c3c083a708263a8a1d3c5e12afd0d2602e801500e6518c74a41d980e6076471b8349044a178c26c88e523ca2c5402e96b5095601cc71f866f1bd90d2602e96b500e632bc71f41d9802a01cc1a481d9044a178c26c88e5119a0deeaa68e4483b30174b5a801500e639145a381d8869339245a38e6c822706041d6801500e65a9c08982250bc6136447288e106ba023c1a486ab099a0dec98e83a71c9a30342a78e4f068637ba1d3c2250692023c03980152d4e178c26c88e511c20dec47688e30d6e2a141269563074e38f43558c0d2166303c64043a7802a093411283490d56133404780732d4e178c26c88e511c20dec98e853911da238c2c58343005605d44bb82b30df20ba42fb8e3d0e7e05746f6437b8d56023c73284ab0b321a24733854f068637ca1a4c08f002a5a9c35b8a850ce201cc1a48e4d17ea395472484b31c9e132c2a4931d285a06fa1a4c0150bc61364476884111c601cc1269563057e0d2471e808f0d6e2a141bd8c231902397a1bdc24d011e1adc542914f0c1e53ac71f84cb0a924c745f7942c8693005403984b31c890afe00a96a705fd044e15f835d0d561adc5428073011e018c266933724c216a40568175272a0d24022931d0a7200ac7448c0f0a9a152c99a8113275a01f4a7583670ada14040f5402b8b921b9401584d886930054338807308e24c0c73342bf802a5a9c039835d266e0afc71f84a7002a19c403985c90a1e12cc1bd8e8e857f00540398e6d0966399a0c0c18106f1094626485bd093e1bd20c0c349002a01cc4a5861b11da239442088cd04a2060416b82bf07610c0e3d9931a830300544a588ed1082186c128834911ca233403983bb07564c9c2c4876b0cb20f244a588e5119a162432a93270a1a1dac02e946d288e0fcc47688410c36094447188e710f206cc25a824d051a060490a83a70d021a1417580070ef21ec4212830311790eae00a894b11da210430d8251069201cc00a83bb1c66186c4a588e7036623b44718879096a09341468181242a0e9c1fd82e505d619641f383aa858b34b40538de4857f252c47288cd11da250447381b3096a195caa6869f28c60f4cb3e82c51a121b8403087b107ea1f9c44382be8777005403988fb17e22fcc1dd434980e60d241ff8d2b08da3a32016c8bf043205d4285802d27a911b603980a71bc611b474f807300ba5ad474984c90a9200544a5833711ce23942f588c323ca08949768b151cd633346ff446d80e6029c6f1841380ba518c00a43ff802a0ffc00a861b129623b4420825111ca233416b80730763104c99385890ed619645f583b0882701cc68e83ad80e60eb2128c2510efa1a021ffc94b11da21044a088e70366239430d84b50cae12cc34f946326a659f46848ddb0dc22a44148877b0ef21e5c1fa8ae30fcd0f4e4a588e5119a23b44a084b50cae1a7ca31932f0dc2164c548434980e60d2471943bb8c36252c47288cd11da21044a084b50cae553434f9463229e3424370806100be09441dd437980e6390a1a4c0731c860054126894b0c360a3434288e711da06cc43c88e310820e9c360800705d61a04351874106921dec3df434f89da53a2183d43301b107ee2e4850f069d049e20585b4802b005419340f5824e4f5200ac1f906f203d400a96c500e612d4384938109ae0f4a00ac1fb002a0de407a82d7060d00561ff80f5002a07ec039835d280639120fdc37901ea104c38281fa889f1b4c226d4351b9507ee0398e43007201cca34953511ce06cc3848e3d03f6391a209c3ff002a01cc6578e36860f022401c8057088e2f344a5876911ca0c1c2944405811212d42238bcd129623948f288cd23d24f54a4186db0b1e))) (q (ReplayFast.packedGroup 6 0x3024603810483f73a2cb248e6483033784b248dd6820b37746618d24805f0c840b08ba501be00bc2768a5312c9021e29f9242805701cc722802b044a06040828287010e07ec00a827100e6111ca3488e523ca2334111823b01124f54a7296450b2a38fc5f78130847701cc5eb81310709088e0fd94690ce201cc14b818704460886039822084470d5c71b41fb80e6378c039801526f639ac60d8ccf1d2607ec0988d2a810f0604082822500560a1c0398379002a09c43388087044608ec71e84470112591429c946911ca47949ea8175044a01ccb0792a91bd908ee03984471bba0e14b07844c844751a447481c511ce230c472869f00e6111c1118349270239946eb8e672c1e50d436a4223a8d2239c34f8073088e349468b960f01121b54a1a823a810f060408280150622061cae3846f004a088c0434311805606040828225050e0de4039844706220da4b078e3f286a37b21a4c01500e6111c2028c371bae372caec94a7020613b44ba431180e610146e8428780e6111c053828706f21a7c183946911ca11cc384831107b20352188cd2f0bc22aa441d85eb1a3230dc6934307802a029c63a429798ea0052143c0a7011e01cc25a844706f251a414388e5096223340c3847329060fb44cc850b0996066cb0c96450e120b1c29c86cb0b790a1e00a863d04e2029c0c396c907d908ee692949f1a4d04160c0802b020a0892110d3811bad0416110801100e638dc082937b0029041603980111c6e00540cc837928d223944668073096a111c68e9483020a3934b078def286a52aa082c37900e6041471e946911ce06cc03984472c1e4afc412410580e604120ccc46f198906060158225064e06643868181002a08eca318053265108ee039946328ca017468b418180e6029c11d8d29129616940c0423b814e01cca31946500a634aca1983d31a4d0666039819900ba518c720419986ba01cc0cc884f030d06660399337020b38fc0cc8e3c80570afc01581050e0a0886039835d00ba3ee4719412180e638ca082c02b002a01cc082812100da476ca328de11cd207eea0a803b2702576460b94e10a564fda090c0731c820054039865702420a5c0fd8471044229dc68b42218086104455641fb802a0a5c35b8a8500a2476c321841104de08843b6823a824301cc0fd8e32820b00ac112801500e612d4082812108f251944818e8b2b5e39a2082c01500e6010c082829704de1044143847127225694a9e4287802a4ba4082423b8cae29b45618679158d041608281fb00e6496c6f041fb80e62d1c6e8412180e6345c53b8d28820b01cc6e98a771ca1035603984b511ca4e04466836b1ccd00ae06a802b020a40540398e37002a18e400a92fd094e023c35b8a8500e62f3432981850622132c09081f997de5112090c6af02410616356860c820b0c5401540d58056015c0368225002a01cc06a8e9b030a3a2c8ed8e692d6a4e0474896550a92041474e418580da005403984b508f2526c4818181a70239a206ac06d002a01cc06a91db28ca592473640d580da005403984b528ca3a3c23c890329364ffc736402b844a00ac00a8187064e09dcb27402b844a00540398671005603540c29337014e018c0c08e9516a2195c3888aad0bde2aec2388af125fa1e1c9ae8ac70a462aca0c2c073096a34b46938657117251a428587e081ab00ac338822501aa029c388858b095607ea06ac073096634b2015c22500e600ac1dd8186805701cc0c3802b09663a3a015c671014e1c44a5d88e911ee239447088cd0a76170c00a8073096a1ffc0c286570cb23074b5a850f035a00ac004859b1cda0fdc135879525fa1f94276896d0a6203542994185896a5c520c0c2872c9d044e11d87168223139428a401583f20054a0c818102221bec00a8113096a175426888e5119a0614aa682bf80e639120ecc18d09da20fc0868536838f1df43bc8a8e830b0c1c1d68111802a044c25a85d509a22394466855d03021adc542807306f604440c28ccf29ca162415f850b193a26a455486f9038e29ac126867517ea393ca6e8ab8838f536c0e38a4f15790616088822506f60c1c00a8113096a175426888e703b2060435b8a8500e6111c0c28dd31c922fd400c84cd094e0d241fd866f1bdd0d26355822500324c74253807317ea005425a85d509a2239447088cd0aba1adc54286711c9e17cca55834308d237bc2ab85590a2a4eb437c8ba91bd219cc5d64185802a044c2ea81d900e638dc08984b50baa1344088822506f60c1c47381810d6e2a140398447030a3744253866f0992023c6f68bef07f506160398e3f002a044c25a85d509a223b44718111044a0934ab1818106f61aac36b88e511c2233435b80730a76143cb5a86e5068611a42cd80530012018402f8175030a194c3b486550fbe09ac1a4834f0566477c37a8dd5092a5b7a1a7cbeb07550d2636b8dcb17b2477c15983aa82230dec0398111057e38cc0c084a7002a044c25a85d509a2239446685890cb2194ca72850d0a221dac28591e523d20acc9ea83f302ea23b448a884111ce01cc223824d073619bc37c82510fbe37b45f58e470da61dec3408819102a17f420f88a482230dec1838113096a175426888e511c206040398349094e0d3c6e984cd0d124cdc93085390222393a1a4c307002a044c2ea81d900e60e9c1a4434f860e) (q (ReplayFast.packedGroup 6 0x5a1c22b800108d6142c1d08dec81ab00ac0dc85dd09ea32745c8402f84ae1074175402b929600bc091811b020a01b40158225002a01cc47291e5119a4f54a7281750a1633ec9c08c751ccd00be4a5812302360354015802f05ae1b5c03988ed11ca24548f288cd23d24f54a728589056608bc0ba83f301da142c3b586531c7e1c0412887df1c7a2fac72382c10baa1ecc0908884824701cc112802b005e046c6e894031c7d046e18a8104821f38f46f680871c690416017802b044a01cc082810f023638fc26485490bd626e4098411b80e60894082810f1a4e17ac0398225005600bc082810f1a4e046c2648549066d04160398e3d00e60054112802f00560354143818704de043c0828e3f0d6e0b5cae185d511da239448a91e5119a47a49ea94e50b120acc0ba80ed0a161dac329898d04a21f643ef896302461ecc5398a93102a205c182877b0455048e0398e468243205440b83550651046e68b94031a4d043e0528015005608940398ccf024504160178701005503560398e43005e1bec015402f821e046c082802f044a252c47288cd0442567406a411b82361adc082802b044a005403982231ba1046e082802f0056089403984b50236048402b86f703025ad406a84d2824301cc00a822500562a1411d8186820b0414087cccf005e00ac18c8224820b00bc00a810500e6374400a8073021e086c5da410f805600bc112801500e608ec04784a500a22edc0e9410580da31d2017c0731c7a043c0828ccf005e00ac36b84b5088e570c47388e524ae230c8f288cd23d24f54a72858907e6144411782ff09ea080422a86d30c32062a017c0731c7a043c17f929d020a570c47288cd29ca142c2c491e511da245447388c30baa01cc08782ff1c86194c082812123d20acc00a93d502ea00ac1128073056a347437c8251022a391c3ef802f2ae638d2082c10f00e6052435b81051bba0044732410580e6043c0a48447096a0054112802b030a1adc08282230baa375c26a881f11ce377c92b88c30402113a0ccc61909ea52d20a4c073021e00ac08d86f700e6043c542814903f601cc0878185a53a38da0a4c0730056089400a812384763472087c0730246061408781491c7a333c35b80730056089425a85d52b86239c47688e524ae24548f288cd23d24f54a889483056605d4329850b0332393c37e8251286a42a472b87df1bde205429f851f0ac50666ae188e511da24542ea8ccf00e638fc01591e523d20acc32993d502ea09443fa87df044a1bf400a863d0c5e01cc0528e4703f255cc2dd8e350d2e05845d04149824600ac03981f6821f061400a81230c7a01cc0cc8e3d00e638cc25a949b11ca2334a41850d00ae54442ea96b50056089400a8073088e374432988e70366099c71f86fd021e075c34e87e90621043e47392570dae0acc1668bef17d62fb47238149021e1ecc4128e350a7e0c840b0962083af133437a84350ede1fdc0528069044e09020ccc02b00e6066437b8e8c83332a1402b80150c7a00ac3178051044a01cc25a85d529365ad447388e524ae2334a8894830ca6142c37b8de318363a4c26686fd033650d47508dff0a7e075c0cc846308ca1234a2287f50b790666133863d0c5e0664166810f04aa1174367944483af04f40b085670f6e42da0ccc19b086a094434b87f70481061600a81230c7a00ac039818503321adc16d8c8d17ea393468f85d52b8609dc23792632a3e333c47688e5091e393c48a91e5119a47a42c486fd0566194c8548e570d362ee40eb42db8332061409180731c7a12d426988e5119a162432988ed122a0174a3680150c7a00ac2ea818704ee11bc17b869b0f660c043ba82db103506660918073061634720c2c123002a01cc6e881991a39048e039818502460d247458e4d12964c9c47481c506050d26039806d002a11e4481822506924c9c2ea94ab22aa2aa21a4c4b51296239447488cd038a520c193830380da11e400a805104b229a403b8b330a4e2aba091c073002a0614036847900ae01440158225096a048c7458c09180e39346ee825912960fbc266831511da239447486531d12210446681c50336520c03b850b0a4e1a04307846306061192091c073024638ca181c48d091e13fc28385bd0c1a4a3a091c0731c8201cc25a822508a60054036847912060c0c4a588e5119a520c47481c511da210447188e70366495c5e6865300a200ac223825900ee175418a85270a421a04091860f08c6123c71f8cb705660b9435d8dd106231b4c412430380ae01cc00a81f3096a111c74c8c151832394c12c894b07de175418a88e711da239447486551d2650d492b8841119a07146ff948300ee14fc369850d0a4e14842b186810f1e1d0c46d8628830b01cc1438e3d0056061402e8073005612d4269946d11da2394159891523ca23349ea94e50b1205d42858653064e17546678e3f04a21f7c3f883031c8d061654280731c86005497e86430d5601740399327298a0fbc28782b30ca638fc0c284c90dea1fd40fc42c388f2240c695428780e60054112802b1a3a374410d823a8013175425a84d311d223dc47288e111da238c29d86e52d6a143c004806100be51c413583f70f2a1f944b6896f065219b412b877d05860ba41a9853484e3170cb3a423b9ba22fbc661411b823639aa111c01117f22fec6618d20820b) (ReplayFast.packedGroup 6 0x2dca3488e523ca4f540ba802b162a00249328dec802b002400a8073003e00b400c8de105da0a5a00cc073003200b46f2802928d223a447b88e5119a23b4420894111ce00ac2f1869f17a22f5400a801f00a2002425a86571a12518c99786e107ea0034030805f152214343cb802f0c1e184430b94f7038e0762017c67b0c02071a016c02d003e0c1c004402d802a007c004937b0052006435b870c8053007c0398e4300124c2400a401f80e637440168073003e38dc35b8019005606e400a81f300e612d43bf80111d2a00a42e894ed29f200ba00fc01900e600ac016801f003201cc01581b9043e00c400a8639001200ac0dc80c301021c0c2f181b90bee103a018c07300320354720402d80e6374401686b7003200ac039801f076900b60398dd1005a00640158073003e00c471b40b780320afa018c009003201cc01581b9043e0054338953d018612d426980c511da239447788e31282233494287a52c4e09d40408e451c6600ac2f18015011e00242a484ab0996084c34e867103e601cc25a8beb1bda38d4b45825d082e05d40bb817b021a2d3415986e305d21974b56402d8032002401581b900e600b435b80b7006217a438540b79d3637843bf8e68806300b403980090a92006401584b5129623b44728941119a00c46eb8de505ea531a018c6b7037212d426580311cda53e401480108063195c34f88b1265d00b6193847100e6006400484b5005a378c6eb8de528d24ffca3188e51a2e0004466947d265e13b428f8c27168500b60398009003200ac0dc84b5043e007c0168e3728fa13b40df402d80e600640008030803f06e406c81dd005100660048019002a4dec039802d1c81006600f839b003100be47388e511d2230c46681c50249007e00c84b509a6239446685890ca6539428591e527aa05d40158b1500ba51b4159858b00e603b200cc0730032374405386ff005a01cc73490151a5100660398019003d00b6016805d001200ac039802f288e48f40ba817924ca37ea017c073005600b402e83ef0ca6511c0ba946d05664c9c2858179005d00b60398dd1005a029c05b80f701e103ee2818a65280a2e7a07bc297001103c60538073096a252c47288cd1a3a4ffc19c9482816f00b40538015001200ac0dc80c300e602dc5f780f0816f00b40538073096a02dc71b94f91a3902de01680a7016d03c604784a500a2074a05bc019001200ac0398e6b018a22b2016c0731ba201cc71980b7005a03c400484a5099a00ac03984b5034638fc6f688431c6903c600a8009016e129457884cd011e01cc01581b9018633dc0b7938b0a0618d42c38bef0e6d00b60398dd1005a02dc00c8009011e166434e86710a061c4c10c85e90ee6002401581b901860054039894b11ce06cc51a8e42816f01cc00c83b4805b01cc00c8009094a007e1da8dd08033002401581b9003201cc00a801f2a7a1bec35580f70df20be421f89950c8e017437b923d1d21007e37d802b003200240dc8015096a00b400f928d039900b601581b9003219c40048015005a191c4cd80b705f210fc4ca40b78d5603dc32184708033005400484ab00e60064a9e86fb00561be435580f705f203c405b84cd01f604140d185d102fa043c0e7886d11c20d0a087c6ab2a7a03dc0dc86f715f5041625586890a9e1bdc6fe40fb8dee3a42078c4ab0a921a2405bc6f71bc1006637d8015005606e400480730032007c25a84d311ca238471f80b700e638cc00a800909561a242a680f10056174425a84d311de4a140398ded2d3e38d2078c7d102de0a8419083e107c60fe41c5401f8d5612ac048854f02ae499405d82130d1248b40da80fb01e258dc97c801f041e4f14b0940198ce212ac2a486470d12006437c8de70842265490c81ba81ef0a84b794031a8c63912004c0f70012017401581b90062518c15f40f780e638f4004805d005601cc25a8a5b283a296491e88e502ea479446691e929ca1624159850b0ca603b671f802f9bda09442aa8128801301cc6e880731c7a002401581b9006212d4a0e88e5119a5444338806d08f223a40e285dd19fe17ccb8e810b00ee293433b80f6801300ac0dc80310ce201cc00480290e1a01cc01581b9006200bc06aca371c8900be0398e3300e6347401584b5283a23bc94288ed1282239c92b85dd002a01cc722865728c60004a408e3725fa13b4b438825028a54acaed8175090a450c5a6402981b20b12004c02b037200c40398029005e06a403983791c6600ac25a941d0dae239446687a511da24540398e3f17d600243bd9192805f01cc0d48029096a00ac0dc8031283a239446687a5002a01cc2238e33283a239c47688e30b1606cc92b85dd1c8648cc5f58825023e050429f86d30f32159c35086a30d7a391c01787f12d0e1b5c0f984f709de211c0c6889512d60c6c3f18a8b0642043a014c4cd005606e401884b5283a239c92b85dd011e19c4061801500e61adc355804d00520b0c98e92fd0c86018c29c84ed2bb6158cb4381450f5e04ecb0e80bb0ab20a841dc8bf7288900a637d80731c6e00ac0dc80310ce211c425a941d11ce230c00a80730ee2018c4da80d5005206b47274029837217cc33884710bba1be43a3802905420c845cb95230ece13b438f84550cd619cc55d40d5805612d4a0e88e71186133447288cd24ae177403980d509da))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc238807f010a019c14043278e26002c388431b897653ca18cc0091dcd070629781c1090a552c26743118012388a185c4bb096e377a184c4bb1bb108163ff93f9099e239c92b81b31186483482b87b304090c1e30c9622860b5bd41df8762860710b4213834685ff17b417f4301888a13d4243422b8f76111c29f86d310ba233c47e822a85ff10c408a953285e70024821426b85e609aa17cd1230012446217bc03b26b1081e103910485eb0bd4889910720ae004466e8ef885eb207c84c421182be045410893a285db002484d401f808a33dc666850302ae02ec00f42e98012444a15ec4b705790b960048e4a83bf1eec0ef42c58ba20b1212fc00928de410a062c49d018a02820c4c18904bd0b8e0ba825e827f13142a0813f02ee5a2a013c69f004d0b6e6018e3a858b10ec26c42c389ea4bc457442c1801242f215fc009219d0af658e923c856f296c7ad42b59142438a152c05d011212f457483db264a1b6214bc0091cc1073e0e78960850f00248c742798012435213acfcb208509ce89f950884cf093430d8e2a84c3002471c425d8e42397212bd3972a510956a33933c83df07bc37641a987ba06a2129c53b0b821eec2b1425180124652120c0091e3108ee0bc968a846b183c1468a1c84634374004919a845f086c86e422b810e4ea42b44105899a4c1c96293cb2a5e04140d841cf90b6073a113c7db16621914233422396024bda110c6432c21087e0048e7282bb17dc0ae421b8012434210cc34b20b1081e004910283ff00f415b40818102426a0fdd0af03f3002485641f7a1b2002487241e583022cdc048821283bb125417141d985ae0792063d095018d075e26583a081ef086c6614043896a03da007c089001d0076021801c83a7002c65b41cf81120caa0e6c7151ad1071e2ea8278837f4a6c11241bb844a404a0dac19b2d31041603180ab0b52023c0218331068a03cc34c82072569002e0059221020903ae07581b503765c1481040eb81d6194481441bb8ba6171480f41b58bce40dc2e7902a835b4e242e8895683530e6485741a3954611dc5508a9e8323078c58981ea831b0e7458792351609062e58d8b0b07222c7a0c2c18516ae0d345bb839716f9061ea838641140d0616206832f16ad043605d804d2412038a075d1c704e5002e005810c805713d4075400b820a486c015800b208506063d58ce880170414327800a82fb050c0ff400b801600ac6bd81050056433c85686fb2136092c092817d0bba105c4e4417da68a0892084c5f327062aa2078c04702a65662076d2a524f2406206ac4190b9e272201bc063014e133405680ed02f9002e01590cd0056410c08480a70056041425780d524521bdc01b800b21a649b481d40378dee12bc91492c50512089407890d328f20acc126803705c903c605380f122064cfc88b40f18ce2029c2af80d5095e489496282a52452089401f80f1220505f6a1c80aa82ef21bc436886123ca52920a5c13f127d052625d81830ba21672094c04100e5048e9739646823f578486741098dee00ac866802b1dce048c08f8225021200ac71c803f1956178c86782611ec9048e0848105024300fc04b4109805643340159043023e089437d802b021200ac37d8121023e089409490d3011a052432385e30246093426c88ed11c6558c8564123a12e44540918f76829304ec1268149228a296c7c341498976558c47188ed283a433a09dd11314b63dda094c02b0df6049408f8225054e1be421f82f914f1049682190ad0516426a090c02b208600ac3558121095e0dfc07b811f0249042677b8f031e36093408441258d5612bc1bf822500561ca4238921b02a617ccb1d8b21024a46340a29148824b42b40a2908122b5048e09f893f248904860158e23023e089401581211bb239d473085e307c9048635584a7199a0dfc07b8dd91cb239c473981452b8651740c188e511de2384942907f0b2d047e9a28104823712ec087c1430a7e13d4a0d410d80564332082c02b1c7103de25b84bb1e3103c63448063099a02ac056808f0da256842f180c901a200d403e81f10c160a041b783670e5616bc2d186f9215215ec17c8b8d19a22e22076c0630b520cc407982812569038658c80dc817308c414040b7a90a0a02030c043022a579c0a587dd0322138a015c6fb016e00ac37b900100c102de05c8009213a002482286ab095600ac04685990012437400480e1016e00ac35584ab011a16640768d7d04961a242a585150dee0a0c23c8b3881db002469d8f2300ae0af2070c0b7001200ac77480d59806151a05bc009213a12ac00480b70cde035486e80092436389469180390496567497194ae81ab12ac337809d0012035473f8c0309390356255866f013a035424e800911ae383206ac4ab00121ccc71d40b78d5612ac015808d0b32002486e80b700123d9a062c18301c102de02e80b681731bdc03040b7a70e4c2a030c6fb00c20206004909c80c3002486d80b700564884004864f215e1be4004802f0102093403090e4816f002486f408180124112039c091017600d2030c4190f6e175c3bd85790612206a02fc47114f500c625484cd011e4b14a3c93cb14de0b2c2d682a8805b00b46be402f85164112016cced2242094c82a402b801238ea014c23d26dd007e10780e2803302e411a401580025202004c01500e6) (ReplayFast.packedGroup 6 0x53c52084a905120a6419192d5029f053c07b81dd0d3e06f41128e3900ae0a84b0c82b3097e195c720414f81ee0b2406c92d5059203dc06c844703ba1a7c25c814f062a38fcb0c82c7036a526c6f686d311cd053e16480f701b202940ee869f097210bc0a7832b0996066cb0c8b01058e2fbcb05432b8656022c18a8dfa829f10bc2ae818f029e21ac0f387090be10cae2238be50aba25a4a1285390a7e37ec0c796de864708940bf8a1d10ca1052164c0f703ba38e452082990512577425c9043064612a434f86c10f8210520eec2c901b24b5416481dd06723902150ce411c7e170c15042c9859238e20eec1dd01b24b5419541b583365484011971d09961554475970b12c61cb40da432b8e0a390a0eec1dd05934bfc86a41dd8e0a39da07bc1dd097203dc112941d11ce06cc92b800902fe0b246ec84e117be3c0a164c4b901ee0894a0e88e70366495c004817f285238e427090ad00121f547b240f780123b9c00480f72086577471c40f7801203dc96a8e590f7a570a0eec2c9044a00241a184790656311c48188e9038a077478d8aef1da507761128c47001212e44ae832f076607721a1c2250e0a002478e8e772a3600e4a1f90748673175415042c980120b2419bd2ff1c710cbe73a959b1c450cae0048f1d233a39dcacd84a914b641d44228fa085934b5473b41dd9f3e3d44acd8eae837f0c0c16081bf05921334005808f04c212a4aee89ff015a1bfc23c91bf2a1648fc96686b10dea084c380840b03b90ca60058278860b12a42dc953b24625422181c00921ad06fe0df82c085ff090cac041bf84c212a491481be853b002c77841bf837e0c64a148224837f012c05281bf05fe3cf418183051f860a74acc95f32a36042c4748039038a3d6c190c07725fa190c97a43058012002c7d043039d6e002c75a42ffa4ba002411282f500aa0bfc1d991a085ff12a400590b719ea051491d84ed0a0e13fc9d584a3232d0bd678f800b1e3906fe0df80091ec906fe92e8009044a3b9c25d90ad0f7605140df923a85c715543c641bf89da06fa16ac69f0a7e12e4a8e8b1711ce2394225844924ae4a2c2b392370f721ec445742d18a7646da15ad40105922e4a150d641281e5472139c321054258b40aa827109c61c7c988837d0f9e0f82138c3210219095eb38844314bd091e0a99208840b018c123825700f902be95f82b91276224c05741b78f76188422d81b711921214b3741b7a916116a094c063034a23ac094863b169906461478e8283130fe41fe959480cf132c031808f095e4f241c1922505a236b4376823901990186033806081ef501c13040858b8614ec139407f85ca4272033c00300cb4b54130406180064b5471d4003836e0b5407b934501ee000cab7828900ea0ad4601807f00c2019410282f521520bfc8504065a2565b0482d4061896a52c2001c2b501ee02140c4870f00fe425c601803f088a029408a815f0422559c049869700ce019414495c509da2c6421581eb0b7e17b495d84cf11ce495c0d988c308ae000c01e819100c242946828271284a449c2a08f7a84e31eec95b827121e9064682d905704a641620c4c0f71806021437e803f02be0844049869703220aa207bc07f05ca0ad2042c07f21320c9c03f82b5010a002c07b8c0307d2300c2f787c7095657d46f78dd302c632a442f84ed0312393a07bc085268a021415a832700fe394407b800b1caa1f24af78e1c81ef0ad403f808500160fa47268dd3212e03dc0878dee810b0ad403f8009010a300c7254085856a01fc0428dd31ca2394c72682db8976066426942d580fe426215ad09d00ff01fc15a8c0304c10ad616d807e84ef0b0485f4255849a095203fc1b700fd078601a81cf8e6207c20dbd62b05aa11c205bc03d12b21204a40407f80fe0b040db934500fe0afc0db80b700ea01e403f800900ea01847b2810f215902de03f831900fe02dc0db8009097600fc08a815f2ace024c01180530512037427684d31f725494473907720ea1f5c37e9078816f06dc042c11502be11c4a518211106e02140338075016d06de130807e81ef579c54184ed05c5037e4a48e4280ff38ec03f812d007e48a408a934502be593c16a84891136024c95e83270e1a498466b82cb036e03dc1b0933b0552037c1ef8b45260101fe71d934500fe42fa0dbc82d2aa501fe86d807f036e1ffc3878e3b039e05949a38489091e0b3c0b29347007e029408a95670046019c03294852672037418183472cae07840f541cf80fe06dc3ff870f1c76073c13b8191814a48a408a815f0d0e5714011806700ca2c642d8903524fa06440f0c3810be1073e0db90af0f6e10643ff87d900fe38ec01f811502be0844ab386970d26008c03295c52656036c2d8835f170e2b7c2938b8e836f43940db90db21c201fc71d8277014a01d485787bb2452057c34395c509121234011806700ca2c648668ee924fa0a943f990dc836f439403f8e3b0dfa00fc052811502be559c011806700ca03742768b19085607ac0f085bf0bda05d40db91ab235a009c83d41b7807e057c0499229091a04540db830521c258fc4898f6701160ad42228ed52106073c83741b7807e057c0498289215e06dc7929185110246ca0dbc7bb203a3b5483782a520f901fe71d843d1c760c9c01f9229022a057c246809305520c1421882ff1a1a)) (q (ReplayFast.packedGroup 6 0x1842f98a4102fe089454e86d1010a42cc20b9114818f01e400980a702f612e40f180790026029c0bd806314820aa40638079014e1c320f1c07900c208947258e5918aa39da0bdc00902f638e4254955f208505ee03c804502f6573c71c417b802605ec25c8079014e01840bf8e3914820a2426788e70366078c86a417b80f24c3471c4013857e0c0c004801281e31b4c6fa401381e2004c03c833700c103c6009817b0632089425c8009283a23b44718a5b046a09f413082d505de0ae420b82e7051248840788f5085df488482942d5a442418213ec00904eb426c85682b92ad508d6327826082fb525471c417b802601e4a4a82608027004c092c0650449004e00490d7001205ec2ee84b90026446478e84d9058a257447291971f4247946898175288639da009c4b9001205ec2ee951d0d3e239c47688e524ae06cc4308941263e098425484e1024a3bdc781817d1e36045c76989ed185a04f40098eae82fb12a40048079212a498c11a8ed2824b1774a8e88e70366495c27084a9097200244ae8125215a30b47b241258bba547447381b324ae138425c895d02fa002482181e3051204943c241e38d3e06668f090d282fb12a40048079212a498c3078a1d05121e140be815906b241820bec13b051a3d42092c12502b23d920bdc30304c212e42ee84d511ce06cc0048a4105320a24aee817b21aa12e42ee84d511ce06cc92b800909c22874830861b229105ee004807914820a2425492630c1e4d4c86a41778a7e05e40bb952a81ef17542f18e0e80f3002403c8d7a802712e434f808b2bca0b540bd801280f301e413040d58eb61e8203cc0d5058203dc96a8078822f0a348f040f780122bd40dd8c7501aa03dc004827480f30024867807901aa03dc0048275037501e606a80f7095200240dd81170d6e557c03c8c552159059e8b794bb22ed045e0048d7b0012435408b815ba442098208bc26101aa03dc16080092086092ca8092d50449035606a921b02f9035608b8d7f01aa056c25d8167033205f408b81e31aae315439c41e38332059c06a81171aae4f8447388c3241a35820ccc1171afe059c0cc811722a506660b380d50976134c47388c324ae045c222943504021b4c6a14167822e059a0bec1171a39035606a815b05ae045c13e411f8baa066426c4117822e078c08f921b02f9078e08b81e3023e12ec26988e523ca28b40ba800921a2537c9328f6483c7045c25d82ef09a6040c47291e5145a05d408f85eb02c6078a08fc1170076002408f42f589760caa08bc11701aa0b5c0088318838f12e47dc800128f9059e6c280d5801235ec1a48261022e071c06a84b92972183c01d947d09da0e54112900106190356004800b04c20c9406a809922990356005816726860024192907704961adc145887b0c3a467c38191a508b2035417a955123310c960b3934300120b5c01d84b9297251f430784ed072a2e6c2c18125215a410c86890d9049603520e3c117064a0cbc3278225001200ec005834b2322071c8a6434b895e002425c94692972239c307834b26860a8c09e90cf069a03c47b2434d888a05fc1a6434b844a0c36a3488ed11c60024856830d20850d2600483438016435a197d345064b0024738800b065e39e20e3c145038d0c1e6f5810f1c4d06560b4829b0fa259644d880d703290ba6a21817528fd06d60df86eb1ab1056e0da8117822e486c0ad4117822e0b92163c047011a054cab28093091a0c920adc11705d25aec07b401b895a153c0ad93c30036161215ad6710d8d045e08b8223a43609820e1c4ad02ce108c5cd808d0992070c35f417d8076546c7024117822e098400488f521a9045e0048261068603dc0528117057e088c26686ff02fa24f414a848f0569088e0bf83070dfe434a0bec6b70c55045e1308c6301ee0984163817d00760d2407b8261022e0b1c0be83032bda51a481f88e724ae3f1ca89904882fb11140be92df02a6002411142c7822e09841a180f7058e318c01d834b06920d3a1a5c03b069621aa1a7c34f1ee20d3c01d81c7028206fc803434f888a583caf68f48858f0d0c13080f7014a05f414a800919d643b401d84b928d252e4474860f038a597498c8ac882fb43b4af69046822f098463182611e82029407b82610686045c163812d00760b24144817d2a2e52ec31088e7207e06cc3dd92b7209d05f6859817d1f7a57b47ab417d807614fc0be42c7825a00242228223a1ce3e6c04585412c8a43b208bd433002e5864163819b099648a40af848d022e139c111434b827a071a1a1c34306310c1e01d83068693071c09e92de868703dc01d95e10686098407b8eeb069200240058f4102be0d2c8c78009241a41c21a5c4bb0076487446188e929c63e8a1a1c34301ee0d2c1978ef2869b495c29f93e90da50d2e07b8c1f068703dc130834300123c5c1a4c03b2a363fa21a1c343151a43aa1a1c8031e82411a19cce412bde386a197c4b92b5d0caea408e3c81ef03dc191c261062b486c15f42d182f24d6c9d342c9808e4ac2159c169085e17aca1842a1ab3a143c5b241e58b9225a207bc0f705d907762548a4119320aa20dfc14502863cf207bc0f7036906f62aa84c90f19053e8f2814e836b00246bd414f83060b4436e94c081ef0b0407b81be823b33a43d481e481bb0374672811d129d03de25c80f703ba) (q (ReplayFast.packedGroup 6 0x412c01e807911363cc490d95e123810416061807911360414084812b18c63f8415e8ee2825724f425692df027a077c7f482bd1dd5042649e84ad058e439c7f58f6b14b63bb2082c0c3020a12dc084921b18c64e0c311903e8213041425b80c300f2226c90d82c72706188c08481bf03bd042603c806d1fa60af41324105820a318c85941058026110c30c80c300f2226c90d811b01e33ca412290868187030c17d82c8814301e401b889b003a028410f8e4100f20b5c03080f0814301e401b889b003a02840308e4f1c0e394415e8dd28143028400e821f1c8201e401b889b01e3381415e8dd0814301e405080e184de030e009952d00f1028603c80371136007400980a105ae0184061828d05560a1a061ce292096373c15e8e02814300dc57280791136007418580a103ca533c906845509ea389a050c0c3006e01e4572889b01c2018470380a11ba5038601b8ae500f2226c00e830b01c2096c2e486231c05038603c85c9099e239c47688c31082483422a904b09da33cc08a816304865c5c340877b1c61030e01b8079113600741858e912d3638a201bc01d01c2066401b80c3025608d40b040c3806e01e416b8061018612b407881050e1903c601b9569021204ac0fc94ed11de4a142e8807905ae0184009969f093a3d8a01bc07905ae01840618013001200dc66996b70e1900de03c82d700c200dc9c185f3027604240bf84b709aa239c43c80f08277004c221807905ae01840e68ab8806f002403c803f05ae018406180130276334ca9780370e1904ee0848013297a239c43c812b218a03c600980f1247a00340008267208104ae03c82d70255042600990c281c30074070921b002611c40848079027600fc00984712a62084209dc01308e201e4052817f221232f488184b3199e443c1b68ef481c3004c03c8e491cc2399c0538ccf1bad007600e81e300220b0409d832301c2097c2ee80090ff6239c92b81b3246609c44bc8f0284e317743fd88e724ae06cc9198a5b28fe05d44bc82b481c30c8c00e822303c6004403c806104e2038209dc2c1003a088c0f18011213e0b540048ef728fe47ac09d42d5803a0b92160c01d057f067403c42b58012510c7c3411f856a01e4030811f1fd90ad603c80611fd108d64bc85d509b2239c92b81b3246607e205bc07900c208d416d80b71d7108d603c80611f924bcc75e41c180f201847fc946f1fa505fe009800922b902e6a4280b88257018411a40f180263b9200ec0f1003a04aa09bc619249904ae07881e3044604dc112819302fe04ac03c80a7241a487447493e115f2318c771412b825601e405387bb028a0ad410b828903810ad60098079056a3b4c40384b5021d064e03c8193241a487447480a72be63baa0c9c00920e104de03c80f1007e078c16b81b92a620c8c09b803d0326400ca404193826e1eec14882be826f01e401f9531207e04dc0538ecb0976043c7a44137807e064c09b80f925250ad652d80091ea104ae631903e823759c403c803f056a024c10b813d02561eecb388079014e0b0475c811b1e790ad63dd828918de412c15a8935243a093a160c5dd24990afe79d84812d81007603c82bf25be0a54429801c857f01e4009829525be11c400e4137807e54c409b416180264302078c161033203c41118e3d00f2029c138c0f70012004c03c8225057e3764a0e8a5b09ea239c6fa92570aaa08041148e5882c30664111816081c30024070420182aa09c2078c199088a002403c80a70446004c15f8e711bb2526ca3f88e702ea495c4618a83040203c20b0c00900f2029c73880e1857e5b0471140c7802601e4020811502c2031c41b80e0857f12d4184429da90200f470f9435060d031e0528041018d0a1e2218ae514fd096e03c80a70142373c59485e32075028625d95f909a6000401e80a111c9091601e8acc846b004c7f1422d80264262050d1e50142507c1c441f98026002489d41e380260b020ccc013052d049603c81150026000c2f5813102c646f423887732e2e2b8208bc079020f01847ef401383f2004c1304065a42a1bf4790401380f201940308225020e12a42f1807900260c7c93a41078632041c1948012820f041c08b84f104c1045e08381250bc6002425d8065002601e402282610952045c26a88e711ca21e48f2819905da410c868828d26aa0914006800121b2099c7d24199824a178c25d811709aa23948f288e710f2002403c81e3208643448679355001a0004133847d21a5045e25481250bc6002425d801300f206640fc84d514b6239c0d99043051a045c7b2926304b60dfa08bcf6521a60dfc34e811683f300240f1c0652135066609285e30012433c25d84d511ce06cc254808d0012004c03c835b0b32078c14490430d3a11bc0cc41078976098426988e70366495c0928009097642b418a8c5500ca041c84b41e3801201e403280610186004c64d8c72833b0184112419780f201847f540c7885e34340b08115033a031c0cb417ba95a181c34a406580ca2f7c13040c7804608b2032c06504460984009800b044a031c14383af00f2029c14e8012818f0afc0bf81f90f7601e4520828909524d1c09e81c0810b3d2c3cf90588027004c03c84a504c205b49a340138012433c00490d7001238e403c80c70026029c0bd84b900c201140338a4125660814959813d00f2) (ReplayFast.packedGroup 6 0x3b2a00ac015003b007403280b70bc6014c25c8003001a01e404b80c321124d0c1248ef9027a504429f8ea8812f007403280b70bc6014c006800b00f2025c0508067095e489409e80c5209644a49f5912e818b000c00686b700f201b4a8e88e724ae230c97681a72b72086205bc0c3016e400400640c380ca38ca05bd21b0143014c032801d1ca248e470e409780a6019400e80031dfa48e4766405380ca08b201bc0031ba1007608b801d006e000c03c80a71d7500de03c80e100f20034a4a8003014e2ca46e792ed243a23a4b2a87071bcd007603c80a70006004c7608079014e004c0018f1108e200dc2598f0f003a3c3462388e5119a49bc02989c4803b01e405380030026007200ac07905ae0672001c00d02b6030c050801500ca000c0dc84bb270602dc04b80f10006005405080c303724e0c25d8065016e025c006800b211a4bbc8494097801a002c009807922de39b48bb816714b600fc0c188ef1f324a1404b952b2281030e050801500ca12ec05b80c7018a030c078c03d0012003400594812321030e050801500060034005908d05d2030a063c0a1002a019400184bb013a0034005801300f245bc736906d14b6507401f8f9911da025c471914113a655aa05bc00d0016004c896905d2d82443a050c01500120034005921b1cf100560508065000606e425d800d00f2078c063938309aa23b447288e323ca005401e80f105720b14689956b02f242cc11f812129023ec200ac00303c612ec0dc80a1018e4e0c26a88e523ca02dc1629203002a421a05bc00303c612ec0dc80a1018e4e0c26a88e500ca415c0a780b6818f019400180c7020212ec2f184cf11da238c006864f04f9040605081e3018e00f417a40f1807a0c6a063c58b03c6028405b887f038d02de032800320ae387452d947f1e9605d442640a1814201940018261001a01e401f8cab001251a447688e304e902860328003001212ec00680790622414c01f8cab0bc6133c15c906111da105ca2488e317810196004807902fa0032001c0a1044a01e400680130006525425d800b00ca02dc0628e6c816f01e400680130006525403280c7097602dc04480131cc239941358e6680cb004c03c8003001a1c1403240c78576388a032c065018e00f403c800d0026000c25d80f1053605a40ca87d10b7e533c36440f1802611c403c800300820454a968163106e59a2063c079001a004c00194951c3502860508224818b003400581ff1c5d02de01e832a814301e4006801300061c1403c800d0026000c23880a12c0e031a050c00d001601e40098003292a019425d809d024a0a749758e8a80cb01e400680130006525414b400d801a09e2021c03f2a6100de0098079073e3c2a00ecc3502610036006807903c6226c18c400d803a003410d800903c6207c867400d806e003400e804304c255a415f821b0ba2060c004809d00f20184856813f093a3d9201bc0090086426a006c0370086003405080b703c601e403082250012226c06294ed11ce06cc0788ed30c420a3425b8f1700ca3c7a078c07911364e9476540c5803a01e400681e31136090205bc00d008601e4116889b1dc102861308043095a05c403c400d8086028415f85d1030648f4a76800d0002239c47288ef036621e446191e511c24a14a6082ed03c60bcc14680b681870adc84640b78c42599c101845b090a0b740a4852103a1028600e821a8087010c03c80a70631010e130801d008602dc05082250ba2060c03c893d095a0a5405385f314ba085c0d740b7803a0984021893d095a02841128009231602dc52d8f9c816f0b6403c40a184c23d04021c07904c20074053804303c6086c0508225030651fc90d8192814301e4601800901425b0486740a1903e41c201bc01d00f200dc44d80a1018602dc07880c502023bbc062801d006e028406180f100f2226c05b8101020a207c874410580f2030c030889b01e253b447288ef250a174405b9569020a42d411d849d1ed9041603c80611136425c24e814b1efd040615e8101020a25e47714105a9da239c92b82bd2a263baa080c2bd2ad20404771861929da239c25688c308aa13b44779285057a174425b828f2d3e0ddc3d796771d4d040615e8ee0818b007401b80a101e201e4061889b018a01e406180611fd9031603c80611d76031408f40f1a1e201e444d80c3016e065c77684bb2dae134c00088e523ca507c078810112f242ca080c4bb09a6239c0d992570c32040462a90e6820301e40309127035a1602078c61909a6239c461845509da01e403084ad2ad242cc078828f06ee1ebcb3b8f6a81e312747be40b7816e412c0789671096e199a05bc0f1096e030c03c889b016e174415e86231d9502de08080b70381040603c8061018a536475e40c5896e01e403094c709a6000447291e5018903c68789671018601e444d8013020a03c4080848b28de3b62080c1010bba12ecb51410580f2226c061810100c23bb425d96d709a6000401e88e5093a479411b410180f201847fd946f1fa9030e03c889b01860414080825100f24b7c14a8fed00e2183c0918eee8203041406180791136004c22196710212040408d8c63058e3c1c0d7818314bd046e6319004820301e444d80c3020a004c2218109243601b416381af025604ec08d81008277004c0c182568257046c8164109820a)))) (q (q (ReplayFast.packedGroup 6 0x14e429f8f3d276e5102104c00900e200042638271046e042c5ef81fb04f617640a280a3018e4d7c104427b84fe088a138c009095201c4263819102162f7c0fd800f0bb2051405180c726be05d41158451179e054c0c9422b8f7605142ec80392692212c92b880d121e15aa0b2c1fb0aba3cf4097822a822b014c28c8248818f4d6c51640a382820b42038c0a3018e00240b2819100e204541d981db02cd04560c880710bb213d426382430d3e0454643816680e3176414a949525be04f40ed815318c6060c03881fb0f76183c9264191800200720b2c00901460426902800c8147031c000800902ca13d4051801309ea525463181fb028a030c0db8240814703140849495046e318c34f81fb0f76028a0b2c009018e09fc0508165292a088c631827103f5059613f810e822b05040bc89292d0d031e007801304ee15740008009292a2f7c254956503f604bc0a584c70112017412082970325003e13f800c8003031c00092210011000608a8009018e0154000800f255e215c0e288d1045e567480c8124822b0a1c0638a8d0011031e0dc8015057a045406381650486386417c4165837200540008191088a022434f897311824a9400940c78012031c02481150372005415e84f500020a4c96f953104de04f40fd8165047e090c2e0803b086506460d68e1903fd031e08a82bd048206e400a84f5088a0004044869f045e14ec4b9828d11824a940634115801201847a0811482cb131c044869f0f760c0208ac0610012010c0fd81b9002a0af40008089048213d4222869f0f76028c07885c10985028e310845b05222122000c0a305ae000400481152442064208ac1150025028e0008009001f2a3404040018372002400a82bd09ea111408a84c704f60ae470c82430d3e009c06382bf03f6059414f943502ce14fc369800f10aa2304051800111b90afe0dc8009002a38642228115098e02249a785390a7e36ac0b3427b848206e40048015057a111426380890d3e09ec95288c110ba14fc15f8047286a54c40b142bf8372002400a82bd098e0224222869f04f64a94460885d0a7e07ec3dd943502be058c96f82c902fa0a2479d427b80120454082827b18c607ea13dc1b90012005427a8115286a3d040b380c7028606da0f5c10305fd045600481151e82018208ac0a5057a06e4004801509ea114c01f8c0300c254c4a4a81fb286a04540af821108e209ecae286871632405c0f585bf0482111426380890d3e1eecb2894370a7e05f215ec27705774b5400442b7811a0c12102c3d10409019ea4a8066844f014411341b7852206da15ac3a91605007e048801e85371c8c14d429d897a0f6a0c3c30f030d003e263800e85371c6c390871d25c90a3622284c701121a7c14642978d3e08aa146c8a708b50a1e030801284ff486c004406f80720154125806e84fb05b495940e5850600b4072427981022d1c0a5427580aa3184957427389265802138c2912d2d064604084990185000e00181908353000c0d4402f800600ba016c003005909be001963e84d7000c1e7412f800604ba133c003281509960018bc884c3000c8dd425f80063a1212dc0031d05095e001902684a3000c691424980063832122c0031bed090e0018db68483000c870423f800646ca11bc003204908d6001911c845b000c65f4225800639f2111c0032355087e00191a88437000c8d742198006469a10bc0031cfd080e001902083ff000c6da41f98006366a0f2c00322c9078e001915883bf000c8af41d18006458a0e6c0032011071e0018cd48383000c8b341bf800646d20d9c0031b7106be00191ac835b000c88f41a780063fda0cec0031f550666001901e832f000c64f419580063e3a0c9c0031ecd060e0018fac82ff000c7d7417d80063d4a0b8c0031f5105a60018fa682cf000c6a6416380063de20b0c0032241056e0019022829f000c67e414b800643320a4c00321bd04fe0018ee88277000c87141318006461a095c003230104a60018da6824b000c83741238006460a090c0031cdd047e001917e8237000c888411780064622087c0031b6504260018d5c820b000c6c6410180062f2a07bc00320c903c6001907c81c3000c84240c7800635aa062c0031fa1030e00190448143000c83d409780063892042c00318ed01e60018c7880a7000c731403d80063a0201bc0031809005600190db000600547f3401d80063f9a00ad4770011004e0018d7c801b000c86d40099c76000e009800d001601e400180a700c2088c0f18261007e12bc962922500ce573c10282252c7617cc0048a9d0e061cfa004c00d00f200fcae780a7212e002c03384af244a04f4844956500f20184112909b010a00f421493c12141000e00480031dcd004e009800906860032009c1e300f2007416b8061001a1adc5428013002a00240508053006e422407b8bff28d2239c92b8097018609cc71e827f1bd9030e03c90891c69025e25c807905ae4224a3488e724ae00340058e3d09ea043c0a292cf1bda04a471f403780a6028400a81e30972000c00685e309aa239c92b8037268604f40a996db1d4d014e050801d002a01e416b8061001a002c0098053012e019c2f9963b016f11c455440a183c6002405080b700f2422471c40b78142003480080368143486c04bc33903c501960b78b2480a7078c0018eef2bde) (q (ReplayFast.packedGroup 6 0x276b3880e903a10016002800900bb4b54000402b801a09bc13b87bb0056010e0a18192805759c40154005813a000402180a103f207fc0808265021e04a402e800481431bfc030409f8be222dc3ec8a510019010e000800908e2004c03080430421027600480011806004a04dc061020902263d98db0800b13d400081b9011214ec16182a526660a746818ae90a1e00143dd87b90f62051c35088cf09be219c46f400180020072049c20b04250006007800b000100ce019886e802b153c05d922d015d00060008015027501c61268a6280df0904019d2570f760f5c362402794de002200ac27f002a01bc01381fb025e00cc2ec81fb025e052c2608177032500ce20b8169023e05e458a885710b223441ba968b19c6072a013c06f006609fc004800d0bb205ac02784a90136064c0bc81410a7e052c58a80f5004e2154059810324ae1e0ca77406f80121ca4019405f82460934092403384fe005402f8033016e01bc0fd812f082e01c404981e50a32090a049c5d903f609dc478801280e3077c0b4810f02f2042ca828873039501be00a8979009a01bc13b404d83be088c0879207014100ce019801505ae09fc02681fb082e1bf40388c52809b02ec0198671013a09fc1c68155009a011c1639443012623541e383bf077a1bf405a80db00e217e45dc8a8701a60e8c55e404d80be09fc05b4033802a0b5c02f827f01ca00cc04f804d12f207ec09780a303be087c5ba810e809b089412281db00a500ce00a82d700be0274072804d050a11ec13f80bb017207ec20b8a9703fa00cc0638153058e510c06e8133168a1642063c1fb05ae000cad840b9802a0b5c0728979016f089408a825080bf017c13f800d0326076c13b40a38bb21eec051808711fe08ea051c195026e067204fc223018e079204ac04102320dbc03e409194962a6c2908a9880bf09fc00a809d016e017c0a98cc9288606842aa922d0ec6132405d809105ae4e8c04a86fd00e217e44dc899f14d6027c39f8c50813f0104a4283bd047a028a04ac47102a6010404a848f274648b405d8091059e027c9b380b90551017e05b80bb04fe005416b805f00e217e40fb8421153a062421f83510881017e16b810d02aa037c156805e821b12c416b85550992137410082ab2772017e37e805e816f02dc04e82c6816f09fc2f980bb002a0b5c04e80b700e204342108a9d087e49640aa94852926167c22040b784fe17cc37e82170b9a02da08bc4a5009e140c0ab80bb0786494463a80e319ca564a086c23111ae045a069c1a314062afa051ca8105ba2a7204bc5cd0bb2086201fc41705bd005613f8081001a005404b8009001e114c04e80a3007e031e0ed8182807f318c01f80bb02a60b1c2aa92df245a04e4674871d168a4b0c05a40a389ea176463181fb0452240490e824f028a1eec0ed924d0dfe067416c9670812f0034037c5190025005600a8080809716e41134015801a090400a80090096052c989822e809709dc00095dd256629045ef8bfd027617640fd87bb09920adc38082fd0bf22e2c20d81f6804f4d6c9ea4015802a088c00a825b03ca090c08580550952000413085d915ba060c92e81fb028a0fc40de823e802b005413b8013004e042c025811f044a13042548bdf037a04bc0b482d10e0201c2025c5d9009611e43478aa880970024a1f8bdf03f608ac0614027804e012c08793130251012e9af95b5027a215c468959d0242047c254804b0136051414c81fa804f17cc10b812b043207fc26085d90216028c0b8925d03f60514063817502a6025ca7e8ad2802b00040e081b304be06bc08585d90262130446b80a3037e05fc92e81fb028a47ac063400f827600060c880090002486c0064001801e005427a85d9000202040d381928003009c004800f00021b5c04e921b05a609ac00685d902a6486c32784af03f6051458885f3288616ac0374027804e0902057ca090796036a013c009243600340048015041213d401380af03f625e4061409f8176054c1239035021a0cd41a38f4303da034a037c64f05c500561048165001209dc32781fb082e0ae400a933f00de052200ac64f002a00041d9818102ce06d42ec809e834f05e4b4389071a2505960b282768303486c087416582ca082413f800d0bb212a415c8729193207ec20b80af06ca060a0b2c20904ee003c00a82510dae059418b870c82cb003c04e82b90dae0b4c9dc83ea80df003c13c401582ca06040378e19002906060008165001e3f7a0b2c009001e01bc13a8519243608d204bc153017604d40c0966280df01540078001098e022403780150492069c0e684990376031491084f10e5208dc34f816480df003c085809700a6081c03780f72442486c4bc81e503be02bc0fd409784fe025c13692af10b20dd400492b309e204f40fd8417152a0032136c10b001e131c11a807f10c612a4ab28162812f042c263820900de025c050872910c605f2104c00f010101c62f285d90435003e104800904da01c40c8810b098e003c2ec851901460ecc0ca426d80124bfc104c20900e20004136823703ca146413d426d841201c4138826d0a3209da136c07104e2042c104800904e60a54a2481df00760bdc136821902ea05e4a21816884e7015413f80a104e6077a138c69f041200240388001098e022400a81cd088a4a9446091e510ba) (ReplayFast.packedGroup 6 0x24ba01ec049014e01840fe83310056011423386450f0e00642f9803d079a190201ec04900c6023c1f0820f01de24ba01ac7ab260100ce015804508ce012423f86450032029c03085f306621e1c00f804d099a00cc49c9478806711fc1a2936d093e01142338063011e024c274820f0c81007e02484cd068a018c047821324fe030427580fd0dd2477a00cc01f2236007c19894eb0092018c04780190c81007e02284a508c211bca75804908fe029c031801f067e00d428d803d0066014c38687c70c61014e252804508c211bca75833b247e0cfc23f8063011e133416681270dea127c302857f0f8a03ea026c049014e0c9a01ec04900c60114a75801f006a029c030803d0bed00d619d808f09965a0c2a495ff03562e7c2de860501f233e401a872d0c0e4bf435a403d8092129401e804508c211bca75801f067648fc23f80a7011e1f2c02684070816014c38684cd00ca1bd2029c33f19010136252803d003e012419f804508c211bc23f80a700c6023c2da8c810e1900f600f832d008a1294230846f29d60124053806303f600cc02685b50e1a00f420080a8809b00cc0fd84a5008a118423794eb065a012405384070806534c01ec82d04420132019c06703ed007e02284a508c211bc02480a700a60124053806100c607dc019803d003e06c2026c6d11072061201ec045094a118423794eb08fe023c26585490bd2309c01e8b9f0afe26e430287c50c921cdc05e8063011e00d410781ed030d00ce0fb84a529d6012404780330996152445f85e9184e00f40ea8b9e806700cc02284a508c2146c026807703f6129402480a7023601840dd8417008a118423794eb25fa18fc02f80a900de282403d86690c9501be02480a700c601f4119933b01210136252851b03ee00cc022846108de53ac3078049014e0184031804d010a041c0ad820300de01d2042c1fb0092029c0318417035a1e7c00f816280df002c97e825704aa0312026c045094a118423794eb00de20e4419804c80ef11bc02480a700c601d69b8870c80df0124053806100c601bc02686910ea20f52037ca092d8e10e2019c045094a11842378049014e018401983270f96575446981b080cf1294022846108de012405380538ffe0c9a019c045094a53ac0248063011e014c2658549169a084c302803301f233e401a8239271607c2019c4cb011e152410994510b7a17a437980330ff1014e024806300a602ac0b7924880a7012405380610bee1f2c03180ab02de31fa026ca99153e147c54d4049800204fa021c001001600ba01ec72d0aa600cc1e285b28067154c3d18212805f04fc001c00d0006002447a80a718c607ec017812d0e5256ac0a9850908e617cc2ec9496805f00bc0a580d9027500be63181fb014e48a47a092d505921224120802f02ea066c137822f0186170402181f929aa078a017c2f124bd0016600825e800700340268003004e0174001864f0011000e040803d03f600742ec8003000a0174986870c800b07ec01e801d0bb2000c0a28011000a09dc01984a90bb2090495f828f0d3e200449b8479241e1e44a17400583f600142ec802f10de556c009402f805e051403740338366098414780332ab500160fd81e503f2076407b81c104960122001c14504b6097c00192bf0d3e24dc4828661241e085c002808706e623ac122403d810207ec00e84170bb200f40208009095e4b1403392250be6081454e403d803a014c01e8013021607ecaad8871038a249c2ec827700ea4d0c151832080eb105c0a281490c6e568403b84ed0496515c3db870301c100f60fd84170bb20944aad810b18a621c40e289270e0600f2029c1fb0026556c6d492a4809b0134029801104ee501c0044029811e00a202ec01104ed014e02680990011013602681fb057600440ef81c100a6081c0f2812d257e0654498808b0a7e45840f1404da68a0022024d2bf082e222a015c46f2bbd003e14782ea800b105c3dd83b68003003c00582410012017402481fb00020024002807500560214a1a800d013609da024c2770056012403a806d000200240028085009a50d427a9207254a027c0be88c70a7e483c04486fd01c102160af84ad08460234a2480b10f5e1a7414481c71e760212024c009008e0004a988005286a00ac03a806d0092081c0b1800d007613d404f84570a7e231c907808903e9027e631847b01410126a488080805701d4002800900020124a1a802b1e4e003413b81fb01371eec0c9853f02860c72015c00900ea09dc0158000811b0234256859880eb000403a82d7050d01d6004800125aa0004004809b000a02dc63181c303f650d400680c304ee010e27a8043036d0016004805d000900ae0af803b053e23744658851244607aca57400580561bf400281fb016a027a02ac7b50f76086a002c2770012001401580a3016a1bf403a805501e2481c0d640558076015403680af009a03b406140af846a42a427a87b31131028e63181fb015e09dc00684f5254a231c9078253045d00ae00280b3014602d40048c6303f600ac05bcf410001028e05a800500da002400080a3016501d603a80008147053423d82930886318c0fd8149001a028c3dd8b23173a1f6421b8b8307260e945bf80d516f102d60578008816709dc0408b75029102be25692290001028eb3880e88143110c141802d1676))) (q (ReplayFast.packedGroup 6 0x4602480030021008ead58048803f1334024401b800610fa00cc0030101005e00182828027042c00982a1231a46740119148802747048e880232165000e00d80190012004c120921b0186012463181fb000600740c9800d0296036409d87010dfe07dc0a485df071d004e00d82410032030c0a580090092007c0018193045e004c09d87010dfe2bcc0fb8149002e186c8fc9531001a07ec2e283708027012400f822f0006064c2a080a7002609a40a487090ae607da00cc01b0012318c02495dd1e8209dc96f813d0006029c00981090032060c9f18236803301240fd95dd04ee029c00980190039006e16b802f0011000e004872900560a54010802903f6006c0018033006a1f6401840358092006c010800310fa1c2a019c021048100ae0a9802a80630154221809d158900ae024812d14820084014800300561f640fd801b25be21ac22182410bea03ac02a809d175d00a6024802900122bcc0ac82992a7d00a600d80030e160124018818f000200a4001815c806300042a796de80371bfc0008049107600c437f8049000600a42fb801a80631bfc0004005812e06642e082028007000c38080008007000c018804924360012018c049014e045c024887d000600a4053801304ee00ec124821726fe048200dc01b0009000e024818f086e27fc00181510bde079a00dd491003500a602480290006132c0d286628053589c0244025811e0122011c145007d003e12c892724e6003a00fc0490062000401288b9004600c4265971d254e007a012c031148e0002011c0a50046132c01880010a921fcc018819b09962c042e340238bda066c26580310002382c3f78d5b0a9200cc0119695011e10dc15980e728625c740f48cf92bfa07ec1c380cf0e62309c35a82af042615f40c24023814a008c01995fd033617b4b4a84cb03d1008e0cd85ed0062008c02892fd0996023c00085491c1653dc5cf87ef0ff9008e019819b0bda5a5401884cb2866008c00b802500d601a40008cf90a92309c39a87f3085600a413b80112c32098ca29836305e20872019c5ed0336514400080318576500c005805c803f1fe40d5801e805f011c9d88080804f002c13e80008043486c021401f8812497a00cc1450bb223c200ac013009200540fd80190016226c0138276803309fc0004015802609fc00a80c30092023c0318019003e00249598a41019203440f7401f809209dc021889a802b0054009801f00920004005889b04ee029c0f9804d005e00040058049014e0e3402682b100324d740dc85f30079007e02480010016226c13b80a703e6077400081b9003e17e4024800b113609dc053801903e60e3401982b1004220b400581f30092029c1c682b1005e00cc03196830372226c13b8045011e0064283803102e60ad458380d72b1e4cc40658417161a1bf4041811302c2117c57f403180c601cc475805919d21cac9ec402180c65a0c02284cd014e0e340fe8439141220c41af8367010611742d8811d031a075c0b9401f8002012403196830372002c44d8277008a029c1c6801f08722824010401f83720124000800b113609dc13380a7003207cc1c680350fb21d6459887ed0f421c946488031025e00bc158817303162c1c00f8398806b0124005889b04ee029c00c81f3071a00dc0ee838d037204bc0f9802f056205cc01a4037aa8a23aa01ac2b5160e2c2c00fc0d703922b4200ac013243601240478063014e00640f9838d037200bc28180410a0a13f413b8613113612ac01a8417006e4cb402982170b9a007c09e8b2724ca4e54090850f002a17dc41c82a716b100565b580151709007e02480190a0609dc44d84ab09fa1414031808f0082184c01b932d00a6085c053838d02424d74287879f003e0a9c5844053811e0b8201ac049014e01fa019c145044900be145807e805712b4a2c401f82ae091200cc0092436000402480190016226c13b4001800200ba00cc04900c6023c022801900124acca848a41041a0854066807c80330124022806300661194a618001009201140158019005e00cc02d806308ca014c005825d1682029ca858461091e4ee4155801f00c233e45af805f0be606949cd9683071600d202dc063014e0b2c8fa4053808a2ccc3a88669010500ce0008049014e0064237801f005e002c02693b90556133423f804500c6023c05685a90066014c02d83470232017e02f8ad916da14b45b3405f80be2b5c2938b6880bf148428f8ada80b701240538333045a053c03c828100e1014e3b68095068d013605381dc807b052c00e822f012e4e7a01ac00b0092029c031808f03a6180c30486490ebe03340d4402b80020064015802e806703e40f08cf880575234024401f80925c740008049003e0064017803d06820cc402280a700c217cc01a892f00561a4494b82808057000400c8049014e01842f98045003e00bc01a803d125e00cc237802a807b133407940358682023c07f81cf0a2900ce1a28341067a0cc423f8045011e05ec232401f80020064017801f2e3a0122015c05b0c81007e024801f091a00ac0cf80bf2cf204d4320833d078233a43968482805701240538061003e12a400c96a102e65aaa00fc049099a00ac1a283410662006423f8045014e01840478467247e19142f98787003e127c9b68111009a00cc41788230dea00d401e820d0d2a) (q (ReplayFast.packedGroup 3 0x5c57e8007018600340a093e70326008c117401b802200240138003000e00440048001003e12a4013800b003a557ca17862f03f6009427f841700421bf42f9935d01d6006c5c58b8500aa143c11f402180220024254829b005602940cb8736800f0024008800b003a00540368c7501865124144816d0022140c9708b2d19ee183c252804f0016007400a805700da092c80c884b10f2001c18980e3017a008409d8197003e00a48f784788043004467b800b003a005401c8b2d11e61a2c0a4401184ee00440108008801709fc000800b00220af2012c0250095000e00181dc805b000c016402b8d9e0122014c0250b0d) (ReplayFast.packedGroup 2 0x14b0032001c000800b003a00340fd841700220024254804f00360054036847908c213fc27691bf004e001c00186350042042c00282a10026003c11f4003802200240138002801b006c005801d002a01b400880090952557c016816b08f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39190 : (runProg 6 (evenMask 217) (s39190,get4 s39190 0) p39190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h72 h74 h85 h99 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3265,Z7434,(R u1 Z3 1)⟩,⟨Z905,Z4528,Z905,Z905⟩,⟨(R u91 Z1590 91),(R (R Z6070 u6 6) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2511,(R Z6930 u6 6),Z2511,Z2511⟩⟩,⟨⟨(R Z190 u72 72),Z3512,(R Z7543 u104 104),(R Z190 u72 72)⟩,⟨Z1037,(R (R Z4819 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1880 37),Z6390,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7012 u6 6) u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z560,Z3745,Z7638,Z560⟩,⟨(R Z1248 u72 72),Z5083,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2160,(R Z6620 u104 104),Z2160,Z2160⟩,⟨(R u120 Z2894 120),Z7118,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z732,(R (R Z3980 u8 8) u72 72),(R (R Z7771 u99 99) u104 104),Z732⟩,⟨Z1483,(R Z5710 u36 36),Z1483,Z1483⟩,⟨Z2377,(R (R Z6813 u21 21) u85 85),Z2377,Z2377⟩,⟨(R Z3099 u108 108),Z7340,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u120 Z3298 120),(R Z7463 u104 104),(R u65 Z24 65)⟩,⟨Z932,Z4621,Z932,Z932⟩,⟨Z1626,(R Z6095 u6 6),Z1626,Z1626⟩,⟨Z2560,(R Z6949 u6 6),Z2560,Z2560⟩⟩,⟨⟨(R Z322 u8 8),Z3574,(R (R Z7573 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1139,(R (R Z4857 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1902 101),(R (R Z6425 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2706 37),(R Z7035 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z621,Z3787,(R Z7663 u104 104),Z621⟩,⟨(R u74 Z1350 74),(R Z5150 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2227 44),(R Z6721 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2933 121),(R Z7144 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z763,(R (R Z4016 u8 8) u72 72),(R Z7794 u99 99),Z763⟩,⟨Z1510,Z5789,Z1510,Z1510⟩,⟨Z2411,Z6844,Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R Z7367 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3326,(R (R Z7491 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z985,Z4726,Z985,Z985⟩,⟨Z1657,Z6160,Z1657,Z1657⟩,⟨Z2585,(R (R (R Z6967 u6 6) u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z447 65),Z3632,(R (R Z7591 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R Z1170 u21 21),(R (R Z4888 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1971 37),Z6470,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7072,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z675,Z3824,Z7695,Z675⟩,⟨(R u91 Z1390 91),Z5382,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z6765,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z7297,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z784,Z4116,Z7833,Z784⟩,⟨Z1532,(R (R Z5980 u21 21) u85 85),Z1532,Z1532⟩,⟨(R u44 Z2436 44),Z6874,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3192,Z7393,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3443,(R Z7513 u99 99),(R u1 Z104 1)⟩,⟨Z1014,(R (R Z4782 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1760,(R Z6320 u104 104),Z1760,Z1760⟩,⟨Z2619,(R (R Z6992 u6 6) u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u74 Z509 74),Z3668,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u74 Z509 74)⟩,⟨(R Z1222 u8 8),(R Z5013 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),Z6556,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2827 u56 56),(R (R Z7095 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z709 74),Z3874,(R Z7743 u104 104),(R u74 Z709 74)⟩,⟨(R u91 Z1422 91),(R Z5466 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R (R Z6793 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u121 Z2982 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4352,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1551,(R Z6044 u6 6),Z1551,Z1551⟩,⟨(R u44 Z2452 44),(R Z6897 u6 6),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3219,(R (R Z7412 u21 21) u85 85),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3271,(R Z7445 u104 104),(R u1 Z8 1)⟩,⟨Z911,Z4548,Z911,Z911⟩,⟨(R u91 Z1597 91),(R Z6080 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R Z6936 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3543,Z7553,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R (R Z4835 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1889 101),Z6396,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2684 120),(R Z7022 u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z582,Z3750,Z7647,Z582⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5094,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2164 u108 108),Z6666,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2903 120),Z7126,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z739,(R (R Z3992 u8 8) u72 72),(R (R Z7775 u99 99) u104 104),Z739⟩,⟨(R Z1498 u85 85),Z5735,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,(R (R Z6817 u21 21) u85 85),Z2381,Z2381⟩,⟨(R Z3103 u108 108),Z7349,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3302,(R Z7467 u104 104),(R u65 Z28 65)⟩,⟨Z936,Z4662,Z936,Z936⟩,⟨Z1640,Z6113,Z1640,Z1640⟩,⟨Z2566,(R Z6954 u6 6),Z2566,Z2566⟩⟩,⟨⟨(R Z347 u72 72),Z3591,(R (R Z7577 u21 21) u85 85),(R Z347 u72 72)⟩,⟨(R Z1143 u85 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z6432 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2722 u21 21),Z7056,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z642,Z3795,Z7674,Z642⟩,⟨(R u27 Z1377 27),Z5177,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),(R Z6727 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2937 121),Z7158,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z768,(R (R Z4022 u8 8) u72 72),(R Z7804 u104 104),Z768⟩,⟨Z1514,Z5817,Z1514,Z1514⟩,⟨Z2416,(R Z6850 u99 99),Z2416,Z2416⟩,⟨(R u121 Z3149 121),(R Z7372 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R (R Z7496 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z1000,(R (R Z4739 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6244 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2589,(R Z6972 u6 6),Z2589,Z2589⟩⟩,⟨⟨(R u74 Z492 74),Z3639,(R (R Z7595 u21 21) u85 85),(R u74 Z492 74)⟩,⟨Z1184,(R (R Z4896 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1998 101),Z6478,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2781 120),Z7080,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),Z3837,(R Z7701 u99 99),(R (R Z696 u6 6) u10 10)⟩,⟨(R u27 Z1395 27),Z5394,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z6769,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z796,Z4250,Z7837,Z796⟩,⟨Z1536,(R Z5997 u104 104),Z1536,Z1536⟩,⟨(R u44 Z2440 44),Z6881,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3199,Z7399,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,Z7526,(R u65 Z125 65)⟩,⟨Z1021,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R Z1786 u36 36),(R (R Z6350 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2642,(R Z6997 u6 6),Z2642,Z2642⟩⟩,⟨⟨(R u27 Z518 27),Z3691,(R (R Z7619 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5021,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),(R Z6578 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2836 120),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z713,Z3881,Z7754,Z713⟩,⟨(R u91 Z1426 91),Z5478,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),(R Z6797 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7326 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4384 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),(R Z6048 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R Z6917 u6 6),Z2464,Z2464⟩,⟨Z3236,(R (R Z7417 u21 21) u85 85),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3280,Z7450,(R u1 Z15 1)⟩,⟨Z920,(R Z4561 u36 36),Z920,Z920⟩,⟨Z1609,(R Z6086 u6 6),Z1609,Z1609⟩,⟨Z2542,(R Z6941 u6 6),Z2542,Z2542⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3550,Z7558,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1113,(R (R Z4844 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1893 101),(R (R Z6406 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2688,(R Z7027 u6 6),Z2688,Z2688⟩⟩,⟨⟨(R u74 Z593 74),Z3756,(R (R Z7652 u99 99) u104 104),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5108,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),Z6696,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7133,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z753,(R (R Z4002 u8 8) u72 72),(R Z7785 u99 99),Z753⟩,⟨Z1502,(R Z5754 u36 36),Z1502,Z1502⟩,⟨Z2392,Z6825,Z2392,Z2392⟩,⟨(R u57 Z3111 57),Z7356,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,Z7477,(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4670,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,Z6127,Z1648,Z1648⟩,⟨Z2573,(R Z6958 u6 6),Z2573,Z2573⟩⟩,⟨⟨Z352,Z3599,(R (R Z7582 u21 21) u85 85),Z352⟩,⟨Z1147,(R (R Z4876 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1957 u104 104),(R (R Z6439 u21 21) u85 85),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 Z2738 101),Z7062,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z648,Z3810,Z7679,Z648⟩,⟨(R u91 Z1381 91),Z5364,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6732,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z7163,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z773,(R (R Z4038 u8 8) u72 72),(R Z7808 u104 104),Z773⟩,⟨Z1518,Z5851,Z1518,Z1518⟩,⟨Z2427,(R Z6855 u99 99),Z2427,Z2427⟩,⟨Z3166,Z7383,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z7502,(R u65 Z71 65)⟩,⟨Z1004,(R (R Z4749 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6254,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2593,(R Z6978 u6 6),Z2593,Z2593⟩⟩,⟨⟨(R u74 Z498 74),Z3645,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u74 Z498 74)⟩,⟨(R Z1196 u85 85),Z4906,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6534 u99 99),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2792 120),Z7085,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z701,Z3854,Z7719,Z701⟩,⟨(R u27 Z1399 27),Z5436,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6775,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),(R Z7311 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4288,Z7843,(R Z802 u8 8)⟩,⟨Z1540,(R Z6029 u6 6),Z1540,Z1540⟩,⟨Z2444,(R (R (R Z6888 u6 6) u21 21) u85 85),Z2444,Z2444⟩,⟨Z3204,(R Z7403 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3471,(R Z7533 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1028,(R (R Z4796 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6360,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2647,(R (R Z7003 u6 6) u99 99),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z544 91),Z3699,(R (R Z7623 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u120 Z1231 120),Z5033,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2119 44),(R Z6590 u99 99),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u120 Z2841 120),(R (R Z7104 u21 21) u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z717,Z3885,Z7758,Z717⟩,⟨(R u91 Z1430 91),Z5489,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2366,Z6803,Z2366,Z2366⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7330 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4444,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),(R Z6053 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6921 u6 6),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3245,(R (R Z7421 u21 21) u85 85),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3289 u56 56),(R Z7458 u99 99),(R u65 Z20 65)⟩,⟨Z927,(R Z4580 u36 36),Z927,Z927⟩,⟨Z1621,(R Z6091 u6 6),Z1621,Z1621⟩,⟨Z2553,(R Z6945 u6 6),Z2553,Z2553⟩⟩,⟨⟨(R Z297 u72 72),Z3566,(R (R Z7568 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1135,(R (R Z4850 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1897 101),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2693,(R Z7031 u6 6),Z2693,Z2693⟩⟩,⟨⟨(R u74 Z605 74),Z3776,(R Z7657 u99 99),(R u74 Z605 74)⟩,⟨(R Z1330 u10 10),Z5127,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6715 u6 6),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2929 57),(R Z7140 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,(R (R (R Z4009 u8 8) u36 36) u72 72),(R Z7789 u99 99),Z758⟩,⟨Z1506,(R Z5774 u36 36),Z1506,Z1506⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,⟨(R u57 Z3118 57),Z7360,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3310 120),Z7483,(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4688,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6148,Z1653,Z1653⟩,⟨Z2580,(R (R (R (R Z6962 u6 6) u21 21) u85 85) u99 99),Z2580,Z2580⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3615,(R (R Z7586 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1158,(R (R Z4883 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1961 37),(R (R Z6444 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2758,Z7068,Z2758,Z2758⟩⟩,⟨⟨Z669,Z3816,Z7685,Z669⟩,⟨(R u91 Z1385 91),(R Z5374 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6737,Z2276,Z2276⟩,⟨Z2946,Z7170,Z2946,Z2946⟩⟩,⟨⟨Z777,(R (R Z4046 u8 8) u72 72),(R Z7812 u104 104),Z777⟩,⟨Z1526,Z5958,Z1526,Z1526⟩,⟨Z2432,(R Z6861 u104 104),Z2432,Z2432⟩,⟨Z3175,Z7388,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3386,Z7507,(R u1 Z99 1)⟩,⟨Z1008,(R (R Z4771 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1735 u36 36) u38 38),Z6296,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2604,(R (R Z6983 u6 6) u99 99),Z2604,Z2604⟩⟩,⟨⟨(R u74 Z504 74),Z3661,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u74 Z504 74)⟩,⟨Z1202,Z4958,Z1202,Z1202⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6545,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2817,Z7090,Z2817,Z2817⟩⟩,⟨⟨Z705,Z3864,(R (R Z7733 u99 99) u104 104),Z705⟩,⟨(R u27 Z1403 27),Z5456,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z6782,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z7317,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z813,Z4320,Z813,Z813⟩,⟨Z1544,(R Z6037 u6 6),Z1544,Z1544⟩,⟨(R u44 Z2448 44),(R (R Z6892 u6 6) u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3208,Z7408,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3489,(R Z7538 u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨Z1032,(R (R Z4802 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6372 u104 104),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2662,(R (R Z7007 u6 6) u99 99),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z554 91),Z3729,(R (R Z7628 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨Z2134,(R Z6596 u99 99),Z2134,Z2134⟩,⟨(R u120 Z2887 120),Z7112,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z726,Z3942,Z7762,Z726⟩,⟨(R Z1469 u21 21),(R Z5611 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R (R Z6808 u21 21) u85 85),Z2371,Z2371⟩,⟨(R u44 Z3066 44),(R Z7335 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z892,Z4508,Z892,Z892⟩,⟨(R u91 Z1580 91),(R Z6062 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6926 u6 6),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3259,Z7428,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3267,(R Z7435 u99 99),(R u1 Z4 1)⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨(R u91 Z1591 91),(R (R Z6071 u6 6) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),(R Z6932 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z191,Z3515,(R Z7544 u104 104),Z191⟩,⟨Z1038,(R (R Z4826 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1881 37),Z6391,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2678 120),(R (R Z7013 u6 6) u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z565,Z3746,(R Z7643 u99 99),Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5089,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2161 74),Z6654,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u120 Z2896 120),(R Z7119 u99 99),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z733,(R (R Z3982 u8 8) u72 72),(R (R Z7772 u99 99) u104 104),Z733⟩,⟨(R Z1494 u85 85),(R Z5711 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,(R (R Z6814 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3100,Z7341,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z3299 120),(R Z7464 u104 104),(R u65 Z25 65)⟩,⟨Z933,Z4644,Z933,Z933⟩,⟨Z1628,(R Z6096 u6 6),Z1628,Z1628⟩,⟨Z2563,(R (R Z6950 u6 6) u99 99),Z2563,Z2563⟩⟩,⟨⟨(R Z323 u8 8),Z3575,(R (R Z7574 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1140,(R (R Z4858 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1904 101),(R (R Z6426 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2708 37),(R Z7036 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z631,Z3789,(R Z7664 u104 104),Z631⟩,⟨(R u74 Z1353 74),(R Z5151 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2229 44),(R (R Z6723 u6 6) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2934 121),(R Z7147 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z764,(R (R Z4018 u8 8) u72 72),(R Z7795 u99 99),Z764⟩,⟨Z1511,Z5793,Z1511,Z1511⟩,⟨Z2412,Z6845,Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R Z7368 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u65 Z64 65)⟩,⟨Z989,Z4728,Z989,Z989⟩,⟨Z1658,Z6237,Z1658,Z1658⟩,⟨Z2586,(R (R (R Z6968 u6 6) u21 21) u85 85),Z2586,Z2586⟩⟩,⟨⟨(R u74 Z486 74),Z3633,(R (R Z7592 u21 21) u85 85),(R u74 Z486 74)⟩,⟨(R Z1174 u21 21),(R (R Z4889 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1972 37),Z6472,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7073 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z681,Z3830,Z7696,Z681⟩,⟨(R u91 Z1391 91),Z5383,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),(R (R Z6766 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2951 57),(R Z7299 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z787,(R Z4216 u36 36),Z7834,Z787⟩,⟨Z1533,Z5985,Z1533,Z1533⟩,⟨Z2437,Z6875,Z2437,Z2437⟩,⟨Z3193,Z7395,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,Z7520,(R u65 Z115 65)⟩,⟨Z1016,(R (R Z4784 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1761,Z6340,Z1761,Z1761⟩,⟨Z2621,(R (R Z6993 u6 6) u104 104),Z2621,Z2621⟩⟩,⟨⟨(R u74 Z510 74),Z3670,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u74 Z510 74)⟩,⟨(R Z1223 u56 56),(R Z5014 u36 36),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2096 121),Z6558,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2829 u56 56),(R (R Z7096 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z710 74),Z3875,(R Z7744 u104 104),(R u74 Z710 74)⟩,⟨(R u91 Z1423 91),(R Z5468 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6794,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2998,(R (R Z7322 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R Z825 u72 72),Z4360,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1552,(R Z6045 u6 6),Z1552,Z1552⟩,⟨(R u44 Z2453 44),(R Z6898 u6 6),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3232,(R (R Z7413 u21 21) u85 85),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3274,Z7447,(R u1 Z9 1)⟩,⟨Z914,Z4550,Z914,Z914⟩,⟨(R u91 Z1598 91),(R Z6081 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2532 121),(R (R Z6937 u6 6) u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3546,Z7554,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,(R (R Z4837 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1890 101),Z6400,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2685 120),(R Z7023 u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u44 Z583 44),Z3752,Z7648,(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5095,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6680,Z2170,Z2170⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7128 u99 99),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z747,(R (R Z3996 u8 8) u72 72),(R Z7782 u99 99),Z747⟩,⟨(R Z1499 u85 85),Z5736,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z6819,Z2382,Z2382⟩,⟨Z3105,Z7350,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3303,Z7474,(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4664,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,Z6115,Z1642,Z1642⟩,⟨Z2567,(R Z6955 u6 6),Z2567,Z2567⟩⟩,⟨⟨(R Z348 u72 72),Z3593,(R (R Z7578 u21 21) u85 85),(R Z348 u72 72)⟩,⟨(R Z1144 u85 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1939 101),(R (R Z6434 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),Z7057,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z643,Z3799,Z7675,Z643⟩,⟨(R u91 Z1378 91),Z5178,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z6728 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2939 121),Z7159,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z770,(R (R Z4024 u8 8) u72 72),(R Z7805 u104 104),Z770⟩,⟨Z1515,Z5818,Z1515,Z1515⟩,⟨Z2417,(R Z6851 u99 99),Z2417,Z2417⟩,⟨(R u121 Z3150 121),(R Z7373 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R (R Z7497 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1001,(R (R Z4740 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6245,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2590,(R (R Z6973 u6 6) u99 99),Z2590,Z2590⟩⟩,⟨⟨(R u74 Z495 74),Z3641,(R (R Z7596 u21 21) u85 85),(R u74 Z495 74)⟩,⟨Z1193,(R (R Z4901 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1999 101),Z6494,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2784,(R (R Z7082 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z698 74),Z3839,(R Z7702 u99 99),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),Z5400,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R Z6770 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z7308,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4252,Z7838,(R Z798 u8 8)⟩,⟨Z1537,(R Z5999 u104 104),Z1537,Z1537⟩,⟨(R u44 Z2441 44),(R Z6885 u6 6),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3200,Z7400,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z7528,(R u65 Z126 65)⟩,⟨Z1025,(R (R Z4792 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1787 u36 36),(R (R Z6352 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2644 u99 99),(R Z6998 u6 6),(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R u27 Z522 27),Z3692,(R (R Z7620 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5022,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2112,(R Z6580 u99 99),Z2112,Z2112⟩,⟨(R u120 Z2837 120),(R (R Z7101 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u74 Z714 74),Z3882,Z7755,(R u74 Z714 74)⟩,⟨(R u91 Z1427 91),Z5481,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),(R Z6798 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7327 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4412,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),(R (R (R Z6049 u6 6) u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,(R Z6918 u6 6),Z2465,Z2465⟩,⟨Z3237,(R (R Z7418 u21 21) u85 85),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3283,(R (R Z7453 u99 99) u104 104),(R u1 Z16 1)⟩,⟨Z921,(R Z4564 u36 36),Z921,Z921⟩,⟨Z1617,(R Z6088 u6 6),Z1617,Z1617⟩,⟨Z2548,(R Z6942 u6 6),Z2548,Z2548⟩⟩,⟨⟨(R Z294 u72 72),Z3551,Z7559,(R Z294 u72 72)⟩,⟨Z1132,(R (R Z4847 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1894 101),(R (R Z6408 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2690 120),(R Z7028 u6 6),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z596,Z3763,(R Z7654 u99 99),Z596⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨Z2181,Z6702,Z2181,Z2181⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7134,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z754,(R (R Z4004 u8 8) u72 72),(R Z7786 u99 99),Z754⟩,⟨Z1503,(R Z5761 u36 36),Z1503,Z1503⟩,⟨Z2394,Z6827,Z2394,Z2394⟩,⟨(R u57 Z3112 57),Z7357,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z3307 120),Z7478,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4672,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z6128,Z1649,Z1649⟩,⟨Z2574,(R (R (R Z6959 u6 6) u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨Z406,Z3602,(R (R Z7583 u21 21) u85 85),Z406⟩,⟨Z1148,(R (R Z4878 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1958,(R (R Z6440 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u101 Z2740 101),Z7064,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z665,Z3811,Z7680,Z665⟩,⟨(R u91 Z1382 91),Z5365,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6734,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z7164,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z774,(R (R Z4040 u8 8) u72 72),(R Z7809 u104 104),Z774⟩,⟨Z1519,Z5852,Z1519,Z1519⟩,⟨Z2429,(R Z6857 u104 104),Z2429,Z2429⟩,⟨Z3172,Z7384,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R Z7503 u99 99),Z88⟩,⟨Z1005,(R (R Z4757 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨Z2594,(R Z6979 u6 6),Z2594,Z2594⟩⟩,⟨⟨(R u74 Z499 74),Z3647,(R (R (R Z7601 u21 21) u85 85) u99 99),(R u74 Z499 74)⟩,⟨(R Z1197 u85 85),Z4914,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6536 u99 99),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2797,(R Z7086 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z702 74),Z3859,Z7720,(R u74 Z702 74)⟩,⟨(R u27 Z1400 27),Z5441,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z6776,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R Z7312 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4304,Z7844,(R Z803 u8 8)⟩,⟨Z1541,(R Z6030 u6 6),Z1541,Z1541⟩,⟨Z2445,(R Z6889 u6 6),Z2445,Z2445⟩,⟨Z3205,Z7405,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3472,(R Z7534 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨Z1029,(R (R Z4797 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6366 u99 99),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2649,(R (R Z7004 u6 6) u99 99),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z546 91),Z3725,(R (R Z7624 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1232,Z5039,Z1232,Z1232⟩,⟨Z2122,(R Z6591 u99 99),Z2122,Z2122⟩,⟨Z2847,(R (R Z7105 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨Z721,Z3886,Z7759,Z721⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2367,Z6804,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7331 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨(R u27 Z1570 27),(R Z6055 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6922 u6 6),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3247,(R (R Z7422 u21 21) u85 85),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3290 u56 56),(R Z7459 u99 99),(R u65 Z21 65)⟩,⟨Z929,(R Z4584 u36 36),Z929,Z929⟩,⟨Z1622,(R Z6092 u6 6),Z1622,Z1622⟩,⟨Z2554,(R (R (R Z6946 u6 6) u21 21) u85 85),Z2554,Z2554⟩⟩,⟨⟨Z298,Z3568,(R (R (R Z7569 u21 21) u85 85) u99 99),Z298⟩,⟨Z1136,(R (R Z4851 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1898 101),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2697,(R Z7032 u6 6),Z2697,Z2697⟩⟩,⟨⟨Z608,Z3780,(R Z7659 u99 99),Z608⟩,⟨(R Z1331 u10 10),Z5131,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6717 u6 6),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7141 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z759,(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7790 u99 99),Z759⟩,⟨Z1507,(R Z5776 u36 36),Z1507,Z1507⟩,⟨Z2403,(R Z6840 u104 104),Z2403,Z2403⟩,⟨(R u121 Z3132 121),(R Z7364 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3313,Z7486,(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4700,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z6156,Z1654,Z1654⟩,⟨Z2581,(R (R (R (R Z6963 u6 6) u21 21) u85 85) u104 104),Z2581,Z2581⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3617,(R (R Z7587 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1167,(R (R Z4884 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1962 37),Z6450,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2760,(R (R Z7069 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨Z670,Z3817,(R Z7688 u99 99),Z670⟩,⟨(R u91 Z1387 91),(R Z5376 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R Z6740 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z780,(R (R Z4048 u8 8) u72 72),(R Z7815 u104 104),Z780⟩,⟨Z1527,Z5966,Z1527,Z1527⟩,⟨Z2433,Z6870,Z2433,Z2433⟩,⟨Z3178,Z7389,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,Z7509,(R u1 Z100 1)⟩,⟨Z1009,(R (R Z4772 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1737 u38 38),(R (R Z6297 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,(R Z6988 u6 6),Z2606,Z2606⟩⟩,⟨⟨(R u74 Z506 74),Z3663,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u74 Z506 74)⟩,⟨Z1203,Z4963,Z1203,Z1203⟩,⟨(R u57 Z2067 57),Z6548,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2819,Z7091,Z2819,Z2819⟩⟩,⟨⟨Z706,Z3866,(R Z7735 u99 99),Z706⟩,⟨(R u27 Z1404 27),Z5462,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R Z6784 u99 99),Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z7318,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z815,Z4328,Z815,Z815⟩,⟨Z1546,(R Z6038 u6 6),Z1546,Z1546⟩,⟨Z2449,(R (R Z6893 u6 6) u104 104),Z2449,Z2449⟩,⟨Z3209,Z7409,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z187,Z3495,(R Z7540 u104 104),Z187⟩,⟨Z1034,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1034,Z1034⟩,⟨(R (R Z1870 u104 104) u108 108),Z6378,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7008 u6 6) u99 99),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3741,(R (R Z7629 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u120 Z1240 120),Z5072,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2148,(R Z6599 u99 99),Z2148,Z2148⟩,⟨(R u120 Z2889 120),Z7113,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z727,(R (R Z3974 u8 8) u72 72),Z7763,Z727⟩,⟨Z1470,Z5625,Z1470,Z1470⟩,⟨Z2374,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2374,Z2374⟩,⟨(R u44 Z3069 44),Z7337,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z896,Z4512,Z896,Z896⟩,⟨(R u91 Z1584 91),(R Z6064 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R Z6927 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z7440,(R u1 Z5 1)⟩,⟨Z909,Z4542,Z909,Z909⟩,⟨(R u91 Z1592 91),(R (R Z6072 u6 6) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),(R (R (R Z6933 u6 6) u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3539,(R Z7545 u104 104),(R Z192 u72 72)⟩,⟨Z1040,(R (R Z4827 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1885 37),Z6392,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2679 120),(R (R Z7014 u6 6) u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z570,Z3747,(R Z7644 u104 104),Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5090,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2162 74),Z6662,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u120 Z2898 120),Z7122,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z734,(R (R Z3984 u8 8) u72 72),(R (R Z7773 u99 99) u104 104),Z734⟩,⟨(R Z1495 u85 85),Z5725,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,(R (R Z6815 u21 21) u85 85),Z2379,Z2379⟩,⟨(R Z3101 u108 108),Z7343,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3300,(R Z7465 u104 104),(R u65 Z26 65)⟩,⟨Z934,Z4648,Z934,Z934⟩,⟨Z1629,Z6105,Z1629,Z1629⟩,⟨Z2564,(R (R Z6951 u6 6) u104 104),Z2564,Z2564⟩⟩,⟨⟨(R Z324 u8 8),Z3579,(R (R Z7575 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1141,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1936 101),(R (R Z6428 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2712 37),Z7054,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z634,Z3792,(R Z7665 u104 104),Z634⟩,⟨Z1355,Z5165,Z1355,Z1355⟩,⟨(R u44 Z2230 44),(R Z6725 u6 6),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2935 121),(R Z7149 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z765,(R (R Z4020 u8 8) u72 72),(R Z7796 u99 99),Z765⟩,⟨Z1512,Z5799,Z1512,Z1512⟩,⟨Z2414,Z6846,Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R Z7369 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u65 Z65 65)⟩,⟨Z992,Z4732,Z992,Z992⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6240,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2587,(R (R (R Z6969 u6 6) u21 21) u85 85),Z2587,Z2587⟩⟩,⟨⟨(R u74 Z488 74),Z3635,(R (R Z7593 u21 21) u85 85),(R u74 Z488 74)⟩,⟨Z1180,(R (R Z4892 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1973 37),Z6474,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),Z7076,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z687,Z3833,(R Z7699 u99 99),Z687⟩,⟨(R u91 Z1392 91),Z5387,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2296 37),Z6767,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2952 57),Z7303,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z789,Z4242,Z7835,Z789⟩,⟨Z1534,Z5987,Z1534,Z1534⟩,⟨Z2438,Z6876,Z2438,Z2438⟩,⟨Z3196,Z7396,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R Z7523 u104 104),(R u65 Z116 65)⟩,⟨Z1018,(R (R Z4787 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1762,Z6341,Z1762,Z1762⟩,⟨Z2627,(R Z6995 u6 6),Z2627,Z2627⟩⟩,⟨⟨(R u74 Z511 74),Z3689,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u74 Z511 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5018 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),Z6562,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2830 u56 56),(R (R Z7097 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z711,Z3876,(R Z7745 u104 104),Z711⟩,⟨(R u91 Z1424 91),(R Z5470 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6795,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z826,Z4368,Z826,Z826⟩,⟨Z1553,(R Z6046 u6 6),Z1553,Z1553⟩,⟨(R u44 Z2454 44),(R Z6899 u6 6),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3233,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,Z7448,(R u1 Z10 1)⟩,⟨Z916,(R Z4556 u36 36),Z916,Z916⟩,⟨Z1606,(R Z6082 u6 6),Z1606,Z1606⟩,⟨Z2537,(R (R Z6938 u6 6) u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3547,Z7555,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1108,(R (R Z4838 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1891 101),(R (R Z6402 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2686 120),(R Z7024 u6 6),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u44 Z584 44),Z3753,Z7649,(R u44 Z584 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5099,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),Z6690,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7131,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z750,(R (R Z3998 u8 8) u72 72),(R Z7783 u99 99),Z750⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨Z2388,(R Z6821 u104 104),Z2388,Z2388⟩,⟨(R u57 Z3106 57),Z7351,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3304 120),Z7475,(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4666,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,(R (R Z6118 u21 21) u85 85),Z1644,Z1644⟩,⟨Z2570,(R Z6956 u6 6),Z2570,Z2570⟩⟩,⟨⟨(R Z349 u72 72),Z3595,(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z349 u72 72)⟩,⟨(R Z1145 u85 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1940 101),(R (R Z6437 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2732 101),Z7058,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z644,Z3803,Z7676,Z644⟩,⟨(R u91 Z1379 91),Z5211,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),(R Z6729 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2940 121),Z7160,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z771,(R (R Z4028 u8 8) u72 72),(R Z7806 u104 104),Z771⟩,⟨Z1516,Z5820,Z1516,Z1516⟩,⟨Z2418,(R Z6853 u99 99),Z2418,Z2418⟩,⟨Z3155,(R Z7374 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3353,(R (R Z7498 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1002,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1002,Z1002⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6250,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2591,(R Z6976 u6 6),Z2591,Z2591⟩⟩,⟨⟨(R u74 Z496 74),Z3642,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u74 Z496 74)⟩,⟨Z1194,(R (R Z4902 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z2000 101),(R Z6500 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2786,Z7083,Z2786,Z2786⟩⟩,⟨⟨Z699,Z3840,(R Z7703 u99 99),Z699⟩,⟨(R u27 Z1397 27),Z5431,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R Z6771 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),Z7309,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4272,Z7839,(R Z799 u8 8)⟩,⟨Z1538,Z6006,Z1538,Z1538⟩,⟨(R u44 Z2442 44),(R Z6886 u6 6),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3201,Z7401,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3469,Z7529,Z141⟩,⟨Z1026,(R (R Z4793 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1788 u36 36),Z6353,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2645 u99 99),(R Z6999 u6 6),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R u27 Z531 27),Z3694,(R (R Z7621 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1228,Z5026,Z1228,Z1228⟩,⟨Z2117,(R Z6582 u99 99),Z2117,Z2117⟩,⟨(R u120 Z2839 120),(R (R Z7102 u21 21) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u74 Z715 74),Z3883,Z7756,(R u74 Z715 74)⟩,⟨(R u91 Z1428 91),Z5485,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2356,Z6800,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7328 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4416,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),(R (R (R Z6050 u6 6) u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,(R (R (R Z6919 u6 6) u21 21) u85 85),Z2471,Z2471⟩,⟨Z3239,(R (R Z7419 u21 21) u85 85),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3285 u56 56),(R Z7455 u99 99),(R u1 Z18 1)⟩,⟨Z922,(R Z4568 u36 36),Z922,Z922⟩,⟨Z1618,(R Z6089 u6 6),Z1618,Z1618⟩,⟨Z2551,(R Z6943 u6 6),Z2551,Z2551⟩⟩,⟨⟨(R Z295 u72 72),Z3563,Z7564,(R Z295 u72 72)⟩,⟨Z1133,(R (R Z4848 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1895 101),(R (R Z6410 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2691 120),(R Z7029 u6 6),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3767,(R Z7655 u99 99),(R u74 Z602 74)⟩,⟨(R Z1328 u10 10),Z5116,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6704,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2914 57),Z7135,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z755,(R (R Z4006 u8 8) u72 72),(R Z7787 u99 99),Z755⟩,⟨Z1504,(R Z5765 u36 36),Z1504,Z1504⟩,⟨Z2395,Z6834,Z2395,Z2395⟩,⟨(R u57 Z3116 57),Z7358,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3308 120),Z7481,(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4673,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,Z6132,Z1651,Z1651⟩,⟨Z2577,(R (R (R Z6960 u6 6) u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R u1 Z417 1),Z3613,(R (R Z7584 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1154,(R (R Z4880 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1959 37),(R (R Z6441 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2748 u85 85),Z7065,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z666,Z3813,Z7682,Z666⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6735 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z7167,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z775,(R (R Z4042 u8 8) u72 72),(R Z7810 u104 104),Z775⟩,⟨Z1520,(R Z5954 u6 6),Z1520,Z1520⟩,⟨Z2430,(R Z6858 u104 104),Z2430,Z2430⟩,⟨Z3173,Z7385,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R Z7504 u104 104),(R u1 Z89 1)⟩,⟨Z1006,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1006,Z1006⟩,⟨(R (R Z1733 u36 36) u38 38),Z6282,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2597,(R Z6980 u6 6),Z2597,Z2597⟩⟩,⟨⟨(R u74 Z500 74),Z3649,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u74 Z500 74)⟩,⟨(R Z1198 u85 85),Z4945,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6538 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2804,(R Z7087 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z703 74),Z3861,Z7727,(R u74 Z703 74)⟩,⟨(R u27 Z1401 27),Z5443,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6777,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z7314,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z804,Z4308,Z7846,Z804⟩,⟨Z1542,(R Z6031 u6 6),Z1542,Z1542⟩,⟨(R u44 Z2446 44),(R Z6890 u6 6),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3206,Z7406,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3473,(R Z7536 u99 99),(R Z165 u36 36)⟩,⟨Z1030,(R (R Z4799 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6368 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2651,(R (R Z7005 u6 6) u99 99),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z548 91),Z3726,(R (R Z7625 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u120 Z1234 120),Z5058,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2128 44),(R Z6592 u99 99),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2858,Z7108,Z2858,Z2858⟩⟩,⟨⟨Z724,Z3890,Z7760,Z724⟩,⟨Z1450,Z5596,Z1450,Z1450⟩,⟨Z2368,(R (R Z6806 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3052,Z7333,Z3052,Z3052⟩⟩,⟨⟨Z884,Z4468,Z884,Z884⟩,⟨(R u27 Z1571 27),(R Z6056 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2485 u104 104),(R (R Z6923 u6 6) u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3251,Z7424,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R Z7460 u99 99),(R u65 Z22 65)⟩,⟨Z930,Z4600,Z930,Z930⟩,⟨Z1623,(R Z6093 u6 6),Z1623,Z1623⟩,⟨Z2557,(R Z6947 u6 6),Z2557,Z2557⟩⟩,⟨⟨Z300,Z3570,(R (R (R Z7570 u21 21) u85 85) u104 104),Z300⟩,⟨Z1137,(R (R Z4852 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1899 101),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R Z7033 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R Z616 u108 108),Z3784,(R Z7661 u104 104),(R Z616 u108 108)⟩,⟨(R u74 Z1345 74),Z5136,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2224 44),(R (R (R Z6718 u6 6) u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),(R Z7142 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z760,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7791 u99 99),Z760⟩,⟨Z1508,(R Z5777 u36 36),Z1508,Z1508⟩,⟨Z2404,Z6842,Z2404,Z2404⟩,⟨(R u121 Z3136 121),(R Z7365 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R (R Z7489 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4704,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,Z6157,Z1655,Z1655⟩,⟨Z2583,(R (R (R Z6965 u6 6) u21 21) u85 85),Z2583,Z2583⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3619,(R (R (R Z7588 u21 21) u85 85) u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1168,(R (R Z4886 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1969 37),Z6456,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2762,Z7070,Z2762,Z2762⟩⟩,⟨⟨Z671,Z3818,Z7691,Z671⟩,⟨(R u91 Z1388 91),(R Z5377 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),Z6742,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z781,(R Z4084 u36 36),(R Z7816 u104 104),Z781⟩,⟨Z1528,Z5976,Z1528,Z1528⟩,⟨Z2434,Z6871,Z2434,Z2434⟩,⟨Z3180,Z7390,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3403,Z7510,(R u1 Z101 1)⟩,⟨Z1011,(R (R Z4777 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1749,(R (R Z6298 u21 21) u85 85),Z1749,Z1749⟩,⟨Z2613,(R Z6989 u6 6),Z2613,Z2613⟩⟩,⟨⟨(R u74 Z507 74),Z3665,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u74 Z507 74)⟩,⟨Z1206,Z5005,Z1206,Z1206⟩,⟨(R u57 Z2076 57),Z6550,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2821,Z7092,Z2821,Z2821⟩⟩,⟨⟨Z707,Z3868,(R Z7737 u99 99),Z707⟩,⟨Z1420,Z5463,Z1420,Z1420⟩,⟨Z2329,(R Z6785 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z7319,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z819,Z4341,Z819,Z819⟩,⟨Z1547,(R Z6040 u6 6),Z1547,Z1547⟩,⟨Z2450,(R Z6895 u6 6),Z2450,Z2450⟩,⟨Z3210,Z7410,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3508,(R Z7541 u104 104),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4806 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1878 37),Z6380,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7010 u6 6) u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3742,(R (R Z7630 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u120 Z1242 120),(R Z5078 u36 36),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u74 Z2150 74),(R Z6616 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 Z2890 120),Z7114,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z728,(R (R Z3976 u8 8) u72 72),Z7766,Z728⟩,⟨Z1476,Z5661,Z1476,Z1476⟩,⟨Z2375,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2375,Z2375⟩,⟨(R u44 Z3072 44),Z7338,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z898,(R Z4516 u36 36),Z898,Z898⟩,⟨(R u91 Z1585 91),(R (R Z6066 u6 6) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),(R Z6928 u6 6),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3270,Z7442,(R u1 Z6 1)⟩,⟨Z910,Z4546,Z910,Z910⟩,⟨(R u91 Z1596 91),(R Z6078 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),(R Z6934 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3540,Z7552,(R Z193 u72 72)⟩,⟨Z1041,(R (R Z4831 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R u37 Z1888 37) u38 38),Z6394,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2680 120),(R (R Z7015 u6 6) u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u44 Z572 44),Z3749,Z7646,(R u44 Z572 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5091,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2163 74),Z6664,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u120 Z2900 120),Z7124,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z735,(R (R Z3988 u8 8) u72 72),(R (R Z7774 u99 99) u104 104),Z735⟩,⟨Z1496,Z5730,Z1496,Z1496⟩,⟨Z2380,(R (R Z6816 u21 21) u85 85),Z2380,Z2380⟩,⟨(R Z3102 u108 108),(R Z7344 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z3301 120),(R Z7466 u104 104),(R u65 Z27 65)⟩,⟨Z935,Z4652,Z935,Z935⟩,⟨Z1635,Z6106,Z1635,Z1635⟩,⟨Z2565,(R Z6953 u6 6),Z2565,Z2565⟩⟩,⟨⟨Z346,Z3586,(R (R Z7576 u21 21) u85 85),Z346⟩,⟨(R Z1142 u85 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z6430 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2714 37),(R (R Z7055 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z640,Z3794,Z7673,Z640⟩,⟨(R u27 Z1368 27),Z5171,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2233 44),(R Z6726 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2936 121),(R Z7150 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z766,(R (R Z4021 u8 8) u72 72),(R Z7803 u104 104),Z766⟩,⟨Z1513,Z5800,Z1513,Z1513⟩,⟨Z2415,(R (R Z6848 u99 99) u104 104),Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R Z7371 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3341,(R (R Z7495 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,(R (R Z4738 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6242 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2588,(R (R (R Z6970 u6 6) u21 21) u85 85),Z2588,Z2588⟩⟩,⟨⟨(R u74 Z489 74),Z3637,(R (R Z7594 u21 21) u85 85),(R u74 Z489 74)⟩,⟨Z1182,(R (R Z4895 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1974 37),Z6476,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7079,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z3835,(R Z7700 u99 99),(R (R Z692 u6 6) u10 10)⟩,⟨(R u91 Z1393 91),Z5390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2299,Z6768,Z2299,Z2299⟩,⟨(R u57 Z2953 57),Z7304,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z793,Z4246,Z7836,Z793⟩,⟨Z1535,Z5988,Z1535,Z1535⟩,⟨Z2439,Z6878,Z2439,Z2439⟩,⟨Z3198,(R (R Z7398 u21 21) u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7525,(R u65 Z117 65)⟩,⟨Z1019,(R (R Z4788 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1763,Z6343,Z1763,Z1763⟩,⟨(R Z2641 u99 99),(R Z6996 u6 6),(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨Z512,Z3690,(R (R Z7618 u21 21) u85 85),Z512⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5019 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z6564,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2834 120),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z712,Z3880,(R Z7746 u104 104),Z712⟩,⟨(R u91 Z1425 91),Z5473,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6796,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4380,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),(R Z6047 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R Z6900 u6 6),Z2455,Z2455⟩,⟨Z3234,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,Z7449,(R u1 Z11 1)⟩,⟨Z918,(R Z4560 u36 36),Z918,Z918⟩,⟨Z1608,(R Z6084 u6 6),Z1608,Z1608⟩,⟨Z2541,(R Z6940 u6 6),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3548,Z7556,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1110,(R (R Z4843 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1892 101),(R (R Z6404 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2687,(R Z7025 u6 6),Z2687,Z2687⟩⟩,⟨⟨(R u74 Z592 74),Z3754,Z7650,(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5100,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),Z6692,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7132,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z752,(R (R Z4000 u8 8) u72 72),(R Z7784 u99 99),Z752⟩,⟨Z1501,Z5750,Z1501,Z1501⟩,⟨Z2389,Z6823,Z2389,Z2389⟩,⟨(R u57 Z3110 57),(R Z7354 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3305 120),Z7476,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,(R (R Z6120 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2571,(R Z6957 u6 6),Z2571,Z2571⟩⟩,⟨⟨(R Z350 u72 72),Z3596,(R (R (R Z7580 u21 21) u85 85) u104 104),(R Z350 u72 72)⟩,⟨(R Z1146 u85 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z6438 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2734 101),(R Z7059 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z647,Z3805,Z7678,Z647⟩,⟨(R u91 Z1380 91),Z5320,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),(R Z6730 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2941 121),Z7161,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z772,(R (R Z4032 u8 8) u72 72),(R Z7807 u104 104),Z772⟩,⟨Z1517,Z5841,Z1517,Z1517⟩,⟨Z2424,(R Z6854 u99 99),Z2424,Z2424⟩,⟨Z3158,(R Z7375 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3355,(R (R Z7499 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1003,(R (R Z4744 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6252,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2592,(R Z6977 u6 6),Z2592,Z2592⟩⟩,⟨⟨(R u74 Z497 74),Z3644,(R (R (R Z7599 u21 21) u85 85) u99 99),(R u74 Z497 74)⟩,⟨(R Z1195 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6510,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2790 120),Z7084,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z700,Z3841,(R Z7704 u99 99),Z700⟩,⟨(R u27 Z1398 27),Z5432,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z6774,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z7310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4276 u36 36),Z7840,(R Z801 u8 8)⟩,⟨Z1539,Z6010,Z1539,Z1539⟩,⟨Z2443,(R Z6887 u6 6),Z2443,Z2443⟩,⟨Z3202,(R Z7402 u99 99),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,(R (R Z7531 u99 99) u104 104),(R Z162 u8 8)⟩,⟨Z1027,(R (R Z4794 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1860,Z6358,Z1860,Z1860⟩,⟨(R Z2646 u99 99),(R (R (R Z7001 u6 6) u99 99) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u91 Z541 91),Z3696,(R (R Z7622 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1229,Z5029,Z1229,Z1229⟩,⟨(R u44 Z2118 44),(R Z6589 u99 99),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u120 Z2840 120),(R (R Z7103 u21 21) u85 85),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u74 Z716 74),Z3884,Z7757,(R u74 Z716 74)⟩,⟨(R u91 Z1429 91),Z5488,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z6801,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7329 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4432 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R (R (R Z6052 u6 6) u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,(R Z6920 u6 6),Z2477,Z2477⟩,⟨Z3240,(R (R Z7420 u21 21) u85 85),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3288 u56 56),(R Z7456 u99 99),(R u65 Z19 65)⟩,⟨Z926,(R Z4572 u36 36),Z926,Z926⟩,⟨Z1620,(R Z6090 u6 6),Z1620,Z1620⟩,⟨Z2552,(R Z6944 u6 6),Z2552,Z2552⟩⟩,⟨⟨(R Z296 u72 72),Z3564,(R (R Z7567 u21 21) u85 85),(R Z296 u72 72)⟩,⟨Z1134,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1896 101),(R (R Z6412 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2692 120),(R Z7030 u6 6),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u74 Z603 74),Z3775,(R Z7656 u99 99),(R u74 Z603 74)⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨(R Z2219 u108 108),(R Z6713 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2916 57),(R Z7139 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z757,(R (R Z4008 u8 8) u72 72),(R Z7788 u99 99),Z757⟩,⟨Z1505,(R Z5771 u36 36),Z1505,Z1505⟩,⟨Z2398,Z6835,Z2398,Z2398⟩,⟨(R u57 Z3117 57),Z7359,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z35,Z3309,Z7482,Z35⟩,⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R Z6140 u104 104),Z1652,Z1652⟩,⟨Z2579,(R (R (R Z6961 u6 6) u21 21) u85 85),Z2579,Z2579⟩⟩,⟨⟨(R Z429 u10 10),Z3614,(R (R Z7585 u21 21) u85 85),(R Z429 u10 10)⟩,⟨Z1156,(R (R Z4882 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1960 37),(R (R Z6442 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2753,Z7066,Z2753,Z2753⟩⟩,⟨⟨Z668,Z3814,Z7683,Z668⟩,⟨(R u91 Z1384 91),Z5370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6736,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z7168,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z776,(R (R Z4044 u8 8) u72 72),(R Z7811 u104 104),Z776⟩,⟨Z1524,(R Z5956 u6 6),Z1524,Z1524⟩,⟨Z2431,(R Z6860 u104 104),Z2431,Z2431⟩,⟨Z3174,Z7386,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,Z7506,(R u1 Z92 1)⟩,⟨Z1007,(R (R Z4762 u8 8) u72 72),Z1007,Z1007⟩,⟨(R (R Z1734 u36 36) u38 38),Z6284,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2600,(R Z6981 u6 6),Z2600,Z2600⟩⟩,⟨⟨(R u74 Z501 74),Z3651,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u74 Z501 74)⟩,⟨Z1201,Z4957,Z1201,Z1201⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6540 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2806,Z7089,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z704 74),Z3862,Z7728,(R u74 Z704 74)⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R (R Z6780 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z7315,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z809,Z4316,Z7849,Z809⟩,⟨Z1543,(R Z6032 u6 6),Z1543,Z1543⟩,⟨(R u44 Z2447 44),(R Z6891 u6 6),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3207,Z7407,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3475,(R Z7537 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨Z1031,(R (R Z4801 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6370 u104 104),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2656,(R (R Z7006 u6 6) u99 99),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z550 91),Z3727,(R (R Z7627 u21 21) u85 85),(R u91 Z550 91)⟩,⟨(R u120 Z1236 120),Z5065,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2129 44),(R Z6594 u99 99),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u120 Z2886 120),(R Z7109 u99 99),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z725,Z3891,Z7761,Z725⟩,⟨Z1457,Z5606,Z1457,Z1457⟩,⟨Z2370,(R (R Z6807 u21 21) u85 85),Z2370,Z2370⟩,⟨(R u44 Z3064 44),(R Z7334 u99 99),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z887,(R Z4476 u36 36),Z887,Z887⟩,⟨(R u27 Z1572 27),(R Z6060 u6 6),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6924 u6 6) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3257,(R Z7426 u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R Z7462 u104 104),(R u65 Z23 65)⟩,⟨Z931,Z4616,Z931,Z931⟩,⟨Z1624,(R Z6094 u6 6),Z1624,Z1624⟩,⟨Z2558,(R Z6948 u6 6),Z2558,Z2558⟩⟩,⟨⟨(R Z321 u8 8),Z3572,(R (R Z7572 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1138,(R (R Z4856 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1901 101),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R Z7034 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z618,Z3786,(R Z7662 u104 104),Z618⟩,⟨(R u74 Z1347 74),Z5141,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2226 44),(R Z6719 u6 6),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2932 121),(R Z7143 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z761,(R (R Z4014 u8 8) u72 72),(R Z7792 u99 99),Z761⟩,⟨Z1509,(R Z5780 u36 36),Z1509,Z1509⟩,⟨Z2406,Z6843,Z2406,Z2406⟩,⟨(R u121 Z3137 121),(R Z7366 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R (R Z7490 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z4724,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z6159,Z1656,Z1656⟩,⟨Z2584,(R (R (R Z6966 u6 6) u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z443 65),Z3620,(R (R (R Z7589 u21 21) u85 85) u104 104),(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),(R (R Z4887 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1970 37),(R Z6464 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7071,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z674,Z3823,Z7692,Z674⟩,⟨(R u91 Z1389 91),(R Z5379 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6745,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z783,Z4114,(R Z7817 u104 104),Z783⟩,⟨Z1531,(R (R Z5978 u21 21) u85 85),Z1531,Z1531⟩,⟨Z2435,Z6872,Z2435,Z2435⟩,⟨Z3181,Z7392,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,Z7512,(R u1 Z103 1)⟩,⟨Z1013,(R (R Z4778 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1752,(R (R Z6300 u21 21) u85 85),Z1752,Z1752⟩,⟨Z2616,(R Z6990 u6 6),Z2616,Z2616⟩⟩,⟨⟨(R u74 Z508 74),Z3666,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u74 Z508 74)⟩,⟨Z1212,Z5010,Z1212,Z1212⟩,⟨Z2086,Z6552,Z2086,Z2086⟩,⟨Z2824,Z7093,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z708 74),Z3873,(R Z7742 u104 104),(R u74 Z708 74)⟩,⟨(R u91 Z1421 91),(R Z5465 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6790,Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z822,Z4348,Z822,Z822⟩,⟨Z1549,(R Z6042 u6 6),Z1549,Z1549⟩,⟨Z2451,(R Z6896 u6 6),Z2451,Z2451⟩,⟨Z3211,(R (R Z7411 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3509,(R Z7542 u104 104),(R Z189 u72 72)⟩,⟨Z1036,(R (R Z4807 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1879 37),Z6388,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7011 u6 6) u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3743,(R Z7634 u99 99),(R u91 Z558 91)⟩,⟨(R u120 Z1245 120),Z5082,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u74 Z2152 74),(R Z6618 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u120 Z2892 120),Z7115,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z729,(R (R Z3978 u8 8) u72 72),(R (R Z7770 u99 99) u104 104),Z729⟩,⟨Z1477,(R Z5666 u36 36),Z1477,Z1477⟩,⟨Z2376,(R (R Z6812 u21 21) u85 85),Z2376,Z2376⟩,⟨Z3074,Z7339,Z3074,Z3074⟩⟩,⟨⟨Z904,Z4526,Z904,Z904⟩,⟨(R u91 Z1586 91),(R (R Z6068 u6 6) u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2499 57),(R Z6929 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7431,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39190 ok39190)
