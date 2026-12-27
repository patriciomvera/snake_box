import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s38456 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035937877538422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972559) (lf 8781343808202534502408) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 1044942878306795588) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105864873598982) (lf 109964250529850) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 417811) (lf 103363220234248) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 9445426598155821203470) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227619420) (lf 1044957166320730192) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 17044376608787) (lf 1134992877669023772) (lf 17044376608787) (lf 17044376608787)) (node (lf 139100906021045) (lf 135802303807520) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 8781370839695903424538) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700960)) (node (node (lf 8191210140077751713934) (lf 8265105198911463276568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1859779) (lf 1112516664463523908) (lf 1859779) (lf 1859779)) (node (lf 1621361843598295080) (lf 8560172043696106668064) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3522875))) (node (node (node (lf 1122437) (lf 125357412974692) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 1117015866312949856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430134419) (lf 990888684172312584) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1071977670210601052) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 123158725681248) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 1112473779885522958) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 999895883829723150) (lf 123709890978005) (lf 123709890978005)) (lf 2089087)) (node (node (lf 1286173) (lf 1134999474738790440) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1112516662047604768) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 1044938477978583066) (lf 140752589668572) (lf 140752589668572)) (lf 3260681)) (node (node (lf 106113677910173) (lf 1080966175619760156) (lf 106113677910173) (lf 106113677910173)) (node (lf 118211393167559) (lf 1153057307581481030) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 8781641058972081029152) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 1144046260975550548) (lf 11879702671) (lf 11879702671)) (node (lf 5839052823) (lf 8191237149027105013768) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 1044942872669454404) (lf 974951) (lf 974951))) (node (node (lf 954862087519273106) (lf 1144031966183538774) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543145) (lf 1112510063769780238) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 8560172033800502018062) (lf 69825498701855) (lf 69825498701855)) (lf 9445881518900173848766)) (node (node (lf 990895282853224602) (lf 139651399680126) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 135804585640030) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425541) (lf 990876586591518746) (lf 128108474425541) (lf 128108474425541)) (lf 3162395)) (node (node (lf 123708011454617) (lf 1135039057962696732) (lf 123708011454617) (lf 123708011454617)) (node (lf 127556839325832) (lf 1112511168515915868) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826438324327) (lf 891820490170613828) (lf 69826438324327) (lf 69826438324327)) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 1135014319756378152) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607919) (lf 1144052859924365436) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967253) (lf 8781641045777941495816) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 1071965570347958342) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1135043458626453624) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 135802303758362) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 8781641049076476379150) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002305)) (node (node (lf 122606352326811) (lf 131956831551590) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197728417) (lf 122058408616030) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608413863) (lf 999895885037682720) (lf 128108608413863) (lf 128108608413863)) (lf 3375401)) (node (node (lf 827433) (lf 131954818482216) (lf 827433) (lf 827433)) (node (lf 1810637) (lf 7305550239107557474312) (lf 1810637) (lf 1810637)) (node (lf 16175194345) (lf 130853695766608) (lf 16175194345) (lf 16175194345)) (lf 3309935)))) (node (node (node (node (lf 1161964990027153414) (lf 107212853870620) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 7046897705) (lf 9150593969139103825978) (lf 7046897705) (lf 7046897705)) (node (lf 184724396580942) (lf 7231844327605877866504) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 990900782289879110) (lf 2023603) (lf 2023603))) (node (node (lf 927828394321764486) (lf 109964250579008) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466515) (lf 891787497708085256) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 7305631307199385174030) (lf 16846119067) (lf 16846119067)) (node (lf 16980598973) (lf 1153049056546455632) (lf 16980598973) (lf 16980598973))) (node (node (lf 10404369013426501156891) (lf 963857191340261406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 891800691847618592) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321697) (lf 891809493577941018) (lf 6510321697) (lf 6510321697)) (lf 9482761497348356702400)) (node (node (lf 53328528793629) (lf 1144046256949018648) (lf 53328528793629) (lf 53328528793629)) (node (lf 178127595151426) (lf 1153029268759904324) (lf 178127595151426) (lf 178127595151426)) (node (lf 132506789404873) (lf 8117459193125526880288) (lf 132506789404873) (lf 132506789404873)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 138551552508028) (lf 1006706695) (lf 1006706695)) (node (lf 12483674274) (lf 131956832010342) (lf 12483674274) (lf 12483674274)) (node (lf 6241820741) (lf 1153018270757945352) (lf 6241820741) (lf 6241820741)) (node (lf 16712114405) (lf 1153043563015045214) (lf 16712114405) (lf 16712114405))) (node (node (lf 1728659) (lf 136352865214584) (lf 1728659) (lf 1728659)) (node (lf 1466535) (lf 96766553120782) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 882808890587643918) (lf 123709890928797) (lf 123709890928797)) (lf 70927023595583)) (node (node (lf 6241394717) (lf 1116994971833925690) (lf 6241394717) (lf 6241394717)) (node (lf 4228243487) (lf 12617908275) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652128) (lf 882790194729222170) (lf 140752589652128) (lf 140752589652128)) (lf 3244301)) (node (node (lf 123705863954585) (lf 131954818383900) (lf 123705863954585) (lf 123705863954585)) (node (lf 7896134315035445444742) (lf 122052099571763) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 9445732852826087604256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244363))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 1080990368768245846) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 891787498379329544) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 8560280149878373056580) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 131956429316192) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 1112516660839645198) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 8117459183229922230286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841377)) (node (node (lf 18144022421519) (lf 1135023663994601556) (lf 18144022421519) (lf 18144022421519)) (node (lf 1441222253865320504) (lf 140749300564019) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134705812644037) (lf 1153006175592775706) (lf 134705812644037) (lf 134705812644037)) (lf 3293467)) (node (node (lf 8265006124671624773784) (lf 9150593953745941037086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 876623) (lf 1071977664975962163) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 1044942877501489220) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211615))) (node (node (node (lf 7379382255801213173892) (lf 131954482987054) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030800529) (lf 16577429555) (lf 132503030800529) (lf 132503030800529)) (node (lf 1549304248956272724) (lf 9445732839631948070920) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523833403) (lf 8781641079862801956934) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214797321) (lf 131951597060120) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751532957909018) (lf 135800021450778) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161129118) (lf 9445732842930482954254) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358904001)) (node (node (lf 122606352326799) (lf 138554572406908) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197630113) (lf 127555966754920) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 882808891795603488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391797)) (node (node (lf 1368103) (lf 1080987067146305576) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8559928836122088685576) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 1071977669405294684) (lf 132507192074417) (lf 132507192074417)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 107214464483380) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 1117024661869101120) (lf 128104984289447) (lf 128104984289447)) (node (lf 22549364817) (lf 8191075019440519381000) (lf 22549364817) (lf 22549364817)) (node (lf 1859795) (lf 1153030368875511878) (lf 1859795) (lf 1859795))) (node (node (lf 88520417992841) (lf 1026927930309902400) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443220149) (lf 135798813491208) (lf 16443220149) (lf 16443220149)) (node (lf 53332555767837) (lf 8560009904213916385294) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050845) (lf 9445732885811436437596) (lf 17249050845) (lf 17249050845))) (node (node (lf 120409073885339) (lf 1144001176435408926) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298023808194401697948) (lf 135800424103968) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 1044931880908816410) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 53328528777241) (lf 900812294920142876) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 135802974240838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803301) (lf 9445624766435030515744) (lf 136905372803301) (lf 136905372803301)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 954870333587488792) (lf 1543626759) (lf 1543626759)) (node (lf 12483674274) (lf 139654084493438) (lf 12483674274) (lf 12483674274)) (node (lf 134705007206597) (lf 990895281242079240) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 891820483728162884) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295670931) (lf 1008922877850550356) (lf 14295670931) (lf 14295670931)) (node (lf 2023615) (lf 135802303660046) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 999902480899489806) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 121506840682651) (lf 1116998270368809024) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 108863462883379) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 8781532969282489057306) (lf 15369789603) (lf 15369789603)) (lf 3211535)) (node (node (lf 88521223381137) (lf 1080987066340999196) (lf 88521223381137) (lf 88521223381137)) (node (lf 128106595147973) (lf 135805256138832) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517069) (lf 107764757430340) (lf 16980517069) (lf 16980517069)) (lf 3260753))) (node (node (node (lf 145138219417609) (lf 1116999920575774750) (lf 145138219417609) (lf 145138219417609)) (node (lf 16040452239) (lf 1117024664016584800) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553853078) (lf 9445624753240890982408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 8781650085962545086532) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838659603) (lf 131956697751652) (lf 5838659603) (lf 5838659603)) (node (lf 12416622761) (lf 720660606197432346) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 9445624756539425865742) (lf 123710025195679) (lf 123710025195679)) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 1117010364996714582) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744829) (lf 108864268189747) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029942616135) (lf 9445723842328297963546) (lf 61029942616135) (lf 61029942616135)) (lf 3490079)) (node (node (lf 1335331) (lf 8264925063722461151272) (lf 1335331) (lf 1335331)) (node (lf 1679555) (lf 1112519964743286878) (lf 1679555) (lf 1679555)) (node (lf 132507192058031) (lf 990900781484572742) (lf 132507192058031) (lf 132507192058031)) (lf 3342687))) (node (node (node (lf 7379454317793767399556) (lf 109964250480692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080961229026295952) (lf 693629112828510216) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376104027) (lf 846761401870663694) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 9445732873716808532038) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893321) (lf 837755302262030364) (lf 10268893321) (lf 10268893321)) (node (lf 12685107355) (lf 1112516661644951578) (lf 12685107355) (lf 12685107355)) (node (lf 6510338141) (lf 792721505682456602) (lf 6510338141) (lf 6510338141)) (lf 141304224751809)) (node (node (lf 122606218076303) (lf 1144052853481914492) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445602264933595480224) (lf 135805659480174) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908841) (lf 999902482107449376) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 11342766243) (lf 1117024660258488360) (lf 11342766243) (lf 11342766243)) (node (lf 5302181903) (lf 792718205939564552) (lf 5302181903) (lf 5302181903)) (node (lf 17248952497) (lf 1153043562209738846) (lf 17248952497) (lf 17248952497)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 13423370384) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 131955624050772) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430150867) (lf 103365905285128) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 130854501072976) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662170760) (lf 1135014321366990912) (lf 87970662170760) (lf 87970662170760)) (node (lf 417815) (lf 1112511162878771208) (lf 417815) (lf 417815)) (node (lf 12839366271999406669852) (lf 882802293517877262) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549821) (lf 9445804950002544263272) (lf 16980549821) (lf 16980549821))) (node (node (lf 981871590655615122) (lf 954855489643642920) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 999887084515123232) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 891816090647707674) (lf 141302345490653) (lf 141302345490653)) (lf 3383707)) (node (node (lf 10625756967207516225564) (lf 1080956280014962716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736550504854511682) (lf 1112516664597741638) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 1071944679627030560) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 1116999920173121560) (lf 10134560903) (lf 10134560903)) (node (lf 1360147564766552102) (lf 9150593983432754987092) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1098999269653364932) (lf 1153024867827712008) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 8781541999571487998020) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295670937) (lf 1008923977362178134) (lf 14295670937) (lf 14295670937)) (node (lf 9076653869361316282518) (lf 78070694699022) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976408625308) (lf 7305793436785970806798) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140203773386943)) (node (node (lf 12684894365) (lf 123158725263456) (lf 12684894365) (lf 12684894365)) (node (lf 12819325087) (lf 16577331280) (lf 12819325087) (lf 12819325087)) (node (lf 6778806341) (lf 8191246166121964421146) (lf 6778806341) (lf 6778806341)) (lf 3391763)) (node (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 127556839325892) (lf 140746078945331) (lf 127556839325892) (lf 127556839325892)) (node (lf 16107995340) (lf 122058408591454) (lf 16107995340) (lf 16107995340)) (lf 3277145))) (node (node (node (lf 84122371432581) (lf 1008913530189774888) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751783081) (lf 9372063007504822370404) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 1071931485487497224) (lf 5839167513) (lf 5839167513)) (node (lf 9445854497302812360888) (lf 9445804930211334963268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 1135033563021803622) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 96767358984218) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 1071934784022380558) (lf 123710025097375) (lf 123710025097375)) (lf 70926620958785)) (node (node (lf 86441664369572614550765582) (lf 1117015862554853472) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557171377) (lf 16577429584) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 882802294725836832) (lf 131407277777123) (lf 131407277777123)) (lf 3277089)) (node (node (lf 6778331171) (lf 1080969474959999016) (lf 6778331171) (lf 6778331171)) (node (lf 1794243) (lf 5903597689503081414664) (lf 1794243) (lf 1794243)) (node (lf 1144046262788341934) (lf 1153030368070205510) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457383))) (node (node (node (lf 1215997190170861574) (lf 1116999922052169780) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466419) (lf 806232303356608520) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 8117261024846317568014) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 999920069864292432) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1008892088102420508) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 96767761080352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338129) (lf 720660608143589402) (lf 6510338129) (lf 6510338129)) (lf 141303956250849)) (node (node (lf 8191075032088930599054) (lf 1117002668952191000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 1112497972765573188) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 7305793446681575456800) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)) (node (node (lf 15503515811) (lf 8486466139891008454702) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 693629114774667272) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 891820490975920196) (lf 2023669) (lf 2023669)) (lf 3391869))))) (node (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 1080987067951611956) (lf 1384489) (lf 1384489)) (node (lf 16040714383) (lf 9445426594857286320136) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 1071964476071067716) (lf 2056439) (lf 2056439))) (node (node (lf 96217938927759) (lf 1008913531397734458) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482931) (lf 103366106611720) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 792721504877150222) (lf 16846151899) (lf 16846151899)) (node (lf 17249050875) (lf 1071978764487606352) (lf 17249050875) (lf 17249050875))) (node (node (lf 32437673631771) (lf 1144000076923781148) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 882793492458659872) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 9445453626350655242266) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171700928)) (node (node (lf 1318945) (lf 9150548914451132366872) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1071964470836232243) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 8781532972581023940640) (lf 136904835916005) (lf 136904835916005)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 126456924602470) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1144037464077221984) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8043744303020015894674) (lf 999895883427069960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 1153042463503417436) (lf 8389566549) (lf 8389566549))) (node (node (lf 10109185075051814371347) (lf 125357748936804) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515671) (lf 720654009127665678) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 1044931880103510030) (lf 139103322218715) (lf 139103322218715)) (lf 70927023824991)) (node (node (lf 2214830107) (lf 109962840899630) (lf 2214830107) (lf 2214830107)) (node (lf 4228341807) (lf 1071944679626792992) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 1071960075742855194) (lf 123709958095008) (lf 123709958095008)) (lf 3326217)) (node (node (lf 123705863954589) (lf 954873082634993692) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 120952453726259) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835670185) (lf 9445723845626832846880) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 131954482839580) (lf 13355835527) (lf 13355835527)) (node (lf 16040468655) (lf 8486511197877514797142) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 8560172030501967134728) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 1071964470836330564) (lf 974935) (lf 974935))) (node (node (lf 954862087250788484) (lf 1026943873429831776) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4362543129) (lf 999877188910473230) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 8781532962685419290638) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 1008922874427998292) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 135805256728680) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 999883785980477466) (lf 15369789637) (lf 15369789637)) (lf 3195163)) (node (node (lf 123708011454609) (lf 1144046257217454108) (lf 123708011454609) (lf 123708011454609)) (node (lf 127556839309448) (lf 1044956066809086003) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030076833839) (lf 107763951337540) (lf 61030076833839) (lf 61030076833839)) (lf 3293533))) (node (node (node (lf 110512261177481) (lf 878307492130979886) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030849681) (lf 135798813253640) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510256153) (lf 9445723832432693313544) (lf 6510256153) (lf 6510256153)) (node (lf 8523849851) (lf 1153030364848586822) (lf 8523849851) (lf 8523849851))) (node (node (lf 7895918115861830975622) (lf 1144050657881211000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1112496870435356698) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194702) (lf 9445723835731228196878) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969585)) (node (node (lf 88521357582479) (lf 1117019161089736806) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288670369) (lf 122058408124510) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1044931881311469600) (lf 131407143526599) (lf 131407143526599)) (lf 3440943)) (node (node (lf 6778429481) (lf 1117002670025932840) (lf 6778429481) (lf 6778429481)) (node (lf 1695823) (lf 639585919246123016) (lf 1695823) (lf 1695823)) (node (lf 17248952559) (lf 140749300564048) (lf 17248952559) (lf 17248952559)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 107212988088350) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 1135039059975962682) (lf 7046766601) (lf 7046766601)) (node (lf 22549241934) (lf 7305631303900850290696) (lf 22549241934) (lf 22549241934)) (node (lf 2056419) (lf 999907981544636486) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414786694) (lf 954870336271843392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482805) (lf 1112497968739041288) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 720654011073822734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 1153052355081388112) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10404369013426366930962) (lf 1008893187614048286) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971869) (lf 1112497970349654048) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 96767358664730) (lf 70925010313297) (lf 70925010313297)) (lf 3162371)) (node (node (lf 35736342749209) (lf 7895918118056491204636) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747322053) (lf 1153057307447263300) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404841) (lf 8191246169420499304480) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 139651064135806) (lf 1543577607) (lf 1543577607)) (node (lf 1425570) (lf 1117019164847833190) (lf 1425570) (lf 1425570)) (node (lf 121510330785989) (lf 882808890184990728) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 1071984267280367720) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403111059) (lf 138551888470140) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 135801498353678) (lf 1466519) (lf 1466519)) (node (lf 139103322218701) (lf 891816089842401294) (lf 139103322218701) (lf 139103322218701)) (lf 115457138711704186634747966)) (node (node (lf 1279072873855819802) (lf 1135009370343440442) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8523341871) (lf 12617932976) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 8117450182627737239578) (lf 6913040483) (lf 6913040483)) (lf 3260685)) (node (node (lf 106113677910161) (lf 1117002669220626460) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486430125394151096454) (lf 135804584968272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 8781695102167609573408) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178833))) (node (node (node (lf 145137145552902) (lf 109964250300446) (lf 145137145552902) (lf 145137145552902)) (node (lf 131403519221903) (lf 9150612004428334268512) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951430) (lf 8117459179931387346952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 8781641078763290329156) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 1117015865977405536) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 1071934784022142990) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424395685918) (lf 8191246159524894654478) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841345)) (node (node (lf 52229017165847) (lf 1008923973939626070) (lf 52229017165847) (lf 52229017165847)) (node (lf 11806492703664705568800) (lf 140749502283904) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 8191345245313766752282) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 8265006124671624773776) (lf 9298167906335885885470) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 876635) (lf 1153042459476590643) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 1071964475265761348) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244383))) (node (node (node (lf 7379454313395251101828) (lf 1116999921649516590) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607889) (lf 135804450734131) (lf 132504104607889) (lf 132504104607889)) (node (lf 1549304248956272664) (lf 9445804897225986129928) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17114833147) (lf 9445723866517553774662) (lf 17114833147) (lf 17114833147))) (node (node (lf 3825410057) (lf 711654512695427100) (lf 3825410057) (lf 3825410057)) (node (lf 12819341499) (lf 990876586591281178) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918370892693662) (lf 8781695092272004923406) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358772929)) (node (node (lf 122608365609119) (lf 139654084034686) (lf 122608365609119) (lf 122608365609119)) (node (lf 7121298999747529801888) (lf 135805256826984) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076843046387410583718) (lf 891816091050360864) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565)) (node (node (lf 3154452519) (lf 9298167911833444024360) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 8781289765007005958152) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 1153042462698111068) (lf 141303419363505) (lf 141303419363505)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 102264245608506) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1135039060378615872) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 8560009900915381501960) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 120958896275536) (lf 1859763) (lf 1859763))) (node (node (lf 97316511015049) (lf 1035935129564659776) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925874) (lf 990866690986631176) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057693) (lf 8781370833098833657870) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050813) (lf 8781695135152958406748) (lf 17249050813) (lf 17249050813))) (node (node (lf 102815008776339) (lf 810740301567524904) (lf 102815008776339) (lf 102815008776339)) (node (lf 1135012671898730652) (lf 990879885126164512) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510223393) (lf 1071953478673088538) (lf 6510223393) (lf 6510223393)) (lf 3326211)) (node (node (lf 53330676293661) (lf 8264898035527627112476) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 990900775847247923) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 990879885126402080) (lf 132506789388489) (lf 132506789388489)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1144050658216755320) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 999902480496836616) (lf 14832804037) (lf 14832804037)) (node (lf 16980549813) (lf 8117459212916736180292) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147990681) (lf 131955624009812) (lf 12147990681) (lf 12147990681)) (node (lf 1368215) (lf 1112496869630050318) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 1044938477173276686) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358887615)) (node (node (lf 12684861595) (lf 1135012668878323776) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 108863463284806) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 9445615755937240875034) (lf 15504007331) (lf 15504007331)) (lf 3244303)) (node (node (lf 106113677893785) (lf 9150593952646429409308) (lf 106113677893785) (lf 106113677893785)) (node (lf 110514274869385) (lf 130849266335795) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980418765) (lf 108864269058118) (lf 16980418765) (lf 16980418765)) (lf 3293521))) (node (node (node (lf 84122371432583) (lf 1144021518340046878) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384938639) (lf 1135039062526099552) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 990866690986868744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 9445732872617296904260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838725143) (lf 1135032463510175844) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 806232304564568090) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 990869989521752078) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590881)) (node (node (lf 52228882882575) (lf 1144031962760986710) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691323553) (lf 135802975125574) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 8560289133987883630618) (lf 57731273252903) (lf 57731273252903)) (lf 3522847)) (node (node (lf 1368227) (lf 900818892795314216) (lf 1368227) (lf 1368227)) (node (lf 1794253) (lf 1153057309192093790) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 999907980739330118) (lf 140203907735727) (lf 140203907735727)) (lf 3514795))) (node (node (node (lf 2195484) (lf 1008913530995081268) (lf 2195484) (lf 2195484)) (node (lf 1080969475564880016) (lf 806229004821676040) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241869851) (lf 7231817309306648477710) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 8781695123058330501190) (lf 17114816699) (lf 17114816699))) (node (node (lf 88520954929289) (lf 109961632940060) (lf 88520954929289) (lf 88520954929289)) (node (lf 16845873339) (lf 1071941381091909658) (lf 16845873339) (lf 16845873339)) (node (lf 53332690051153) (lf 846764701210902554) (lf 53332690051153) (lf 53332690051153)) (lf 141304224686305)) (node (node (lf 122606218043535) (lf 9150287705672744402968) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445602264933327044768) (lf 140750105870387) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 1044938478381236256) (lf 66527500755045) (lf 66527500755045)) (lf 3473719)) (node (node (lf 11745435815) (lf 1135039058768003112) (lf 11745435815) (lf 11745435815)) (node (lf 7449862223) (lf 846761401468010504) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314353) (lf 1071984266475061352) (lf 141303419314353) (lf 141303419314353)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 116561319952468) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 1008923977697722454) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698586323) (lf 882802293115224072) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 140750105870416) (lf 8121131109) (lf 8121131109))) (node (node (lf 96766755192968) (lf 1144021520621748288) (lf 96766755192968) (lf 96766755192968)) (node (lf 93696104730989123072213014) (lf 1112516660436992008) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 891809492772634638) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664395965)) (node (node (lf 981886983952629915) (lf 1008898685172187176) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592315) (lf 1044923081459916832) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 103364428431386) (lf 123710025212065) (lf 123710025212065)) (lf 3178761)) (node (node (lf 10625756967207516225560) (lf 9150341751067296202780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12027664488512300269574) (lf 1071965570347876403) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474212521) (lf 1153009474127659040) (lf 128108474212521) (lf 128108474212521)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 1135014318682636312) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 1080990368634028116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9445624786226239815748) (lf 2023543) (lf 2023543))) (node (node (lf 14295670941) (lf 131955758227542) (lf 14295670941) (lf 14295670941)) (node (lf 4362543157) (lf 135799216144398) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 882783597659455502) (lf 1826911) (lf 1826911)) (lf 9445881521099734106334)) (node (node (lf 14832378013) (lf 126457260146790) (lf 14832378013) (lf 14832378013)) (node (lf 17114325179) (lf 120958090969139) (lf 17114325179) (lf 17114325179)) (node (lf 7047258181) (lf 8560181047596826542106) (lf 7047258181) (lf 7047258181)) (lf 3424531)) (node (node (lf 123708011454621) (lf 1080990364875931676) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514207752328) (lf 140749501890640) (lf 110514207752328) (lf 110514207752328)) (node (lf 16913400012) (lf 127555966730344) (lf 16913400012) (lf 16913400012)) (lf 3178845))) (node (node (node (lf 92919001325701) (lf 1026927928699289640) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524493969) (lf 1135039062928752742) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120967255) (lf 1152996279988125704) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 990900775847329862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 136355549569144) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 135801498451994) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 1152999578523009038) (lf 140202833862815) (lf 140202833862815)) (lf 14167680482238421467232)) (node (node (lf 88521357615255) (lf 1135030261064368224) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728441) (lf 120958896275507) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608643271) (lf 891809493980594208) (lf 128108608643271) (lf 128108608643271)) (lf 3326241)) (node (node (lf 434211) (lf 1008916278968844328) (lf 434211) (lf 434211)) (node (lf 119860593524930) (lf 792711608869699592) (lf 119860593524930) (lf 119860593524930)) (node (lf 1080995317645164718) (lf 120958090969168) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3539303))) (node (node (node (lf 1216014782356905990) (lf 1135014320561684532) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 434227) (lf 1112477078017802248) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8191048001141289992206) (lf 14832853203) (lf 14832853203)) (node (lf 70926889558109) (lf 1044956066809086032) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 101715631349897) (lf 1026906486611935260) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187765) (lf 135801498501152) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 8117288053041151606810) (lf 8657838175) (lf 8657838175)) (lf 141303956250817)) (node (node (lf 8191210140627843104918) (lf 7896161310237346398232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 135802840023108) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 882793493264105504) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391803)) (node (node (lf 11745419399) (lf 1080981569990737966) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 8117261021547782684680) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 107764756643908) (lf 2056437) (lf 2056437)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3309953) (lf 548871) (lf 548871)) (node (lf 2751782921) (lf 1080980471284400186) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998018190) (lf 792721504474497032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023651) (lf 1153029269363884100) (lf 2023651) (lf 2023651))) (node (node (lf 113810124972175) (lf 131954483085370) (lf 113810124972175) (lf 113810124972175)) (node (lf 1532083) (lf 135802303610888) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 846764700405596174) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 1153043558988234832) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10404224882845128286226) (lf 756691608480841758) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138589) (lf 882793495881351200) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321745) (lf 103365905432602) (lf 6510321745) (lf 6510321745)) (lf 9482770506746634698944)) (node (node (lf 18144022470681) (lf 1080987066072563736) (lf 18144022470681) (lf 18144022470681)) (node (lf 1459221260487139394) (lf 1071964475467087940) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608659657) (lf 9445615759235775758368) (lf 128108608659657) (lf 128108608659657)) (lf 3375425))) (node (node (node (lf 1613957) (lf 16107724944) (lf 1613957) (lf 1613957)) (node (lf 1044936280432255112) (lf 1035953272043389028) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1744981) (lf 1044931879700856840) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1044957171957956702) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237139) (lf 126457260564582) (lf 1237139) (lf 1237139)) (node (lf 2023609) (lf 806232303759261710) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 1071953477867782158) (lf 139103053766869) (lf 139103053766869)) (lf 70927023726687)) (node (node (lf 51129505521691) (lf 109963243552820) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 1112519960582537248) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 1153024869035671578) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178765)) (node (node (lf 88521357598865) (lf 1026930676673052700) (lf 88521357598865) (lf 88521357598865)) (node (lf 127008023044231) (lf 120958292295760) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 8560289137286418513952) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 1080987070233313366) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 8781532959386884407304) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 1153029265336959044) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519223940) (lf 1035951072684589152) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120705081) (lf 1044913185855266830) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 9445615749340171108366) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2105473)) (node (node (lf 18144022454287) (lf 1026937272937513044) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862534689) (lf 130853695766579) (lf 70922862534689) (lf 70922862534689)) (node (lf 16443580645) (lf 1044919782925271066) (lf 16443580645) (lf 16443580645)) (lf 3244315)) (node (node (lf 7084274890716363292816) (lf 1080980469405351966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 647235) (lf 1044956071842349148) (lf 647235) (lf 647235)) (node (lf 69826438324271) (lf 990899681972944964) (lf 69826438324271) (lf 69826438324271)) (lf 3342685))) (node (node (node (lf 110512261243017) (lf 109964250431534) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751733905) (lf 135799215906830) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120868889) (lf 8560289124092278980616) (lf 8120868889) (lf 8120868889)) (node (lf 8389615723) (lf 8191345269503022563398) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1112497969947000858) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 8560289127390813863950) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969537)) (node (node (lf 122606352326807) (lf 1144040758854008934) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695665) (lf 135804585738334) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 1071953479075741728) (lf 131407143297191) (lf 131407143297191)) (lf 3506479)) (node (node (lf 827445) (lf 1080980470076440616) (lf 827445) (lf 827445)) (node (lf 5436465223) (lf 8117206978352254140424) (lf 5436465223) (lf 5436465223)) (node (lf 16175194289) (lf 999920075367235676) (lf 16175194289) (lf 16175194289)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 107213659177000) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 131954818678848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 184724396580942) (lf 720650712538939400) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 1044943977818423366) (lf 2056403) (lf 2056403))) (node (node (lf 927837191354318991) (lf 963877535526600768) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1387172460663054386) (lf 74772159815688) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1810525) (lf 8117288046444081840142) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 8560289170271767347292) (lf 17249050869) (lf 17249050869))) (node (node (lf 10404369013426501148690) (lf 1116979578671136798) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 864795044787683484) (lf 87966299349024) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 53332555735073) (lf 990888685380272154) (lf 53332555735073) (lf 53332555735073)) (lf 3195139)) (node (node (lf 53328528793625) (lf 8264852999531353325596) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377215173) (lf 108857020432435) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 8560181050895361425440) (lf 136904835915977) (lf 136904835915977)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 1523886) (lf 136355549610104) (lf 1523886) (lf 1523886)) (node (lf 14832804051) (lf 891816089439748104) (lf 14832804051) (lf 14832804051)) (node (lf 16712114357) (lf 1153049060573184104) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 139651400097918) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 103363622887438) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 103363623125006) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711704186634616894)) (node (node (lf 10805813403) (lf 109964048859200) (lf 10805813403) (lf 10805813403)) (node (lf 8523341855) (lf 16577429680) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 8191237158922709663770) (lf 7181492323) (lf 7181492323)) (lf 3326221)) (node (node (lf 123705863954577) (lf 8265105201110486532124) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466154191170060422) (lf 127550328799283) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 9445777888822361391136) (lf 8255299691) (lf 8255299691)) (lf 3211601))) (node (node (node (lf 145138219294726) (lf 1008913529518686238) (lf 145138219294726) (lf 145138219294726)) (node (lf 11745419407) (lf 1080990369439334496) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 8191246156226359771144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 9445723865418042146884) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1135030264486920288) (lf 5838675991) (lf 5838675991)) (node (lf 94300641436780481642561560) (lf 1112519959374577678) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 105785658223678075989245982) (lf 8560181040999756775438) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023808609)) (node (node (lf 34636831121423) (lf 1035945571703898198) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115691421873) (lf 140754065686656) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867797004484) (lf 8560280126788628873242) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408159)) (node (node (lf 8265006124671624741008) (lf 9371954882630858309662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1486246157188972610) (lf 1112516666208354398) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538181550126) (lf 1153029268558577732) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3277151))) (node (node (node (lf 7379454317793297612932) (lf 1135014320159031342) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446912512144) (lf 135805658841139) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1549304248956256280) (lf 5903651735997144842254) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599003) (lf 8560289158177139441734) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 756690508969213980) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105016045559963) (lf 1112511164086730778) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 9445777878926756741134) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751857)) (node (node (lf 87421577519247) (lf 1135043455203901560) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933595545776) (lf 130854501072947) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 103364831084576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)) (node (node (lf 6912548903) (lf 9371954888128416448552) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 9445372551661757775880) (lf 6375989319) (lf 6375989319)) (node (lf 17248952553) (lf 1044957171152650334) (lf 17248952553) (lf 17248952553)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 107214867136570) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 1144046259633373248) (lf 101716705222793) (lf 101716705222793)) (node (lf 5704933395) (lf 8781370829800298774536) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 122058407919696) (lf 1728691) (lf 1728691))) (node (node (lf 97317584773263) (lf 131954483134528) (lf 97317584773263) (lf 97317584773263)) (node (lf 466995) (lf 990890333439754248) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 9445453619753585475598) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 9445777921807710224476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 120409073901723) (lf 837761899331797032) (lf 120409073901723) (lf 120409073901723)) (node (lf 1135011022429913244) (lf 990890335050367008) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8657838113) (lf 1153018271965904922) (lf 8657838113) (lf 8657838113)) (lf 3547567)) (node (node (lf 53330676293657) (lf 8412471988117571960860) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 1112510067527876678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388457) (lf 999887084515360800) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 79187223900077411688054791) (lf 1008913529116033048) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 61026049777679) (lf 8265105231896812109908) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 1044938476770623496) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 8191246189211708604484) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474329) (lf 1117009268907638868) (lf 14295474329) (lf 14295474329)) (node (lf 2023591) (lf 891790796242968590) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811278492) (lf 1071960074937548814) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358756543)) (node (node (lf 14832345243) (lf 1144019868133081152) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 135802975027270) (lf 17114341567) (lf 17114341567)) (node (lf 1035953273856082082) (lf 891797393983979546) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260687)) (node (node (lf 123705863938201) (lf 9371954881531346681884) (lf 123705863938201) (lf 123705863938201)) (node (lf 128106595147913) (lf 130853897093200) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554573095116) (lf 12617908304) (lf 138554573095116) (lf 138554573095116)) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 878307491728326696) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458745999) (lf 1144046261780856928) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272597) (lf 999873890375827464) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 8781695121958818873412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671562903) (lf 1144039662764933220) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 1112477079225761818) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 999877188910710798) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590849)) (node (node (lf 52231030431759) (lf 1035951069262037088) (lf 52231030431759) (lf 52231030431759)) (node (lf 141300197744817) (lf 12617121843) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798886) (lf 8781650062872800903194) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211553)) (node (node (lf 1859747) (lf 9150395800859894513704) (lf 1859747) (lf 1859747)) (node (lf 1695939) (lf 1071984262045827123) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 1044943977013116998) (lf 140203773452463) (lf 140203773452463)) (lf 3359079))) (node (node (node (lf 1171471) (lf 1026927929504596020) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497287824) (lf 1112473779482869768) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255168603) (lf 7305604285601620901902) (lf 8255168603) (lf 8255168603)) (node (lf 16846119099) (lf 9445777909713082318918) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780617) (lf 954848892573876252) (lf 10805780617) (lf 10805780617)) (node (lf 138001394393243) (lf 1071941381696372762) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 7231844337501482516506) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686273)) (node (node (lf 122608365592719) (lf 963880281621315608) (lf 122608365592719) (lf 122608365592719)) (node (lf 9445602263833815416992) (lf 140750106288256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498665) (lf 1071960076145508384) (lf 57731273498665) (lf 57731273498665)) (lf 3522871)) (node (node (lf 15503532199) (lf 1144046258022760488) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 7231817306008113594376) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011731804336) (lf 1153049059767877736) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 117660831580246) (lf 1597603) (lf 1597603)) (node (lf 1044936280432255142) (lf 1117010368754810966) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14295916691) (lf 891809492369981448) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 999920076172542044) (lf 8121131093) (lf 8121131093))) (node (node (lf 96767761850510) (lf 116561655914580) (lf 96767761850510) (lf 96767761850510)) (node (lf 1515699) (lf 1071931485487259656) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 96766553358350) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980353213)) (node (node (lf 981886983818403986) (lf 131952670801960) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592303) (lf 1044933530578911264) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 990895282450038810) (lf 141302345490593) (lf 141302345490593)) (lf 3211529)) (node (node (lf 88521357631641) (lf 1080959578549895196) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027736546106338197510) (lf 1112519963132674118) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803273) (lf 8191345248612301635616) (lf 136905372803273) (lf 136905372803273)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 1117024663211278420) (lf 11879702695) (lf 11879702695)) (node (lf 5839151175) (lf 882780299124572168) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 990899676335702084) (lf 991351) (lf 991351))) (node (node (lf 810733705035399300) (lf 1117010368419266646) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825639449) (lf 990869989521514510) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 8117450176030667472910) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106302)) (node (node (lf 121508719763613) (lf 16107765904) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 135804451422300) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 8781541976481743814682) (lf 7852564549) (lf 7852564549)) (lf 3522835)) (node (node (lf 106113677861009) (lf 9150620974244193681436) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044945627757707400) (lf 140754065293392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16913301708) (lf 130854501613678) (lf 16913301708) (lf 16913301708)) (lf 3195229))) (node (node (node (lf 110512261111941) (lf 131954482937896) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849705) (lf 1135043461646352504) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272537) (lf 8191345235418162102280) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 999907975236288582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 138554572824700) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 103364428193818) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 8191345238716696985614) (lf 122610245099679) (lf 122610245099679)) (lf 141304359002361)) (node (node (lf 88521357615247) (lf 1144037460319125600) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557105825) (lf 135804451520604) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 96767761317920) (lf 131407277777095) (lf 131407277777095)) (lf 3195173)) (node (node (lf 827427) (lf 1026930677478359080) (lf 827427) (lf 827427)) (node (lf 14832738501) (lf 846754804398145544) (lf 14832738501) (lf 14832738501)) (node (lf 1144046262788145326) (lf 122057602613328) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309929))) (node (node (node (lf 1216014783430647814) (lf 1144021519816441908) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483379) (lf 96766150467592) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 8559982882616152113166) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619420) (lf 1071977664975962192) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828750302635278472) (lf 131951865495580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557187741) (lf 103364830847008) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338081) (lf 8191075029336124031002) (lf 6510338081) (lf 6510338081)) (lf 141303956119745)) (node (node (lf 8191210140627843104910) (lf 8265096191712208519192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 1112510067393658948) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 8117450185926272122912) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3440955)) (node (node (lf 15503581351) (lf 8486511175887282241582) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 8191047997842755108872) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 990899682778251332) (lf 2007267) (lf 2007267)) (lf 3359103))))) (node (node (node (node (node (lf 548883) (lf 107212585435160) (lf 548883) (lf 548883)) (node (lf 3825541129) (lf 1080987068354265146) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 846764700002942984) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 108864268271686) (lf 2023635) (lf 2023635))) (node (node (lf 783713206245908614) (lf 1116999922454822970) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466531) (lf 1112496869227397128) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 7231844330904412749838) (lf 14698569883) (lf 14698569883)) (node (lf 16980599005) (lf 1071984262045827152) (lf 16980599005) (lf 16980599005))) (node (node (lf 10404368998033204142098) (lf 109961767157790) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 1112496870838009888) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838173) (lf 882802294323183642) (lf 8657838173) (lf 8657838173)) (lf 9482770504547611443392)) (node (node (lf 35736342749213) (lf 9150593950447406153752) (lf 35736342749213) (lf 35736342749213)) (node (lf 178126521409602) (lf 1112519962998456388) (lf 178126521409602) (lf 178126521409602)) (node (lf 128108608659625) (lf 891800692518862880) (lf 128108608659625) (lf 128108608659625)) (lf 3408193))) (node (node (node (lf 1105927) (lf 136352529252472) (lf 1105927) (lf 1105927)) (node (lf 12550791331) (lf 1117018065336205412) (lf 12550791331) (lf 12550791331)) (node (lf 51132995625029) (lf 1071953477465128968) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 1071978769722228830) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269907) (lf 16107765955) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 1112477078420455438) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 1153018271160598542) (lf 139103322218709) (lf 139103322218709)) (lf 70927023726655)) (node (node (lf 6241361947) (lf 1008908580776837178) (lf 6241361947) (lf 6241361947)) (node (lf 8523341883) (lf 1153057305031344160) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668512) (lf 7305793443383040573466) (lf 140752589668512) (lf 140752589668512)) (lf 3195149)) (node (node (lf 106113677910169) (lf 1035937875927810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489772093634) (lf 135804450734160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150634525732254580904) (lf 8781650066171335786528) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 9150593984532266614870) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 9445615746041636225032) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 8191345268403510935620) (lf 2089207) (lf 2089207))) (node (node (lf 954862087519273092) (lf 131956428505155) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825541145) (lf 1044933529370951694) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 891790796914212878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 52229017165851) (lf 1035944472192270420) (lf 52229017165851) (lf 52229017165851)) (node (lf 1441187619047669792) (lf 135805659381870) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241477) (lf 1071941381092147226) (lf 15638241477) (lf 15638241477)) (lf 3277083)) (node (node (lf 8264866511433774596240) (lf 1080987066475216926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 745551) (lf 1112516666074136668) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 999906881227702340) (lf 69826438291503) (lf 69826438291503)) (lf 3162463))) (node (node (node (lf 6198790635083801870468) (lf 1008913530592428078) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 135800423866400) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 8781650052977196253192) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 8560280150977884684358) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910025) (lf 109961364504600) (lf 1677910025) (lf 1677910025)) (node (lf 1414197357364863026) (lf 84667764465690) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9371954918371161194654) (lf 8781650056275731136526) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904033)) (node (node (lf 105014166282383) (lf 136355549151352) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197695649) (lf 127555966140467) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 1153018272368558112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413)) (node (node (lf 1315106070263562274) (lf 8265105207707556298792) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 6376005711) (lf 8190993954647226564616) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363561) (lf 1044956071641022556) (lf 141303419363561) (lf 141303419363561)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 107214061830190) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 1080987068756918336) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 8117288043145546956808) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 1071965575582695494) (lf 2056371) (lf 2056371))) (node (node (lf 927837191354310790) (lf 1008913531800387648) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685090997) (lf 98415418146824) (lf 12685090997) (lf 12685090997)) (node (lf 68725987057749) (lf 8191075022739054264334) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 8781650099156684619868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 102815008792731) (lf 1134993977180651550) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671898730676) (lf 98417028759584) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010313249) (lf 999895884635029530) (lf 70925010313249) (lf 70925010313249)) (lf 3227907)) (node (node (lf 35736342732825) (lf 9371657643955939688476) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 108863664291910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608430249) (lf 8781541979780278698016) (lf 128108608430249) (lf 128108608430249)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 109964250251288) (lf 4764803079) (lf 4764803079)) (node (lf 1523874) (lf 138554572865660) (lf 1523874) (lf 1523874)) (node (lf 14295916741) (lf 103363220471816) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 1153052359108067438) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147957907) (lf 963886881576763476) (lf 12147957907) (lf 12147957907)) (node (lf 1564823) (lf 103366106660878) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 990895281644732430) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985951)) (node (node (lf 103914654638235) (lf 131954281414720) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 135802840809540) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8560172040397571784730) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 123708011454623) (lf 9371909845535072895004) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 127555362160720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517093) (lf 9445804910420125663264) (lf 16980517093) (lf 16980517093)) (lf 3244369))) (node (node (node (lf 1188972293469052934) (lf 131954482855966) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12819226767) (lf 9150621011627589025888) (lf 12819226767) (lf 12819226767)) (node (lf 1108003719927611542) (lf 8781541966586139164680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034793) (lf 8560289157077627813956) (lf 8658034793) (lf 8658034793))) (node (node (lf 2080563219) (lf 1144037463741677664) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 1153057303823384590) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 8781541969884674048014) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808577)) (node (node (lf 52229017165839) (lf 131955757809750) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691421857) (lf 135802840907844) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8781641055673546145818) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 8265006124671490523280) (lf 1135039058096914462) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695949) (lf 1071978764487606323) (lf 1695949) (lf 1695949)) (node (lf 140203907735783) (lf 108863462965318) (lf 140203907735783) (lf 140203907735783)) (lf 3318163))) (node (node (node (lf 7379454317793767399558) (lf 878307492533633076) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1080969475564880040) (lf 1112467182413004808) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 792718206342217742) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 8781650087062056714310) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780631) (lf 810733704497758236) (lf 10805780631) (lf 10805780631)) (node (lf 138001528627387) (lf 1044919782925033498) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 9445804900524521013262) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 105014032031887) (lf 1144050654458658936) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445602264933595545760) (lf 130854501146734) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870067985174806694) (lf 990895282852692000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183)) (node (node (lf 6912598055) (lf 9150611973642008690728) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (node (lf 16175145137) (lf 1071978768916922462) (lf 16175145137) (lf 16175145137)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 107215269789760) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 1008922878186094676) (lf 128105521225897) (lf 128105521225897)) (node (lf 5839151123) (lf 9445453616455050592264) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 127555966140496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 97317584773257) (lf 1116999922857476160) (lf 97317584773257) (lf 97317584773257)) (node (lf 417831) (lf 1112510063367127048) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 103365905334286) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549853) (lf 9445804943405474496604) (lf 16980549853) (lf 16980549853))) (node (node (lf 837756402579759250) (lf 109962438246440) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1135012671898681500) (lf 1112510064977739808) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010214945) (lf 882808891392950298) (lf 70925010214945) (lf 70925010214945)) (lf 3358983)) (node (node (lf 10625756950164884652056) (lf 8486258964412544385052) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630279) (lf 1112511167039520838) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1044923081460154400) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 131954482806808) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585039) (lf 9150548947436481200212) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416773) (lf 1071960074534895624) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 8560181070686570725444) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957893) (lf 1135023667417153620) (lf 12147957893) (lf 12147957893)) (node (lf 2023575) (lf 1112497969141694478) (lf 2023575) (lf 2023575)) (node (lf 9298154428528259072156) (lf 1153024868230365198) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824415)) (node (node (lf 121508719730843) (lf 117661167124566) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 11811815475) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 8117459189826991996954) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 106113677893777) (lf 8486529180390187106332) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595131529) (lf 135805658841168) (lf 128106595131529) (lf 128106595131529)) (node (lf 16913400036) (lf 120958896963676) (lf 16913400036) (lf 16913400036)) (lf 3227993))) (node (node (node (lf 110511187370119) (lf 109964250382376) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715618958) (lf 9372063005305799114848) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120885333) (lf 1044909887320621064) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 9445777908613570691140) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 1117019164512288870) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 96767358427162) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 1044913185855504398) (lf 140202833862863) (lf 140202833862863)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 131956428898400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197744801) (lf 12617932880) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118569510) (lf 103365905481760) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244321)) (node (node (lf 335907) (lf 8265006128515753967656) (lf 335907) (lf 335907)) (node (lf 1794255) (lf 5682236760618164142088) (lf 1794255) (lf 1794255)) (node (lf 1144046262788341966) (lf 1071965574777389126) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3408231))) (node (node (node (lf 43432789794823) (lf 131954483036212) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564830864) (lf 720650710592782344) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6376087579) (lf 693632413309550606) (lf 6376087579) (lf 6376087579)) (node (lf 1144052860663316666) (lf 9445804931310846591046) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12416458905) (lf 963856091828633628) (lf 12416458905) (lf 12416458905)) (node (lf 16845856923) (lf 1112519960179884058) (lf 16845856923) (lf 16845856923)) (node (lf 53332690051105) (lf 7305631313796454940698) (lf 53332690051105) (lf 53332690051105)) (lf 141304224555201)) (node (node (lf 7010483411371519295630) (lf 1008916277895102488) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 565315) (lf 140754065784960) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 1153024869438324768) (lf 66527500754985) (lf 66527500754985)) (lf 3326265)) (node (node (lf 11745419427) (lf 8265105211006091182126) (lf 11745419427) (lf 11745419427)) (node (lf 7449731087) (lf 7305604282303086018568) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 1153052358302761070) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 123158389719136) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044931881915957384) (lf 131956429357152) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698602707) (lf 96766150705160) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1044956072446328924) (lf 8121131061) (lf 8121131061))) (node (node (lf 96767761850504) (lf 117661167542358) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564857) (lf 693632411363393550) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 990888684574965774) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 981886983952621714) (lf 1116985076229275688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592287) (lf 1044923082466983968) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 999902481704796186) (lf 141302345474209) (lf 141302345474209)) (lf 3227913)) (node (node (lf 88521357631633) (lf 1080962877084827676) (lf 88521357631633) (lf 88521357631633)) (node (lf 98531217821735768159698950) (lf 1153030368271532102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 8560280130087163756576) (lf 136905372803241) (lf 136905372803241)) (lf 3260743))) (node (node (node (lf 10134610055) (lf 109964250284060) (lf 10134610055) (lf 10134610055)) (node (lf 12819243183) (lf 1135039061720793172) (lf 12819243183) (lf 12819243183)) (node (lf 6376054855) (lf 8117450172732132589576) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 999906875724660804) (lf 1040503) (lf 1040503))) (node (node (lf 954848893111255172) (lf 1135024766928781398) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639541) (lf 990890333842407438) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 8191237152325639897102) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 14832607389) (lf 136352864796792) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 122057602613299) (lf 17114325167) (lf 17114325167)) (node (lf 15638241507) (lf 9445624763136495632410) (lf 15638241507) (lf 15638241507)) (lf 3375385)) (node (node (lf 123705863905425) (lf 1117024659453181980) (lf 123705863905425) (lf 123705863905425)) (node (lf 1044945627757707400) (lf 999920069864292403) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 140750106263680) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 1116999921246863400) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783057) (lf 1144050660901109880) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120885273) (lf 8560280116893024223240) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 1044943972181082182) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 139654084452478) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 103366106759194) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 8560280120191559106574) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002337)) (node (node (lf 105014166282395) (lf 131956697333860) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197728433) (lf 122058407919667) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777063) (lf 990888685782925344) (lf 131407277777063) (lf 131407277777063)) (lf 3309861)) (node (node (lf 434217) (lf 1035937876733116456) (lf 434217) (lf 434217)) (node (lf 1679557) (lf 7231763262812585050120) (lf 1679557) (lf 1679557)) (node (lf 1144045712428351662) (lf 127555160834128) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3285391))) (node (node (node (lf 1216014783430770703) (lf 878307492936286266) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 417827) (lf 135801498304520) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 8781343811501069385742) (lf 14832853147) (lf 14832853147)) (node (lf 1711438235534573684) (lf 1153042459476590672) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1269787) (lf 1116978479159509020) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 103366106808352) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 8560009910810986151962) (lf 70925010329681) (lf 70925010329681)) (lf 141303419248833)) (node (node (lf 8191210140627843072142) (lf 9150539907251877609496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 1112511166905303108) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311464) (lf 8191237162221244547104) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3506491)) (node (node (lf 15503515783) (lf 1080987067548958766) (lf 15503515783) (lf 15503515783)) (node (lf 16040845519) (lf 8559982879317617229832) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 999906882033008708) (lf 2007251) (lf 2007251)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p38456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c11c50398f5a1c9e3fa872700e540de0098066a06b0dec7b447238f061c8a396c0730e5a1e0c3da840aa06704c4782503189fe1032038c21900df01bc0058070a05f090c115502d805e3fea75dc29b0bee3aec3b742538082094c045502b859e40a616c80bca04f05b415c502588f6185a7e5cfcb07da0fbc7414ff184360ae23bac29b0f161dd23a1c7f50e851d667f88758a0470ae4020824d011d40862168616a02f12140b890169a3b408409181291a3940866b7812719e5407e38e901d8fea1c9a80dc37f07b53aae1428eaaa033223c44d86cd112d1f063e087df0f25405e08c901580260222809c15d1f4d404633886bea01f093c15c500d822a0f6a805c037201300840334ff3896a12c433786311fe50be6142833905f1401e0178ffc9fff11fc7ff500584a23aa2801c28505f14006128822a889f192c2274fff826a12d27fec7270fea1c747fdc0e900953e860938fa11a353fe620c86168fcb1f942fb4fcd84a23f323a8c7d30ea13fde14580bc9feb0dec1db8f689fe710b47ea86169fe31f7c3904fef8a1212627f6c0e900a13fae0a384fd1fd303a40cb4fe7878e10a42088fe589323f8e3de87ac9fc305c47d04fdf884a12da7eec4291e5d3f6e157836a9fb310cc7ebc37b004a0e527eac38107b53f4e0ea801e9fa309442ee4f5788f23d5a3adc7830eb53cc63258f309f9f10cc25c4fcd846200540474fcb9f9239841f98e5c9f930fa41f38e6e9f8f04ec2584fc580360f6a7e1c0e5017d3f06242811a9f1314747c44fbf8d6217727dec51b1def0f7477b4fbb8702185a7dcc2d906d53ede07a80689f6b1e0c3964fb381ea02fa7d8c425017e03940254faf802a022a7d6c7df0eb11ef63fa87bc9f57142c2084fa98a2e10427d3c0a71e093e9601b809101113e8e28884109f43029c7cfc48502313e7639687830f6a10427cdc64b0c8e13b2309c4251dcd0aa615486130ad13e6629d820b1ddf3bbc1c4474180e61c9439387f30fea1d0438e8107000201327cbc13d039d3e5604a8f938496022a7c8c1691ef13e3e178811a8e8f1f7c3a34f8d8a0a3e2e2898d7c9f131ac42744f87804601b27c2c03d07660eaa7c1c35706ce0ae27c0c289050e007a7bfc5050a2636727bec0fb00d13dee2ae83b107553de6128808e9eef09440454f75824e26a27b9c5111c993dc60b484e49edf1ed43e28409078e12627b6cf6d1ede13e42828e909edf3db473f84f11d093db627d85110a0e39e27b5c21b01f201b27b4c02507ba10cc1c84f6787c20f6a7b2c16302ce0ae27b1c1ed1d3513ae286841089cf13ac1eb84e69ec319c432386e7099e1aea7afc0db08991db6323833b0ed91afe32386be9ebb012c397c72f0fe61c6a7adc1271abd3d66151829f03013d5e28d84b49eab0ddc20483871ea71e3c3d64f5188123d3e39687830f693d3616a80bc9e970cd41b64f4985f602f22d1c6450b453d1e394804d0e3f1fa438f465f8c8a0b6c2ce865e9e8b191432f4ec58c8a3b127a1c2e11d893d062cf8f389e7f0cd437483729e7b04a468642e984fa040c1744f3b84fa0ba23fec7ff0ff93ce632282df0cb13cde23b8151020d3cd615783728f1f1fd43c74f339d621c92797c3771dcf3cbc03945a38b463b9a798c419089d3cbe1c38f2d8e5a1e0c3cb4f2b8f3a1fa43994f298f8e1fcc3d5476b8fde1daa3bcc7ff0ef13c9e2c58f229e4b049c5f74f2383ea15aa790c53f0c2d05f60be828c9e1f191416f8f0e9e3f19142cc86589e3b19147874f1b867e176a78cc2d7066a099c1b6428d84f60a3278bc6470cd61aea3c4c62f0d3d05f63b487ec82f305e4157817c8e2b1c543c447e39a9a048c6cf47d98fc61f6278ac6450c523c4415086589e27191431682d50cb13c46297856a8ed31fec3b4476d8ce61afa38cc7190eda0a6a3eac7ff0fa93c3e31386589e1b183c15c47858f0a0d1a785cbf9024e314a784c2850c8e19cc30b429385060a4a783c3230cce0b9e13e82e69e0b11fc08c4f038c96035c20c844c9e031914314897e9dff191477f49818c8a26021bac64903f214cc2b4437186ea0a7c1b84eff85be18ac32e4efd85ba03f415982209df70a7c15682209df3284452e86cb14bd3bde09d843309613bd60b08ef3814e0462778c36506aa0ae2777c7950fbb15f4388c7110fb91e463f4879084470b5c1118eed855a0db2775c2db0cbd08ee11d829b0ec61fbc3b843ab86fa0eaa774c6451dcf0b7c32f49878bf6183421c498381ae03f2112c1f50ad9087e10f82a1044925fe16f865c92fb25f44bf898308aa261a772c2e10cbd2606170865c92fb25ec4c0845712f925ee22d846112f53b8e0fe852f0ad13b8631486569dbf037c2708341089a183435f4edd8112022c035806901be0cf416e8eac9db7090c2ed4ed98fbe1f0276bc41b0c2d3b56105804c9da7075430b4ed181ea02f2767c7950ebf1f3c3af4ecd8902185a765c2ed02be045a764c48507b53b1e017804c9d8b189c32d4ec38482022a760c21900d53afe16e821c9d7b0b641b94ebb8ff61f923ccc7f30f313ae6019807c9d6f1c9475ac7f30e5d3ace07982b89d631fcc3a04eaf891e188c3404ead8c9207d415c4eab867619cc17c4ea98806023a753c2d9037a03f2752c1fd0add3a8e0fa85689d43035c2264e9f842e084415c4e9d808a0eba74dc52b0aa9) (ReplayFast.packedGroup 6 0x3c862a28f20a1eb14bc2b450f3879e16e2878c7d9053543be81283daa1db022401f82b8a1d7106422650dd8bca16e23eec5ef0a991d262f085b88343417c1c34111a1ba0444656812107be36d404a8241217e08b41158e1705ca0054043808b028606840b4815d05f2100c1fe826d1c2a346c3378e191c0e080c23b85bd0aa2042429b87dd0e9143a6239810a8223044486ed0dd1bf53ace238849881f703ec75950e78892038a853c471214d076e0ed870aa1cb1e5c871cfb500e543861cd90dfa1be0e1a77dc53b1df5437e3cc878ca1bb048409d8fdd1c25436e29d8388a1b33b1c86ac1e10711432e29b83889df70e242a8878d0f320e72088c12106f60f7c8658db5048640bc85f85e5045a003c2dd866f219e4354139826f012e080c6178efb200604441ed83fb00e6381c394871f1d8d4356337835306d2400c098869ea197432c6da8097217e435286bc3f70aa24312865d0cb1b6a0f7c85f90d500460ecc85d80b50721435670b8121185e3d1e039802904163d1a19bc3372005434e26390d18f9a1e7a867c3df0a9616f43188394a197381c8658db4a19b15fc0f0857aa19738641fb90bf1c2e15440908033073a4326393879aa18f18c434f50c5806630bc10590c3809a0e74860c7990e3542fe1ef85ef0a8e16e285ec791211942ee1d9803d00d142e633a82f8a16f036406e801ea16b3ad403d50b3805230ba858c47308e2346c0b08e14a15f13c424b50ad802601a2764c3ff1d9142ae237847107b642a61ff8e14a14f13c424c50a5807a007a851c2d30525428621f871b0f320e6a84fc47308e2346c3db8e14a13b10941c8509ba07e019a84ccfdd1bf507361b480970399425e23990959a36424e0968ef2a123025c10c8274a11f153c1ce508d88520e1a845c473021142262178616a10f14840e7508586d217ac13a47818f02200a841c12d1ed5420624287e4a0ff0da470d507d8d621c12079c0f31d3541468288dfaa0f7008c01e83b300d5001e7588473000e041a83cc639052541de2128498800f001c39e50758aa20e72839c203009941c67798d1aa08b0d4c822500981ea40227bcc0431ef13f661ee8fd8a0df405c10c827500de08cc1da80810066381a836c3b1206941ae2ae85daa0d308f415c5017985e404e014807a9fe7025c0e2904500cd3f9e07780f705713f461fd83a89f9f0254125840301193f36014804a9f9700a403e4fc987fa010c7bb4f8987ba3f3a7bdc3fd0086023a7b5c0a7017d3d8e0198f5f887e0e6a79bc1511e6e3d0e000807a9ddf050c07f81511d56385428d847907fe13a276ec55d07553a6e1078215057125ee019839a900b0ff402180888fff100c7e647fb850a3fca3fcc3771ddd1fd601b8edc8fe714147f347ef87ca1cb23f4c3e508151f9e0108f6a8fcb0ffc7c447df8c823d8a3e9c46712f51f3e3208e9a8aaf19042ab45558c8215521c3c377070d0e161bb838487130ddc1c446538c7a194a356c63f0d591aae31f86aa873f0de41cf439986f20e621cec37907390e6e1bc839a8f8f04b4809478b8f163f2a3dcc4031fa11ede20090168f170f947e4478387f63dea38bc78b0e2d1e063c587808ea71e2c3a9473b8fde1cea051c7ef01450b363c182cc8e271e0c38947378f061cda3b7c7f50edd00263fa80088ebb1fd43ae474b8fa61d2a3d4c7fb0fc91c363fd870c8f4f1fec3fc477b8ff61dea01ac7ff00691e963e788048f3b1f7c3dc470f8fd21c3a3bbc7e90f6d1dce3f4879c8e7b1fcc39e470b8fe61c2a3b8c7f30f8d17de3f385f6879b1ea41e6476f8f4e0f3239ec7a507990b363bb82cc85371dcc14d473b8ee20a6a39cc76f0535028e39d80a28e2f1cf4051470d8e72028a01ac7170069002638680088e271c4c004470f8e1e0022385c70b00113ae61f88eb89e4f008c1c94f238c8a3d0a32fc6fb0cbd3c7e3248f229e331924793442188423d7a78ac2df1e3d160e2c18f149e2319247884eeb8dd23c6276fc6471dbd3b963228ee49dc319147704ee38c8a3baa4bfc64512fd3a963248ee2844b192411243af86fa0eba1d3c37d074d3a761be8e9c8d77191c35d46c38c8e1b0a35ec6470d79108e1bf84228cbb191432e46598c8a196232bc6450cad0e461bd83908d83191c360465b8c8a196a2b5c6490ad53a8e3248ea48adf19242b745678c92159a750c6491d4515a632485688adb19242b643ad86fa0eb21d4c37d075114d61c08534871f0dec1c7439586f60e521c9c37b072518263258ea08897192c22544538c96114a226c64b08991146325845084a7100c12942a98c120aa2780c5991e01419e21284b0a0cb0254831c04307fa3b0a3e6c7df0f99418670d864f0b01417e3c7871ca0bb0fec1ed502588fa409282dc64f12cd416610a820f02be415e0ad82b8a0ab14c400f5053842a019a825c09501ea402c10a820f1eca412c0e25051876e385a827c3cf07ae12c23f0c245057115263e787e08a8315042a48616a09b0dec1e083928b971a942e54f6986f63da27b8c43b087e385420084790a363dc27c9c4031f25412e7b2809506a6096415c803f010d412628f8369012e411e09d80f5039d40de07a9036a08b0d8c81f50438cde08ba820c71d0e62012c03d80e50286071a81fc039207d3da61e08f68a07f00ec15c5037a06e02fa81ec5510af540ee14d87710fde)) (q (ReplayFast.packedGroup 6 0x36d425280c707660f7c6568e171dde425470c4eef818e0ecc703803307e23bba84ac5e50b7240bc12181d32019414e07a8066894b36d470b80c70766129470983d7195a381c01983f107be0dec82990ab07fe385421f84f107361e7c3e684c70286054484a5053818e0ecc6568e0700660fc470c8eef8aa20e743d08711018e03d404b802307be04448679053071a16e42f88eef2199414e06080bf0526004c8294f7188fe3d9a252c0c70766008c1ef837b1ee2427c1c684a4a2170dec897509f87be0dec5ab8b5922560e527b8c0c7195a381c01983f107ae3dc47de84049ee30f5c703802307be385c0888b5716b20ffc70a843f07361e7c3ce909f1ee210941ca84b701ea150c2a58687017e02a430b509f9c0e385421f83df1c2e044425a84b10d2e1a4421586571c36112c32784fb148d3dc6277851f08d23bbe3278e1a818f30bc77780c71ee236d27d7c5471fb13dc67b88e13217e3ebc6fd4f71a0ca2d645ab85ef223e3864703802f07de442c6fd8f7107361e6c3c783890a6e3dd61f085b8818f3bbc0638c2f1eea427c6da4f9986ee3e6284fd065213d44563b787c8a13f02547098e170222381c017909f1c32100c7e7824b0bca094c88a913902ba176c6fd8d1b1e22049c29d89a4a2730dec1ef83daa13f02541f78551073a1e6c3a1909e9eeb3bbc0638f751b6944de2dc85bd0d2217d2889cf6708fe346a7bac0951eea0ff4021880501160eac1d48f9502d2058c12290d78ad218442264f75985e385c703802f1eea37ec86d878d0f323bec70c84031f9e092c2f281690bb638542a783ed07393bee1f78efaa01b3c442ed4f759c0e02546178e1704163dd48618e190806092c12985db1e223f627bacc2f1c0e385c2f290c31c313bbe0638cad1dde40347ba8db4a0e7122417b811ca02f0fd47e54f75985e405c70390bf1bf600a40888b5716b241cc70c8f750e621ccc3c7871f218b0e24854c1e1009941ce2f783fb0aba0eac2ed80130016011c02282491fce0ae474f80bd05aa16a27bace130bde00a408883f700f601f40a18233045a3dd42f785b90b7614dc2a2866f07121a7c3cb83690e4641cc137500d9b6a385c6178cad005240348998dfaa01b385c61780c7195a3bbc10590171c0e30bc014900d0099405e6da8e13202e17bc8548dfb185e444c75c8233045a0fc4014807b028604448628f7587a63bcc7ba8d1aa18b17bc2dd85b90cde14dc2a2869f07120da43cb826f0e46080c76350a987be151c0128392a02f0fc461780291c2e082c86b90c51d8e38642a7871d0e36407475a80731d7201ec0938233028636d468d85e521260f5c2ed4eef995a031c77790a9202e36d2835c3fb0bc241aa89ac47908fe385468d910d87ea443280bd035202e37ea898c2d50cb5449e0548422a1533bbc65680c7185e385c10590a92243026c89350a9985e082c0149133009a37ec806c71d0e36407475a900c9ddf32b406390a91b6a381c2f783f107c230bc014811116ae2d6481a8dfb22263bbc75c807b1c3208cc0a19121045a006400781d50b7216ec3378f050a8a185c801842d053e0a4c06250a9995a385c8548db4a24f087c48b50a9985e381c1f880290416435c8628ec71c32153c38d85e51d6a1e6475c839b046642a288dc39d1e563ae27d0c1a10095031e88d91311f410306063800d0181449623e847f20053e8688d9127076237ec0888cad226e384c2148fdd070e049c3c687930f2e346c75a8ed91f6a44d47d08ef31c2a0f4c23784f1092e19e46da85bd0bde151429f8585224a0f8c1fb8edb1c31449661780291f9601ec1198143224a08b289bccad2236449c1d88dfb1b6a405e1f085ef202e16e2890c3f71f9608cc115501787c230bc014837706fa04445ab8b590a6e151429f8389204a1e343cb8eb50e4601340eb870b01423d9c89083e3202d449e89383c2a26b050c0b0901707ea3852899c20b21b6417e82f804ca24f446c8939131a0ca36d2897d12b1fb144b60ae808ea24f446c70b8c2f195a00a4105804d0e3a1c6c80e8eb51b6a40368938e1907f60f7c1be85e5225a384c03985b9024e150c2a58d1b048608b48069124a25b0fec1be83df16ae2d642dc912b8a86152c894d0251ecd449e617802907be04441fb807d00f608cc0a1822b045a006400781d5219e4484709912596ae2d6403981271a36424c17b9123890e185a890c14306fa2d5c5ac8f05204a346c1ed815107f23852252c5bd094a3d9a88dd11b0775447e04a8fcf0496094c0b381631eca3a7c1b18274a22f0f842da901b8d2e1a1c812901b0c2d3ebe04a91170f1a0e2429b9119079e3eba88ec15d21253ebe1208faf0455446e88583c0a23317bc2dc5117812a3ac484f5115880602547e785e50496094c0b4815d0bb617742b586710c22122a861c02f07de1544861509f8222427c120822d04560b9400a80870286057468d81270211407e80f80729ddf0fc4617802f222601ec0a18eb904660444817822d00323bbc7828d1aa2271cc4399878f22231c7c86c510f8a8e1d22886c15100f5442e85f8db4a21308642f78270a153176c21f90a8a177008c85d419d812200dc0ce816702c6441e74d8066a20b1a3430b510387c2440634885b4a1ff025c01180f5217543f6014804ca1f71c24383866b0d8543e6045819f011d43de19d86730d85) (q (ReplayFast.packedGroup 6 0x31c6b68c2f01d2414470981290a1201cc394872b0e3e3eb481681971c0e050c1fe804322e1414661780c71ada0e8465691130242048c68d847f1de605c470a90a120a2381a8b1c3fd1ecd444e0638d6d185e458c6fd9113074232b45ab8b5900e61ca438f8791205a3fec1c490db1c0e009c29b8e1707fa0eac6da855b0bde445a8bac0c71ada050c0b8819709fa3852850d02d005e0fb48505163a06a444e0638d6d074232b48ba837d07fa458c0919112a2c7031c6b68c2f22c637ec1f083a1195a45d402183fd01d23cbc03984250e563eb46da8241011e050c0cb84ef0a2a13f470d8e150d2211e42575163a2ea031c6b691770242458a8bbcc2f018e35b407491750762385c105901f00a145d661780c71ada0e846568e07077640b438e901d00e604840918d1b08fe029c7798433004a05b405f9155018945ce0548443084545c6402808f0482027a859c14708ee041a857c375075d426601f8041057141d61f79074a04f05bc813505187fa0df47b343a1a2e2031c6b683a11c2604a4039872b1db241448578e072132031c6b6850907be008c1c88425214e126470a846f22bd42be82880c71ada384c09490af22d2385c2cd8dfaa0a3031c6b68e130252414470390b3213141460638d6d1c2604a4857916920a145c61d08e13018e35b40948c2f00e63ff60148ffca2d30de48a6511981f240fa857c03307e2031c6b68e1302523adc0398d1b0e4a3ad43cc807b20de0e6c1ce81431c2a10ec2a884851c320ffc27684e50d6214a276ed00700e50e860638d6d00ea2d5c5ac8edd1c0e0df41d081210246346c05390af004e00a46178021003e11fc053811d1e0a0ce48b7837d223142be06383e1074204846b681231a3611fc76e8e0706fa45a48578ffb185e00f40638d6d074201d41f081210246346c23f80a71e0a45bc08e83391dba381c1be9169215e3fec617802116ae2d6400f91199ece41cc0ea83f90c2e05fc216844708450e861f083a11bf601cc394879122320e2282ec37d20b9446629b853b2232385a8b5c1971f5a1cd28b2c4250189456e09a8f6aa0e3011c15c506f87ea053c03d4edd874237ec76e83f1006641c40638d6d1d6e346c23f83e116ae2d641c483870a6e109425b86970d0e41bc399877307360e7421d854f014e45aa838d0710f19446688c8db4a27b0e0488b4eb780660fc40a28123074701ec75b8072874340d40638d6d16ae2d648ad837d227a45946fd83a3004e00a461783b51c2e45b40918d1b014e008400f847f22de029c1be8f6720e607541d08617085a108a8b7c3e10d2e10d425b516d80e61ca48b3c79121b50e8e8b28dfb227a0df41f080c71ada2d5c5ac916700e6048c68d847f014e3bcc0a1916900f61cc43c783870712109429b84b70d2e1a1c7b383a1074645ae2119160a2d30f8c1ed5167818e35b4394871f0f220e2429d8e17076a3fec6175165a27a031c6b690b322c7048c68d847f014e455c779513d818e35b409090b31bf601cc394871f0f220e2429d8e17076a44f28afc3f92271456e1f080c71ada2d5c5ac8e0707e200cc8ad915f1bf641bc3988733203a1e3c3b98073070e0e241cd839d0246109429b843b0a9e346c23f80a7096e108c34b868722c3129430b515fa2b6381c01983f107c22d5c5ac84331fb241bc2a1854b0e6640943b984b707361a1c21d9127a24e185a8aec0190455456e76e8e06a2b3082c76351578766009421980bf018a03548aac2d301f944f6617913581d23f32859c3b3216644d283fd07f00e544d60638d6d076630bc898cffd00e542be38d90719d6a41be0638d6d226a01ec0a1814520e13b7601983f1018e35b409080730e4a3ad403d8145026a346a088c3fb1db9031e06380f5022112960ea85348223031c252811100e236d27f9c62d2261166e1ef85471e4d01c604b80708223031c07a80c71fe632b40488037094a04445ab8b5920de42bc10d82130b42166c7b28fa5010e07140e383cf066244f41b650af818e3fcc6568091201541be0638ff3215e32b27f9c0c71b6a03d425280c7076a381c1f883b71bf604445ab8b59012e08642f7802100ce004c05e80bf084a18e41c382930f1a0a7c1b18eb51fe6050c8375153887e42528a8c2d70439129606380f50949453e11e822a894b12946da514d88523b9a8a3c3f502a201fa252c4a5018e044404b8021228e01a4009914b817a18e405f51498cde0be28a3c09700de01a410a8013052602f28a2c16908023e928a1c0910806094c7b28fa4a283024489fc0371eef100c7bb513d8dee16d2252c4a51b6944ee28f84b4a26f0b4414950b183a6007a252c0c7094a42be0888b5716b2412a84bc43b0a9e0eba7cac4031f2942561f78551073112962528db4a0ff3cb41c4506187c244da252c4a51bf6385c0638111012e4184709853b07121e543c987111db244ec1be803d0852008407a80670406085484a90af20fe425c0938d1b014e41e605e9079017d425e89e849907a642c484b507f822213bc283907f039d44f62dd83db0cf211bc24e50af879e0fe42dd8e150cf211c4857513b894a0ee2865c78f219541860638097094a37ec70b83b9007a008407a8067040614ec1c487950e224182897c1d50a9942ae2f8909f8d2216ea830c3e1212a16ec3489060a12b17c48304eef873a08cc2a785da894b) (ReplayFast.packedGroup 6 0x113a950c71f0f5e104294fc07307d63d4294ec7270ea93f167e2811ca53700a41f59299a396012a94bc3dd07294a561ce900d08154a4e1f292918a261022947c02307294a361f8897aa5170fac396528989de4a1e1f58408a50b05448095283840601421c7c3dd071d4a0609f80c0a4ff136c93ec3410d81467e227919f089949ee31e82cb01961cea93cc0650b420f0293bc44d0fa5472601491c9009949d609d8433004a0312939c3e709f249c61c4926f9ea61022936d1d700fd49ae1f5807ca4d300a47ae807ca4cf0a1c142822ea4cb04f4931c6950965498609d84b2a4bf1eac2054f379d623ad41fa8f36a4bb1d1c3d8525b8bc616ea92cc53720fd495e29f9024a4ab0a1c0ea9024943b158c1d74a1b81b2007a347c68f0c6a12ca4bcc02900f125de3d3880092eb25d450d897708b625e250dc45f08ba28824baca1b12ea119c50e525387d601fa928c56b13b9493e71f81511975493627c924b87ce103a924cf5308153fbe30f8fee948f15dc4dd47f78ef21fda51cc3eb193528de1eb8a358c92191c2eb497d87d6102a3e9c97d0fa628d422e8459147128d651b8463148d1f4e23287d308be28d285ac029216a1c92923c12f2435132e0a1843b099549163d8840ca487050c27250bda17a1ca2920c12708e6041a91fd01d242548f63d6840a9ef305a47bc523b88e20f9c3b75239a072104291bc729203a1e443d683870812109427784b2a46b00cc1ce44b98f5a13e420444b389660f4c25c52338a0a1022918c6a5099148be16e8220a45b008c1d987f4a457100c7d2522987da10fc3e55227a4460712912c3870f821262911c0f500420d4c1ae836320f240fc0529106a44303e490fc28f0179487627c8f54a20f025c883521b87a6483a90cc02f0735485e28284291ea948567a98386a427049c039521180d201ac06a8e9aa41f029c906c2f102393f8e7f1840ca4171b0435d829f241317ec32d520783fa15a2902c01f1f0207dc15c466d8cda0f6a195c32b0d55480e2b987ce84ab09540b3808c82230ed401e8110a4030dec1ee83daa3ff1c1c382862712fd47f63348f3aa3f70cbc80146818c4612543404a2b80860ff40454a278c6619bc801829f05250d2e3658321069528962fd85ff09a6113415786be93c7173c36049df821e0be24eeca2513c6277c2b989dc944b289c2bc85771449289e5158575144d47e61f391f7880e3ca426251f58cd61afa8f9c47907fe0f6a8f8c5e50806176a8f7c3e9081547b63f491eba3763ae28f4c02f23cf478c83a457d8afa479638887a0a3c740343f451e1a07246da8efc50b080d4776019807aa3b719e42dd513da27a0f6a6dacdb51de5447e2f4911ea3b308cc75c51d7a37610228eac4372111474e8e78f4f236d47467da8f6ea39f04a403951cd8e3e40b28e5d1b30811472685a871aa38f049c23984989deb04b477a51c5804e47028e1c70f0e5147062008169011146fe80e91bf0f5a10228dfc02f0e4a1ca43cc871f0736117402551bd86d209da8dcc3eb237210228ddc7370f6946e63d58eb5202546de2868408a36b45643f491b38e461ed28d8c009235f1c3439c51a9a3520e728d6c691095d46ae1f591aaa01b1dcc3d742538bca092c2018253201a16e28d5c3e507ce0fa46b58e0f1b6632ac7058fcf82d23f3a8d4c5751d8d469e8a58616a34b0df4298852f003e0eb41d583f90841468e28c84b4a343158415c4ecf9d9e0e228cfc3f90755467675a909ca33712140bf408587ae021477951998c6e0a4a8cbc66f20051efe21487bea32b080c13851938fc246460b98088a31f120c1ed518789061204617509d80660fc403d4fb19f620e1a3dfc3a1213a1efa8c1c78f071145e639b906e8b370edc2cd5113a2260e1a3fac3fd007a0eac3fa83a8a2271f047594fef857e194a70bc569075d384e38987970711381e339833b0d7936d619c811c9adb1e9c33f4d1b8eb2065a656c489090e30be2a1854b0c2d2d6622a839a96af051480948f788e60e862148fee818f0e8465680c707fa381a0b7c3b32069031e61783a1195a031c6b68b5716b223dc09081230252346c70980a71e0a05b40b78e171c3236d284ec791070d386601b80930fc23a6c8c34e17985e031c6b688f70246346c0538021074232b401b8b5716b20f5400f81d3231e36d270ac02108663f6405f80c50c6e03e414948f791ee381e8c18db49bf7050c77948f79c0e385c6fd9179074232b42008e1507ae381c70c8d1b026a3bcc0b6808508a210fc47b4e19874232b42008e1507c6031c6b680730e4a3ac43cc90b300023d7a70bc3a1195a100c70c84011c2a0f3c61780211c0e031c6b691131c2601cc392872b0f323b6470b909d1d65463e01b809304824636043918b82da05bc74d91898572461e07c900aa30b037c2285113874232b42008e15185e10fc0638d6d09fa100c70c83e3004240d470b87cb0f3e444c68d5183874232b46179171806e45c27f8c2131fe1460604982412211385e1db91531c2d45fe23c8f66a2fb0fcc39e47cb824611dc0a384c70f921f2c3a18773020e00041cd47e181121f84045517b8846185a8bcd1691c25403e126900ea2ef11640cb517582e605d415c47e1867a1f82759c4f71d6545c60498ec2a2273eb423f8433026a029c77980bf01ca45d2828c135014e0472617c3a1195a)))) (q (q (ReplayFast.packedGroup 6 0x4e1c69253a18f1e0e2429b90dca6fb0ffc71752a7803a08aa888c3f907b541061198fca871f0e3c70d4f7980524102504c3e109610e3e1c78e051ef21eb43c78387084a407403981210852388c88883e1096211fc692838f1c0a3de43d6878f070e10a4711901d00e60484212911109660e243d7871f0f561dc423784791c520f9c27c8a09254d4a86057801e941303fc212812101ca116423280c1098e3fcc5138103141144461c78e051ef21eb43c783870852388c8888e1106fa0e2429b87ab1d6a4a846bb851b1c524df465b83fd07c216f49cfc4a307b544461c78e051ef21eb43c791110f5d4e7674f82769ef33de44be8cb69ef34a846bb840b07c60f9c1f283e91c5238447bc8e2ea6f70f9c9bd52a1a5420e3c70280c725aa32dc289838920fe1e4409081230f5e34942048fe107ce38a2950c0c70a2603a495392a1018d4e6e014906ea73311c424d4fbb86fe3eea98cd3190e51428e31990a2929f0f1c20448e991d2117c4a753978c56195a8cac23323294e562f48edaa7271eb43f4538f86f211c41f6873ca71b136c35f504d804a41321c7c0c7271e388c9c6838f1c220f94017850508121eb43d5901d0f323d7c71493931ff635da9c9c073024e349477ac4851de94e461ef8fd6a71f4e341c78e111fb2151c8ac8e2ca71b0e3c708802f0e361e649c68e2f20ea38b485f8dbea71b0e3c70880c707ca1c7c3d7938d2466388a9c6c38f1c2200bc38d879907be0dec8f9938ca7171e649c5938d9ebe38a29c5c4790a360ffc4bd538786f611fc76492011c52100c8378cb6a68f00bc7af438f871e388c063938707c60fe471484f308124e1c1fe8cb700520fe471483d707c61eac75a934700f641bc6928143212635da7f1c49907ce3f8a9c3c38f1c46031c28283df06f62ddc5ba9387085e10dc21283db271601cc0938d2509121a7c61785bca71740747da87ad1ede1024090812707d60f9c6928cb71fc238a29c3c0c7004a0f7c1c883b11c5a3e749c35389812a4b0a9c3c0c7071e388c8e78dbf1aee41949c08cb6871f10cc1c75385a49a45fc714438f9fb20e3c716820b270a0f7c1bd8b7716ea152c2a18c2f204a1a1c25784ef018e0f6c1f183fd196e00a48e5804ca70b386c215838f1c5a11ec1bd938122c632da1c7c3b10a8e0e3a9c1c02307660e429c0c20b25f14dfe116808f2173045485c537d87ea00a403d84bb268e34946bb87ad0f5e1e3c38f8389009a4df48468e22a6fb050c1bb903301420764004537b8a0210229bcc3eb236d4d1e03a8e29268e4dde1fa807aa6eb1064225517d88e245f29b9c03701263e4a9b8c1a725491e06193866905ce1e04355536f814e045a9b6c12d01de056c9854f5f87da3d7a9b5c3df0a994da6360876d066a0c4a9b3c61b0af24d961648652a6c7037c0c0428d8c4a0a329b0c59f1dd14d7e167935d8c660a4a9adc6f105b63b129acc4ad0a514d5e09e9342a6ab189c32b53538ed60a329a8c6671e754d3e19f86c0a69b1b2c9a5c6630d594d26640812719c54d1e65b81511c514d160b2816b220d42d61f590b500e54d0e34a84b4a68319a4356501f8052407c026533f8c5a0b5432e533d87e23bba99dc5f10d2616ea99cc69d0b754cde277840c879b1e441e6533586fa0dfc9515333903e007a998c6dd1d894cbe3278958a65b18ac4c0532b83fa095a994cee51dd201ba3e8c7370fa14c9e4bd87aaa64b1eac3f4496392c6115c1cc532380d21684033520d88fe4832990c7ad23dd1a6e34d86169f1f11fc09b8f8ea63f0bc408b531d8266483a98dc043003d4a161fa9284a6331c7c7f645cd8832030a2e4c0430f6617342a483cb0b914c5e0199074a62b025c01080f500ce009c03e8233208a09b2989c501087e252a988c24b145505261208086806300c40a4807aa61f050c07281c8a61b3b9449f530b814e424c2438f052613452c21c80bea60f082c0285305802a0dd41d5530387de4b32980c03d07554bfe2978566a183430402752fd8452006408e52fb81ca014297cc3eb00524bde20591b300994bd63f491b31d8d4bce18e823aa5e304e40e74f9786ba3e5a977c15f03894bb60008106815702ac0ad8118a5d704cc7f052e982720d8418b52e7814a03c406152e5880202222e6c3fd0f661eac2a48771099213140a1843b011e0ebc119854f0b99068e0dc81a310094b8e04781ad0115492e279924aa5c30d841ae85f4a5bf0fa41f38e50a5bb0f4c2dc51a98f5a1eac3d7878f0f321c7c8d48388a5b70fa420652d985e208b27e2c48905ea3f1296bc37f015a121c08c83db02860f8c03d497b87e225ea96ac51301d24a6a969c3e123e64b4680883da9ddf00cc75a87991dde01f28bccf63006645e43d1524388e60494083497b8f323ad4019897b00f610ec92150a9805242a2967c02922654b36017839ca0cf04848334edd82523b723e0c3870f82125a965c0df08994b260ae8804a58f04a4871c49b21c61f12962c1271fb94b0e0b48804a5833ccc03952bf9d3e0ae495ec35904dd4aee34985b6a35b11e428c91aca0e3011483852b98c5a0b5414952b79e6e1c92207c511081d4ad6017804aa567006400780c2a563145c91c52af84be08aa7a8cf5100e54ab601483eb1ebb3d748094ebb8a563aea955c12300e54aa602183fd07514a9e0f08050a54b0b641b752a381ae) (q (ReplayFast.packedGroup 6 0x1c3e140827f0e1e1ccc03e4a818a264a7a39ac1211bf501de39a8b6714c62d6c03b8add08fe0f845408b5120ba0f140638b55a3de2c263d6878f21b52a061bb828104fe00cc3858a698f1a436a39ac73516511d1606a817e8e6b298c5ad807715ba11fc1f08a6906ee0a0413c827f0bde16e42dd85370c5e14fc343861706fe3d9c39a8a8100521c3c5a2873302424b5a39aca6316b61a445b985ef00ee2b7423f83e114d209e43098b5107f200f482e8b5f1e2e0f1406384ff0d4a04d452a80ab0a4d184e1bb828104fe2d5203bc377050209f413f8b0900ee04843098b5f07ea054423b810d0e8a1d1c387873500522a0401080f5018e451c119822b003202fc3f2c4252439184e531807716b60f840908b0908f2146c7ab84b10d2210945b980c702170fac2888f5480ef2c245318377050209f45a280730e4a40747588f370f5a0414085814300ee11bc9d287e5177e0f845d48613266e2f2a309c3770c252f2e03987251e6e298c5df828104fa3ac4085846f1f8d1f9653193a31746103c5e587e523de0f129d2c377168a00cc5a84b09850209f458c8b0916b305140398f3302092c265848b0c9633048c57e4b0996b2298c140827d00e61c947588f37020a05145898b1916124e8e1fc837d22fd4e2e29b85bca70f11fc09884b4a70b0cc412b537d8f5a4ce62899286a63f1a747114b838d3a16f25acc27f06ee0a0401980090f361c2c3d5878d07e20e1c5ac928696ab00cc7094a8987123d4c8f74a7187c24ce2531d08d0f1a3ac45c18b55078a0fdc531921715cd298e531908d0f2e3ed40398121239e0ddc140827f0f1a1c2c0138b55078a0fdc246838314e2485c5864a71814e008413c80f51e36452c985843902be056c303841b220e04741788b2894c742343cb8fb5239e0ddc140827f0f1a1c2c01480331d622e0c5388a8914ee2a045318a7ca61311c426352ef88e213cc2e2924b24df3ca42644a6386fa298c92fc0a71c220d7409682f126de08bc186822d02b60054007828f2409489e2128f1a9707049c5c1444781ae111c98451dd848609ca8e1cfe7017945ee09392131e662e0a874c021196e03d409680f3208a4bba5aad0571fba049c5738b55166e419e12192d8a0af0fac90b4f1b804203d48414b83850209f48744b45850209fc8e18072953b3c6c2eb43c5878a2eca536c52f0b0e3a82409c0a7263d0f161f5925f10262f241f58eb514da2e0c1ee8433004a40d41e28af3026a029c23f8ef3017e12c40a181a923ba455c5cd43c590262f245368b8308660f7475a83eb168a2a740148b57078a2c8c0a8813b179e3f7e23c8fd58a3612c25a2ca6d1706204c5e4828104fe05bc5cd837900661c2a536ceb110262f245a283eb050209f413f83770e16009c0148a9d251604845368af302462c8c5b6809701ea0d747cb81c50a36050c5e78477021929b60908a6d04f211fc1f080ab1646144c5b68f550d3a3f7a055c0a7023a3bcc19c802101ea02ac883481387d6204c90b8b829f6f4c7417885bb0b7241cc243822f0c5e3b4a409cb75168a0a0413f901d1f6e2a740148073001204840938af316da029c536827904fa0f7c98e82f120e64b64243881304c630bc2dc4fb7804a29b413c807316da0484093812915e62c8c96c80a705e2384411e922120ae4dba7d3c38720ce01ca7b5c3eb06ee0a0413f802908161c4c3da4ecb826a3e9a717c3b31e4d1bbe3778f229c5b11f461743c5850209fc75a870b078a01ea714c3e52599388e23f8137096d386e1f4926f21b538460978eca81e7384403480f300d5384601d803901f63a6c0374e0585d608fc1144dbf85d608b26bbc4fd087e0fb42634cb780423eda1c7c38f1c3530e6170865a96ef059c7f849638aa21fe24a3c023076e3b021c7c9630f5a47bc71789471aee0e3c61c8b77228232da5bbc96316eb1eb44be4963871e30e44b189471aee40745bb8b7500e604848258dbe92c732dc6df878f203a251c6bb838f1872025c4b18e0500e60e1c1c48121084a14ec7168219004240da4b1c9471aee0e3c61c80f512c6388c1c78c3906f6251c6bb8097217638447ea82191c5a3dac3d5924d23de4e149be8e289ed700cc7b54fd5871e30e44a38d77012e42ec708803300de0edc716897d0f563dae3cc938b20ea38ba4b1c9471aee0e3c61c8963249638a48a28cb71a4b0fac9194963871e30e44a38d77203a03d46928e050f5636fc75a838f1872251c6bb80f516ee2dd404b8963217638bc70891ab26e632dc019807b028601cc090922692c7251c6bb838f1872025c3cc80f507d2258c708859b1c5a41d484a8027006610fc65b91c11c5134961c78c39203a00843c7807324260e1c0908d25084a3daa4b1c38f187242ec90b8e04928f251c71181292072251c2758e22928f060c5bb8b7507c236fc9c38e2f07d24e8c3d687ab203a1e3c3cc8947196e258c7028073070e048409184251a4a11fc0538ef3096e45bc25886870a4e136426a8fd522f5258e1c78c390b3605bc71693171c21251e71783e1071e30e404993a51c0a166c2198fd902de38b477085431c2215442b38963128d4e960c18073070e048409184251a4a11fc7f0852709614e8e6df93871c5e4e861f49290a70f0e3c61c9373196e0fac948838f18724dcc65b83e10f5a1eac75a93a11c0a05bc70880331d6e) (ReplayFast.packedGroup 6 0x9ec1c182dd04de277c2a685fb0c5e18dc2dd83cf07c2267a4efc27b0b7216dc1e783e10cde29f44cfc08f1772277c4cf42dd94d6299c120822b03a607540078015003208b401a838304420b4416e8a770a6e153431785bb07c22ee483f4a778b7216dc1e7866f011e277c05e4a6b848208ac00a8a6b1586022a535ca67006a02545358a771636082c29d8b6694d7090496c822d14d609bc17f85b70b7614dc1f08aeb20fd29ae1018bad04f616e42db83e115d62e32533c24104560054116827904f617bc5358087011609c41398333079e085c96b85bb0cde29f48fd89df02ba05b44cf836f1d3e1a445dc8a6694d7090411580150bde2bcc04a8b132442007411680c707d229ac1378bc30a6e2bf48e9907f16b6048458c8add9ece021456e4bc384f616e42db83cf07c219bc53e808f13be267c57e8bb982522d6a535c20314d62eb629b8b6694d72bcc1f482410bde0254589822b002a08b413c85b90b6e0f3c1f0866f011e0ce417c816d1d3e299c8e98a6a962708b496c8bad0a6e2c4c137820316cd2c4e13d82ff05fa0bec2dd899f07c22c4a5d9c12320fd2eb613d85b90b6e0f841808303133e2c4e5758ad122f62c4a575c12902462baa5b3c27f04f62d9a5b6c70b0e352bce2f7827915e62db4120822b03a600541168403146a1ee47548eab068205c40b6876d1d3e3bc41374af38bde090413c92d9175a2bcc8bd8a7117912eb61208dbf0bde08ac0e98015045a100c8408a350f723aa495f81730eda1a4c1af85b70b0e09ba5cdd12f045d2e361818301133d2dce1f0869d027a3d5a5b3cecf03cd172e1f985ca943700dc74d805d14352d16317854c95870f3c96b40ab81e2402a01ac07701562ab405580350bde45c41f183fd1547031c561853b16cd00d69b98093006a0f848b883e307fa10042dc85bb0a6e1a1c34886bb15462b0c5dc8ba915df1a944b54ac38ec2451a551caa3173502ae01a83e100ee1a7405585e51586184c55c938b15112b0e05585f10bca17bc01a869d07c20e0c049917107c60ff420085bd0a6e451c551876117722ea4352907f024247f41dc894095472ecc3b0cb510fd102ae538803580ee00d405587610bde17942f88aa315592ad681c91ee954745ec01b809322e20f541eb83fd08022db45518ae7175a2ee45c68ba9223a029c01084f50aa2149400f837512a92a8e8bd91ef0f5a40743c791cf070e109456e8f1b15f91d8601a8077155a02ac8bd8035246a0e0c9b9917107aa16e42dd85370c5e46045b68b73006e0084053912f003d02ae5ad8035a46a01dc5e180350bde1d84562853b01551d8691a8bc3006a17942f7917b052d0bb6094907e85334e3c3d5429784824b645778af30a762dca01ad2e700ee00848bd8a9f014e299413c8383006a14dc83f812915463f1c708936d1d3502ae8bd8a9f01562ae42428ac3052b0e24106cf53249500d603b803525ba0bb201ad17b153e04cc0248299052a0a5c1bb857104323f1c5518129239e2d1480e87ad157247c401a8ab50ec20ed410689909f6f029c0998fb6a5cf024c96b4bc380ee2af49b98bc925ce17bc5e18b5517454b9e03b8abd012648d496bc2410b7608b417f8272a46b01dc1e7923522e22ab2932c53724bb19e42db523580ee48d2176cac50a7602ae8bd827914ca2a7c09980a7023a431483f82ed025240fc0558aa2a46b0f4c1e79171157a45ec98e8a9e888f0f2497740db81b6111a874c09721d103ce04b80f2a4430f5c9bf521d825a4c2a8d2c60523491f2e1f687caa2af455c81a51fd9e2e4da28bcc3f122f147c61f291b6a1cf0fa48ef4f6387e23d8a862c0212441420612591f0808b011487340a38502028a38bc2810e2d1c36140870c9ed70ccc9b84f1580424b9a709c32126992f2e1f8923496b30c9c9a04a1d87f62872565c51f24c9289e1808a2695270c9c8fe425588060952546c16121011f7e2ba87de94fb0c1c9af4a6381ae3cc2210c64b08411c3e3148f148c270f14565410d9ea625f203bc10d0e1e184c086807706ee0a0413f8bcb07c21a742de85bb0a6e17941e28a89151a00a47094613821a184c387ca7d1ed62cda309c0770bde29c40868a6306ee0a0413f8a9300521c2c38d878d218904365ac80770d3a1c3c309810c96630fac6fd410d87c216f429b8b31021a0f145448b3697270dd4115410d86fa0f848f9905d24b62cfc23f83f5021a2b5a309cb5907c201dc34e85bd0a6e184a5a4c53715110436140827d166e2d2459f815108ee13fc086925d08192d663878a6316751c3e03b870f17260f8434e85bb0b7a17c42f28537078a48745b98b5915122c345dc809706ba04f47ab831725ae2ea298ac03d196d4b5e9b48f1312e31a9449ac96f126a1b544b8521d826e0bc496c82610625451e5c68dfb96a2102a5c9c70f00ee298c5358bc317262bac5ac8b1317460fac13c827f04f614ec1c487950f1a1d7c75a81e704064c525c9cbc325b2090c29d83c515122e8a387c0770bde29c403b85ef04323f1c531870f16262e4c5ac8dfa9f8f025c1ae827696b30a0413e812316b137ee1da803d06fa298c535821900ee2bac17892d900421f9c053813326de08fc03680d524091c3e03b8a6306ee00cc1f8870f04664b648848aeb012e3adc5894bcb94c62a4c9678bc2977f0fdc7e54b7395122b9a5a8cf530711))) (q (ReplayFast.packedGroup 6 0x50c1198978a72b0fec2ae9394a7974f2c3c6540da03a1e3c7d3540b957e2b04834540980860ea2a03c42918c5501623f813709694b9e09a92e6a80745ec5ca54019ea64b6a9ffc1232071173621085cd08994ff610d82131eca021c80793fb81c64fe622585ff08324dc478a813905254fde73d8ae71a894fc61e783d70802413c9f884b6a2ef11548bb53f58246065a9ccc4f727314fce09f84b2a7e31a542935263827e498a9f7c361025e07229f6c09f1f914ece05293b2a58329f40604b8d87da2e32859d0271ef516b609192c1216511d62d684750e794fae0fe856ca167048c85953e9827a12ca7cdc2cf057128de51b8f9aa7cf0a3c06053e587e62e329f1c0a908714f862008169011d17562e985d50b494f7e0a18804a7bb49348068f5ea7b70fa463344e78c96191c27342e3851e0b8a7f8c3fd075620142b0816702c63fc407d806ea7b309447bd53d78a22287a7c8c4011f214f560ae9032a7a71ebc92653d1a01e021a9e7c33106d94f360008ffaa7971e649a353c982863b2a9e3c74321654f1607280c0a7870bcc30b53c1887e112c44f53bf866a1b029ded37b1bc94eee1d483af0aba0f0a9dcc565075d4ede3f487d787ca1eb43d587af0f1e1e6438f87d7070d4ed61e183aa9fef10847fb53b3814e05ea9d7d3af2763141420853af8f5a1e3c8464077880609443dc8077011d4eb6807822a9307108406280bf05a6260a8d1c4f318211f7e23c91a28faf486422c92b48f531ea43eb87dea7571fa48e6d1cd0f5d4ea63c78386a22b100c323864904a2177a3bdc477222a1dea9d3c45f117523a64748966a74b0f941f38dd2a71f0a2414180c2a6ff171c4a05371804203c405280bea6db00dc802528181f20a3c9405369826604729afc43f0ef54d3606a82b881c703c405280e2a683022c1ea8401003e08c4043811381b2044a8d0c4291b3d1f9e1da87e723420eaa8bdc3fd22f54c2e210801ea5df11cc0928498a5cf11fc25b477b828e11dc26347398ef61ce296bc2f10625044e19c811302f5414623f9050a32313741d7403f807e464295fc473024e126a941c53b1a8949ce09c9220a46b0df41de8818a4430d7418b51b787a616ea8c9c095008620140b187e0a2f719243258043075d451e1f085bca1db048468e8fe11c3940c620c8438a02b0fa42074fb7812a091c0b380869de311cc2388bfc9d9f0fa41f38e8e9d830fa41f28c4e9d6713cc2858c68970709dc5c181ce9d5b0d741b4838e86c70d8c10b82768c1f03d4805425587ca0f9c62640dd812a092c0468255080617942ee80dd04e6183c1b486be979f1a742db4a1b982e142c60747f589e6142c6d4405d80ba024c5158247048a20141fe837d006e0084055900b1f0203e470c830f055319241d7405d812628ac123880507fa4dcc01b8219042a1fd402e83ab07520aa406f8eac8feb085410c80931456091c122880507fa0df49b980371f021fd418783af0c920dd450d4bc9877201aa5e1c1291d652ee61f085b497670f3c2dd4bad87de48625d4c5f10802092c7df4ba396a24dea5c6c4770e792e0e072928296cf126c5adc47308e2350a59fc401006e024c8c94b3b88ee051c0844b37848208b2594c03701260084760494f929e126a591c24125b12c66141828506292c4e144828502392aa628085171d2109e61f3903080ef050c35084c8806b00d403b827915512c3629b8dfa95fb04c40ae90151e092be62a8930295cf11fc98e427995ce00d413c8b3695e712248914abd806e024465b427995e609e429b8035157a0f8434e813d1eae49cc59f4abd806a2af4579cae715e609e401a8b370d3a0f8429b803515f22bf45d98ad695fb2be409b8e23084a0e147f08791167e1ebc9bd4af384f214dc01a8b3b05da2be219bc22f066e08aa575c1711d952b9e01a8b2895bb0f9c90b4279806a09e45944ad187d246da13ccaad04f12b167a9841084f309e401a8abd95722b5c8bd8b3a957304e40ae881284f309e4556c3e1170509e613c8ba3161a45ec8e7812915ce1cac0998ed91fc22ea427b8471093619e498e8a9f87a616f213cc27922f62a7c5688aeb0fe71fcc8e74aa3a39e04a43f9d01d0f5a1fcc8db4a9f806a2be409991cf1fc2407459f87ad249509e659d803580ee00d413c8aac94ef0fa490b4a658c9e11b213cc03500ee299456282790bca184c5aa8ab894cb17bc13cc03500ee299413c8a71157a45ec54f8a6b8266486c7db408d880205a40464a678802023a4efc3cf0b7924962fd860b0a9923be7b290ec81bb092c20190811f2617741388273011a03741a082d71d590c3e32580df05710b76187810f062d0a5e34991f4820b15748404035806a0e0c120822b002a299c16e85e5020a418c043808b077a0f8c1e783d708022a8c116822b03a6075401a838325b20a5c13d89df06ba09b411082d112490a5e19c827b030605ec151822104da0bfc17e82fb0b7a153431a84b715d623ba082c2dd0bca299c120822b003a005404a89df020a0a5c9108a6b00e61ca480e87910f5a29dc561d1ef018d29de86d8bd494d7048456e8bb893bf2c3458d8b5516450416140827d024601cc392901d1d621eb408290b30286023c2008bcf23de2ea216eca67048208ac0e9803505ba267e138827305ae088216eca6b012a2bf45358a67048208ac0ea8015045a) (q (ReplayFast.packedGroup 6 0x50ec4098a91028625e25dfcbf9177e351aa08cc53177e39f2303c6070871501ea0890fc96db41fc04c83890f221ebc47e940b280e084412d82030bde026409c835d286641fc1c487910f5e1e543af8b6d1b7e08ac2c3801903a2003c0f3828b244202f460b943f1fcd502e55d8cd32876049c63b54078bde02641ae826f11fa04e4a19944b047a08fc5b6853f0a8a305c5d985bb24e60c4c8db921b051e0bcc9a49407024e492c5508c7b0c2e0ae428e8165088a1392a03cac119c2502c7f383e9081213bc0e4870502ca1b0a9a4d34917072e0c6704c178d26305ca1d8acd1582439c5674c178d26305c9a4c1271902511463f4c178d2650dc5c1d01519c52db62f780990b6e52643499349292523f62f78a708e5f14dc5b68b830e5e17bc2db8bcf0d26078480f8073203a1eb447e8c17181e501c606472f96da2e0c29b8bcf0bde4b742db8121263a07740f0872f24d20684792cf25181d49a61f883eb07ee519c6c3472f8bde04841ae9433285a09dc1398211046608fc397926918c2049c600526987ee49a4a4d8bf8a4d3048482b8a9728f51cbe0149269009a0fdc397547b9fce51ec0e24b838a6e2e0c2f785b725ba2f3c33c869303c252545f18bed17ca2f64285931d06ba2f5ca1692bf17d63b643d890e6a92b14dc2f785b70d2619e45e792dd263a52546368c8b191a3254039850b0e563b6495f549582724c7497dc37700e63b9c39484250e3e4beca4848fd827223f25c1c5370bde4b745e781e1284e2e0c5378be52876049c5eb5427991a049c98e8c6c970704841ae94330bde16dc34986990d1219e45e792dd263a524ca1383870f261e5c3c88ed90e461ebc5c1944509de338c95f8c80a86b078480f50a982720d74a19826323de08b411587ad05d6074c0ea878f2151470e2f790f296db2db48e154078a164a1a8e1d49500e61ca438f83771dce109404c81390a6e5264a0394350bde16dca4880e51f9a10a48e154358a6e0264a4c83771dce17bc2db8429286d501e29b8073203a1eb4394871f06ee3b9ca4b81e1203e17bc2db8693280e4054a1a54978a6e0264a4c8425027207842f785b70d2652440728051280e40545f14979805225e402694118466080c1374b6d96da525404c81390a6e5264a4985ef0b6e07740f092692386049c82b8bf8a38704e41ae943318c22a5c8e152698052013438e878f070e109493483f107d652349ca9410a92704e41ae94330bde16dca1b812718fe2a848e1543782720d74a198ce11582470e121902f045a36fc00c800f03a6289c8e150a99fce0e1c212949296db026409c8537292a525c1fb94990bde16dc34990a903ba07845b68c03034300a4934804d084a06825b6c377024e2db463150a98a6e16dc1fb81e503ba0784a1b8425070e1e5c3c887230f5e4054a4d90a917f1526e1bb812716da314aa1bc3f7292206940df949b24d22fe482b8bfaa4d35244072837700523f34934871d04660024116822b0142289ca1b549b87ee0ddc0938b6d18a614444e38a030206289c5035499a8764b64324864504b6098c2d25497813204e41ae94330a6e17bc2db92dd0d121a64349931d03c2509c1c387910f5e4d269a49445a88a40546695445824e439c63b54278cf25114a1354918182289c117801929215116214842517ca334c56092f5202a144466487b30f5e51143d2871f0c2e0144054846508461b6c22186a519b9525629b8bcea33b050c8ce523187ee11dc0a8923096db00a48e4804d02022db2a49c0c1052250cca4a831305e6185ca49822aa92b0304148868b0602185c11494938152524600780be979f17bc5e754819d6a520288cc02100d64464037548f88aa4a32a46c4291cb54fc619a85dc9ddf0fc41ff8eee86cb0d941374e19827e4fc259fcb3f08020a8c14f8e18a91704cc77954898c9219142d4548784664b62a42c35f04ed520e2008171011152067658143213951fe9bc947d9e9e473aa3dc143286151e63d5897ca41b04dc9065477825230c2a3acc5f02462b9c5ff4e9d86ea3a727cdc2831f3551ce6598c7d15ce337a9fbc12302524fda2f5c5eb28e31ac4a37c2430bb9432e86587aca8db40bc00a8ea8a8d70bf405e54698f321c922f9c5f328bd4a76091929d032d519e9ca8d98a8cb09047bd546382461cb2a30c5370ec1517e1af826ea8bb0fac3d687ab0f5e407475a871f00e6404c0c28fcca8b70d7c13954598a2630529f2d3e50f55515e1428287046125fe87d91ff12fe17ec3615455848209caa29c20325e94f2e9e5908ca8a34194734544f812a5136120808ca897090c1375449807a0eb2a23c301045d51162ad84a4a88741c422483aea88325f4063540f80523f3402680e504060714a07826c9ebb00a47ae543f8c8e1762a1ec471092d50ee98e83d924bd50e60078015003203d4033821520f150de00780c4a86b10a4629543385060a14186543187d625f48dd807e8e5f1cbc7e5542f827640da038c0f500e150b62f491dca8570f9420354299dea32c2a13c42919c550963d79014a84719143238706a843147c7cb813d159602e4910541f807a0ee27e0c161025e0bc47e04b8382422e0aa0ed1ef19d54c5604b83b52629506e1f29216823f2bcc08f5419884a485690a840aa82f1ccc3b98f62a82b049c80f5413885232baa08c4291cf940860ea9020a81f) (ReplayFast.packedGroup 6 0x8640108a830bde3f1c5878b1114e2364c55f89d322122e0c13b4abf96222c3c0908127177e33e2541c2190bde2a0c83f85370b6e2afc18489d304ed2afe83f82190bde274c0f088ec955f3d4c9434a83824208642f78fc707d629c482b8aaf157e0d341af91091b4608cc541840e957f17bc538812104323f1c0108aaf06be097c6d1822b045a006417d916502152abe2f78a7104323f1c58a8b1707d60084a25826f1b4208cc11f8a83250e40542778da30d2616dc18b83130e0a16ec29f8545051e089c1e88f09207e02a400f4a83962a2c5c3d687ab0f1e3ad41c483871d7201f429b84251b12009c8e193710fcd244e0a18233286106860c681a11226335c5418cb29227244c8ca80c693a70ddc83f8ee70a6e07940f0842525ba16dc98e89d2922708641bb85ef155e41fc7738537084a4b742db931d03ca07844e98277060e244a4e9cabf06160c0c4e9822f00c24aca55fd49100c22642557c1210bde29c455f41a1831a06846488cd71966025c09c80f506ba073c27781c502862b245638021287631f45578ac50f5a2f3c66f8473182e3f1c139823f1d364dc42129224982f179420383e919d52f3e538851f0bca33b480a8cea958b1d0c3c78389070e14dc2128aad017e337c0509240955f049c66f8aad0a6e253e56283888343008410c81a1190a2ac4557809701ea17bc033904504ed06865e78097191606844a74bcf843200842f78fc704ee09c45538aa517070d341ac909b01e241a24a7c21920fe01cc29b872b203a3b643d685ef179e3f1c2db8c8d0cf21a4c4a7850b1929068610c85ef1f8e305a0c6c1a1031a497c0638c3519662e0c854525f831a068492f926918ae4fdc8545269a51604a45c19474a4bf06340d08cd715072a0c83f80730a6e407455687ad09d6337a785d25d129d2a0e091812928e506360d0818d018e060c04c919507d617bc541907f00e614dc3928729203a16dc75a871f0f5a3c2c9bc92871862145c542c691071d2a0e2f7812117062a0c54290cb28ed2e0e1f5945d170610228cac5ef24be41fc03985370e5640742db85b91db21eb433c83e1232a32ba92fc5ef155e2ac40908129195e432e1f08b6d96da25e686585b8831b060c04c818d12f217bc92f8a7118a604a48e7907f0e5614dc76c92dd0b6e4c7433c869317f2316c28792bea4bf17bc1bb925f20fe01cc773901f0a6e1ca421282030b6e1c7c13b8fcd06120c1c9e2525f8bde0484091812911fa460e6a08ba7174a2efa54ac7231ff525e62f78979152a41fc0398537203a2f3c2db87ad0d264de4943851718c52a562f78121024604a447e8bfb152a2a5c5df49798bde0faca2e8979250e0e24a1a8b83831206460c88f5c831b2e0c5f191830bde0484099813f20fe01cc63b8cd30a6e0784394872b08e616dc38f8ed90e8219e4028818d09352e0e5c191830bde29c455f8be520fe01cc28685370e5640742db8ed90f5a19e44a74b8383060264090813f20fe01cc29b872b203a3b643d685ef0b6e19e43498309285a2e0c8cac50d129d460e2f78a71157e41fc29b85b90b6e486c0f092fa957f048c0948c7915822afc5dfd31d014e41cc96e84871e41166683f807303c24c620d0c599018e068461a8bbf196542a6a1a907e977f25f497c87ad03c2460a397c6830c2d06862cc80c70e5e321404c8c0707d617bc4bc838903c20684090901e92f31e343cb8eb50e463c2a0d0c53703ba078496e81a10b6d1cbe2cc80c70e5e25e45418a85177e0e2483f879102421ebc5b68c31024e492c5f98ef518652db62f783e10b7214fc2a28b6c977f17bc29b85b907c2415c61849798bde0fac4bc83890f1a1e5c3c88eb50e461ebc7e590fd0466080c137840f1d5925e64bc8121286925e62f785370b6e4b741f581dd03c206868e481431de60682397c3770e5e048409d94131dcd1cbe2f78aaf156225e429b853f0a8a0e2483f87910f5e2db465781270e5d2db61f090250b761a1c30b8fbb085a3d9c25883e3266d25e62f785b907c232bca098377070e3b9c3c881270f5e1cbe638924b285116662cc89790e5e2db41c4907f0f221ebc5df897d1b2d2efe3cb87230f1a3ad4090835d021a503c62b4b6d96da365c60981e125f11cbe1c18be919ae2b246488139246a497c63e872f071241fc3c881270f5e337c34e94211f4633b24bcc59906ee026409c897916da0e2483f878d0f2e3ad4391810d1762315ca1d802921fa35140eb81270e1639ec080869d07c201ec7ab83f51d012db629b8b6d1762315ca1d81e12506407c55681271cf52db69458537155a078497c8a9b18be50ec0938bfe92f3026409c8be919ae2b24a1d8c7d0e5e41fc0938cdf14e217948548cea8e5f31f429b81e1155a337c093921325f640742db87ad0bca50722ccc72f16da2efc4bc85ef07121e443d787970e461e3475a8599181a49a478545998bde0fac94384ef14e23c2c50d835f0d261c2413b85990b6d3c2e87e91951f952efe1c487910f5e17bc83f8bbf182f2a9c5528a71284e323496e91b7024e14fc2a28689224631b25dfc8fd281617bc1ae8277024250b460b85b70626166417893490e121c0c28e90f696db02645b6897991fa0e2483f85ef06ba1e5c391878d1d6a2cc44bc8bbf040643f47854bbf84de512c1199411024e2efa4bcc35d02721e5c391878d1d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x131c3e69244848f017425d8037012609040439185128e4dcc010934106ea00648b8877b0aa227dc291824693ef38649e980c68ef712ec908852326260fbc1bc8d4509fa10fc123877b0b8627da908ce191c2a0484063903926f5463601b8093086604fc70c93710fc138662198e18a31702ac01b837b0042029c8c4c01f216300dc049824103a64632123c4fd048d03c60498037014e0084078808b010e0f548589188815700dc0498241010e00849a081d3231202ac19c822ca313024c8c54a43a7fe4dea055c093006e03c40458401010e008402e921102f60ee410c80aa848f10fc52140f18042017401b8093048a091c8c482191d360ee4078494d8aa210fc4a6540b8f62492aa02c5f10b7148a63529228a7a74df48a953c5879e42aa9bec77327a54d262938a54807f100401f53378a26386a97dc53b0ff14ae62009170a51318142a64b4587020f442dd8b450b7148a63a187c90991258e29d89629ed713f4914469b9ed6024c307805d07064a2434d426d848209b2944c21907714a0e1b4851f039d46260559188a4e71e3c8545269824604a46a0525f81be0eba8f8d47d23e143b609490eca4b317c4a2d4f6b8d360e0c01b809322e209041e78401010e24b41168019001e075419c8f6b042a0864032900324b208b408792d920f1496659485bc9ed708b419c827104da019c06a817b25b217c47b54b298cde2ca2801c54d0c6e18d49594b29944e400c18180bc925b0904115469b957a090434d48f38be25212078c0f100d11a6e5948383012600dc0458401010e2cdca2b869b04560ce415b85f90c0a003c0bd854d00d62c8c08790f3160217c41338527125a23cc0c98938a4871a74a02523789aa113234dc0370126021c59b822b0672003c908468b8d161a6a554c50d15513c362878e788c07180c7864bcf979e32ba8dfc42d015202fa792cf250252048c5fd4a29945a28a42bb89e0a34f17c426c8526a3432d5461b51958c6a10e4308854ca307466c08e4a658a2229928b2c2030b0145360198efa9e8705147a19242a25f04040044aaf955e436a893c10d21b5432e9238adf0b7142a61c48537228d428e53880c6a13748140fd82b895c30f842db91b715c212d27e3c23304063f1a834c2f125f941160938f36a087410c19b50379dea14827ead2b901853f1e13781c304e13d4e7598c5d09fe318a0d8c019001e4acc0d880c49dff0f848b784b70d0e449a773c2190bde3f1a60bc47902763f525e7c12919092f1609c835d039d2ebe1f291be97370fa46734b6d84ce073a598c021012e50ba58ac3f51eb92b86090925895bf0bc42dd869917352a060948fdc8d8707847f645a5814e068609680bc831b075406a91a6831306340d086c303121694063947f1c3e2a04090813500e634843928eb71e6e38349d18e24950351fc70f83e107d62a04690812320fe01cc29b901d246e43743d686911c5640541c74a81a8fe387c1f58021014e144c7aa842522b64b9c06280f926b916962d28377150239ec094914c95034fdc2f9d07f0b5714dc55645a58b4a51fc1bb85ab178a2f1c2f98a811a9a048c58a4a81a63a4b6490d848504ba16e47468537174517ce94585ab28fe048c6a68ae1014e060c0108389070e17cc21285f1017e3a5428b81e10a52246c03089da8b572ab429b8b308313062406385a50bde16ac54081831a3a2b7c570c7910f5e4ce256fc0a700420e241c38537084a16dc542c0c5214602fa2d5c5ef06ee0f8454285ab02463b9c83f8073084a14dc80e92dd0f5a4a242584a8587c217bc23f85b90a6e0e243c887af250e13bc28b8a85096916ae1f085ef15c22b7c5b645a582422a020c4c21900420ddc2f78189024204cc09f8ee720fe01cc21285370e4a40742db8eb50f321eb43498309061609bc1198eb90b561694061801300da0ed4a4645ab87d64de4943807f0a2e05146a84189843217bc0108377031223f45d78ee720fe01cc21285370e4a1ca42db87990f221a4c2f994910b4b3c8c2d585a5076a153c5e5948c975f048c094918283132a040918129031117ce0538389070e14dc21292dd0b6e0474180c3010189062647e83eb043217bc5d7878d0f223ad43d792870a2e062403f82330be64b646a84baf83060e241c38537084a4b742db931d0d2652446a881e10a2e3c8c29485ab00c2246a5c1c3b507512da60398a83a03a1eb494849d3a03a4df2361c1a1031a0e0c1bb89d30d8635cc541812102763b9c2148e1e950703d404b8b6916d600845418215287241e40528e9b162f08fc1154a83812e01ba361c38315062ebc5d88d970272025c07a835d038a073c0378b17170609cc11f82431d364dc40b28eff130e148436186930e052e0e04b813901ea0d740e781c50be209746df8e9b02ca148258bc69d14e22ab4939825d05222afe897822a80df03d4010806f283e019a541ca83157d2c56773842526e23a6c587c23f1b7d2afe0868abe958f121498e4abf87120e1c29b8aad23412a0e1f580210272025c07a835d038a073c0a184ef250e1eb43d5878f1d6a0e1c03f84250466457405f49d38432274c06383eb0bde2a0c55f907f0a6e485c7ba8d6e957f08641f585ef1506048455f8ac5a42e35ba55fcaff160217bc8654a838042025c07a827100ce08cc013807d0e6240743c78073070e0484212903693a7) (ReplayFast.packedGroup 6 0x1eb480e807328ee2c8c79247479c5a15f40038efb1a461d1a77dd0bf1c5b3bec716857d000e17cc7968c3f1ed751f48f74f2da3e22d5462f4efb9c5a15f41f780070be63bec8e98c3e9df715f471685f3000e47c42f78c3104824b6459b892d1e4a006400780731d373cb44a64e2d8afa001c2f98e2d1d361fa461587ad15ce40749558bf49d3716fc3b08537155a468461a4e518a761d82716c0070afa17cc2f788fd18560f84a3085b89c33151492b4b67a17e3da22becb670af92e160918d2a96cf47348f7457d96ce15f485f8b85033a3b7473d4b85970a2c640634d55872e3da2691c39717a3001c7b44b3b885e2cea58cc13f0d3a2c645bf4b85833a2ec25bfc3df06f604fc34e84331fb244ac5b8c3d7096d2d9e9d583830be52cfe32092cc96770f041c84af782e2023a541c3e124852806a308aac93fb077438549f988f638b24fbd37d268d259616f822092c310048bf47f994e235a23bdc3ef087e4d1c352879f0f9a13122f9c57d0be61fe43bd494d8712253429b83030b6d25361c483870a6e10942db8a2701891fe60178efb018e1fe46c98d9704822cdc4968b2305ca005467c8127128f484c39287291d621e448458389028614dc8e1808e8ff32a043fc47bb89ee1eea3fcc02f1df639ec2f78b37125a2c8c00c800f24d241fc03985370e5216dc38f879106063ec23ddc14709911dee0038c0d0e8f314c09480c704822cdc4968b2305ca00545fc877b0e8e1cac8e7477b9676422c62a814314cd17ce2be877b018e23f407885f31b2d03c629d8551041603c22f9c5f3033a4fda211c5ef07c224b42dc801903aa16ec29b85450d0e0e2492a86170f1a10b4211879908762eb23bdc57d018e0e5c2df8007125a074c0ea8aad14e215bc29b85ef077a315c2a685510c6e1fe40ef8a008d37080c1a182768afb001c61e8d7b033a39042f78007187a40b438e901d239e428c71e44cd814e4da20cec20b218503c62be9302815700bc10590c120e9024e23f813720d1001e01b809326e6001c8bd80ab173a2edc1f280f1164a45145e8843f09f20904043814302ba133457b40f1800e02ac9b98bb722f62e741f28a8300e6048c5b88b2315ed02ae049800722f600dc055894701e245140ce93730f161a6c5cb84f9249a1eac3b88241010e050c0ae8ae508ee13245a986a524b22e8234dc093000e45ec01b80ab128e03c48a2819d0d362f342a8824116ca0d7492c826d17a6080c80a864f0f661c442bf469b8126001c8bd80370156251c0789145033a4f4c049800722f600dc055894701e245140ce93730f1610fc27c8241010e050c0ae8af1099b11dc3bd419d8c92192c5c88bb1129a2eaa078c0f1000e45ec0ce8b0b099a4ae45cb44cda2f6290c5728b2316a506760ce800705620adc01b809322e20904200808702f64b645b2419d897603c40498037000e0ac415b8241010e05ec9e98037012602ac4a38007166e0bc45b540f1800e03c495c8baa81e3001c25d8093006e0ac415b8241010e05ec59b82f1018d02ae003869b01564ae45bf40ab800e1a6c8bd8b790c8e19240499181170215444b289610d4a17c45c540078d3600dc9b98007015601745c240ab833a03c4055800701264dcc266922d0f762cfc73747bba6e6024c9168d8f006e008c92687ad203a01cc0918d3d048242c49a044cd8d36024c9b984cc81e302ac003869b01264dcc07884cda0c638e2078d22d1cc102ae0ce8b3f000e4dcc26680ab1b4e4a4c3d6901d00e6048c0788d54815703c4266937301560e5c59f878b033a001c21f87bb1a02090423b84f9006e024c04381430ef525563e687b18f6249323ddc43f09f24dcc3e584090f5a407403981291a46353c70c9170899b067459f800726e6366474180f11ed6351a123d01d0f5a4a4a055c007033a4dcc34d8d83167e3944721869b26e64dec3d6901d00e6048c7018b231a61001e003803700423e041ea917080bb0dec0118f80800f06740558b3f00ba001c6c58e5d0a264b6c3d6901d1c1601cc59181231a71001e0ce80ab167e008402e803701264dcc0788247128e13343dd8cf709f249343d5917104824d040438375028635ac70c85231b12049c00347bb80ba290c92687ad203a01cc68c812922e2386469b44cd833a02ac1238093006e251c0788b3f004201749b98d871a6a048c0a384fd22e209049a083d7010e00641ba918513f2148c72d80070f762d9c5e180c70cf2109411689df08460bcc617400788ee0fcc3b88007099217042e289fc848f03c40ce805d0d3635e46938a431c6103c60108037014e03c41bd9188833b2cfc010805d006e024c7db860f20963a6c10a819d27f502ae59f83ef2316024c01b80ab128e091c4fb8551099a33f46ca89551efe367496d8473024e1eb43d987ab0f7a1c443cc8499219a115c84a4955967e02ac12384cd22e238646b844cd967e462c055824712aa47bc3d6901d00e6048c0948d4b099a347a4aacb3f07de462c04980370156251c12389f70aa200849b9824126820dd44fc85231cf214244aa49f9a2e2386406349f79b4a3a04a318d52899b10cc940918c848f462c0558093006e251c010805d26e612ec1209341010e0dd40a19185048e27dc9e9855107de0de467c9153087e11dc3cd879f13f21f3426685c50edd27de1f78d9719fe11dc27c843f0ef7)) (q (ReplayFast.packedGroup 6 0x36e25b0cb6319624a7c063469b83362d7c6ff83dd0d36389c5b28b61007a0fec1d983ab2706158c218902520b930ce01b914301223df25b1cb6303352d7e0cd8b5f19622d8e0038db896bf031c8938b5e8ccb199468f4b5f8336495c6dc469b833636e45af80c7000e32c41f4840b0f561e645b18dff0d36389498b90ff1c152d8e063819b1b72001c57f4b5f818e066c6dc800707d235c420587ad203a01cc8e781231c3a347c1f08e151bfe2bfe5aa818895872c24205475b8a76253a163c53f15fd066e1638cb103361d6c5618e1d239e35c404a8db895872d8c56187af0e3e1eb43c783e118660b1c6588b6516c22d7c6dc8ec7125a382c2de801d03aa0ff434b90ee96c72b0c3d7871f0f5a1e3c61982c719622d945b08537071237fc1bd854b0a8640945af8ec722c6382a561c0c71586389c8c58fa3071d1d6e39487910e3e0b1c658819b1b7202546b8875b16bf36e4619820b03c238941c492988eb73fb461942c780ea066c04c8183018e30cc01483eb16be2d8ca2087ad0f561ebc80e8eb50e3e01cc7e5807b009a012c19481eb01960b1c39d874f02ae04049098e1d28420ddc1bc8dff1c1640d41d8875aa843075c004541f8be21e0e34891b7227519ee090872c84a71d3c0ab419b833619ec65880c707d6094a33dc67b1c4e0f8470e8db9018e3e4c0218e0b01ba47c46b8467b818e0fa4129c3e107be19ec70e419b9866031c6dc819b1c4a507c65882531c4e47a43c1541f9866031c0cd875ba7023892129cf930086094a0cdcc331b7215c434d8dff0336389c3a481890bde4204125858704e11a6e85f8db88337031c1f485ef283a507c6b883ef0a2603a47058409100a1ebc3da81430e3e1d6c0cd869b00a1507e06385ef16ca2d841b190b51c161f5c12090151d5a09caa0ec5710311435638f879121aa43f294cd0bf1bfd1e0e8318e0a80171e0c0059068a1d70f9494c4fd79dc24e5c7eb4753a7923d72332d3d907d63bd4332867ba42e37fa332c7ab0f323ad43d687bd1e36109401080a701ea452c05e83eb1dea2d7c5b18505226e43ac1bc8eb9213a2f2c946823302860ca42a780d3087a424c0ab83d708de1d4c24b876f0cca170c29685f71c4e19ec2ed85e3071d44de01e83b3226e3e1a9ecc5051dea4f649438cb0a7b33bd40ae923307ca0fa470593d91c4d43ae7058ef51ad542b626a90ea801b0034856541385060b447b2541181ea04e40e2540f9fe602f2a04c47309e2054486953ff8286424a9fdc2fd045d4fe66838dc702a232629fbc5d3067e1af2509cef9279e284a9f4c33d04ad4f3e36793ce94271b1c50953cf8daa29829d0c25905ae4f3a872d0e507094e3e010921ca4fb140c352890b24fa2572258c47f026a12c23e2c7c517850bd624482f4a1a3409477f4d779ebe43446bb537d814e455a70ac023014e04d42198e1506030c04711537989f210248068f62a2771a4489d4fe389e611c47f15085812a092c84251cb8a26472c7fd5377a03a1eb491953738a6e16da9b4c09507dd4d062a784a4a22312141be91109f7b11e47de531b87f200f41d58a6d00d54c4e1ff9470a0fb147483e530b86fa0dec981c3b910312a568468029152a1e5a92dc69324b54b362868f9d239d4ae61f49232a35b0f848d64a67806e299a299c1f90a6615aa934c14521390c0609f80a706024142598c4331661495e0038188a1a70fd421f90d3251949269fc8450a48b07e400f524385b618a437e865a8f531644770452b8c8214ac3d4461597661772303c5f90c0d180630a8601087148467b6894b12b2115c4a149338d8e24ca8f1c25120d5474601783e5235346a420551cd985e38ba8cdc37b07ba47ca8c9c08b067a02228c6c66905cd462e1f0869124b542d61fe919283230fac85a945d03224a1a8c4c02926ed4606315865aa2e3478c714513180860ff41d541a180420a0c14480f5034144a61f58fca9da3008476850d98d3a4fa2143c28705120df498d50c387c247ca860c12720fd42c621290a5a3a201ca834c3df0a8e0ec41c9504b87be151c2da43c7878e48927d8cfb10f564de27dbc02508664e3a7d8ceb51d623d0a589c2a705560a14144811723362c4a796d2cf03113bee3c7872321b138b6012801e9aab0f8482e45ad8b5a048c00091309a6f0f9c8e94d23850e0a241be90a496770df401e8b3a9a3700dc02e47c58f8a3ed48e74b3b80423e0258ec0bf05a6031257fc54522512b160918d3694f3010c1fe837d28124c14985494d8246345a4a3cd1b00a10bd605382f526d123f60b894648d6b1c2438286550d6a0ae23a3d01d0f5a4e822f9ce7f09ee3a12211c24101250fbe2be8397000e0fbc53d8a790be61d1c012842307be413459b82f3167630ba3a3c57d000e0fbc60685f318262d5460445f3800e15f41f784230be642fc60445f3800e23f46078241166e24b459182e5002a2fbc7928946884715f40038c0707df15f41f784230be647a45908b1d1ae62dfc6cf8b23158a33fa2f9c57d033a365a211d0bf07df15f41f785f3084647a46c08747242e367a3a3d1e91b0228046b944238be615f4211874704824b644a68d7d19ea2b1609387ee929b090496c83ef0bde2cdc4968019001e49244a64747884617cc2be8d6907de2b12211c8fd0afa35a45808aff084515f6716857d000e1d1c85f8d5523de) (q (ReplayFast.packedGroup 6 0x425e02183fd09fe1a9480a91f9212e17227b8c3e107fa0df423c83da8ff70fa41f283e71b7a36cc0cd837d218512c62588db30ff6355c7b8809c8ff7455c6d8813b0122325c1f087fb033611e460b9125084a042c1c747fb81ea04ec27c84091eaa1eb421292731e365242258d1570ff6024464b84b116c6066a258cdb11dea146c2585157a06a10cc0129185076601846d9915b07ca34148ab94631aad46167ec8b2d1656026c8c28db31def0ff477b5185813e455e7de819b13ee2d8c60c8091192d1fee6ab83e50ff6518c68247fb813a2bac23f809d1b620f846ab8b2d03364dec3d6813520a236d404293250ff52bf60cd84f907ce46149d88c1913ee10246d987ad07fa010c402901d15fa464c0398d57024206446d893b322ad46169e38db3033610fc49b91851d954ec601b93c727624f367bb8dbca78f0ff457e8f711aad4ec60cd8db327a636ec1db8db1033636cc21f84f907ce11fc765911d230a10244a587ad264b149c3489272a1634074a0692ab08fe3412258c3970306031c8d5941901ea34149928db72426049c80e84b10f5a42c464b5325827652449304b15829e2c5294cc033253241d20c8d3b11b66031c5408db71ee2325c0c88143028a4c927b8c0c706fa0ff49e381231ee14f1e039901d0f5a47bc9bd819b218636f29d8c04925c94de60a193259d963412972c0c70fd230643eb80c6a4db13fc1c751e1a42e36da8ddc617090e0f6a7b8cf711a092d9601983f116c9432632b8ee10c4e16d2858d1452496066a7fdc3eb0f1a1e4475a87990f5e427494684bf08113ec63b685d89beb0ffc99e93249be3090c11643c788520f1c90b4deb87c211e434891ad096a10946fa4de3887e13ec234472f8bda1cba6ecc40307b5373628f869109651cbe2dc85bb0a8a14fc3974d779bce082c61047c989fa11dc0a383ed26be35dc3e48001278d0efe1bd83be89ab13548c24d718c22182c2454d678c2217f421c4d1581aa136c0bd43a5a3fe09d2070c421003e0e940708450994f0dec8c383da8eb304940a281970eb244d25a6d18725b92d2e1f58fb08963484c123cf2f203a35c47fd41f783ee2d346f541f787c207dc6e68dd883ef378c0fb8df11696305c6b38247194e3adc68a8ecb0962050c277909d237650aa123cde303ee37c45758d15048e4aaa7fdc7ad285537361be81f71be20fe48bf4b4b83ee37c423c8b4b1b9a10941c387910f5e378c0fb8df112fa329c20083db06fa1fa46ec4df582423cba5a6cb4b1b9a42f403981f71be204a46b381271dea34525a5cb4b1bd62d346fa8d669e9343245e54df59bc607dc6f88ef51a2a299e533921298530ffc89c4b4d969637ac0948b4d0a12378c61483b31bb20f948f04c2987be00948588390969b2d2c6f58129030607dc6f88c29239e1ca4395871f1f5a142407491351ff6065c65380270286027c9724b4b96962d345bf838e83ef3d246f58df5024e34541c7812103ee329c6f184f307ce204c96c8143046649b26fad0391be94b6e0928fea9f4b0f7c9c14df782ba3e926facf491bd6492c6f141f7a5b637340128de31bea37641fe804307ce3d246f5837d09762d2c5a685212466474c3d68d67203a484c0398d150242029c896815d071e007c7088df703ee3f9a96dcde31e922b746f552bb804a30bc1c952b7804a41a27a4cf491bc549de939869d071d3d265a58b4d249a1eb43c7838f16fe1a748548dcc9e6f048c79b8725255537d66fa8de29bef029c0e48f4926dd0c9e3bc83269beb37d45b18ca69beb0e5c25d8b4b169a49dc4fb8c29006e450430780911bee4f4c9fe8df4a53f00e49e8527789f210fc1f68d670f96102468a87ad203a473c6f5927720a14a66806897ca1d700bc875527785e20e3a6b8cd710e4948b69098127256d1fde333867f0fee3cea8e6c2d126b93fbe14182d105713be62c290f482fb187c0be8fee93e31b3c4f84a1394263be49e78a14a31b00f41d98023217601ac7818a6d289145ce96d8dbca2c741bc8dd937a928f03a44a35143884a125a89ec04314564f8404f513b87be4732895c023076600f40364a138d42284a70ac3dd1c2944961f0913a8afb060c2be4b4586f62d1288dc25128d92e361bc8b8c8feb14343fa50b5a2f642d26dac0a71b690c9e193918ca15b12048b94d1b9a3648b251bc5f12575038e1ff8a36807300e4071460f8122183a7fec0df21591fee89287fa9efb0f8489e4ef786f644aa2e4c3f30b91389e7fe91ce9c4b40748e74e1da6ee484a705c15d012a20126ffcfbd033536e623f802508663b2c77b81a92105041e38f93cd020d35c63cc948e9a3f12fc0cd4cb180661ac41ff8b658bba175c119854f22352d8e1f5937896c30fd475a873d000a41ba3f3c03d0fcd2d7e7a78d2494cf40743d693b08fa709440b88a668d373bd468b4665881a10947f2419b96c632c434d8e1d018e141494387ad203a473c0398d710d3638745b18cb10336031c09081270cc91a6e5af8dff03361a6c7fa8e248d37066c5af8dff018e15c434d84ef0a2635c43e98ef7027603d423d937101824cfc93b47d396be10cc6ff469b96be37fc2198b5f1bfe0f740cd928f0a6e2d840908b631962031c34d8e0b250e1eac3cc928d08763ad484e81430f661c442b88ecb1a3e048c6b880f501824cfc3e9851f071e193c2c082031662) (ReplayFast.packedGroup 6 0x1f9416983070b6e0ab42f6837301ea02dc3f280b9072a0b4c15682b505f607fc1be8047015e4814116439587be0e520ffc7e5060e16dc4ef82d3055a17b41b981a703e202dc55685e1132a02bc7f983bb0b4e07e40ff93331eda242435e86710c1a460a484c9090b7907c63f281f303e20bec114499583821bfc1b944c1877624f2174c32505d10cb6260832d269520fe41f801e8aeb26542ba89b8932b26dc4ca8573132d26de2bb8579136d46ae1ea85dea31b00dc043448f891e367c2898e7aa30b017c07e47e58fca06427bfc4f709e635725b8c57124a1252e47c88eb0982240a4a4c3cf16e1250e27c8f7e922304844a1894892130f3c1e984e8897f252c25f8911097a24224a9c38f033613fc06344bf897e13044a94fa7834e0ccc0bd41fb866207ec7cd47e585a60a4c3f285f91f4e45cc7cd5183a546139264bc1a7192d45ce198822c9f4f08f47d3515b808e0fec9dc5157a4ae395a89bc189198944764d68b5ca163001c92b8cc09fa709841164fa783a608a277bc6fb1e2536f61f78c0a9b7706247004db7932207844d2494b92ba252c261890a9b6751241d483fb06e9355e69081231ae5341632286470e01325e1998176983312dc2944b5d8c8e0cd47cd49bd866219240fe8f9a82ef26d40bb499b838203f22bac9bd0aea266a4dad183022d26b60fc89ac8fcb0cbc16982930bf23e6c2fd81d323f602cc4da836b034e3bcc1ec87e503f608aa580c2d305060df483887e4936b0cbc16982930bf23e6c4d7c1d3229d26b60ff87e4931f39ec62f8d9f25aa337a4a1c4950926250a4c6cb5d02522c024c5c98b131a26b426189b4931b130425f89ae931726344c584bd131d09160208245010d2cb633791fa9657115440e4afd929223e424788f4929324044a4849112b51f9605b92a0896307cc04193e88323031c6dd819b0322355c3f28db1096236dc6dc8d051fb22bf460c8b2d16560f9c4fb84f9081236cc3d58eb5250a3bdc64b46f7a40e0eba258cdbb033613c457e8c190322355c25880c707ce27dc2048db30f5a40749098d051b7a2bf460c80c71b76066c1f384f108121eb480e92131a0a01cc09087ab1d6a12340c88d57096200a494d807b01ca050c0e381c52126148437f86f7236d1f966dd819b0fca36dc56e80c69b7b4b2464b47e595fa36ec0cd81911aae031c97283e71b661f946de8c968fcb2bf460c80c71b76066c0c88d570fca341423f8131224a0e3c27f92f903c2253a3f2cafd1832031c6dd819b07ce06446ab815123721f949364dbb818e2bf46dd8db10322355c25892e51b664b0c64b83eb23c212c40c88d5715fa36ec6d892e51b664b0c64b83eb1832146c23c813b1ef20f84a064dbb818e06446ab84b11b760fac8d592c3192d36ee0c88d571dea34147de8e1d1b6d2bf60638afd1fa636dc23c8dbb0322355c8a28c9712fa1eb43c7901d1f7a36c41f08fa69fa706446ab8afd228a325c4be87ad203a456a6ddc1911aae2bf48a28c9712fa1eb480e851b22b636da68dc7e9201a4a3257ecafd0322355c68d8afd033606446ab84b101ea0084033803d2162031a68dc60f192d2bf60cd80c71a363f4c6d88afd192e36ec858cb631b6536ee1da8dbb212f2c249264afd9fa636c468d80c715fa066c25890971b660ed46dd84f921b61e443d78f7722e5425e1cb8fd31a362bf40c88d5709622cb459593fd07713f4e68d80c715fa066c25883b3076e36cc6dd8b6327a64f3464b4d1b95fa06446ab84b1196d2bf601b8c97007a36cc0cd8b63018d2bae07a938e8ff74c6c8c641919fa636dc06385130ff6066c0c88db307ca10243d687ab203a3ad457e8c9715d64aac6824afd9fa636dc93493792139064606381911b623f4c6db8afd192e4ce40b7945d18312bf63fd819b018e144c0c88db10962201468d814302e2306468280e925391fee06381911b623f4c6db84b109764dec3d58eb515fa36cc0b78c190b5a4e6c3fd4afd818e4dec3d5877107ce12ec2898fd31b6e12c48bc935f0ff7325c57e8d048323064464b8fd31b6e060c25880c70ff6144c1f084090f5a49cc80e90b10d224aac25685270f6e34120c8cfd31b6e060c03a80c70ff6144c99c87ad0f56407475a81911eaa4aac0398c19084a3414090847f1d9636d49b8814302fe42749d18db29fa74b3406344eb829e13dc23890d28963031c2758db1096236dc84b84eb1b6212c46db8fd301222a8c6ab44eb896236dc2758c97223a1eb480e80c722ae44dc6d98b630336456e77a92131a0944de88e87ad203a01cc8ab8fd3096236dc07a80230242049c6828f1b014e10dc89b80bca2af13ac04e511d89d6325c06384b11a4a36da275cfd30122355c2588db728fa3f4c04884b11b6e031c2758d569fa7027c06384b11b6e3f4c6d88fdd211a485c093879107ce34143d793d89fa7031c2588db70a0a48e460c80c7096236dc012837b0136027c5968b2b024e455c6828437085e447477a80a70912066c30b89f71b66010c7e950a58a0a42928abc0250242049c682911d014e420c1e980c501ee46641ca5097a0ae325a7b8c7af0e3e4c1a258c4b1018e027c04d8f711b624b943fd8dbd1b6512c606387fb09613dc68ab80c69b7b1f1c1f08d051ee2066c23b87e5071e13fc84b84091b7a1eb43c783890a6e1d2429d8dba8fcb147c34887e524c1)))) (q (q (ReplayFast.packedGroup 6 0x4840938fe119e11816282861d0c0a320a30ec505091a148c024809f24ce2bec0c885e7043e358c105891a8c0b181420487ad203a064490992eb19e11816024809f07d20f946b28fc91ab5179e01290cf07be151c1c983950b7216f421785890d1245822d4c5230a5215d61ff85e31f7d143e028845f0afd12ae255939e89ef1b748fa44e385b61962247c2db0dfa460219ec33d26990f263158c38876f10648cf43038606465a1a8cf170b750d3621f83cb079213e43d887cd098a1704926900d07310b4e27d877a851319e48714229894e10e20fdc47109e6438a0f8c50521c501c61db807082fb010c1fe93b481fb13dc98440b785060a2476840af857e05f2032c4e10682037c35f860d08a5015e19480cb0e31014e285850f1af500ee01d8ea700760b4c02980fc80ab048c6a840538fca0d841a781a700ca0c1417d830726de12fc029403b81ea00ea020cd611efe357a01dc7e500aa0d441af806509c6010431b82fb060e0b4c14180b9016e07c405780150076015c01b903f16ba181438087e30bce095c11441f186f60e042a685ed0cfd02be0fd82d3015e02dc05c80650fca0154931835f060a0bec183848f03e107ee02082d3015e02dc00f85310172015431b857500c21f8c2f6806509c61f941838701223a16a202ac7e505f60b4c02a81f9045903ee33b8fba80ab0b4c05780b700aa138c3f282fb060e0a0c07d834d0c3a07ec2d494891f3619fc81f924483f71f9417d82d3060e0c14271806500aa02e405b80af01f6001c64b806104e208bc259801d03f6192c27392108c3b1f9402083070c6e016c298936b0b75016e17d822e80ab010431b87e505f60c1c169861d015e16ec02a805b07a2007c8b9853106e608649b5420f855a083c1b9461d84ce16541b982ad0439019616981c100ca18740fc87e505f608b230ec7e5038201945388528864f0cc412f837283f30cc4130837280cb0c9c3fb86eb0dfe1b1405c84e30fca0bec18381f900ca1fac3bc87fd0c3a125453088f1141518765208a050cd22a4c5ac82e901fe12ec7d389c483f3297424a8a3c80cb0c9c3fb86ff0fca02e418382d303f2187424a89e500ca286230ec6ff13e6019451741f98fca0c1c0e080b90dfe187419387f70dd60d4436282d301fa4d942bb8781092a28640fc8a3a8f031bac37f87e506a21b140e080b9060e23b451f461d8c3a186451f43278dd61bfc3f283510d8a0c1417d89a11386210c193899d0f02171c4dd8649135a3e6a193c7e5060a1b1437f82d3060e0bec27186eb134226fc4e189c1064e1fac30c89bd11ea266403289a891eb291c9b248f18fca0c1c33482e915262d6407f84bb1f4e273a476c7e5060e0b4c30e93650aee28bc52d80fd03f3015c0fc406580ca266a3fbc7e506a20d7c17d87f7097e2cf47cd47f78fca1bfc53847e38a9a4dac1c844e38fca191417d84e31fe51ab65628d8883f70cc40fd92048cff0f442dd4621866a1b941b945a7a70239222bac1bd2309138e1a884bf1f35014e5ae80531f35133626682f5224512fe0e9822e891f23fc59e41f98fca0a4405780b705f60c1c14186491f3607e40ff86771f7626b20ffc3d9003d07c61168331240903ee8b9837280a7139c0ff40418fca2ab402087e5060e0bec54f84cc808315d414182d30fca0c1c17d830500822d7424780fb153e277c25f81f100a623ac4a5890111e223ec48188f90cce0c9431086c90cfe25dc356405383e21f94183804116ba15d414182d313be2a7c17d8305091e03ec25f89090b6e09ac02f805300c21f8c19889bd1f360dcc1d5864b0c0a19142f6898b16e22f320f8c28305a61f9418389df153e01045ae82fb060a123c07d8575097e16dc2d38ef7023607c4135805f00c227744de87e283e31f94183804116ba15d414182d313be2a7c17d8305091e03ec0f884bf86660c3c271817a83e31f94183804116ba15d448484bf03e23e6a25fc64b097e2f040938aec8b4f277c2db82d30bde17b41b9831906660cc448487e31fe63db42d347e3813a014c04745a79216256c4ac892712ba040c30c86c70fed15d614187e5060e0bec182804116ba123c07d85b70dfe14a208dc7e3023604a467f411b824e1f8a07dca9f038206f40d3834f01f60d8408d890903fd123e0208b5d0fca0c1c54f830505f645540e081bd034e0d3c1b0811b12123e6c0ffc6450c9612fc5768bd311ea15d20f8c3311b7d01063f28307008216dc17d8fd280b32e146be40418172010416987e5037a0c1c2db82ad06e6027c02c8395060a2ab40f88061056a0a0c81f85ed0df62a7c4cb89df05f626b426689dd075636dc3f181271a8a34eca0d8d2e808307c43f28307132e277c2db830505f60b4c0ff8ef7091e02e455680b7015e23b464b80410b4d23b62db82ad132a23fc6bb88ed1242246448f891b122a241430e86d3064a040c3fb48ff92222bf2247c0b90fca0c1c2db82d3055a123c2f180f506e523d647a88ff020623e4369890091ff24ac369892691eb242c369890e8aeb23fc49481031219123e3f283070b6e0b4c156830503e226540ff8ef7136e2ab415a8283207e265c4ef82fb016e02bc2d38c97135a460c2ba88f511f2123c48051839222460a2d3c2ad056a169a8c1d36f1a1a048c7ad4d4b9b3a048c6a549b7a5c216da4cbc3d10b79169e902808a83ff) (q (ReplayFast.packedGroup 6 0x27e62c983b883fb175c0fe85dc93e70f7c95d49e587be0e422b5c5330ad60e0400f49c38bc2175a477c5ed22050e76279847107ce092c20188ef0992050c0478027073a403492548ef8f9a502a3eec2c71bb10bbe1778bf88c2347f44ae44a3a1be3d8a177c2ef1e4a2fcc2518bf517e21a741f08999155a2d2460045ffa4e64e4a251ca7514e62dfa24bc47d096d0bbe24b84a317f62fcc09089e513e60bbc2ff861117e20d7404a87dd28a90bbe09084a317f62fcc24b89c313e6279453a8a7313f214fc2a2861717e20d7404a85ef06260d8c5d9827705de084447749f993f21534148922117e127e6298892d17e127ce4f28a7514e600941ef854713e61a24617842f015228141c849f393ca151c1ef802514e627e41c889f301522816062828f078242d45f849f38a8e0f7c53a8a73185e27cc2dd840325c20bcc18949f993ca151c5ff842f13e6100420183fd17fa30049e98bf693e729d45398c2f227219d4189835d17e127964e189df153e4ebc89c8bf493bb05a40e449c394ea29cc4a58bf1166e270c4e7c2eb1fcd270e4968b370032003c1758b28892f128c5fd8bf302422f5c1f589cf1806142c20687ad0f561ef43cc8bf113860d7453a8a73004a0f7c2f390cf17fe125c2a189dd24420c4c4cc82f305d6300430b9317085e02a45fb80bf1602074c7f349dd804a433c1bd86890c2e10bc0549491018a03bc07b8a27045a08fc84d449787be00941ca85bd209a109433c849708de457c77849cf97e62f5c1f58bf1146e4cec29b83df1bf62fd24e2c537146d270e90b8bf4894704844e18bf107c2128ca0f8c0289472ffc5f886c50c9e128c2128433272e2fd41e18a2d070e17943c894251801128e5ff8bf10a220f8453a8a73182e2ff492687ad0f661e3c3d284a31292271481a90db17e9271688583c289472ffc32786c507c219e434b86db0cae1a9460085e5145a29441e084a320b9270e5f885ef1f5e2fd40908a7314ea26dc60183e10ae2062488f8c0112f240524e0ca5114a61b5450749bf8a3e4d0a4dbd1250bda26da218c64f126a25b4365893088570f749c1842b086238bc01e83b300460f5c23e83a71a46469430b49bd9dc24e5c94b49bb86c241f24dbce19220526b60b18b7693432a7c25a43a78c9619241d3499f93f22a7a4cecf67058e2ab24cdd30f00f526662f285ba932f1a4c2f685b6932b0a8c14f817e860300941ee843306010b1e1eb82c6931b461c614497b92f6322a4c5c95b0b7525ee4bd837b190e0e243c887af06fa1fa4644497b86f6321c29d8c9112f617bc641497b8a6e0f445538aa50b6a256c64249778d061a347dd495b8d121a647dd494b83a6093411544dd89ba4b2a495c1ef0b8e1f3a494c3251e76055c493c7510efd2486199817e923302549ea815d0026021a48ac12f1025244623c9356921f0ffc99e878c9213132411989058d421772481c03d076a01b2480d3c51ecd1fee01187fa91ff094489e48fba08616ea35ec6e50d7923e633382e891eb1e343c8897b0f5e13bca1548f1954e45ec58544cd85e208bc0ea84cc91db49cc3d648438a3237aa3fbc02921aa1ccc9354085810a33c21d5d19302f5011e023856507551b768678ed28bd717b484f40858dba33e42f58bef000e31b41f5808519ea436c3c887af24664934207928719f633f468184ef1bd502162f58bef19f2001c6368ad515a625f43d68cf3203a2dfc04280728bd71b744218cf719f217ac68091ef0f5a40743c78073010a4e0463683fd06fa2b545699465166e3d9c85c90db08fa11ec5568c2f19e917ae4218cf719f20fec3fb8cfb010a01cc80e87ad1f56492c68185eb19f9210e67c91e90fde340404287f799e61f962f28a708dbb33e46798cff217e17bc67a8a710db902162b886dd19ea347467d83df19e2021463683eb27023c94282840d0f561e6499d85291a063f5c3278a51144217941d98d01262e33da042ccfb000e021479246dda75e33ea334c3df227610bc9c14605a36e4c721f1c12708e64892042c08507d60f8c334860487c702141f583e907ce0f8c28292671926369c59286dd078e42946c187b1884a1e061ef80250ef7329c1ca46dd8242049c7f08d008cd302141f583e50cd215c436e8c890312002c64346dd8cd202141f283e7020a362c85f911b1af205c47ee812719ed19a62f2808507ce0f8c0248505091a090ca378edb045608b42d4801503a614cc33494650132267a334c6690eda1b741ef91390b761a4c85c46dd87864eec6bf80df089a10a420c8a168cd3138426f913927750bde1e192a8810b141420487ad203a01cc90987af0e3e485c246808505ee19a2042c50508121eb480e8073242e012424692670ef61b7404280988ef7064428284090f563ad496c90410c091b7620487ad203a01cc09087af0e3e499c36e8121009235a485f8d730dfa2f3c3db90630a460f0449c46fd80523b5236ec0a725b20bc45918813047e08bc4da800f03aa0adc06a914b099919a69338cf515aa347467885e702363b548ac802919ee418c63642f7824201249338099013e2cdc120822b0032003c0ea808519ea2b5468e85e7219e0bcc08d8617041610bc7e18050810b090411581d5003a003c59b812116460bdc6b4898d07be433c04291ba8c3b10bc05f46058c0a18746b08add1ab118766418d591fba) (ReplayFast.packedGroup 6 0x1c6644987190c8204841df8d011b6e3f241a1895b0daa0e041bf848d086a3c24443827d0636345405c88390586063c51e810310a236447fe85d3117a218c06681ef0e761df47834d158242004400d8879017a0aec14687670ef223e44288a25868206a468a47198c820efc6db8d010686256c36a837b06fe10e44c38639144a4fdc43c88bd10c609ec15d828d063a07bc3b3871901a62144820c3412719406e22c889e9f373e6c44a501991ba1b5c4644fa79f4e4062806c67327ee08aa7e9c38106fe3aac1488f089f930f6400d811d1d4e04626dbcdb70daa1b3c4724fc5837e205a7e1c6470cd6499c7dd4fbf8c620dec1bf84389f73232436c88da9f4f3e9c46786cf11953e9e36c86d111c53e6e46f86d1119121ce0f188729eff228c7bec37b06fa16741dc4f3b91a221dc0f1885d0b46229a5cfc37f06fa2e7a795c01d12b63cac6db4f35803a3cae115801d27ee19cc1174ef78c5610e2423c3bf07b20f44008801b108e12dc36a88450792503a778c45911753bb646d88df0d8e2372775c3bf0022006c05e80c503820f2447a433187aa0cc49f84ed1803a40ba753c4db0ed93a8e00e826184c208aa193c3bf003a08ac11783270ba60bfc16d8e629d330bf45ac4e639cc63a6446786c711993a6636686d311c9398e47088e30d92232a502c84d1082220c50288349caf095c1154e5387020df42e88ea29c47388c47286d11199388e36b86cb119d340668088e10db223326f5cef51a0d08a631882289b6f238c36588e09b230efc68086d50d9649fc4714d8b877e226444b86c70da6226c93f888e9aa30db4691c2ff045d340e22b888a9a031b5436b88ca99ff115c4464cfd811606ac0474cf585423bb25ddc8d303c621825cfc4d308952c9e323866b1f752c069d08eeb2355235e46b88a295ab0184061486b915222ac36388ac90c721ac431485590aa218246cc38106f618a42a648d78ae622a2449c89311b1217e0ef887090ab215436a885e9127235c36a88929317222445486d51155258e0f1887680a7014c71e85171af9256e46e88db0daa225247ac8c911ba1b4c46d468b91be1b2c46e4567824e345a1dfc38f06f60efc1be868b15aa39121dfc1f7077e15c400e892d03110efe0fb8567077e229a2b3c3bf12b6258c2b381890bca0fbc74c456786fa23d44ad83810bca159c45285511d16474463543bf86fa23d41df497b829e0e8a4adc1f706fa2e845cf897b12b60e3a47ac8f503ed25ee1be837b1c760f442de89990a6e39dc5448e6291eb0df447a800719a20dec71d89631b222e845cf83d107020f547319057267239ac3d6901b24e523d64b183d906f60df458088f51b362ef45dd81f7000e062466d85711d6e0ee46a48819071e0bd44c5895b29163eec135829105b923d60fb83e51602258c90b926706f60f641ea837d000e06242b883b919ea22a467e8b271b4625ec01988f523ce0e246d785370bca3df267ec3e52526144c3d687ab1eaa1e3c3cc8457071215cc1cc4b0186f6258c1ec83d51b0a39141f2851308121eac75a81f7000e33148bc909d24d2394c0a18d3316023b2c2944cfb915233e622d889e99ef20bc23388a899eb004400b8ee51dd201b2679c37f06fa209c233845b100e4a8c40e4b8b803a004400b801b26652e2679592688d170dec5c589631b0a2e241e88129024633cc7268d331f761a2c21a8e2299e70dec4b18d8507a20f5409081231f8a34ca64bc00719892fb686d81889793078442b48f592c60df46c883d907aa3fec47a8da8968b117c4464963968a258c1be8bc900ea07dc04b818917da4b3c6284bed97da0dec1be896303ee025c5e48075168a06242b883bd0066479c64b8c6b0bca229a64bc03307d646a25f6c96303ee025c5e48075168a06249678c5a848f091c0394bc983ee2d144b1837b06fa025c04a8bed226e33440179132968b07dc1bd8e4512c6025c04a8c47198a4e0472b837b17162e245e4496386f6258c5a292351716499c0fb8bc98bde262c1c74b458022005c0fb896306f62d1467a8e56968b0df41bd89631c7607dc0038cc5006639142b891e7168a39624b1ccf719e607dc1bd8011002e0df467c8c971792001c8ab8203224e33bc4b18cd099f333dc0fb8b458bca2d124c5c3d1131533de0fb8011002e33c467ac21920a533ce1be837b19e615c49814cf386fa398c0fb837b06fe005c92b8189077647049e08e8499e30dec1be83bb1031329e1be837b0771325e1bd923498db227c99a882e8d170e041bd837f17122e2c3454c29916222d4601c37f06fa119c22d8831254622ba5f7c3df194d2f4e1418aa5278646625e0c2a31e692e0e01e8b82970b11fc6aa4b778a36411a5b8c14312292d6600e822e969303049f180bc96034c9c9434afd86d20262576c1fd1e22175a378c6f109c5285e2828a1695ab1fbc71d4ad3994606246604ac5931a0f7c1c94aa58702415248cc24112312a4e16b82671e7d1a0636386630d0121b60de8fb890d721b436a886a94e7161497f44ed883610e206bc0d701aa13b2530c0cb063e1c6252ec13b1bb5296e06f92368607043c19c8302948f1c3c2db4a3f88f212d251ed35102561d2c3bf4a3ba0e20eba494c1031251289e84c808e94430af41464a058206281202bc64100ad286616d918080af07bc02b4a0b837a3af2502c0cb1251))) (q (ReplayFast.packedGroup 6 0x56606680d71fe6225c1df86d3111e04ac1ec83d10c723062095c0cd0076226c05d888b112e2e7c67f40d7819a035c0958159111e22540d482e1111216747a241a9912a20b40d48463111506a60c5888882b304ac06680d7057600ec44d8b9f111a3f144458459105904ae06b812b03760aec00d8011038202fa095c03b07b20dfc1ea837d02560abc19a8333069e233c42984e908a6347c460412b82b2035c09581eb0076007411781b303d221f40f288d482b304ac06b82db06da007411782fd003a016c775412b80763a8c46f835301ae0b6c76892090d79035e1df8159025606a406b86d3007606bc5c541a984d6070c47a412b82b20efc066895b025617946c5412b819a035c1df86d3111e06a4416812b0076033444d876d09a62d120d4c3bf01ae1b4c066888f0076226c0ac8183003a06a40da8103205e381a0acc3bf01ae1b4c01d80cd0636226c44781590eda134c446845f1f8a20b20acc3bf01ae1b4c066831b111e05640d6881682b3033418d83bf01ae1b4c447812b8306040c0dc881682070334424887f0cce20f417481030efa1dfc3b5874b025612544458159105a02e443782bf05190566192827d0076033444d83bf12b6032c0ac927a86370efc06b86d3030600ec00e8011002e006c18d8121035e398c47a9333066a06ac505884d106a07a4441827d0cce0c9447c8a050efa12ec93d93bf13c6174c46281ef10cd06be1df86d30636060c0d781c303822094405882b100e0dbc0f4881486df032c19a882504fa199c19282e912521df425d927b277e278c2e9882303de203a18dc31b0376070c404431b803a004400b801b108206dc99941b3865e0b3c17d836c81af00ec066801d112e238c19a80d7059e06cc02d836c8367033444b83bf06de160c47a40d7819a225c43c858301ae06cc510883883670efc47a88cb019a225c01d88e30306069c0d98851108a124c0f48887064a364206bc3bf019a225c01d88e30b0623d400e87670ef2035c41c81a70366214442288f9201a221a06bc0e5019a225c008801b104e06dc05e403b819a0efc350831b1cc63bb401d86c7112e035c29585838386209a295c3bf0d8e0dbc5ac832f0022006c1b8837305fa40a2209c2e926a61df206bc31b019a0efc01d86c7112e1a847768e63003a0b3c06b81f904c208c21b7c26b104d0986167832f05f60dba06bc2cf077e1b1c00e8183035e07040dd88511072211406580d7110e0cbc17d826106d9035e331837f06fa24a425d84c3089622f201dc3bf06361a8473180cd11322384209852b116e00ec232883a80770f641ea81c10076035c293452b8636033444c83bf0d423bb4295826b105114ae35083bf0636499c0668899082618e407d8e63059e14ac1b940fb87b20ac419780fa8a57070c414441386360efc3508eed082614ac2d0886a8a570efc18d86a10a55104e18d83bf0d42104c295cca710d5104e430887b0826078c469441386360efc3508eed0b2621aa1e4c2ad054209ac1a3c1c306e50c6e7f983bf06360d1c12b92431e750d1e46e86c911910c6e0f58f7f04ae197c18d433f91420aec44e431b84ae3b8c2cf88571fe6078c4384257819a22547be8888819b0efc06686a10d9636dc3458f7d1155033606688e5077e095c680834311c20c6c469898b173e22fc4ad837b06fa117c22b83b9107622dc2d080b910aa0c760f1887a86370efc1a182571316095c1df834312b60dec1be89f884af033412b88ab0b2e329a12bc0cd04ae237215dc01100360f248c0833f1e99095e06682570b3a22aa12bc0cd1e2622ac2d18bbb10f5062e2ce9396819b0efc36b825703160334711901927ee17ec7a08590819b062c15d8257063a14ac1a38f7d1ca622b45cf93f70bf619843398c391e82215c44e88a3105e227c44088a5058207b431180cd0c86104c13e831b1d750d1e295834711a114ae1df8629187207ac34588b3106e2e7c778418b8576095c1df818b0e320c743b4852b0d163df4456452b87aa0df45cf8ea724fe4104330858d0a56160c0f585da8b1b0f546538f7d0b1a176a295c5bf114e215c44e88a3113e22042e78623082609f429588a48ed3168c45690410bf63d044534719877e1b5c3b445918e3216420c5c257077e1b5c0c58769a0324d843b485918b2207ac4614769877e406438cc59d1141164642c8f1310e5062e12b818b26c2095c0c581eb1efa2f2442d81df1fe621d218ec37b06fe18ac19f8847087107ae2c888d88317095c1df838106fe1a2c434884f173e0c7445d8643068e2344387862910ba30e478482c103d620dc442818b04fa29843c24347914e168c42e8ff312c50cfe1bd837f09523bda18fc38106fa229478c885685cf1d443b24257877e1b541a18f2a83d319cc9fb92a682b305642e785d3112607bc431415983d20efc4ad838106fa15bc44981ef03da218c42a833f269e097425d825700ea056449382e685770efc36a83430022006c0908d1512b634046db8fc9057602f441c914b017e3f4c0c7888706360c7c428834109b6278c38c431f86f60dfc0818a3d091a10e215dc121077e34546808db71f921b545128851030e22d418f80b910f20aec14687690f0e0d1a45ac1870242004400d80c5116a3f4c24a8887063636460818a3c9a2b0484008801b1a2a0f247f980c49a2b0484008801b281d) (q (ReplayFast.packedGroup 6 0x4cb211dce13047612ec25e884b0646227a100c17700ca080412c82c5066a1b84505926707aa2c9a162c20102ee228445688a70dea0efc366935b11510966032825f254d0806455803904021ba44534201915600e40bb88a1064a33ec37d88a682ef229c0bb8857063e0c8445482c90d8a1bfc37986e7111222ac4568663058a0964174820110c90b260bb8857064222a493383bf007222ac16488890d9e22b4593863105f90c8637c936084b300e4362861906f60dfc40087a704b2227431a8439091a19f2100c3210cc600e4362806506fe0df470982010d550b161908663058a00e4362864d00ca0dfc1be88a311ae0d3c3f587d50ffa24ac70986ab10ca080625d85bf0896080444f84c310950b26379806504d2070c1b8869d0a5105de0bb88a905920cc42d788ab00721bfc3738889115a0c8433180390d8a18641a48d6d0f0d0cc60bb88a911460cc4199822911550cce16480390d8a1bfc3739367111222b43f883210e2a0d22198c17711520bf644e825988ae1194636417789de0dfc1be86f9067e00e445586ef1d8a20bc151844f20350196412817700ca0bf440c406584b2019217ec82506f60df41dc8011002e0eec991933506610b3e14186330c2d02ce1928fbf05f9019641280b3077e019437682ce8663209c40d8457103902ce0598333102e0cc440f44759f722252199c0650c4e0ccc40f43d58c62189c14d434f8c3615cc32943338166205c03286d11f8620aa198c6d9104d0cb615282b106d50b663138b2684b30194114c37b06fe08a20fec631164d02ce41280650b5e02cc0f0882082ef3df440c40b3901a02cc412806504ce1bd440c85a10be902ce4068065070200741be80b31e321bd46918b00816720341ea817703fa02cc2eb4177866205dc16b8065003a1b846a8417787020f541be826704b2176c78f80b38b1e2062035c33301aa05da032c06505b2004400b8cf100ce01ac412933501661be4196859d267e0d3c595885910e6230a1a7c2d90022005c678806700d62094059859d265a206a059c0b3104d078e1bd837d0bda0ee2059c0b305b233c400e801b0022005c9998067266a116c40e40b385b2004400b8cf100ce4cd4035882506f60df44fc83b90ae20d3c032882905920b64008801719e2019c412881d104211d40f188090166204223ac6c50c32194c3f687a70dce20ac340845f1036201c05780b910210f266ef8dcf0aa237821b7c37b06fe18e421c436d9e9600ea1a7c2d9101907060e08ebc865b18a4008801700d6019c2cb898083fb004400b83d500360df40fe856b0bad06a60d488ba85b30b64412429b98520a6c232846311950a6e41a829b10710bf6196883305fa20c2196c32d05fa1174458432d9172118c457432b8df61ba4193c32506370c9c18d88b908ce22f2193c8351072116c419432587b20dfc1ea837d0896113c06f84e886470dfc1be80df08a50c6e22f845d11950bf622c845510690b6616c930a85d3171c19542cf803a004400b801b059d0b662d08818859f33cc99940cd819a00e444c403b807200ec47242bf81aa248205bc0b7244506be15581ae8577060c87640fb866a03ea14dc46118050a3609e89be84f71464488420f8542083a130c03d1b65095e37f83c884771b24196420184b612c20fcc3df221d07ae31386f083d3107c26e404787f6011a01cc679007106eea1186b4836b0fc465841af8546510a0d0c3e1283d05661f08782825714c4801410387e611d206bc1a121d10196414803980ca0efc081803911ea035c135812a81af0efc081803911ea398c03280d7003a0dc40ac83271c0e08ba0acc3bf020600e4095c01d0022005c00d88270da64cca01cc15900ca035c0d782d903f204ac1be9279002e00741bd83b90b1208041dd80610a4e0dfc9519267007620ac323833509b600e415c41af82b2019406b803b0022006c0d781b506e22d64130946a836b09ac41541af9e6a0566095837b06fa0eec0ac883702560184412415982b200ec46f8b9f274d06a622f883682b3040c46d412b914e040c03280d7077e04ac549886a8257019406b812b10ae20641358f3f059e217a095c10310d60efa081c06501ae00ec16d81031efa22b479f826b1031040e03282db01ae00ec00e865b0bf6237c19a8621205e1af2032c257077e033406b88970da6223c0328526819305440424065819a0efc44b86d3111e019443782bf04f600ec44d84d309b62234424810310fe199c064845f1059040e06980cd112e18f41df895b0076226c1c0837f0ce63c2470393f70b7e173c4318893065207bc14d87d92406115c448863511150326066803b11360efc44b86d3111e134c44684db019202d468140c9819a212444b806510de0afc31284131079019601d80cd11360efc1c0837f1fe6225c369888f025620f40ac8f0900ca223406484db1092040c0c2882d0172340a064c0cd06fe0e0401d889b02b23c2443f827d01ae3fcc44b83bf0da6223c0958fc90c7a256c0d488491b160d0451281790b7e174c2e7817b105a01d4431889301920b2c19181ef047506a61bf83810076033444d81591e12035c7f98897077e1b4c447812b107a0f641e881430206061441680b9096e1492032c37f070200ec066889b02b23c247f98897077e1b4c447812b107a0df426980650c12212408181851059) (ReplayFast.packedGroup 6 0xc9c2db853707123e32193c3350806092c93386e10cd629f435f82fb06b219ac86392b3205d08de2b882d90536012411b809904a617bc933810d064a14dc2a28389160e35f45ba901d242602142668d68864b4bd40f0895e84a70624643423785b20a6c1f282811b42485c6c1423587ca0de43d687ab1d6a1e6475c909d1c52486497a82350b8608dc06982070ede45f412943239b564b3c6c1432199220674649431f805e0f941bc87ad0f561ebc75a87990e3e3ae484e8e29243201340f7832901a6081c39d87750e9e1f6c2aa852d0ede48ec2398156863b06d46c242538e7611cc129431b9b3e479c6d042fda17e0b6217dd175144d0b6614d82d9002200bc17d8d6322b2067438d8d650f32430c7af8d6085f74edc7d78d5885b3004414d82c507be357c16c8d630fde45640ce80bb0e3e359476487af05d3492c6b042d995f6499c168c5e703210b166af93af1ab10a9e6d0819d1b3d0a6e14d8d89054e356c155c7e51ad50a6e16282a71ab62c2c93382ab1af20a6c1678c8885370b1414d42cf80220f7c86e89990496100c8408dd9131a19b47888c2f05660a84156848701f50aae1538d5b0bca0aaa164d1b324950b161628d7903f20a9a162c2a71ab617a42b88b0b24ce0624840855905820aac6c442c18022100c1f087dd222d0aae6b59067205e37c40428019001e3a6c90942a79ab6363c1408c890536363c6ad82810ae2062485f8d7885374e046c642858d064412140c28507de17bc6b58a7105023622142c3ef1b1a47bc3d6901d00e604843d7871f00ea0fbc478926716aa4c1c6b58d7901ca0904116892d03aa0bcc00c800f0507433c84480be85030fbc1f490bf242e35e213fc0071b7a3052135c011014e38b212cc12d26dd095e13f82810e1507d60fa85871e2108ee008890084531a44570420182a20fd409383a283fb44e46b341e38c6a3fe20e0c6cb0d9e25b20dbc4a9094e0c5a0d9c4bb029e49f20d4c47f1411064e0088e0721861db20c5c2d1233105de00892d0829b0f9494a40fb82f6289a066c0bb02463cf205dcf5b01090196009806481670fc4018909d1d72053481d40af87ca080c926843f09f21eac3d787990eee3d7c1cc80270aee019c072846a80cb431481f405b87664aa201dc20b1bd900e61b087088037001c6e04017825225ea008c0b307a2006c2da837b06fa005c1dc80b3002217b4066401d82720cda00dc01b003a164c00b401d803600740bb80b30022033400b870911b60b145cf81a8803b006c0598011019a05dc381401b86f60df41dc80168023004401d8039002e02bc162832a802302cc057801700b6004400d80bb047602cc02d80af007600e407d8701066a019400e92af003a01940db93fb00ca0df443681e31e620c6a07dc0af00b602cc03283d907a20dec00e837f0c560b6c07d8439096a04fc0db92af06d500ee059818b11c22374059805b0c5603ec16d864500ca499c13586fb1f7600ec1b9836d0ce606dc0c98314831702cc05788cd06fe0df40d988bf2546062a0d9c0af0166116c466418b88ce20ea05dc3d907a202ec25a836e815f016c059837f06fa123c00b82c5015e0dbc0c588e11076117c45f8b9f0896146401d418b80b6123c00b80b306f60df403283b90776018c0c588db00b6005c1bf837d015e0dbc01c8519089602cc1bd806507720eec031818b058a06a2057c0b3002e0dec1be806507720eec031818b10ee02cc02d848f002e0dec1be806507720eec031818b0366236c01c86c506f60df41dc8571015d06ce1bd837d00ca0ee41dd806311ba062e03281c304d61bfc12b8593178200e401d88d316ba0c74430405b8166062c19a81b304b2016c37581c1173e00e445f88e108be20ea02dc1b3053609640c5833500ca0074008801b10da07f402d80c483fb019412c818b066a3a6443641b3831602cc032801d255e1b9401c88b705b60cd403281b3141620ec23188cc8317062c059803b0dfe19fa0c5c01700ca0b040c5829a83c70a8c7ed418b8166004400d80c30c8a0f64141862d1f7619dc17d801100363f520bbc597002d02ce032837b0022006c1be801703fa05dc05981e3077e3e9c7cd859d03160ef47898ad483c705dc0fe80b303c608045ac82850cde0b220f1c1e3002d02ce059830900ca06dc933825906e20cb44bb419581ca4ad2059c0170022006c05982c50452191405e81950d0a3fca114c177002e0b140fe83268167005c032837b06fa0a9c0bb81fd016505de00d8177002e0b140088229017d05de0bb86f305560c2c14183d112ee16e4152919885570aac2568017058a004400d8fbf01850b2632286271f7505de0bb80648557005c008801b04770b1405e41fd802e0dec1be823b03fa0aac14e8f31058a4cc430084a706350b1603282c186f60df4153423b802e01941bd837d04760a9e03083ba8477006c323866b032a004406140fb854e03ea100c4750e0e0efa0d9c065068e03320cac38106fe0b3a0c9c0650dd209ac00e81b3045d05de0dc9358816b03540364017914e499c1008177002e02d437182d9019902d60bb80b51141005e44488a1115a005c05ac8a919ee22841be8461113a298c67c40178da20efc37688ab0476200c38a88010f4e198c00e8011002e006c757889d05820d2c0c98195107e02d441742c185820b0c42b882f0b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4819445b88b6379c22d861b0b36371222dc6251b922d8c6f68d250f5a407490983df08b5189630d839716c6166c6e38d250c471eb480e9213239e165c6834621a296133230dc61b183607e4612461b8b7e186c6e281f91bcd186e69291f10501186634e89988c03151c61245d796aa32922eacc4116e630aa2e9c5b90b9f16f434985f48b8f263486e45af85ca08b22d0c50d0095167e66f800718bd165e77a804a8b230d1c6f6458f868e371a2c6c6911a0a26da2c4c5e303ed161e1218df11d5617622c1c98d20990a6614c924a8ad737bc77a8d128ab3100457b45558b52255a29ac485227114b60038c608583100c2f08a35058114ae70c83708a3311fc1b844e980923da226eccc30b3633aa26dc47908020dba269c6cb12d512f61ff837b091d12c61ff836f06f63b5a256c3ff06fe123a255c021006e029c00f81d305d604cc07cd371057203e49f344a9927214a42f6893c89274eac610448f87fe28d4766836e88d71a4c2f685ba88b70dcc68842ab824a2fca13fc6792731012e025827f08b60aac18d404b84fe362413f845b0096302c18d8007191234943d6901d1ad6484c17e445b84fe363c22d827f1616499c5aa8d7908d636245bf8d6a88d7012c13f8c0b08b60c6c0038c8916aa35e401183eb1616499c2828f51024e35ac0428467a19e133222dc27f0096302c6c6846708d6116a23ac027221911ae13f804b1816495c18d446784fe36240258c0b063636340038c890b36415c6bc445b9fea35e218fc3ff06f50c6e13f8d5a85fb419c04242c58bca0c6a153c64f219909fe16282a704fe0ccc17e85e507be008c121822b045a16ec86781d50a6617642ed8f0907fe1db4370826f04e6018c21789e486371a242dd42fd800e008c93383df05fa00cc18d845b25322c9418f445b8066499c590831f96fe0c7a18dc03307ca499c18d831f219e116c94c8b250a0a3d4409384cd0109116e9338b210a0a3d44266811a85fb324c648855123de1ecc3888c85219a193c17e427f86660a9c13f83c10bca116c230c0991279116e0258333058a0a9c13f8a7b24ce0b3a13fc04b0666304c153827f182a4a645ec4333854e42fc16242a7858a0a9c22d809d19060ccc6b183df16c635840da81f70a22193c8f68fd7046625641a385a888b70ccc16282a7009630140118afb24ce115e0c8843987be433c1984333809630142cd82c4854f0b140258333180a320c6b2859b054d0046008899c87b7004487743d9802212aa1eac011216d0f460088dd881c3004407043bf802225821cec01122fd0e6600892d2870300447c0437f802219b21bec01123e50dee008918e86e70044764437180223d9a1b7c01107b5007e008801e86670b14025833318090d260938084866700441f28d650b360f7c6b1840b0f5a407403993d31ac210044b083db090a02ea175c2eb049e08b2198c01124b6100c6ec82511b7e08b411582f303aa14cc30b85df090205da191c011006e100c6ec8251200a42e411885330bb6177c2f1834109be05da162c04b064630241628349000e321c1988d830bca29c401983e5066610243d58eb5267a42741eb83ff0286522c6bf910d01090cce6be805309e60cca198c007190e499c94c8d81043217bc19887310f5a3ae4119945f14e236148738d7c866317bc80e8b0714e235f49098a6b01090c8e162834906620c8a1a5c7f51b450c8e025834b0bca0dbc5ec81890646436a1b7c5e514e2303c840824b0806153c2ee86a1073a30445d492eb14360214a15836d9e9e484a162c349058a1a742ff8d5886d74dcc83f434f8d2618121a5c04b04fe30545ec929903110b1e9d78d9e858300442f083e11bb20b0416385fd0ab2495429a43499ad20644198804b180d0d1e00890c2867f2c347ba43339afe06d46c243319ca2495a196c019014a4eb2195d21719190c9e9d78d5e8647243c7fd8c1083bb0f941bc87e91bf61eb40ee8008863f35d48f38d7285b314147f28d24836b178c0da42a7a532358a14dc4290a0a4892140c02f06f21eac12b87ab063e1e643208e28821b1924a1f404b821a012c16c829b05020a9c2f28a71190a0c869c08d72854f0c8c190819d16ea407403982a71ae50a0608682d905360a0411b8322864b14cc4964323a36a36aa18ec79b1df61e8a153c02f06f21fa497a87ab0f6a075c75a8713213a0284080920d010904362b8804b05b2499c2f7810d14e20a9c0c490bf1ad10a9e2f78403210228d42ac82c0821b012c16c829b021a15c40c48049013217bc19285470ff1043616c85ef00960a045388d748097012c16c829b021a1794153831d270216fc1f28b1f1636367c18f84092496142c6d281b51b590c768da8c9085fb4cec64a42a7821a0b6411bd0810a6640ba086c2d905360a9c0868321046e0f7c17e819d163e2c6c11a90151b5a4cec6b942fd854e0f946d5820b0fde472409081271aea050c129c813010908de1908323033a06246c0410d85360a9c16c82810fde049c6ba8b230109012e17e82d9053608dc2df85ef0ae20f94024804b0132094c08683270a6e0e245828b031afa0c7c92584091afe014c18e43278bde00bc2db91c3267a2d9438d804d040609c413b935b0ba9012e2f7802f07ca092c20190810bba28d42a7855f1c521e6c3d187730f1e1c8c3d7804d0096102410180e504de) (ReplayFast.packedGroup 6 0xf948e9818324ce0e5c5e38cdf0afa0b3c7494235819e0e5c025853905022d8c29e859f16be01cc90982350bed167e1ae80971a4a50448ce87aa8a7b066c69287ad1dea40749098d20850300cc1f283791c3e2d8c1ef8e8d26763f0474a8d4d081e1eb43d5901d1d6a01cc75c909d020208cc1404539872e012c067859f0c0217fc311853d0c5a2ebc909835d1f8231f404a85388c5b513c659453d99ca14f40cd462397d2513c63245ff87ca001c2ff8cb31f82141463e861986da1022300c59f097617fc92587ad203a01cc90989f70bd317a461a45ff800e025c65983df06ba4cec09c80f5210d167e2cf8cdf1c3e14f604a853c8bef2a6ca1d82ee8bd32fa459182ee8b3b0f941cb8e491702141420487ad1c0240748e7921300961356a1d8d2e888307d42db42578882095a11ac2351a49110685f80ce84af033c06884d504ae51fc06780d109aa095c019837916c634943d687ab203a3ad43cc92131d72427494682330652110421e81570e9e028c140c00903a208aa12bc2571bfa17bc1cb92d500960d741f2840b25ea1eac1018eb523b209ba12bcb631c8e0e5c61f8dfd1dce012c75b8ac71a5508d601983e506f21eac140879904ae2cfc11a456ba8762fd226ac0cf217e135229ec35d0a73514c13642118802084410b82fa89ab034406783e509aa060c28984090f5a407403991cf00b232f4274cb231bf913561cb804b09aa13a41cb804b0a5717bc26744e9997a27dc5d78cbf24263bd463944d58bde133c0ee8bde899f025459b892d04820054139808b010e0d745d9815d229103461cb80d10096499c26784d51d6e13a499c87ad0f56407475a8073213a050c7658d5715e22dfa274ceb71a5e4ce4a4087aa89ab133c06880cf09aa0e5c5e88ac9163232ca26ac3970096330400383ef188639541f083d1068e11fc72785ad1a5d133e06883970096033c26790bf1d6e17bc5b193390f5a1eac80e8eb500e63ae484e81210466050c1158a710032345c7cf819a899f033c93384cf03f217a426a44cf819e034485f84ce89bb14ac7ba43918722003c81744d585821052267c5ef082a0fbc249ca711c0510565388ca881a3033c1cb841501a2124c03a8b631bfe0f84933861916e61a742028bcd0983267c1b84493819e0e5c27484cf09261302267c3e10c32037465944c18982001c1df8c64898332cc5b98ce489270f941cb84f927ba10fc20480270f5a4074039812109262fa41e08095126e24e412084d5010d124e0d084bb000e025c01184dd196633b44de835d0d3a47f44b840d187c210540678e010c322dcc5738e551c9e03446974415819e42fc06785ef082a124c538839700920eec1f08b63033617ac28d93d7071d124e2f783e50956025c10c8ee7092609c41c7823323d6103a255ca711855105e2198aca882b033c85f80cf082a0e5c20b44938bde0da4348851f11de46f47808708882f025400385ef0981105685f81dd17be27dc65f8b73195107767738ca881a30f941bc84f9069a4f9420440cf81a200d40ee8183019e10520eec1dd01a20e5c02591f1082e124a20ac0d103ba091e3f787610a6e07840c892f5155a2f6c610812715722fc20eec0d1072e12ac0198247032228040ee80cd0096415c8b18ac71bc9077606884ab006a060c0674103a92216da067c24700660f941bc87610fd248540ee85390a7a1eac20a8eb50f323ae484e8bcb03de033c19481010c821c5c38687db0bee1d343e7810302ad12ae0688397099e012c8f88417193e0e5c02591f1082e2cf493383e50fde4854066842509560642267c0d10706133c56991451bda105c6f3924b0f5a40743c79213070e489c68844cf882e133a26bd217193d133e1f287ef0ec248540908537084a06444cb802101ea02fc009845f228a02447b685212646255a22fc429193d115e2668c6e882f17fc168c69d0321075e09d89b681a3188c22b839701a237cc3008de90b36309c8f8804b175e27dc909856a81a318b43008623072e075c02580d1184a379c5d7845b242637b477a8d1083af0f9428984090f5a40748e7849281a30f941bc83df0a8e0b4401283930c7200bc0c8899703ee142c87392f521d61eb43d58f5122e2081c10281d703c21e6412b81270c8200245d685b901a2105c2ce91af0d4e117c5258a590a42133c26b836e8c730f9422d85051846102477a87ad247e2fc2168d267167a0b42316c6010c460f941cb862d0096166c8e98de68c5b180431183e50b36379c22d8505081237b43d6901d1dea484c68846279f7a012a300c6270c460e5c300804b0c5a4eac61246018c02188c3168ded0c672dcc0c8462d8a8e1892300c6270c46064455689f70c01189e31192671fea06445a18b7e8c47115c6e583e5072e163c6e2845b0a0a371c31184088b1f0f941cb858f1b8e189c02585130c5710246d887ad15ce40749558d068c4f2dcc6d8458f87ca13e41a684091b621eac5738b8d1a0d116e1a683e50a0a10243d5837922f9115e1f2845b08ae3724313858f1b89189e28284091b621eb480e825124264b646834625955a064222bd267072e1894011859b1686115a312d267072e07e41e08b43184a27dc6f680251589186e12892d888b7116c64c81f91945163e93382c080ef1c943b8807688b7116c2c78dc916c6466c6f6458f88b607e45b1858e815b)) (q (ReplayFast.packedGroup 6 0x16e41158999231618bc29981d5095902be1ef8372806305749154009819e46d41f280cf0012474c0578031072e0f94067800923a6012c24692670ae2485c28284090f5a4074039921302ae1154079862d0bed055e0908007012a0f0417789390f6e057429082450be20da48de922f038903ce1f2850508121eb480e92130f661c4490b839723a6012c246845507be03cc1e78acd287631fa079c55108b6433432780d326763204567943a81a7066c77a8c7080630f94067800923a600c4057d2991a4a2d8c3d687ab203a3ad43cc92131d7242745e5928d01a60ca42a980a384720b9c0ab4031872e0f94067800923a6012c2469267006216fc123850508121eb40c8901d00e6484c0518bdb0c360bba051c023219e4504555845680630e5c1f291d3009615c490b850508121eb480e92130062028c0578639184d02be1cb83e523a6012c011914507ca141420487ad203a484c0c89267219e02bc22d8d0f16821332057cb47099a344a051cca518de116c77a8ca080630ee460d8abd19310026067839701e6002401880a30bca02bc2ff8b63030a012c99c87ad0f56407475a933d00e63ae41ff82331a964b640cd41858ae205361cb862c815f028c933857107ca0e5c057804b0a2610243d6901d00e6048c0598007152e0b3a059c5e9195d02be06e862d17c9028e1ef83e506f2028c01992990c02103c28891ed0f5a1eac7a882331d6a388411592d9213a07448978d4e814714b42a891ef23ce1ecc0138711219a4f4c32780a3000e4da462e91c107dd028e671933b195d00c600480f307be499c6108b3d006237a40518c9f00662d8c6f2898d251e053421b93410961028e06780311bd2008c59e83df24ce15c41cb90cf06620642018c0cf253247bc9e98c9f0f5a379480e9145032201cc066812102e2204a004c0f307be033c9338571072e002401885e5015e028c02585130c46462c4cc90dd0c9e432431786870a8629442478526815f17945388b631bea066a051c0310bca29c42b8839701ba18b45ee403187ca0de41cb80af0096105c0199299078a3adc99c87ad0f561ed480e8eb50f3201cc75c909d00622f2c9468329030a061c3208553087a08e405987630412194416680a303b5105e1cb80af009615c41f2851308121eb43d9901d0e2201cc0918417079e2f445738c7e88630f7c99d44178aa20fbc866864f02020e3c5738c80820317c434891b7047502be0c183790fd21eb43d987ab203a1c4475a879900e60484057803325320f148f68d1b213a2f2c5b183290c86034c2a982390ec61d9439d8751041219440ab8581020227f2057c1a10fd21ecc3888571015e193c8668551079e1a745b9835d23fa488499f8431012e02545f543cf986e001c65a40af871e2dcc057800718d64f4c63440af99d24f4c677400981e6033c1e78009072e012c1a383df24ce1fa43d6901d2316064403985270d3a2ab454181210246152c2a184b515b60f5c1ed40098b7e499c1bc87e90f5a1ecc3d587af203a1c4475a87990eee064403980af006647b468d909d179608cc19480d30aa608ac11c81d10ec6002421e8101014502be556854b0a6e04f45b9869d231607dc1ef8571072e193c2c084171bc602bc2128a7f0b3d105e6508b41066102be011864f07be02bc6f18091084a2aac2cf43cf81e60f7c06792670ae20e5c3f487ad203a0644039869d024229c42fa87df082e012c09183cf27a62b9c68743cf968e2dfa079c0cf0ae20e5c1dc87e90f5a1eac80e878f0f3201cc86d858f01e6179449e84ab000e025c02581230afa3d8c99e83cf07fe43cc6968adf033512ae2558c3e81e71fa43d6878f21b640740398571072e0ee493385391c96380c6228b8700422c3c57380f31a62048c02545398fd21eb480e807302421e3c86d87ab0f321ecc3888571072e4a642a89095219a10fc327853900960fbc091857c8a7314e42ea81a1192d163e06787e90f5a1e3c86d901d00e615c41cb83b924ce371460d8b2f0b3a00842c781231b96012c1a38c331b8e2d8c64c459d9b6216746e2464d8b7226642a58543048608ac29984ac8c7b152c2a190d08c5b025c1a944ad848637c42568fb08c47462c538838e8c033a5c1ef933b1c4117fe9338571072e2a5c12183df0bca08ac4cc90dd0a66263461885d9161e0a5a296c52d19c117de2f283df0486133c2dc822b1be22664537898d0a66176419d829717b90d4e2f28243205e37c4139853306a60da476d85d907fe19cc35f45e9a0ce31e2123c0cf0bee17a41238c1a8bef0f940678191072e012c2fb91d31b8a327c128853b25b2033483f45f7a3e237a22f4c5e922820f945618c988bd332946f48dcb228a436c1068dee8b3f267c25b459d95ce341a2becca9197a14f65738c728a7311540038095077a24ec22ec375125911566548ab3197a484c1cdd43b18e50a06290895684af3b4c82140d184864422067c0d107ca033c017831d0fae0e6ca15845d08aa3e82067c0d107ca485c067818900ea495c93383970502012c1f792930f5a407403992ab04ad0a0606780d124ae0f9490b8189050214ac62f428181a2033c0c492570a56280461a425785de17a412b8c6120ce51da12bc2c1140230da11ac13b016e2dda068c0cf01a2095c2ce8235050201d475b947f0306499c5e3898f1c3e353401184668503) (q (ReplayFast.packedGroup 6 0x17941f880330ca212643928eb50f32427475c8539028608cc1ff80e30b52176c2a7839f087613941e98481063d161e17385e50c5e29c4030857103f2499c00486150c7218c40c480331a5208049098e3f0b0e1c922eac6b904224af417d43358d42002424c87250e521dc438f87910baa3b1c101838904de14dc19a82970b6d17565ad8bf9181a175462a44418bca100c12585dd166e1104a2f876c863b002471e8c53063a18f229cd09d0192002429c8d948ca300246c98eb71a810d961b2864182e2446a1b2c5e5048608ac0868df1002a074c3dc90050eda409c10b83648c7b0b9c0048e7918a6334c1f6802f211e420231cc5710c5918c60c48e3c8c5f00240634615880628d488f458785ce179477741f58bca090c2c38df11d5651bc30a81f5238518b60c48cba83eb2cb40fa826e8883100c12887b90bb636fc14b8440863f0c7c790874888d319e48a1949088b3100c12885df0bb6178c0c9839906821ffa191c2c108060f84191825124b62ab46df894b07323c442ef40c9829e03220dac03303690df666b864f19b50b9e004837d1aba11642348dc305ce2ce49338397068e188e01180f5027646fc2198fd9089618f21bec00908b20b9c1f0837d1bba45e421f84fd193a1f2c1e8847f1a1511a6311800908d2377c22c82e721b61e3475a80c716e645045738ddd193a342c019910c8c4700242348ddf08b20b9c6ae80090a7641fc09180c715ce342a234c00908b2188c17344598012307c01784591b8611a48998dde88d3002423486238bc2428a22cc00908b2357460f83df08d20df48508ddc88d3002422c8d5d183e3b7423444598c5a01841f08009183e116438d8799268e188a316c0090bc2428c00481f91b86307c234831d1fba4d1c2c1c1270b05188e1be8ddc8b13057412c42e788d201842f080090b36370c84691690f1a049c0948d0b1aba0b9c0188c9c8b073774258cef51a151246053812d20f112263b8808288d300246ed446181f61d2424384891e4103ee097920e8107100c0a18083120a1322030c009072e01846ed8ba51cf6179407d8c53005e11841f892cf0416456471e91c90e36125475a8e7902a241bc6a082e71b251186030800901f6314c0178e7b174a376c1cb8cd3226638f4054c3df015241320dad417221903ee03080091bb606d46a0800719a60e5c75b80fa836b0184004814d8c36376a07dc62d1b250186004839700c200cc07d83df24ce0534826854b0a8606d423085e5092a188c2f283df00660024234820117f2456438d87991332031c5e5933b0a9e12b2234cc550922350a230cc1f0aa6505468544598012377c8ac8c1e836b11641cb83df209a499c1f880091672307c2a98cad203e1cd48e4414d80c203ec0da85e508d20534019800909321c94230808504023bbc6ca4499a426473c042446981f601840da84598012186a0dac3df0012377c2348d0b024e3adc23994091aba377407a81b503ee3f5c283864f00e61c9439587991db2031c9468499027211644b9446987e200241b98ddd08e210fc7b184f122f21e7c3d190d31aba1e743e6873702863c6c2628eb921261094350823307ae11a42ee864f0b1112561ef904d0a8600941ff8a3515da1adc8ea83c113c91246105941488c33ad4777853881f7018403a8009072e03ec2c183bd096217940048461092230f48ac80090e3a1c6c80e82e7242634a2248c009018e179400481391352124409392cf17f112462f281391352029c77a8e1105ce1e341c383890922125429b8a1f145e43cc2fb8b6488c31794230458381f600242c192571c81188e6a282011d01160e07d8061072e18b42c180091af63adc694861ba0ce031a2c1c009018e17945348eb5267a42741eb83ff21e6050c29b948b20fe0d2429cc033001241bc9348d4288c301d423044b183123902176d0671a5103ee0048dc31bbe018406380090a76436c83f878d024e04a475a8d0b1aba2dc484e406180120e5c176926700c2377c1678cd680c3002403080c681531794201824b0bba28d41ef83d1210226342f484b103ea3c4480882b30542421407d406185da499c1ef8009072e14e42f2933b058a16ec2dc82cf0d32150c55d8617004a475405489e500c22f8c8ac871d203a484c185d06718ed01860128cdb0cae193c03081391f65018666d8507191614a409489591366018418580c28a730bb49338009072e2ce464e8439804a10e2176c009072e0bb46ef823719ad0bb6004861b05da160c29c42ed80120e5c0038cbb0a7618b4176461b8012370c64e853b21b641fc3cb812702521c8c6858d5d22b200c460f418780460f7c0c346018a4224e2176ccd319760bb464545ff9ae20dba2fbc6df23e917a6656836e8bab0fb43dd458fa766007a2c1c397046d154e2a98c1e8afb18c41bf869e8a7332ec29d85388aa7082c6ef42cfa102037432482ce8a73002466b8cbb17c600bc105905f071112c61568f11153912ae29081c8891f0bbc22dc1271861115e09382ee887b47bc622441796be01ca207c1291c410f3e17a91d4878b32bc09380d28663049c34d819a85cf3ad499e909d07ae4ffa166c0a7003d091e1f0931e848b0f842f19100846b13cca1e420988f248020edc3df0b0507461288574830f445421c8322830b14449974157937a416a079c0970469033e1f085e50486) (ReplayFast.packedGroup 6 0x1f940f18d58839b05bc6b440b380be04440e6820d06aa2a8c66f853b20fe327c09180b286ab08340e680d1275e323214ecc8d192201b4647420d839a017c106829d06aa32f214ec29d041a0734933841b03c632642f291cf203a1eb47d483fe8837017c10681cd24ce0cec65443ffa626331214ec05f041a073493380d1154e0a74643420d839a03441068c87197a34dc65f420da4ce017c06881e30835073602f8111041a0ffc82b81cd24ae379a222c02105990ffe106926701a211140f183ff1b8a4ce43d6901d00e6419c02c444580be11141ff83551bf911161ff805f01a237f420dd26701690ffea3f820d87d6017c08880d1041a415c5618d9e84ff23cc7808702841b499c068820d03c609fc6be41e380be04441fd803d01a20f7c9c18e2f0766150c7e88047074e078c162809d21763afc83d420d841a034402f8d6906ab499c19dc3fb00460ecc1d38ac4853b0f7c4c68e2e841b034402f8111041a0a746cf90971b390a7682b820da4ce083419d80d1053a35f219dc21900bd0a76068805f041a499c10c827f9a4a1eb480e8d5920ce126210cc11107f600f41ef93831c5e0ecc2a18fd1008e0e9c20c81e3058a17e2106c0d1041a415c6b7420d81a2017c9338d69016b0fec01e83df00464e0c71783b322723f441d3841b195a1084304844d02820a8c83c406d841a436a02fc0d100be01b40308d87198e02d41a38e5d1e6e34d457380c6816b01842cd8e311b0e396c06391cf0e563b64094850908520e84977846f263a34d2036c05f0b3615c4030806d1972495c64d406d81a2017c030859b0bc201b40c88a711b82415c6e8406da4ce17841218df104320434115826f002a003c0e9832f00da29c4a2f82f305fe0d642d485b7236e2ecc15c8f211db618e42228585016a1392036c59b00c209fc6f882190bc2090c137832f0456003c00a83e10bd63dd40c992a50bb21614036427f9bf2415c70440638a2e1404738405f81a2017c0308d871b9e01845c785e5019e090c72d822b0252473c299872b1db63b641ff8bb304fe397202fc05f00c2326c068805f03220fac0258061053a474c5738dd080bf17941218df10456003c29981d51db617641ff8bb321e60cec3b6868d0bee1b8427b835504de017c03187e326ea25d220bc5371e150a76025926700c22cd4684829d028a0d1c0bc8b7f013a0ee4483429d9ba22d2c68441cd8a262aba07ed17701f903460e680d1022200f414e85db082e1f9432d8dc30fca2e1408883fb1bbe327429d8b73007a07dc6858ddd0c9e0fd427d847702a2436c3ca878d0e221dc4263843b075e153c2bd45db882e0734068829d0bb6198c317865303ee376c283842907c63f04685462f8c5e105a331c4810c5e194e9338ddb1bba10a427883e30ca6342a2edc29d039a105c3178dc2882f031c0e6c0d102220a7420b85db039a2dcc3f28ca31932425c65046618a762d4413c41cd839a06422edc0d1082e2e141f08111053a176c34e87e50cc20fac9c58dfa8cc31a745b983e10b7a4fe4a18823301ea04ac115465b8d3a04f45b98b85048a178c28f83610d1e1c14384854d13021acc50e93630391176e0688417039a2e1414e8db107d60f846fd897d242a14dc2de87ad084a4074039812101ea52420e6c0d1082e0d1c5c2811107f6073431c424982ca01120e6c5e5048a147c3488369039a1c2415186290cb9073604b85e5048a147c348836904921c240c086291302073220bc29d082e176c3178c9f275e32622edc41701a2176c317865a8cbf0a3c10e465b8222415c8938de68ca704bc01080f5243a169478d80a72296057c0ad828f0c0e40c48ad82b88bb7105c14e862f1b8a176c32945af846616ba329cb5f0ca3484c68345db9b8a34943d592d9122a3ad4119814324a5105e06885db053a034465484170bb7064492b83fb0bca28d404b853b20fe048405b8354882f36c41fd8dfd012e176c20b84bb0c71105e19884168c7b07a41d746398bca37c43b6946e8c63153c2bf462f812e0d741aa45db86d20d562f291dc81a3176c1aa80d10bc218b653881908bb701840688dcf00c2034414e8dc100c237548938c9a86ab03441aa80611b9d0d56030829d01a237040308dd100c20d4e82b8c9a81a3025c1a9809701a10a7614e835508c310ac6aa4355853a01841aa8b3524ce0e7a1aac29d24ce166c067429d8b360d5423083b3008e176c07a829d043a44aa2fccf0322560874151844c8bb70f7c9c183b3007a3f441fd83a70832011c011859b01ea44ac10e82a3158a1132230c06106aa373c03083551ba201841aa846107be0dcc2eacc9b1a120db61b68d2488c301841aa8b3524ce008c2cd819102720f7c03090cf24b637542668f6d08c212b60938d08874b0ecc85d907b008e3afa1aad267012e008c2cd90ff0bca0f7c121902f219e2664139853303aa12b437085d88493092435983550749161e0938c708a7317e4944418b81ea3f64219813b1662062c06044818bc61a4c4dd446183ee3f5c290864f13650e7e7de8622866b06245ef431f87c211fc1e8431da39a0302173c4730535038e923846080c30b9c317906705ce17943178a7100c215c40fc92670012161c071862d0496100c8408007021a17742af85d505ce179453880e300c207e4004831d066a35ec61e90a11c7d038e03082e724ce)))) (q (q (ReplayFast.packedGroup 6 0x53689c904b08de0a22054d267015104461f391d301ba012a07ed1d3009502a603080a91c6d030e84085710649022e25d840301163aa4971814302ce06ac264817713ae177c3678630816b11c427983e704961794018802724963e4c75484890f55017e73685751ce900d60008061006a312c6648dd12702399c85f81891c6500d6000806100be00d40c48352806b0004030805f006a17542f280b51972333463a904b024e11cc33c81f0816b0db469390bf1a75017e01a805f00c202d486d853b0f2e1e4483f8fb50f5e049c24c8fab1a3234e42408d3e816b00d402f8061016a082c0618c9b282a3422061c57100c2499c2f293811972125466540b580c22fdc1b68be080bf018402f80b5189633247968dd0816b0f9c279806d016a10240c487af21aa326a02fc06100be312c66480c31ba1017e030805f00ed02d65fb922d17c101de92587ad203a484c69381f91a75017e92587ad0f5e407438f921300e60bbc37e8c74806b018403b803500be326c6e88dd328fe165a02fc06101fa01840c490db0a761e4483f87af02523eac025805f259e332c5468cd080bf31345468c50806b00d407f8061016a307464d8dd11666017a05ac061016a03f66258f2d199102d6036818880ef018403b80b51b8202bc6e940b580c203f405a83df06e642fc73640fd81fa0f7c05a40fd86e631349c08cca80ef018403b8c1d193637446e08029006207e46ea407780c201dc07e40178052005a07ecc4b1992030e71980bba70202ce85f8e6680ef018403b80b3016b419c6fc40b383f2419c706407780c201dc65c8c3b005200c2050c679133101de2b8924b0f5a1ef41e083df133219e411a84250721017e1bb802909e6492c8dc87ad0f5e054c0aa878f0e3e0e1c1c490fd084e081c10281d9236100c61648ed4800300c403b80011aaa10ac1a3831f0142060c088800703222ab4128936d157e0bac31a86371e2a05ea018c0a1000200c402f80b30306001c6ed8d0b019a030a059c05f014200c400080071bb604a4214911303224bac6ee405f8142060c03b80310002001c201926700be370a050c0310002001c8a08d5c80ef00c40008061171e0c8c01880610002396c8a08d87239e04a43958ed9014234d423980b300c200c40008b8f00ed028603080a10fa63972050c0611cb645046c391cf0e563b640948b91171e100c2388bc3084a0284059c3a11c6102861ef85e9251d0176551831a8083049c1734031800200c402e80410142044400380b30a76344409192ab0a2640741e387ad1bce4dec2c840b3830641fc5d180cd02460d1c68740a18082000402e80310141017e19d805e8143499c003840301420d1c19d8dc5239e40743d68fa903a207da050c18324ce017c20d40418002001c02080a1228a0d1c193408987560222050c0410002017408880072282358484b8d62808301740189267000201048a28347067602145338d7c80bf44e4215805e8083010402e8001000e45046af84611ab1010602e803100021234003913f0122021424c8d5901760104239872b07be4e0c76c907680bf086405a405d80620004030805d0142017c1a380070636374406687f280bf0004003805d06360284018926700c2342402f92ab05821ca48b38dd4814301840009267000e370403bc59b030d01768a08000806300043e9805d0062000418f8077014204440038de71a6e37b2050d0db0f2e1e447da87af000e473c9de407780ba00c4000831f00bf018400380a1006e37446ea8dd3274a017c28685e100ed028686d87971f6a017e8e78dd080bb00043e980310002001c201805f00ba0c7c6e38d371b89017e003806100be01e66ea859b1b8101de238807680bf15c49338007030e3702018c001063e00c4201804b00ba1f4c018804b0222001c6ac82c721b61e443d782e91abd000603c805f000202cc05080c70fca2e140918d0a814300041a380010166028406387e51939028602f8001170a028403c80b3022245b46a28f371d0103461fd918b0c71028602f8001016603440e687e5013a370c08883a480f303440598001018e1f946ae400180020ffc059805f0222028403c8e7b09ca3502061c4730f7d0286059814d00f3000454083fe80030ffc059805f01a208340f18cbb1a5238f40a28021025204448e787250e5603f475a8eb11f5a3b6471f92410142000403c850904664afc9778197033215d42d48679084a03941a18e4501864cfc6e185e51381083602f83fb00ba02cc1068dc2839b02cc06340fd8e563b647d687250ee204a40a783f501fa2f0a02ec03d07be01740e6913887ff034402f81110166365c0f18d7b0a76364c1ff90c101090ffe05980d11aba0836059861a83c702cc93381e3018d073671783b3074e32b2059c05f022203440598b85039a08341ff84f70fca14cc63e92ab203a1eb49bd834719c914ce2728c6e89ef04445c283ff07f613dc63e92ab203a1eb49bd839d19c913de63884e5824645b21ffcc830fca3212106c05f07f602cc1ce81cd00be02cc5c2926701a208340f18c8718e6290c65f420d839a083465441cd839a0fac02f80b301a2449c1ff84c78b5637ea1ffc111170a355c94541cd81660d1c02f80b3039a08345c283ff0fca106e6e38a431a0d0ffe5c289d306ab2534039420d80be118405941cd80be02cc0689267039a) (q (ReplayFast.packedGroup 6 0x49c17780a9015f121477a931d180d02a6833819a8143011c016802b006a00040548bdf015e2f9c27983fb07be179451a926701422f5c059c5e90b7102be1ef837317ae141405040a9800202a40368be68153000429d90db0f2e3ed48e78bd920fe484c051cef505dd011e016802b006a00040238bdb20ae30940058c1a808f00b4015803507f600040238189272a12ec62183df186a01de99d8638808f000401a802b005a011c2829057250e1eb480e9213272a319462180af17fd011e5f4800b066900b60158001005a011c04d9381000215c410f820b00ee12ec279806d123632640c883df24b6148203bc0010ae2087c03b85050416245c2b8891b194214741e180a903ed01de10580b31905011e016802b006a0fec93385e5146a011c1f384f308e200c4036924b23a600a43d687af203a1ef438f921300e64c1c09080e500ee11541ef899921ba17a4234407785fa2f3a023c02d270200b401580350146141405a83fb0bca28d410592670002011c1ef80772426034c16290dd185e150c2f48c7b23aa42b203bc3df0bca28d4933872b203a3b643d68fab1332437433c85e9257e31ec640848118e1011e2b88cbf0786011c03b8cc50c9e27844b28a2c816b141405a8c87191e0f7c1b980850143049c23980a121c502d610580b3a632473a051c03507f6179451a802d041615c4015926721b614ec89987950f2241fc001875f0f5e0484094812703ce3eac14580a3078a48843498699099a3202051c5e5053a4c4c64a402d805600d41fd802d07ce13cc051906b0bc208cc51a8d37272a02cc8eb8fca8167499c20487ad03224074641921301c631ba051c02d09e60f9c0158035014602cc05a926702a606445a18dc902ab1334086c025219d02d620487af21aa328a059c4bb07f6179492687ad0f561ebc80e8eb50e3e484c059912921fa08cc101826f06d218e2059ccb320ce31f2051c02d07ce00ac01a80a323a6358a051c3fb24ce17940c48a351a6e32446c0802907be080404285e921b900b6282802b005a00d42df80b3030602d4005810d01463262086c1830b7e028c7ee8191024e32847e08c6e816b060c2df80a3194502ce016802b006a02cc00593af1ab2389c64c40b3805a358c015802d239e40743d68d25194500b62828035005600b49ca818307f6179451a92670b7e06240518cc119ca0f7c1b98c7d2426049c7da8f6f084a26349c840a387d600a494d92870f5a1eac3d7901d1d6a1c7c909807b00fa43f40658329040a028a016c02b0002026412185e50aa900ae01a8001021a00ac05984f307ce10240c887ad203a094496c921317e100ae086847109e60f9c01a80010b7e07340aa820b006202d4204802b005a087c3d687af203a1c7c909930704a201d45158f7b013e06b40d5815d13a2275c56b8ad905864bca0e6c3e700860fec2ae89c3075e1a8421d91f682ab00d408680b3000209445158f7b013e05740a9c4f307ce10243d6923f1a21043601a800102a605540e6804307f6179412581051f2a17747bd8c651826137c28691cf025244e4395901d021a310a0aac153006a00040aa88ff04a200045158f7b20d6027c0a1815d0076061c6a94155808604147ca81550a1a142c6d28ba91b5905561258f7b0286010c7ca810502aa05c47ce849882ab36948e781290e563eb47f44153806a00040a98155039b23fc611415580860fec2f2824b1f2a17747bd834102aa010c1258f7b07f617942ee8f951752137c0b8913909321ca480e87910f5a436c7d58c4682ab30448e787290f22436c62083df02aa05da0a9c50502a5061e09384730e81054e1058571006a0fec0008153043e061c89c80c304a2010c89e90f9225a4b8c4c981271a1d061e128820b14563dec89e809f035a067c0ae8993024e1d6c696415387f6179412585dd1ef60d040a983df2272137c8088155a676066a0a9c3fb049617942ee8f7b068242042b280431f263e54105857124ce00041e185a92552276c2708edf061e099416f87090d26066a041c0430bca092c7c980831ef504461288110829b10ec262411187f60442045c5e300860fec5158f7b25c6022c0a181ab0b6213244eb86cb13d504460218f7b25c607a41d789e70a9e143a061c09f100a246c2688522816711c427983e7008617941258f931ef6255404140a987be193c7eb891e80ef1ac428e836923fe276a02fd33b07be179451a946f1be216e42f48eaa80bb0fac75a87711212494a01ac05d00c200d40008c4b1ba2500c20192670bca092c84085dd0a9e017c03b8e650d723e64733855f04220bec95e864103e901de25d84411c11017e71980b324ce15c4167405d80c2000401a805f00ee02a40308dd300ba3bd49628d088153492c3d68191203a094496c92131a1101de000803500be01dc05485050806018406185e11b82374c1ef814d06e612b2061c0611ba902a603b8001006a017c2b8926700c22cd46e081db1ba501de000803500be100c03080a91baa178451a83e724ce01dc8e9819101c6012a054d2670ae22cd46e084390321017e93380610bca044406180a900be1854025850d02a5017e12585e51cda017c7e7850b0096054e8e781290e564074086d07f1db21eb420b40a98806179412585dd021a42049338061015218542af804b0a1a04a40a68e350d72084417d92bd1bf1) (ReplayFast.packedGroup 6 0xb601a80770fca00b201ac001006a00ac2a9805d008e307c6ed8d0b024e407c64e4047808e0f7c1fd8001006a087c015855300ba026c89c807724ce2ce42f492d9123a16f42e88699094a2bca03bc02b018d017602383df000200d410f802b0aa6010c0c8925b1bb607dc7bb825125b2401404f913d1a1606b40cf8ddd024e13d44c94055808628ac896809e808f00d4016c02b005a370a01ac3fb005a00ac0008047187a0f7c93385e50069011e015802d008e082c1fd85e5146a499c063805500ba02bc65d8e3d20ce5054694405d80ba0f7c03b405d997638f471f802904020bb202ac5e507f6420412580dd0aca158c7bd85dd0286020c02e805507be061c71e40838682179400082970b6e26649b585fb0d7e419ca2f817b0546088202ac24b1ef601740b883df1a51011e93385e507f639041ef8035a1ba031c2a1854b267612f431c402d8002011c015802d006a307a023c02b005a00d45c28383008e14ec967913320fe32740138d0b0246064455690051eee357480081a50255011e015802d1bbe00d63f280c6805b00ac000802d183e0004015802d18a600040158c570a762a4483f8129024e031c606943b17f100b6015802d006a377c9678c9c806b00b40158ddf21b61e5c7da80c71bb6484c12892d91a1500b6015802d006a4b3c86d8cd30f2e3ed4909830b018d00d60158189005b010c7ca802d0a76436c3cb907f1f6a186c24c8d9302463502016c0431f2a39ec5408d96805700ac0008061006a00b460e806100021f94616402d805600d4000802d008e0fec93381910d3a29fc2608c1a808f020c1a38c22805b00b401540358056499c0308035008e0b042b885e100aa022c0fc8dc081171f940fc8df880ab06243164047806a00ac1f0806100aa022c02380a907a237549c08c9a8153499c0c88b351b82028634e899e8117425c0238dd480ab00d4015806100aa0d1c6e94055806a00ac023d267019d00d6015926707f600b401a805501160fec1f092670106011c0c8836f0d3a4e0464c8aab133d011e5a18d5508f611f4933804680ab00ac1fd926700aa022e2f0855d13862a742f08a3507c20dbc1cc8e1904890156015802d006a0fec1f0926701160dbc1a3847d08f62d0402a408b868e37b49678ca0806b00ac933802d00020b0410f803507ce0f841e8846f24ce45ec24680830142082c0c8918b0d3a29c40fb899f081613fc2ce87b30f5616b412887110ee2022c6ac40a187c20f4423d847d24ce0b048bd80478322011c6e4408387ce00ee2638190806b00ac1f083d108f611f41a39267058245ec016803b006a01560c88dc7008f30bc5564035868e37b422c854f25f500b61a380d08057000401a802b005a015462e8047187e30841ef83fb00ee30c2023c0470ae20fec29d90db0f221ebc13c8c2118c617940418be526f64a1c83f8c0f09de0484618835d0d263b6ca2592210e12159416a82208107010c7ca8ba3181d015602a8c3f1842499c54b80ae80bb17941fd805c80ab011c86d8c210f221ebc29d907f1862419c7928fcf12fa2f92023cc5f001630fc6108105031100b60239381005a011c84b820b0ae200ac01a83fb0002015464f821f1b8a44e492684f90f661ebc06187110e3e044202ac02d008e425c25d802b006a0fec2f28055197a0f7c2dd8caf161e0a5ca3740558bca12ec1fd804304963e547bd85dd02861a8402a913908de250c02fc3e724de102202acd7d0b5a34ac8338dfc808f00b40158035008e015406984f90165015602a80a0808f00b40158035016a017c054805f00860f9c1fd8047020a3e5489c8d9f08de14049bd8f29010502d6016802b006a015464f8035005600b402a80a9a3c6379a02ac4bb07f617940c48043049604147ca8f7b0bba367c1a08ba30a6e16dc14b8e1e805b00ac01a802d270201d402a80a9016a034e6f3800b1b8902d605483fb016602d4005855d13861ac47b940b58bca14449898e948167179494387ab0f5e517475a871f225243f4119820320d609bc6cf835d1c3d02a603a81890143379c83582330fed0156746800b1c8e06246f2402d805600d4000802d00a9017e66f800b197901566f28c9f006a000447f402d8bca00b402a805f016602a428880a0816733740218f951285017e02a820b07f6179451a926700be02a465e80af87be171a054c5e507f6010c1258f9517523dec2ee817109be44e46be8e4d00b24ac202fc3fb0bca3374723804304963e541ef8f7b0bba36740a1834102ee4cec15d894680ab082c86d853b22661e543c8907f0006009c3af87af03ce0a2c7d181210bca0fec02f805501434c4c671405584963e545d48f7b1b4605c402a405f8bca33740cd8e9128de0bac1af8297062d00b62f283fb005a011c1ef800b19be3a3402ec24b07a23dec26f85dc808f32f40828e48805b0fec2f283830312092c0828f7b0bba3a3427082f680570004015802d008e017402f806d183629fc933924b0f5a064480e921302aa2fc202fcbdb0152308a02ec047005a00d41fd80010bca028402f806d08e213cc51a926724961eb43d5901d00ba484c039814302420bbc05783df016502be4098c2a80bf017c054c50507d6474c94387ad203a484c03980af05dd017e05a83fb24ce31041ef80a900be3d4a054d2870f5a4074054921317f902d629d907f28fe))) (q (ReplayFast.packedGroup 6 0x47e3d5814d0b921dc4119854f1ef6132c1d74105820a013c08f86a507c213fc362814b80020d449a4411f8002124c1f3833e820b13fc02786c50002149408286a514aa091436090f7277e1aec78b934f055e0ab418c8341140e2704306860b14a627fc4e3827d0486047c7bd804b08a615bc1a2814b028e291452693510c8607bc39c411f8ae213fc3528a550682271c323926703a2047c0c48176823f182c2fd80a7023d04160278167000204141548de91aca04a4238829a85530f9c27f8001055208dc7a842a980ea13fc00082a91a6e14b42d68b231a9d0aa61f38da108120a543d68537203a4b7498e849882cf013c362852509fe000408281d10cc20622082cd831a6e392a027c105033629c4082819b009e2ae4082804f02ce133c6ee4167809e04140b383e9099e379407186191a1d059e082804f0002133c6f7410582ce428c0b380c70552038c08286a5009e1b1400082eb0d820b12167c09506c642d20b3c04f0d8a000416a86c1277e3c5c9a782cf02ce3dec90583bb145a28bc36a8a0c85ab041427f86a5009e295417482d505cd0ba627f804307fa4b8c1198411029b0ff402184ff07e61a943d987ab0b9215243b8854f0b960ebc1e5814c85cf0eec51842df80123702167c091059d0b56048896a859f1b049a78167231904160278001020a133c6f04105820a0644154c4cf009d0416538804f000204142678add1bd104162678dca809f013c08282a91bb90b1e360934f1b7d0aa6027862d009e041464e8ddb018e2ce493380ad245a342a124c0011bc1091652a93bf141d0416027862d009e000412282491bde0fa493380e3168237940c88b551ea237b409381051a1d0926122804f0d8a0aa435284ff00020f9c7a8812104920642154c00104f3329400090571bd109160278dc7009e36c41228001009e1b146e586a5027209268fe82c4815b0414865404f809e29c406382790ae206240278a710336000413c804f14e2499c1248e0319521a9427f83e10d8a0d447ba8c2b169e29544b585bb0a7e151403081ad0d0e185c0568d1684f3000402782a914e2066c1f0897904f10aa6538819b055229c4124c2491c050aa65388c2b19524e047004275988a330c9c08e5484931a9404b827512d5013e0278249018d013e0278001049209d40cd809715de380c56e8e2084eb025c36293bf0d763c5c9a790910bf602cc79c82748493013c3628ee70491013e027941d055104160978bbe80c34a143e89230809f013c71e8c3d020a38fc65d84710052031c10082d51a52491c8ed90e2809f0aa42b88001009e0d740c486c5048a4b7c030404f855215c40c4804e858b148452a404f8d8a000412292df009e018620687ab1d6a3d440cd8dfd185632a409391891a2e050c84983d7236e018496e404f8002091496f840d0f5a40743d58eb50f5e1c7c7a88455009e0b3c543943a809f1b14000812125be00a4894807b0466050c1378203009e039425542a98d8a092406386c500020b14154875b03110aa636282c525be10343d7871f055230ac87e8ca8855338041058c2a849300041548f1706ba0b1c12442d59c7a2dec093943b1a510b3e61f921317e90b264ec89f113e90b1e15486990cad0b167a9824509fe142c66e92cf1d190b0e50182c183be27a2154c2bb05510afe1ef80010166284c04d86c10d760ab414f85b50c1a19c487a821d227210141d9912b0c12512215dc3df0b750aa600082bb055202cc9df80d08577000415485b7124a1aec50981c31eda02d2154c2a9000216dc314854d0cb214c4150829f1cad0aa6000835d0b6e249435d8ee114250a7652a89c70986291214bc3d9051700d414586d90da2297a145c035142a1b34508424b9cfa13d474142499eda148401a42458a1613fc72342438d821aec14f85fb0cb1069e8bd90b280d7069c0354237881e35d211ac3e10bd506be1fc81ae84330e5c199420d834e0afa103c63717a507e600090608023499c00841f5a4ce179a0f8c38d0ff5078e28283c683b70f540c041d98bfa182c34f41d1813a255a0e6cd19024e38220e0c04b1b0d054e0c48e36822313e46e3402d805a04440a98f0d1b29067e0bb8cbf1afe051469641778192321c0a38c7282ab27344e586c7139102d652880b514a500b601685f31b35054e28184f51b2504663d480ae8223145c3fa84ff1b39041671e84f51c7d038e07184f50a163772071cde509fe376a069d33f0e0503464b3896b0d8e25a2067ca5514a61b2c50740c3925e134c4b440b58d8e2952059c96912ce1b5449740af926a07044998930815325bc48684c312a1022e32582a88107029c03bcaf3023101862d9837f0f1101767f38248806b295452886cf141d00b6554834a805714440fb400b8a1a468a000c02b00c2002c6e780610056002c5c78001005a0b0401a402d805601840058dcf0056002c000802d00c200d62b890bf031238c2016c00b0056018472d800117222e3c88f8d870252473c3928eb11be2446c172814321160d9469a4001805601840058dcf0056000400585e500c2312472f8b8f046e331c9678e3107be031c99d864c801700b42f0807714e200d403b83fb005a178451a800b005600049ca92671bb6307c6e18c9d258a342c0718a951ab9011e3628520806b478c016c035005601dc3f2869d005a355459c9267133d) (q (ReplayFast.packedGroup 6 0x147c3488d05006e024401080f5157a402c09d904707020ee48929103038e0d5c1b383fd03d229b451d41a3806e024401080f5157a402c1c083b922f60ff45158805232607cc0b18fef1f0625fc0d180c1017a359c75083ae83f70574575415983ee37740fd8ddb14ba0562107c537132d07ee6e1842909e211c41f187c11a1619e430280c683e3159c6fe41ef993a054468541ed98360f9c64c84090f563ad494291892792341a0f5c6750621077e99f865d0b4a3d620ecd2171ba1074632483ac837b123452e8433208e498407a92c0837345ec5bc41998852128a0c7ca6d1f0905de38390fb068207220a5c1d523a903b69be8eca81c300f420e841904c2007a05ec421017a031201cc51f0d2a00e2068c30d018d02f678180bc80d300dc0488068819f11441519248816729b407a912a80b70ecc011805b07fa02cc89840cb886a0f6a05ac0f5120502ce98280e0808f011c02bc10500ae3ebc3628f6d00021b14082805703de02cc3528a54816702cc08290bf00af000405a8056816700d412440578002015c01a8de080af015c01a80b30d3a031a059c0010d8a032c35280b28197000436280571e2e00d473e824b08e2000473e867901964b1c6cc40cb81960d7406340cb80023a1c362828b12ae3c3c04b89e90416316205ac6a509f6052a059cf6d0295015e15d8104806b041401a80571f5e011a01ac0010d8a02cc78b810500ae00d400084ff14aa1a9405a40c387be38bc0f88fa480af015c362852700ae000436280b31e2e030c352896b037e262412f85208187030c02b80010d8a02cc01a80470d2e195c82d8df28187015c00086c501663c5c08281c3018602440658697094e195c7d28405052d032e362852100ad030e02b800900021b140598035013614846eb83fd07b1015e00084ff12ae1b140598f17006a015c04f81910d8a1a6432b828b060e280c0ef89e905ae083c10e4057800213fc4ab86c501663c5c08280570d2e195c14581ab14fa0a74210927480af000427f803501661b1478b800912ae052c35186a50186060c354863f03b2033c02480910c264d54528828b035606f467a9385138e26142b489ff01960b2c52680570e7e03b2067c6c526aa294414581ab037a33d411189c7130a15a44f480cb059629342bb81ed0aae2f5487840c38d8a1a6432b8a5105160c2418382ff035606f44d88a03140e271c4c282bd0c3e104a059c1052096000427f80c30d4a052c01a8009019e1b14293810507be1b1400080472192034436093bf0d760ab414f85b5016619c487a81b9029a12dc15f821d07fa0e345148e0c818713fc3628001031e05dc29340b38d8a02cc12180c282ef000408284ff006a033c0c7800907be1b140e880d1277e053415f83fd1c1d033e27f81050d8a00040cc81eb0a4e1b14529814b019e1b1c0bb8a5083d7041427f92670002063c0e880d10c8e2dfa0ccc4ff0d8a0004290818e81a3284c0e180d0831f1b14529814b019e1b1c7718a50816b002495b8dd6806b041485f803509fe1b1400080b50d4a149c0a540b5806a06643628001016a3c5c29384ff12ae063c0f586970d8a195a0c7c4ff12ae1b140c781eb851609944f48a7d03f5063e33c8f1d03d60b8450789851aea063c71040b58002041401a84ff0d8a149c362814b019e1a8405a82db048905de271854b177100d608290bf006a1a9427f817683a304141ef86c52191052e3628a55277e3c5c0a541778d8a00040bb81d11e2e25ac0df8989008e097e34b84a70cae29042328a5e83a300040bb810507be1b14864835112d6070c50940cf8d8a033a01ac0350ae20742067c0cf0297090c4e04035820a0664362800103a20aec01a86970cae416c04a8097186e4e0465a40358002041427f819907be1b141a882bb0a421b144ab85b90f1219bc116825f04b6052c01a41ef9e2e412a0e8c105033242fc0008e2a833307bc08283df0d8a00041a884ff03a2149c0cc41d183de04141ef86c500020d4429290bf09fe255c36281d106b2097c12280b505fe08b2122c4e31e3a152c2db41d189fe1b140e880ce83f7077c501418f831e07ea0f7c1ef217e04120f7c105000229c41ef86c506a213fc15d852106ba1b140e8c0351e1e052e78982c2820b052c0828ddd020a066c538814b03a204147d487ad203a473c6f241d1809e052c0828d60829704140cd8a710295066634e91b707c21b1425780b51432033a0a5c1050336000402786c5005a14940a5819902ee04cc4d886a10d8a1494016895703a2097c96c41d18d8a283c067828b031e3c8c4c24199809e04140008da71b2a367453b8d7e829704140cd8001009e04140a586c50a4a00b40cc8e7916b604a40e886c500024efc4d88309060a16dc05a8a030e1e0b020e8c00102ee04a450786cb21c5066695881291a95052e362802d1b4e36546ce808507d21862082c1052146041406381050296013c36285250332000412486a50a060b1c52a4199809e1b14292814b0a06041400081770d4a39f423886a50a0604a44d891cf21c61cac3658fad026606640a38d4682ef1b141228a5506863c5c9a789c1148e09ba0a5c04f020a1b140008d990d4a05dc27d814a82ef1b14292802d000236643528a550d824d3c6df80c682cf45ec5ce414d8d7619c41b7411f87fa010c35283e709fe047a0a5c3e10295) (ReplayFast.packedGroup 6 0x11c1b0801d02ae02448a28ddf1bba45046f091530f3e1f340cc8ddb0a3e06f20ccc43f07da06442789309028650420c7c6931296183c32f92e882af064401c804706c200740ab818f1bba342c28e81991bb6049c0d1419987ba09ea0c7c1570072011c0c881611bb9055e0ab8d0b036a32720abc1910072011c09783610d264b5a067c3df1c5e150c07a912b02ae033a0afc3f906f5055e1fc8ea11f0902d634880698a3e019e2199260803b0004033803924ce01a40e3804724ce071c0488a2b0c1e00740f9851f22a2411a034c067012200e401080f500d1019e0af80671b8606440048dc1007202d40ab40db87ca28e2033c19101b61a740af8067007217b40fb851111da104206dc15f00ce00e42f6802b0002097c0c783e91ea2048406d418f801208a2033c03902be064403380b500022ce40c7406782be06446ed8429007217b40fb8507000232740cc8dcf076a0f8c0338d0a833345a40cc858282bf00e402381ab1b8607ec34983610012370464c815f07d637142828f510242049c18982f11a0d07ee0d58db083af0fa465241ab8072011c0fd81ab02be06420d5c1fb03ae00e40238191159610941c387910f5e25f40d541fb83ae00040fd91270bad07ee65183eb04c9075e6ef8039008e075c0c881fb02be373a0ebcddb0322075c1098ddc83af00e4023869306c204e4189842909e20bc41f18d0a83770f9c122415f807a057a05acaad0b2a02d20c7cb73080a00420afc3e10d22147c09e8aad051a2b2c1b085390d1e0c5c92a80b10042007a034c03726460ee4034401d812220140b1803707fa37dc93381c7145645ec8a2802101ea183c0f99413003a17341d7401d86ea15a42fe860b003a2d220abc13901b5042e2148a1681b703d4010803d016a0ed42c5930128920fe406d8421076e02fa081d14b09da02fa05ac0210169019e48a80fb25b2057c1eb932b2601011e00085f48073019c0238039009e0fe41ce80390d8a013c0ab802b0002040c6e58dc507d23d440938dea820700e4362804f02ae00ac8a293af193e0fac0858f511bf61094090853701ea3c6c08141578072013c6ed85071b8610a40eb90e500e614dc3958ed924ba127a033c04707be38bc00080f5019e44ac1fc818e808f055c02380010072086c2cd8091006e45142888035274a37b46e98def0c9e101c2a880230f661ebc3888777207a15fc29b8203072a019c21280e508d9055e31680470072086c011926702ae2cd464d8dd107d6142c7a88191024e119c68441578012011e0ab80471939055e10d859b1bbe00e436280230122055c0dd404784362ce4933839f1b9e000410d859b079200e46ed804703ae3d22023c0471bb9086e01c804f043600246e0863300124514114cc9b07d6076210dc039009e370c6e7821b0c66376a10dc1d722d106ee0489145045106ae0048c9a81674594804407f88fe3e3c0a182f100fe08cc97e403983ee086c01c80010376499c05980091bae2cd48f787ad03560e7c6e841aba03a00240d541bb8436499c0008039228a092c1fc81bb073a097c1f482791dea098213cc4d7193109966e492171bcd09864be87ad0f1e09846e290db1bcd098680e92170ca1097e13c8dca8497002464d8dc107d6210c0ec40b387be02ca0ddc03d07f2022c28e81ba84934ebc670421b807207dc10d848d08f22974892421b8a3a376c10d80c70d260d8438286af03ae2ce493381a30cd2373a10dcdc30426376a0ddc3b5170606ec980421383ae3f720fdc0011bc2453464e40b387f23e140598e2e83771124221855b0ac23e0c14281ba83af049c25841618a3a058407a93ee8347451464e83f1006603d409c81c902860e8a0bbc161025e072a0acc0f525e1033e07a81768073056406781a324ce00247ec80f5086605bc09d862301820a943228ba1007246620d1c159000203d40bb80cf03ee068c6e88dd725721eb480e81aba42606441a78d0883470024067c159019e3f6407a843302de3edc09d854b073e03041528645177a00e414940cf82b237746ed847109e237740008de107e6166c6ef80f502ee0f246e780cf06f210fc8a9879b0f3e1dbc3e684c50b8a29249f589fa82ef0f7c2cd83b3270638bc895803d085e150c75083ad233e0acc2fc4159800205649338177034615c40e3878b03ee06ac5978dc71b9601e41a6829903ae37120d5c23503563794282842907c607ec68741aba4ce071c27c81ab1ba210a41f181fb1a1106ae27c9267038e00dc04880f52016084c10d80cf03560d341248b3d135a4a7a124c37708e20f3484641ab9bd22d1c21481ab07c6344a0ecc00903b1071e01b8091076a45ec7f841a382ee00040d181c703ed068e0bb80910002068c114cf6d050105de0ac817707c207dc28f8691270e0004114811119324b7c6e38dcb27f2341c204943108ee1eb4463876f0b8a017a122c3eb1735088e28f822882ef056400081f702ee088c1228dc519322cbc0048dc1004203d44818213035648b468341ab81ea00840d5424589f20f9c107c4090f5a1e3c0c8820f071105de0ac800102ee088e6f78dc7043b29dc6f2417783ee0564000821d1b8a32646e592b90f56411401080f502ee341a10ec3e7000209e490b8b551bcd06ae57585a502be056c7f7417795d604b478d80a70b4a452c99f903111d206ac0d68176838f))))) (q (q (q (ReplayFast.packedGroup 6 0x486c1eb848707260e9c2a042398452077c03b85bf05e204cc96c931d26de12fc11f83d7132a05fc1878e9d045d077e0ef807681f70bc407d8915045e0f5c0f48015215d07cea1d81f32639077e0ef822987d2086e2828213881a1eb480e921305de3d42069c6930be2034c18b41df85e250ec96c8259122629ba0d6c3f90a6901de03b83e9091a301c28694771ea1056e24281fa823b0fa47a8407780ee12342478ab481bb111c9294077825a029c77a802507be4adc0268437085e03741c9854300ee056c2268213023a06b40d281df12e9047677a811d0436071a109c3a70425086e1b4812d014e01342178bb30d0609cc13b89f3047a0a941104077814e3bcc03b81f387ae0e9a08ec48d0be23acc30040dd825a029c02683df091a03161c685b90be203142be85bc818b0f5c4ef811d0cde431a026c02527222c748cc80c48063013c026803101ba08a406e803103e64bac83283e9040b474c70e808483e70374018906507d216fca32802507fa010c0f992a9075e0ec41ba8e050b1d07ce246894301be07cc0b6c1211ea102261028b0f02f5007e1fe80432326201401293b3003e05b404480df043505b6099816c84530fa42df848d28ca419491987ad203a01cc0908d1d02db05b41fe80431fc209ac0f9821ba5520ebc1d8837484270f7c2f442058566037c1d785ff0ad107f659b90b92271045659b8115227107ee1ef837b0f0207f48ea41f3804a260c217844c8357475458e414b8b7a16e42f890c680630fa401881ab091a052c5e780ce829703740d58031256e2d7c8e78320810710bc85640318356499c85f808307d212346598ab10a0a3d440908587078a029c83980a7004a058401880e5004e420c0a5801e8107499c1f4938100522dac69287ad0f56009480e8eb5219e484c0398fcb00f6348409082330286020c0dac1d5045506ae0d580dd07d2499c95b81b523a63244553840b0a0a1eb47a8901d004a048424c80a702c2039431041b583560fa420587ad0f56407475a8499290e3f2a0d5c1ab036906f600c81d303aa0bcc0de41b587d2499c0da81f308161eb43d9901d0e22484c1ef835d26763f5c0fd82a5056a191c5508acf04424b64327820b0592098c48f41fb87be4ceca1d8c810416193c2c0857f0a6e153c25293910b7a1a248ea41f3959214147a8943b024e31f20dad26727020fa469287ad0f56407475a921300e63f2c0908233161e08ac11692d90032003c0e981d505e62bc40de41aba56e037693380dd07d203f4004848d217e06ac1e092b90f5a40740398121039a2d4c0ae80251de60f7c6568392835742fc00483c125721eb480e921303562b941ef8025209a27942a18b3705e647520d5d2b90f5a4074039812106ba0254246815d0f6e072c290815d29160f4c99d40dd87d2474c933804b217e4ae43d6901d00120f0490980dd07be009482689e50a8610940d58ef503362e5c1e741ab87be00242df84bb080a06ac55b8fe30bd2049c06e41ab8b7e12ec20283df001200a410080dd0bd24e045cc40dd9a764e0463a404d809e013400081ab01ba499c96683fd22f60f7c2828025036a369c47e8499010a3ed40938f6f084a1dea0dac48d249a1eb480e807309322c8c11b41ab809e013406e804b0b42473c7da81291ede061e2128107804a4e444f28547078103ae3aa87570e86041a06ec0dd01d505262f782ce810f09044968015010d03ae07590650012025410581ab1a7a484c0c3872902861c7c0a48ed5238a39ba0d5c009012a05740a4944d1cdd05260188027029103ae00490bf20ca39ca073c3e709e64c22026c04f036a06ac000861300520fac2828d2525361eb43d587af01ce03ac80e8eb50e3e484c7e5807b009a0ca410282390ec61cec31d8af528762dba0e3c38f006a066a0decfe7050506ae02781b500022b340de8ce7249a1eb480e9213035650ec65a41bd9dea299c63f41b5836a00a496a804b000234943d792b70e3e3b546d541b5a59a063a0d5c00118fd06660008cce831f000464941619ee247ba0abc47116c102b60c78d82812311740be404f812230ac04880ad02ae013c6b492d51951013e1f48ca9270238042f781610a16013c7a884bb066105866548ead036a05820abc0ad0122055c1f491d31ad1055e00490651bf102b604880011c050246048815717be0fac00080ad03321eb421e4199950e4074909856a82af002461d8001188a0fa483280ada3a63022048d267012202b41f491d302ae17bc0cc8b0725721eb480e8073035612620ccc5ef06ba066495c81b58f561ebc75a871f280e44a20ccd2b90f5a40749098198835704845df415782ae068e64393811b01055e0ab921303324e045c084d483332acc1cd415787d24dda056d2cd0122499c0008b871986360c0ab8e550bde02b41b68d3082af0fac000820b2392407c0a18121024e204c698409182ae0fa48e9800925721eb480e9213164602420abd2cd001200040ab418fa5aa330a0b0cd251951055e71c90651b05033e9bb80728123349c832808480d31a6418a4039803a166c0c88039008e00743498069003a00e40008091008e06440678157228a058406d80091ba238746844157803a00e400080cf0322011c349809106c2063c0048dd11ba6326c69287ab208a342409792d68123024400e8dcf0002033a048c1910072) (q (ReplayFast.packedGroup 6 0xb465e8e47020a01f4726402d8bde0fac5be8ef5017639342888f51024207c41ae802c81773bd42f783690a3a02ec3988733203a1c7c0398fcd03e2039458780dc817700a41f5912900f608cc0a1822d045609bc0e98203203e04840f889cf0391001600f9267000a02ec5b380091cd247bc3d6901d00e6039c3568b231c11039e04a8121172a38240438b37125a252c1798f650032003c0ea81aa817700149338013014345ec1fe83710142055a044c3dd0d3a04f42cf401380260f7c1fe804328ca41940ab90bf022a0222009c3fd0086519449690bf22720dd48c84005803e499c00980050176039c0048ab716fe32aa073d2d50c4d0016009801f24ce039c9d183df19c20fa456083f9217e44e466f846f230e2a7c205820b280a19e43d687b325ee338c38887a5000a1444327876f0db6170486640e7803e004c9d19267217e046c1fc80250106039a08dd381178d039e4be87ab1d6a44a411983df06f61b7411540dd82720d740e481651d3e09bc11e82b90caa0b8a009c01f002642fc7b480bb8012332400480ba8027007c9338012819f3e3c906823f019d01f603e924c81b3192c0e8407d8f5e1c7c3d58eb5225243f4119820304de2bf413840679b7201f2027c69d0862149c1ef80dd134100c687b91fd0d260c4a009c031009e004a016c40d0f563ad4014926b01b23f1c97c401383760f7c85f933b002602640168aad0d3a019c277867b01bb0f7c25a84b307ae267c1c683a681b710cc9f940679ea204842938f88805b05e41ef802d0a4a3d44485811b1a963f5c064818519c5004e58783df26761b0485f835d01b62ab434e813d0a96195c0128b7f0866019c0458013017e039427781bf253602bc567408b8d3a2dfc21989490115036e7b681bb1ea2103409087ab1d6a06ec29080d919c2337466f8ce30416193c3528a571446168c4f640d98052266c94d40cf81b205fa027c2f103760f7c57390bf161e4cec1178019001e075486780fb005a3d44090920f136a0adc5794031806206ec85f804f0e5a048402ac3df0866015203ec3df086604ec02ac04d00320cdc8218496806300c402a894308fe08ec4a9405583763d4485f804f08fe08ec1b881210a4e10cc827404f995e4e0470f4031a17e0f7c053812d1b7241cc026842f029630bc5e393811581007e0008031003e306c0278c2707d229fc2469267001230741fe80551846141403e8bf108e6049c332878080fb002460e83fd14fe499c0ad4055801230740278c2707d213cc95c87ab0ee2084c95b83fd008601541358375075e10ec0738143100a07f404f404f801230740278c2307f20f7c5ed8a7f24ce01f45f88473024e1ec416c407d8012444460e404f97b6309c03e804f180a03743d58ad080fb48b45f8404f8012013c60e401f8062007c03e8009019e4b3402540cf819e299c68440cf9dea4e948e98163009501f6018801f0012326c06d8009005234943d687ab203a3ad4909807d0322521c684401f803e00c40d880cf034a0f9c47f8dc683af047c7d441b1803e00c46e583e9034b033c00f803123a648cc6ac87ad203a484c683816395720642067c01f006232641f580291a4a1eac75a807d04661eb480e921303ae341a00fc031019e058c9f6801e82c7007c0218f91003e06c4954825107fa010c5158f7b21f2058c0d282308363007c128801f07fa010c8bd926714563dec87c8cfd02c60694118915b143a3d940c8828f01820e2c8ea905d06fe07aa00fd2b7003e0ff48bd9267048a064200fc1b10322027c00f40ef93ba03dc077900e8363089c0d881ff032109161ef9139169a461c2e741ff80860ff41ef837b27c245ec933878117de475410284a4836306c4246926703fd08c601284210c3a11320ffc02514f204e41ef83fd008645ec89c894b05d635c47f38569075e108420f80bf09160e3434485bc836312341fe804303623dec89c90b903d242bc11841b1848a009453c83df07fa010c89c824d1ae215a41d78421083e07fc245844d0bf60dfc15182930b7a0e340d84245900a28ac1fe8043227209346b881e91c2d089e1fe804303fa44b2102cea50ba507f62c4822704d5033e0188001019e0234102808d019e07f48e98c8283fb033c0fe81ad25aa35820fec08d019e005c95b93811ac5033e00081fd011a033c70e8c6e819f4adc0fe808d019e049c11cd3811a2107f6000804e83af4b640c8408d87d6075a03bcca1270237b2027d2b701f60642018c04f006201dc004800103fa3b04627824517ee049c11c81fd185a049c04a847304822cdc0439259011a0b940a18c511d6631349148108848b2c8c61642398b423b047a8421b82ba021a06eceb501b907f600081fd043508a60048c4e84373b040048e1d17ed07f693381fd090a002498e8c2c83fb101485f83df00122a2c2f4904c80ef0004027803103fa499c03b906507fa45ec24682291802305479284730a1a086c24681fb17de0a2454f421b982a34dc63341fd809e00c403b8157164601da0abc3fd03fa519203bc07702ad077e5f5947f1829055e0008beb07d6055c0ef91d31829077e95b83eb0002077c63383f90a6a086a0efc00124961eac82280fb1801055e0008c3681bb053c06e815680ef499c03b81df158e08a20efc077091a077c0058239048a3c9408e42458762009409982f5263a) (ReplayFast.packedGroup 6 0x49343d6878f071214dc027cb55132e379a009c3e907ce37ba002c04f000a002400f926700da374489e83610a3a05a4273801280db000400f8003242e018e1f48ef51fba049c6894013827203ba002c01f0006026c00981910002023426b90571bca00140a18151122a3432009c51d03220d840bb80630272072c00981ce80c7327c637845f024e3cba027c191003f013c00f80030706499c00083bf00da0024087878b0202018c20487ad0f1e0e2429b9277020a17bc5568e0d16aa383a036c3bf00020e0c087804b001201b429583bd022a39dc73986611cdd0456000806d012a09044a58b37124615b40c9937f1275043e087811180020452087c3fd22f602b2050c7472555013e001804f000206ec048cac3031101b62f88222809f007c0018189001200040278091013201b42b8884307c2000423c8383151247bc3d6940d24e64d541e1893f0af215cc1ec891712760fe4112409187c2000400484790a3650343d691ef00db4e8c667404f809e4b549d1804a809f0fac1f084790a36503491e400587d646e49568005202501062f7939c805b2d54648401f8002007c001838324ce00b4020804f01222a8c025404f94ee0104004804f20ca39cc0368e6e809f4e2477a8fdd024e34f2020c0090bde01040b3852b0142012c09491d31e5e41fc3c584250a6e013a050c0410a5617bc1c180a1020a42f403991cf046e369c6d789c505290286020852b0012059c0ab40418bde002403a838307d2474c295804b11e2055c08280410bde0904a328b37125a252c0d3810f0226003c10b902b04dd01061f491d300961264042901d024e1eb483f924b0a6e36a4a328b37146e0102016c14b005a36840508e930a7641fc5d1812102463a3c7f08d4e814302847678162814300240ad8e68805b052c00480a1022217bc0258009070600b47328105174639ac29b8a371c1100b61f48401048224b400a808f02e200b20b0c3c32609028605083e9029605840b1c3830bde04144a184090f5a1ebc3c7871f071214dc3618da3146e35ba0b0c00902b7500c0abc5ef0482519459b894b02e205d48ba8211257a34748a4836a82970024a28800920ca14ac088cb551ccd02861c18090809f10041208b37125a252c00c8015001e16dc0478303163a45d2020d1490b6d007e001801f009e415c02080779546063a020d21703763bd40208c7e809f06249678ce0803f2bfc001401382860394956400588c64ea43984003800a000c60d8a7f003e028461040038002001400f80031b8a0f8416f801307fa013c1e19131260a36c4102822a809f2cbc0088db08027000c00282df003e37149d18dc7022207b2001c00300260014027926700122cd403b404fa2f60ff4933910a800700040128005003e37a41f48013001237441fe8043167a499c8348de71aee47bc0b092f70f5a03940018191203a1d744a59139048a01cc6f28121023e07dc3498a9f0a6e43d40f38ff7075d004e0008013000a013c55580a1a4ce01de5bf8190809f013c0098005001201dc9c08faf1ba901de836808d00ee49343d687ab203a3ad40399013250a405c0908143047208cc8ae8f04809f004c002804f00124e8c64d404f800a004c0048faf27464e046ea4013800a007c64f93811bce002495b8dd0800b0014009804f001230ea027c0050026007c61f8001009e028408ad06502364e8c0a540a1814230249d18c4114862fd45738c2a814331149d18c4117be04ec0d0924d09f2311c3d58771185648c45738bf4809f17bc9d18105046a311a009c01f000a004c0279267001230b45458b7e809f002462540138002499c002801f0026013c08a93a301ce02845eb8be714862f6208ac04f0866419453780ec81170f9c633404f81164e8c0278121207247bca2c9286809f039c027805481173ef409d8db900ce51e475a8b1901162a6423a8a7481db0224033404d8a86013481284211dfd039e09a80ec8027000463080e700262f92073c025152e039c8678bfb099a30c2073d2b718be25f43d587710f661c4401283df152e433c618933b18c614443279231219a31742a783f903f60dec041918722c101f60a2916b16ad00b602580090d5a2da2002c001003e499c002802d00fa039c04880091c7238dc8f787ad203a01cc09087af0eee0ef41f08157009637e408a812301d21a742f88d271c764b9c2128a6482af38dc71c8095289e068471a8e3b0c9e1a9449f82431281052e1fe804328ca24b45918b0f06ea497c0bd411b87fa519459b90b906e101ee1e1807a81cf01f407385ef022b00245388df881cf01f400481b907fa02b62f784dc80fb392c1f4840b0f5a4074039807d09d2016203ec00920ca38ca03dd0b522624aa415182a121ad00b6002801f005a02b403d807d197a321c8f787ad203a01cc09180dd8a7a32a203ed2d5034501ee03d8cbd0bde105203dc07b25aa17bc5388d7c80f732a401483e9239635a2016c00500fa09d403e9267003e0014016807b15a647bc3d6901d00e604840d08cc50c9e47bc3d98711041616042d58ca880f700a41f480092702054c9d18e4f249a1eac75a807b250a36ec0a189151a5d01f6933801f000a00b42f7813b00fa02ec53881c6817717bc28f89b706d2508a03ec13b0bde0f84004851b1fbe28fc2168687274616e45bc8f20805b32f42d385ef197a))) (q (ReplayFast.packedGroup 6 0x1124002406da4ce0084032c09706ba504409c80f502d601949a2401f8002007a011c14527e9007e011806d003e00246eb406d80f60024036407b803e01ec011c009004501560038b7306ba36e41cf82b705620604a0840238046007c02a819124ce2cd45bf4055803e000c1f480231c2a01b40c5804b0a2605b402a406d80463f642a580031c2a10cc003801f24ce166c1ee869d027e4a0406d84b7086229c49b8865d08f611e44cf8f611742113c2938b9705622e643278097030202a2020c13700fd008e004801f0006008c0038dd10012010400f80030046001c6eb404187d2007c0018023000e00e407e403f88020912011c023007e007c0048e0880470024036801f007e000c2cd8e6700720f7c04b835d00464cec8678e6b0cae01040c2406d803e00fc0048dd10096002400183df172a499c011933b219e39ac95884cd0d5900fe00f803f00da01ee0048e0e80db01b401f801f00f600240cc407b803e51fc025403f803e01ec01f8009195500fe01f807b003e349400487ad203a000c01c80a1039a01ca050c0f50046124415283df1e36035c053812d01890106a0883df2676010203dc03f00db000c01c804586ba025c1ef933b008a056202fc08b0a410116a0880418a42134426c9138807f007c7b5804a803f000c01183b3007e166c53c8003003e030c04e8003007e499c005c3b307be3c9c2a5854301863e9401e80d90b36008c070800b0c2e51247818f8704b609a4116866f0b7500fe00183b3007a0fe41d4844324ce03641ef837b13e5007e00183b3007a00e404b8cb680170dd48a790f4800b1f9c0ba824f1ef5000e0018001000a007c1148041007e002a020c01f000a0004760807a807f1a7401dc8ed23dd00ae4218fa919dd007e01d800b000a000c01f801f0d3a00ac00092730f5a4dec8f78c6680571a7460883e724e612e200fc003000a007c005803b007e00ac04c852312860e0c0c489390ae20f0a015c001008200ac62e8c6103ae0112015d1d302520fa4015404598ba318c4e28ba28083303c53b8c14807f4e8c002803b0006007c933800b158e000401f8c0f17f60284630403f808a000401f8f2500d900fe00083f9070645ec0218a2b100a00fc8c987e106b201041e1817d0752481c2218a5b1ace042a022c001013245ec1fc8383125a055c0b0403b8076002c002800300be000434e8ec10089023e09e869d24423e5c05c90d880bf017c12a807a811700c434985f104fe28da03dc009242e312a02fc009189610a428281e307c6028a01dc00b003e0014001803b0002382c0978ef506ba00c40dd81890ae2034c584807a8077499c0018005003e002c01d800100be04f434e8b73034206ec476807ba3de102463384ff18d5017e1c1809527124c440a4807a807700040018005007631846008127005500ee001801f20ca2bfa005c00100120014616800b00be00ec00f80050116301c23f819b186e046c11d809917ba0e3c29381b281174e8c005405f8012001461680050076002c9d18c0717e6290c0cd400b807600140058001181e3184a3b8ab48017002c01d801f000a000c02f8c0728fe2f7202fc001048224b400a8559242e0fa4045400b800a00ec02f808f00021c9c3d6800b181e4dec62e400b8016492c9ed8408811f30c41558c0680bf00ec00f8005000634740a0800100be01b655a81df18c1017e1c1840104822cdc496894b00320054007808f02ea05cc17c8603130e2c7201dc003000a007c01d805f00da246423f8131224a062400080cd0cc214ec5448c6a819b2f9c893818880bf01b401d801f000a000c1c18001186e2fcc0cd8477019a2f740a8813b03420e3c4a986a500bd033604a80cc80db3bd403640e3a81a4c82036c00524ce00ec9d1806d07c211e409d8c1722de3d5c216868704ad01b60048a8a8077000c002801f00da038c01d8001031203bc5aa8c6081df00040dd92168077086c01d40e39dea00ea066cb37125a133c04380150bde02368a482f91d8624944ef406d8006001400f8095000246840c4404f80e61cac76c90e524ca127201dc001007630041778ab48077000422d8ab50057078c630401f800a00ac602803b1846007c6108063000500ee002801f184200249d18c1c803f001400f402b805600140008c2707d2000c01d8c2300da07dc27f804f129d01b6348804591da102a01dc3e108f2210c28d804480570014610801f8002309c1f492170005001600f802b000a000c00080130075018e9bd80518f5a0b44939404f8a6e1892015c04f000a007c001802b274600240258c9b108651747d481f6809f001400f8632808b50340fb87ad202900ae1df8005803e00140288003008a357c6f28ba30a6e00040158de9009e0642028c01f000a027c0018045000237a41f48d5f25aa472c9488c9f004e1eb4a41901d019a01ca022caa3064d00ae0fb80e31bca0f9c20487af001237440008de9023e435464f40058056007c0228de5249a1eb480e8073024200246e880050a4207dc07180011bd21a9408f809b0c220642022d3af000500ae00f80050056000c031801f0012374459e800503ee000c93380011bd20fa480a811d1eaa1ebc6fd8121084a1c7c0c890d503c2327c0288169227a0394060828f065a01148074063a42e00040314005803e000c00280010026064490b8de91bca) (q (ReplayFast.packedGroup 6 0xc00e8007001200b41f4801b0ae2076403c402d806a00b4001801d000e0fa401d4035803a000c00d80070072012c1fe8219006223c40088190805b00ac016801f003a00240dc801b24ce290c01a83fd03ae0dc423f8e1911de34ca01ac003003a001c00f8dc0805b00741df8003003a001c00f8dc68057000c00e8007007200c4050401d803a00ac1f4803109ae014400ec01d00560fa4018801f0081007601583e90062000c00e805100720caa00ec003003600c400f8c8703ba0072015c02d005600d4521803100a231bc02ccae7032100d6016802b0062007c52180dc805700b4015805109760f8400d8031003e000c643801d0bde42ac01a8cc4805b006c018801f00b24e8c65085ef00590166004801b0062326c2f78a7119550146a0e801a805b041403140058036000c1fe8b8324ce0012015c031000600e4641401b8056006c000803119d6000c0038df28057006c015802d00a20004001800700a62a046f440518056006c028802c80270004009803a80a3000c003805300020efc289853b002649c2016c0030056001c00d8001003e372a015c01b0062000400f8cc30056338403b801b006200040158ce1003e00c40008cc321b61e443d787931db2000c00e80970a0a10a41f18c7f1dea06ec67391df214e33bc0908369011632d2015c031003600b40c7801f00620004661853b21b62e8c3c88ce70f5e00aa016c01b003e000c00e80310002330c56680a319de19840798ce680370fa400f802d00b2006c5aa82648077144c028840880370164016801b07d2144c01d927080b300b400d8059003e01a67b58dc480b300b400d801f0a260fa4315402d803600c400f80030a2600b470d90b0805b007c001802d000e006c1f480310083474c65e402d803600b40018031003e4cdc858402d80360fa48f787ad203a000c003851300823d4200dc003003600e46b18031000600e45aa80a080370fa40188003000e006c016832b000600c400383e9242e2b0402c8cae805b01a40188003000e00b2036c0b7208d01a6001809701ea01b434e8069178901b6001809700de0f84001821501ea0084248813b20f20064115825d11f501a627794012151018e1f08003000e00c485593a319d1006e00180070062007c643801b0006001c018801f156632a402cc00301ea025c000835d00da04e4013c05f1789006e001801b007a025c00f800700623304559800101ea4024079813b016e4a0c0e28ee9197e073c662927f0c9e1a944b7401b8006001c00f80311982025c1dc801b27a632fc02c8cbd25721eac3cc9075004e32da02cc003000e00c400f807e80a7000400180391ac900ee29b81f8804703940114031806200ec02980750002007c12f403180b200ec02980310002007c6f780631b950166029803b00124e8c0008dd68077014c018818307d601d400f8003007602740348b5503b2144c02c826480d300ec029803107d6007c8e98dc480b30ed4254403b80a60164168803a80b300c4289805300620fac00f862a80a701ec018818307d6499c00f80690bde474c0298f8b16fa3d440908059177e37f2020c3e121560102034c003006200240c183eb0002007c8e980531f1638cc7a8803d024201640108dfd059a204c907837507ae18f2029c03107d6040403a851326723d443d6901d0083048c09080030012060c000801f0082149c029803d00d22b9c34e8a7123fa2ab40bc8d33033e1ea40aa406980060084933801f06aa2d3c23f82cd014e41cc0d4916f2041014e00f8df915ce349a020d267003e11e49d18b791bf2349c8b784cc806300c40208053064e01444be405380f60106018801f07d62c1c9338d59008235f40478d8500a63d446b48121024e021426682f1052201a2047c031003e35640208d7d07d6141470e8f51010a04846b4921b2675010600f83eb0002360c02583e121564e8c6c28d7f09fe10343d58eb50ee235a40209231010900c600f8003003a01d401885710312007c001801d012e17bc7738009003e000c49e83b51bf101ee1f58075012100c600f8003003a01d403d897d0f5a1e3c5f68031003e000400483eb1c9638e470e8e0301f634c2018c97d0f5a40741f58031242a37ec03984250a6e04840629146806325f43d6901d003e000c00e8097000201cc701812106ba2dcc34e8a71011600c455681191cb101ee03a80a900f62d5400f80030312007203dc08f003e000c00e809707d601ec066852112ae3d4409080f516da01ba066c07b003e000c00e83690be2025c1f5926700023d4409091bd011607c45a7905915d5023e04783eb151247bc90a8ab50a6e1eb4212812124e60316556801f0006007404b80f5063a01ba047c3eb0146023c20687ab0ee2007c001801d012e01d401080f500de0854062835d155a2b9c58794110256076a062c19b071e12449188d16811f007c001801d012e13bc0478952817349fc0e240a9803e000c00e807501522bfc25d801f000600741f580b90a0a3d4419881271f822b8c03640b9803e000c00e8b7d00da37f2054c07508f2146c05493a307c2007c001801d012e00241dc932901c624fc0a9864f1c7502a600f8003003a025c1b48b768147000c00f90490039006e00f8003003632e2050c01f000635640038c8680ff2acc079406f803e01bc001407b803e141427c8e46800b) (ReplayFast.packedGroup 6 0x1c940a48eb51f9608cc115826f0032074c02e8e9e809f4c540a98429262a06642f7943b019a115c027405f808a05f40638ee7031204b40a8815300e250ec0714045818e0114967820b025a407ca1d812701c501162b88045025a14e43038199085214ec04b8944808b04e42b885bf00be0f0c0a984290a7601144d291951345017e09c835d0042025c032805f02b101de03c914d02a5009e05d92670006009c87f807707be4adc04580a30052031c084933b08e6049c1009213011e0284395850707f23b6424d8679017101de1fb85bf0ae2031c03b820b0dfa407c38d81271d6a3f2c1198139004a03ec587822b045a063c0de4077818e16fc87f819907be04e42b880fb08ae4cec0298fd70c9e141c4d9852107f202045f781e113710116a1d8456804f499c01380c7008a42fc03b4045808a03b40388109804a42fc0458467021503b685f80a280e30de41fb8473024e484c7a487251d6a1cf42e18fca808b04e41ae80250b7e03d404b8071039e022c032805e804f0094013820b033a407c0348127219e031c26680c4804f00942df804500f201a401340458ae216fc2a880c7027201141e081992876115c4d393eb172502ee93380030b7e02ec0a580ed1e5a018a076c185017f0084013c0f5012e031c1ae813900ca009a05dd267018e02ec85f8164817706142b880bb00c600a4105819d1daa01bc38d943b07be3ad406b933b221a058c7eb81610c9e020205dc35d004a061407a809721760194a088bc500de05840a184ef21a611bc23b931d01ad02e61ef8bef0b79020601290cf07be020c0af8c2f0c2e16e42de81d50456511c12e89d503ca27ba033ceb51d6202042d7810880c31c44153404f88e6013a02cc1890295000e00180b900b2043ca0e813080b302e400180bb0072026c033813b07ee499c0b3816d07c226dc0fb80bf022a13ec0308059016d02fe23c851b281a3de205dc0b90ae2000c9338189027617bc05d80b5020a050205cc003017201241e180c9017e024496781308193069489040bf87ee02d40be820b259e47240a181a11d96038a05cc0030172014404881b10262436c3ca878d000a1e943b883e121564e8c07e852702ae193c35284fb24621b6c04286791ffd02e600180670b7e499c05c815301460f0c1f081b921b61e543c687a50ee242ac9d1805302aa193c35284fb24621b6c066867920a24b9c87b9397146502e609d85bf01ea025c94180b5019200340be8097007a402409d80f52506015401080b901da4dc405f801902b502e62df864f020a1a9427d895904ce02e44b7417d831204da0adc17d162e441a076c435012e00f480483e1027603d4941817d0012129c2dd85bd04ba2afa006c13b01ea025c9418055004246fc1dc8405089600344ba80bf09420dc2064c0a10292056c29d864f21b6069c3ca807b01671c4401e80b2816b2dcc06340559e264e5c06040039f5e01541ee843307ee02d402481a52392043c60b8db90006045205ac055021e019e01c804a80ab3ebc933903507ee015402483c100ce0244073820b23924e8c064815680cf10cc6dc80b501da019c04490d902fa063c277806081db10cc1ee8c1702ea03b202ad2671fb214dc1ee805500a202440b781c1215606ac07e4055886616fc02a819901d9015602a818a83730f8403c93170aa21e8438890ab054e014a0d8c131229a070202ac097018601520d7cb89262d06ae32781a6835306bc15c41a7a07a479498b4003800607ba068c00301a1069600185528347000c1be41a18006493a0cfc003151d066e0018e868333000c548418f80062ba20c2c003174d031e00180c68303000c6cc417f80062ed20bec003177905de0018bb682eb000c5d5417380062c420b8c003157505b60018dc282d7000c6f041698006376a0b3c003167105960018e7a82c7000c73f4161800639e20adc0031d09055e0018d9482ab000c62a4153800630f20a8c0031c61052e0018e3c8293000c71f41418006391209bc0031c8104c60018d7a825f000c65d412d80062dea095c0031c85047e0018e82823b000c62c411b800639f208cc0031d1504560018ddc821f000c6ae410b8006351207ec0031b3503be0018d9281c7000c69440e1800631da06ec0031a8d036e0018d4281af000c6a040d380063522066c00317f103160018d34816f000c68540a98006377a051c00318ad02860018e808123000c6cb408f80063a22045c003176101fe0018e6080f7000c72e40798006312203bc0031cbd01be0018e5a80db000c6e7406980062e42031c00318a5014e0018c5a80a3000c606404b8006307a020c00319b100ee0018c8a806b000c66a40318006335a016c00319a500ae0018cc6803f000c5f1401d8006336a00dc0031939004e0a68a56801304ec0364005800600e46ae400380120074001801b000e004c0028001154637a200ec0030036001c01c8013000a000400f8da1275e360a00dc01f006200140008cc30492004e00480050062000400d8ca500a60efc009401b803615c492b8002801300140188001003e000c66180071b950016001801d000e00d4004800503ae07dc289802b07d2083c00d4005805a000c00d8009076a007401b80d9000900b6015802d00060074003821c806b00ac001801d005a001c01c8326805700ac00f802d0006007400380688013)))) (q (q (ReplayFast.packedGroup 6 0xf0402183fd048a44e408a8d71006613c42b490e313260ebc33c81c3017a107c2108a9f06260a3c103404f82da4b14022cab9016d00ce1fe8043258628ac4028d7103d21bda00bc10d1fb240d47d78543078240941fe9138801b04a41a440038002000c0b580c70006000400b817702fe0114026811b001a047485f819b1e8e049c019404d821a3ef42198fd90276022402640458002000c0b580030002003408e812b00ea3cb2006c003000205fc0bb801700ea00e400690ff073e02fa006c03902fe05dc05f8039025603d404b817701e604ec9418119020a17bc0cd90db0a76193c00680b30f2900cea1d80dc805300e40aa40238272487a00bc003002e00040c04017808a008c00080170006037408d80330239008e02280290002005c1ef800301ba046c02b80231d6e01fc1d98e2f07f229b4980404580520004001817702fe02e2019c0e90a121d62014c001002e00a400180dd0256048c0398eb70e5601fc76c88f72746046a014c001002e000c06e8f37023d005e00b80010052000c08e8e27023500a6014804e802f013c000804500b21214001811b035a01fc01983f102520e8c0a1801680b30114027800100af000c08f811b09d61f1403f84251f49013e000804f000604ac08e8a95226a046c38e92730d3a031a027c0450002000c0958a8102350116000800300ea04d4589847f22de36d401080a702ee031c12382f5218a10b481f8617154a2ab2014c3dd004a10cc09a80a706022a1497340238006037400185091d6e389403f8755004644aa00bd48b018d004e01480c68007000c0228013002e013c02b805900420e0c0538133218a04cc053926715ce0bc498e92d910262cf425f833d020501660b480b71e6e3adc08a93a300d9015e0098190802f004c00b804a809f2a04022c0450026499c0b68167017205a2022c0170026017c2df8075009605b404e859b018602a4047806c802f000c00b801307ee03a47ae8143028a3b2c05b40178026017c08780131c4e05a2009c01300ea011400b8f2d00060fdc07480e3028a3d7200bc0170006004c07483f70ea500a61788133162608bc0078056802f0114001801301d20fdc03a80290ae206240a5850900e2005c07140298052389c0a5913302c9005e03a85710312052c00b8149090a4c740634049819e024a022c003002603a402283f7217e012481a83c1162a3d749d1804f028a036a024c3f70006004c024926700be01d401280c700af029c98e92d905ea04cc1788487047e26d49b7822f056e0632024c0e91c4e02b47ae40458092004e02b80450026000c1fb807500ce01648e787251d6a3ac47a1926700ea01ac0c4812d0bde0194063406b8312038a033d0bf00af0114009807502fa059400191cf0e4a3ad41fb8eb11e86499c08480c6808b004c03a8189008a004c09b80538bde29c40634045802642fc045803d9632031a009c9af24ce004c03380530ae2000c03a85bf008a2a040318185007a14ec83f81210246035c0638021014e1114587931d099a431440983750352040c1488699041a0b72022c01300a626bc93380670ae2000c02f83f700ea16fc0968153029600f48e787251d6a3ac47a180e30042029c2228375018e2c3c1788133263a43140d481170e8a040a009c06700a64e8c080800300be149c022853b20fe0f842b885bf0242048c063869d15ce2ab425a80db01a63b841eb84fd0025011602f85270ae2000c03a85bf0292050427e814f008a193c352805704c608b487b8a57139a26547a2406780a601d4933807d018e02ec03380a7026601dc01084cd05e2204c148914b00d6034205dc053018e01f42b883b924ce04fc53881b9155a26bc58780bb086a03e205dcb0f157e098c12e911880fb01a48a6812c80a7499c00183f7021a01f402980bb0332018c06391cf0e4a3ad47588f43099a033205dc3df24ce16fc7d283b3007a38bc21780d9001630ba056c14501ad002e1ef92670015014e03e83df0ae2000c02f807502de013c066814502024e8c0298fd70a4e05e428a864f139101f60568067021a499c03e8069099a031a03ed3170f461cdc75c823325b2031a033c00307ee01f4062806f024a0514239921300ce1c9203ec003035e4c5c03e80d6815b499c2b8903507823854056806901732dfc06340ad800606bc2a893170f42040438882a701a502461e088e6811f4c5c03ed469239d01c6092807c80cf3ac4976806680cb04cc5df405f8306000e03a8002808b1b140224009812e002202ed2670159009e28f802680ab3b9402a40578976015a027cdb901cd01162df81b2804f17b42c640138c9e1a940094003804e043c0138003008a02440c490bf0261011607783f7008a0144105901f23920484093814304a6031a022c0ef0042011409884290a760e143cb8fb5018e2c3c0398121024e021405382f1263a204c4da80d50205011693381730b7e0f7c02281c10cd2002e0af800a808b0f7c98b85510f421c44063933b054e03f2013c00307ee009c01c809b008a013c01c8169009602a40b6908d1fba1e3c090812703223de405b924708d640da027c0a902ce07d40634045807216fc2b88169034a0114025901f024e031c07d80b6808b15c41e080c8804f000c1fb92670176009c022805f02fa17bc063835d009e00a40c4812d161e50ec07192130402) (q (ReplayFast.packedGroup 6 0x4440018007078200740068477001e000401f801f206a0104095813702a2025409d80ab05a603949418140801b000c0078001007e003400380e31ed2000c0008111007d003e0018001007e003c0888022801f000c003838307860074000803f07c2499c00c8021012a003a00cc0030706007400c801a8047000c000800d000e007c06e810b01e20312010c00307fa4aa440281e906dd004e009801b8006000400d8044803b000c00e800d01b60084955801902ad00860018175000200fc9338007002d00760018001023e00fc003801f0e4a1e6400e80a115f2044403d401d8002014c01f401b8006048c003801f08ee3fac0a380ea801f12ec0018001001a003a009c003001a013a004c00900050036063800d20ce00fa006c0c70846000a004c05907de05da001c009001a0004001400d8036003402b801324ce0024219813b003a009c1e181010191007602b8013003610cc01d8001006600ac004801d0d4a04140108023031217bc3279397078628ca011c02100ae004c00d8433003a041401584fb000200cc35283e10012026c023894112ba164c25385bc8043015c009800103264d3c116401b80ae004c1f0800d000200cc0159267007a002400d804d027600ec6e68189003a15c432786a500aa0f0c519814d1e2e2522006c0570026006c063800d009200d2006c0c701fe0084018802b00ae004c01a8179028e048c09f88ea8007003400a80210026008c00a80310ae2007c074802900760f0c42188e700064c32014c571002a007c014810d0866260477e91ad0416000c48f4029802a00c400f80e90ae202441fc8208804700340098023003606247d7803a803f012c0058051003e14ac0168199033e031c5bf8001023a002c02880150052031c051802d003e054c1e190db0f1a1e648a98079155a252c87a9130803f002400f401580ae005405a8012802b100400a839d007d00567c880152001008604e8021013100de0108038805300a40aa8021800e0022006c48d007d002e0218009006e00841c0800b018e060c02d8433085e10dc01f8251045a0bcc88a800c80b700840048037000e002c0b38001007e0f84216843507022ab453884db00b6149c37f872f036e15340588aa480b70f8421a838109b629c4556869d027e12d41eb90251c322a9402380b1014a0c5418b832f02260d6c81140438096010c0164059a2f601a2021c0010332007c0c1804307fa0162020c001007605b4063926702560fbc0a880411646003a02cc05d0221010601d8057077e052a005c0010015000e00181a2807b000c0b8403b800604ba01ac00301c100ce00180408063000c01d402b800600d2011c0030061007e001801e803b000c00e401b8006006a005c0c70006002400382eb1296059c93380f9027e00ca002c009000e0012004c0030036000c0048001001605c401e4009800604bc0c480030046000c09780090006060c063802b024603845388a831d96469c28c402b8006436c06387950e2214ec2b880010082060c0808aad003a3b840d18515207a00ac9d1813f0a4e26ca004c0030076025c004801d000200b4063835d1dce1a7409e8b7323fa488499f80ae8013000c01d800302e2008c28f800880af1234016404f81ba0fbc062403f8006002a016c003004700040054013800600b2006c1b50c2d002e0068033007e004c063800d008200cc011803f01c2013c016803b0a1242fc018800b0056154402b8425238e10c43e180610039015e006803f007603840168023018e00cc85f80310a120104027800b005615441ef80252722279453984310a523f5c0d18a4e8017499c0b8800b0cd1013e016803b0a12007c8e787290e561c7c7d68ed9205a4b6c977802b006a10941fc926702e21e0201fc00d007e00cc0b8943b018d00fe0068033004600fc9338171017d00fe00f802d01c2049c933817107be031c09c90bf0062082c2188fd7003a068c28389b31356148404083c0804700fc006812f009e008c016404f801a00b4019926702e202fc77a8035025e007c0c493cb0ae200ac1e181f3018d00fe006802d01c2049c7ee812e8067003400d4023950200ea006c033001a046c027806f00460fba00cc019007d013e02783fd000e018c0c2926701ae015c83280ef02460f7c08692b702ca082c7f687211f5a3fac0b0808306f63b4c496405781ae001c031814b20ca03bc0918598801b00cc006804f9646031a021c00700ad00360118007001a010c022804f00af04741f78078809f14248e787290e563f7438f8ed9205a03140a8818725dd01160c083ef0381010e0118043000e03340068b3728ca0b940a184991e66422a021c023001a2cdca3282e502861264392872b1d623eb484580850a123fa2007d17b07fa2cdc49694651296044c007833902f60a8c06a80df16524aa451d8ef906ea17bc2db4023818e00661ae8095000e133c496894b04da17bc00c800f245e008c110403f812a133c59b892d010e17bc00a815d011900ce0b48033021e031c094804f0086166c086816724ce011401f84cd00da04543e480b68087043c09485090096027c07491cf0e521cac38f8fad205a010a027c10f150205b2022cb3b22f60ff495b91390cd2120c02d404380da4f7c0cb403382d2031c022804f024e11cc07f80250272059c933803903ea252c0d2821f1322) (ReplayFast.packedGroup 3 0x1e2c00f802f00421094870401b802a006a010c02d07c2000409d8dcd00521a7425b846f004100a6016813b1b9a0f84014803908de12dc9ae80f7292100e60008021806e007c00a801b00420b4c0034035805a10cc01b8397020d000e02c8002802f005c0014007800e07da019d131000500c614380028057001c0fc40298f8e000a013c007008d008e003816c8043001c0b5401d800e05a200dc00702290066003810e8027001c05b400f800e02a2006c00700d900261fe8002800f000c000803f077e000c00385ef099e001c000803f001200341eb805c801b000c00e8001007e0f841b783fd0025001e0018001007e))) (q (ReplayFast.packedGroup 2 0x2428c801309ca003a00bc00b001a05bc0058003004a00c400b400b8036006400591cf003a4aac0098ae7018d002e00d8019200e002a00dc037003e00b409d80350046006c9a3843f0f461c8c0108029084a06540604029802a0e5c000878b006e007c01790e0804300d40118397003610fc01b80150002) (q (ReplayFast.packedGroup 1 0x440634005805a002c0019267001a002400b83e1001e006400280150276001c6e680cb078600cc297802a800f009c0828006801f005c011800b001a) (ReplayFast.packedGroup 0 0x2c0068001007e0014004800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38456 : (runProg 6 (evenMask 217) (s38456,get4 s38456 0) p38456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h74 h82 h85 h104 h108 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u18 (R u6 Z1107 6) 18) 22)
  have u30 := (R u22 (R u18 (R u6 Z1112 6) 18) 22)
  have u54 := (R u22 (R u18 (R u6 Z1114 6) 18) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38456 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z5612 u36 36),Z985,Z985⟩,⟨(R u101 Z1999 101),Z6777,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R Z7693 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4476 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5985 u30 30),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z7067,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3181 u30 30),(R Z7808 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z619,(R Z4766 u8 8),Z619,Z619⟩,⟨Z1533,(R Z6308 u30 30),Z1533,Z1533⟩,⟨Z2444,Z7305,Z2444,Z2444⟩,Z3311⟩,⟨⟨Z776,Z5029,Z776,Z776⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6556,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7449,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1039 u82 82),(R Z5771 u36 36),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u121 Z2106 121),(R Z6823 u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R Z7721 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z406,(R Z4564 u36 36),Z406,Z406⟩,⟨(R u91 Z1380 91),Z6108,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R Z7113 u24 24),Z2356,Z2356⟩,Z3211⟩,⟨⟨Z671,(R Z4797 u8 8),Z671,Z671⟩,⟨(R u27 Z1560 27),Z6336,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7349 u30 30),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3355⟩,⟨⟨Z806,(R Z5134 u56 56),Z806,Z806⟩,⟨Z1796,Z6600,Z1796,Z1796⟩,⟨Z2692,Z7477,Z2692,Z2692⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),(R Z5813 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2179 44),Z6843,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7744 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4648,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1399 27),Z6148,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z7133,Z2392,Z2392⟩,Z3262⟩,⟨⟨(R Z721 u70 70),(R (R Z4867 u8 8) u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1598 91),(R Z6476 u24 24),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2570,(R Z7371 u104 104),Z2570,Z2570⟩,Z3441⟩,⟨⟨Z822,(R Z5188 u56 56),Z822,Z822⟩,⟨(R (R Z1869 u104 104) u108 108),Z6656,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2817,(R Z7643 u24 24),Z2817,Z2817⟩,Z3746⟩⟩,⟨⟨⟨Z185,Z4308,Z185,Z185⟩,⟨Z1236,(R Z5871 u56 56),Z1236,Z1236⟩,⟨(R u44 Z2235 44),Z6872,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3105,(R Z7774 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),Z4724,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),(R Z6252 u30 30),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z7161,Z2427,Z2427⟩,Z3294⟩,⟨⟨Z754,(R (R Z4894 u8 8) u56 56),Z754,Z754⟩,⟨Z1648,(R Z6514 u30 30),Z1648,Z1648⟩,⟨Z2630,(R Z7429 u24 24),Z2630,Z2630⟩,Z3508⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R (R Z5378 u36 36) u56 56),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6739,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u118 Z2886 118),(R (R Z7665 u24 24) u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3980 u8 8),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u18 Z1004 18),Z5690,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6783,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),(R Z7699 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4516 u36 36),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5993,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7073,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u118 Z3193 118),(R Z7814 u104 104),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4776 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1542,Z6313,Z1542,Z1542⟩,⟨(R u44 Z2448 44),(R Z7334 u24 24),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3316⟩,⟨⟨Z781,(R Z5053 u56 56),Z781,Z781⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6566,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2679,Z7455,Z2679,Z2679⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4044 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z5779 u36 36) u56 56),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u44 Z2128 44),(R Z6828 u24 24),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2974 121),(R Z7726 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4580 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1384 91),(R Z6121 u24 24),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,(R Z7118 u30 30),Z2368,Z2368⟩,Z3221⟩,⟨⟨(R u6 Z686 6),(R Z4846 u8 8),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u27 Z1570 27),(R (R Z6449 u24 24) u30 30),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7354 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3375⟩,⟨⟨Z810,(R (R Z5153 u36 36) u56 56),Z810,Z810⟩,⟨Z1813,(R Z6609 u104 104),Z1813,Z1813⟩,⟨Z2698,Z7482,Z2698,Z2698⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨Z1183,(R Z5828 u56 56),Z1183,Z1183⟩,⟨Z2214,(R Z6848 u104 104),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7755,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z512,(R Z4660 u56 56),Z512,Z512⟩,⟨(R u27 Z1403 27),Z6156,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,Z7139,Z2406,Z2406⟩,Z3267⟩,⟨⟨Z729,(R Z4874 u8 8),Z729,Z729⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6489 u24 24),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2581,(R Z7376 u104 104),Z2581,Z2581⟩,Z3447⟩,⟨⟨Z826,Z5295,Z826,Z826⟩,⟨(R u37 Z1880 37),Z6665,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),(R Z7648 u24 24),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3752⟩⟩,⟨⟨⟨Z189,(R Z4408 u56 56),Z189,Z189⟩,⟨Z1246,(R Z5910 u30 30),Z1246,Z1246⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6877,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7785,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4747 u8 8) u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1470 u30 30),(R Z6264 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2432,Z7166,Z2432,Z2432⟩,Z3299⟩,⟨⟨Z759,(R (R Z4899 u8 8) u56 56),Z759,Z759⟩,⟨Z1652,(R Z6518 u30 30),Z1652,Z1652⟩,⟨Z2642,(R Z7434 u30 30),Z2642,Z2642⟩,Z3564⟩,⟨⟨Z936,(R Z5399 u56 56),Z936,Z936⟩,⟨(R u37 Z1961 37),Z6744,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2892,(R Z7676 u24 24),Z2892,Z2892⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4000 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,(R Z5747 u56 56),Z1022,Z1022⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6788,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R Z7704 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,Z4532,Z384,Z384⟩,⟨(R u74 Z1352 74),(R Z6000 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2342,Z7078,Z2342,Z2342⟩,⟨(R u118 Z3198 118),Z7836,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z654,(R Z4783 u8 8),Z654,Z654⟩,⟨Z1549,(R Z6320 u104 104),Z1549,Z1549⟩,⟨(R u44 Z2452 44),(R Z7339 u24 24),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩,⟨⟨Z790,(R Z5078 u36 36),Z790,Z790⟩,⟨Z1760,(R Z6572 u104 104),Z1760,Z1760⟩,⟨Z2684,Z7460,Z2684,Z2684⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z5785 u36 36) u56 56),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2160,(R Z6833 u30 30),Z2160,Z2160⟩,⟨(R u121 Z2978 121),(R Z7733 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4596,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1389 91),(R Z6128 u30 30),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,(R Z7123 u30 30),Z2377,Z2377⟩,Z3245⟩,⟨⟨Z701,(R Z4856 u8 8),Z701,Z701⟩,⟨(R u91 Z1584 91),(R Z6457 u24 24),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z7360,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3384⟩,⟨⟨Z814,(R Z5174 u56 56),Z814,Z814⟩,⟨Z1847,(R Z6616 u104 104),Z1847,Z1847⟩,⟨(R u118 Z2793 118),(R (R Z7633 u24 24) u30 30),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4244,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u85 Z1190 85),(R Z5847 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2221 u108 108),Z6855,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u44 Z3072 44),Z7761,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4680 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1422 91),Z6233,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z7144,Z2412,Z2412⟩,Z3274⟩,⟨⟨Z739,(R Z4880 u8 8),Z739,Z739⟩,⟨Z1636,(R Z6497 u30 30),Z1636,Z1636⟩,⟨Z2600,Z7387,Z2600,Z2600⟩,Z3465⟩,⟨⟨Z830,Z5333,Z830,Z830⟩,⟨(R u101 Z1890 101),Z6684,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2839,(R Z7654 u24 24),Z2839,Z2839⟩,Z3757⟩⟩,⟨⟨⟨Z193,(R Z4432 u36 36),Z193,Z193⟩,⟨(R Z1250 u86 86),Z5965,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u37 Z2278 37),(R Z7057 u30 30),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),Z7790,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4756 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1481 85),Z6280,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2436 44),(R Z7295 u24 24),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3303⟩,⟨⟨Z765,(R Z4903 u8 8),Z765,Z765⟩,⟨Z1656,(R Z6528 u30 30),Z1656,Z1656⟩,⟨Z2647,(R Z7439 u30 30),Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u91 Z964 91),(R Z5412 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1971 37),(R Z6767 u24 24),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u118 Z2900 118),(R Z7681 u24 24),(R u118 Z2900 118),(R u118 Z2900 118)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u8 8) u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,(R (R Z5757 u36 36) u56 56),Z1034,Z1034⟩,⟨(R u121 Z2093 121),(R (R Z6818 u24 24) u30 30),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R (R Z7710 u30 30) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4548,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u27 Z1369 27),Z6012,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2351 u38 38),(R Z7108 u24 24),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u118 Z3202 118),Z7851,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4790 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1553,Z6329,Z1553,Z1553⟩,⟨Z2464,(R Z7344 u30 30),Z2464,Z2464⟩,Z3341⟩,⟨⟨(R Z801 u8 8),(R Z5084 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1786 u36 36),Z6588,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2688,(R Z7466 u104 104),Z2688,Z2688⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1170 u21 21) u24 24),Z5799,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2164 u108 108),(R Z6838 u30 30),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2982 121),Z7739,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4624,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1393 91),(R Z6137 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2381,Z7128,Z2381,Z2381⟩,Z3257⟩,⟨⟨(R u74 Z709 74),(R (R Z4861 u8 8) u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1591 91),(R (R Z6464 u24 24) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2551 18),Z7365,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3403⟩,⟨⟨Z818,Z5180,Z818,Z818⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6625 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u118 (R (R Z2802 u86 86) u117 117) 118),(R (R Z7638 u24 24) u30 30),(R u118 (R (R Z2802 u86 86) u117 117) 118),(R u118 (R (R Z2802 u86 86) u117 117) 118)⟩,Z3729⟩⟩,⟨⟨⟨Z178,Z4288,Z178,Z178⟩,⟨Z1232,Z5861,Z1232,Z1232⟩,⟨(R u44 Z2227 44),(R Z6861 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3100,Z7768,Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),Z4704,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z6247 u24 24),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,(R Z7150 u104 104),Z2417,Z2417⟩,Z3283⟩,⟨⟨Z749,(R Z4886 u8 8),Z749,Z749⟩,⟨Z1643,(R (R Z6504 u30 30) u104 104),Z1643,Z1643⟩,⟨Z2621,(R Z7424 u24 24),Z2621,Z2621⟩,Z3472⟩,⟨⟨(R u18 Z887 18),(R Z5369 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 Z1898 101),Z6733,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2854 u117 117),(R Z7659 u24 24),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4460,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1254,Z5970,Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z7062,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R Z7803 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z605 74),(R Z4761 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1496,(R Z6301 u24 24),Z1496,Z1496⟩,⟨(R u44 Z2440 44),(R Z7299 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3307⟩,⟨⟨Z772,(R Z5018 u36 36),Z772,Z772⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6536,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,Z7444,Z2662,Z2662⟩,Z3589⟩,⟨⟨(R u91 Z977 91),Z5561,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1995 101),(R Z6771 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),(R Z7688 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R Z5634 u56 56),Z989,Z989⟩,⟨(R u101 Z2000 101),Z6778,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R Z7695 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,Z4488,Z334,Z334⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5986 u30 30),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z7070 u24 24),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u118 Z3186 118),(R Z7810 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z621,(R Z4767 u8 8),Z621,Z621⟩,⟨Z1536,Z6309,Z1536,Z1536⟩,⟨Z2445,Z7306,Z2445,Z2445⟩,Z3312⟩,⟨⟨Z777,Z5033,Z777,Z777⟩,⟨Z1712,Z6561,Z1712,Z1712⟩,⟨Z2675,Z7451,Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,(R Z5773 u36 36),Z1040,Z1040⟩,⟨Z2112,(R Z6824 u24 24),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R Z7722 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4568 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1381 91),Z6109,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R Z7114 u24 24),Z2358,Z2358⟩,Z3214⟩,⟨⟨(R u6 Z673 6),(R (R Z4816 u8 8) u36 36),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1564 27),Z6341,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7351 u30 30),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3359⟩,⟨⟨Z807,(R Z5148 u36 36),Z807,Z807⟩,⟨Z1797,(R Z6605 u104 104),Z1797,Z1797⟩,⟨Z2693,Z7478,Z2693,Z2693⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1178 85),Z5818,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2207,Z6844,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7746 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4652,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1400 27),Z6149,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z7135,Z2401,Z2401⟩,Z3263⟩,⟨⟨Z724,(R Z4869 u8 8),Z724,Z724⟩,⟨Z1606,(R Z6480 u24 24),Z1606,Z1606⟩,⟨(R u118 Z2573 118),(R Z7372 u104 104),(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3443⟩,⟨⟨Z823,(R Z5189 u56 56),Z823,Z823⟩,⟨(R (R Z1870 u104 104) u108 108),Z6657,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2819,(R (R Z7644 u24 24) u104 104),Z2819,Z2819⟩,Z3747⟩⟩,⟨⟨⟨Z186,Z4380,Z186,Z186⟩,⟨Z1237,Z5874,Z1237,Z1237⟩,⟨(R u44 Z2236 44),Z6873,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3106 57),(R Z7775 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z560,Z4728,Z560,Z560⟩,⟨Z1446,Z6256,Z1446,Z1446⟩,⟨Z2429,Z7162,Z2429,Z2429⟩,Z3295⟩,⟨⟨Z755,(R Z4895 u8 8),Z755,Z755⟩,⟨Z1649,(R Z6515 u30 30),Z1649,Z1649⟩,⟨Z2632,(R Z7430 u24 24),Z2632,Z2632⟩,Z3539⟩,⟨⟨(R u18 Z898 18),(R Z5379 u36 36),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1958,(R Z6740 u104 104),Z1958,Z1958⟩,⟨(R u118 Z2887 118),(R (R Z7666 u24 24) u104 104),(R u118 Z2887 118),(R u118 Z2887 118)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3984 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1005 18),(R Z5703 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6784,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),(R Z7700 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4520,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1307,Z5996,Z1307,Z1307⟩,⟨Z2325,(R Z7074 u104 104),Z2325,Z2325⟩,⟨Z3194,(R Z7817 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z643 u5 5),(R Z4777 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1545,Z6316,Z1545,Z1545⟩,⟨Z2449,(R (R Z7335 u24 24) u104 104),Z2449,Z2449⟩,Z3317⟩,⟨⟨Z783,Z5065,Z783,Z783⟩,⟨Z1749,Z6568,Z1749,Z1749⟩,⟨Z2680,Z7456,Z2680,Z2680⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4048 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R Z5780 u36 36),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨Z2148,(R Z6829 u30 30),Z2148,Z2148⟩,⟨(R u121 Z2975 121),(R Z7728 u30 30),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4584 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z6124 u24 24),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2369,(R Z7119 u30 30),Z2369,Z2369⟩,Z3233⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z4847 u8 8),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u27 Z1571 27),(R (R Z6450 u24 24) u30 30),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z7356,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3376⟩,⟨⟨Z811,(R Z5154 u36 36),Z811,Z811⟩,⟨Z1814,(R Z6612 u104 104),Z1814,Z1814⟩,⟨Z2699,Z7484,Z2699,Z2699⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4216 u36 36),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1184,Z5840,Z1184,Z1184⟩,⟨(R Z2217 u108 108),Z6850,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7757,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4664,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),Z6161,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,Z7140,Z2407,Z2407⟩,Z3268⟩,⟨⟨Z731,(R Z4876 u8 8),Z731,Z731⟩,⟨(R Z1629 u30 30),(R Z6490 u24 24),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u118 Z2584 118),Z7383,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3456⟩,⟨⟨Z827,Z5296,Z827,Z827⟩,⟨(R u37 Z1885 37),Z6669,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),(R Z7650 u24 24),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3753⟩⟩,⟨⟨⟨Z190,Z4412,Z190,Z190⟩,⟨Z1247,Z5930,Z1247,Z1247⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6883,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z7786,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4751 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u85 Z1475 85),Z6269,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2433,Z7168,Z2433,Z2433⟩,Z3300⟩,⟨⟨Z760,(R (R Z4900 u8 8) u56 56),Z760,Z760⟩,⟨Z1653,(R Z6520 u30 30),Z1653,Z1653⟩,⟨Z2644,(R Z7435 u30 30),Z2644,Z2644⟩,Z3566⟩,⟨⟨(R u27 Z941 27),Z5401,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),Z6746,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,(R Z7677 u24 24),Z2894,Z2894⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4003 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5748 u56 56),Z1025,Z1025⟩,⟨(R u57 Z2067 57),Z6789,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R (R Z7706 u30 30) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z385,Z4536,Z385,Z385⟩,⟨(R Z1355 u82 82),Z6005,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,⟨(R u118 Z3199 118),Z7838,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z656,(R Z4786 u8 8),Z656,Z656⟩,⟨(R Z1550 u86 86),Z6325,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2453 44),(R Z7341 u24 24),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3327⟩,⟨⟨Z793,Z5081,Z793,Z793⟩,⟨Z1761,Z6577,Z1761,Z1761⟩,⟨Z2685,(R Z7462 u104 104),Z2685,Z2685⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5787 u36 36),Z1148,Z1148⟩,⟨(R u74 Z2161 74),(R Z6834 u30 30),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2979 121),Z7735,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4608 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1390 91),Z6132,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,(R Z7124 u30 30),Z2378,Z2378⟩,Z3246⟩,⟨⟨(R u74 Z703 74),(R Z4857 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1585 91),(R Z6459 u24 24),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z7361,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩,⟨⟨Z815,Z5175,Z815,Z815⟩,⟨Z1848,(R Z6621 u104 104),Z1848,Z1848⟩,⟨(R u118 Z2796 118),(R (R Z7634 u24 24) u30 30),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3694⟩⟩,⟨⟨⟨Z172,Z4252,Z172,Z172⟩,⟨Z1193,(R Z5848 u56 56),Z1193,Z1193⟩,⟨Z2222,(R Z6857 u104 104),Z2222,Z2222⟩,⟨Z3074,Z7762,Z3074,Z3074⟩⟩,⟨⟨(R u27 Z531 27),Z4688,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z6234,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R Z7146 u104 104),Z2414,Z2414⟩,Z3276⟩,⟨⟨Z742,(R Z4882 u8 8),Z742,Z742⟩,⟨Z1640,(R Z6500 u30 30),Z1640,Z1640⟩,⟨Z2604,Z7388,Z2604,Z2604⟩,Z3467⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5342 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1891 101),Z6688,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,(R Z7655 u24 24),Z2841,Z2841⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4444,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1251 u86 86),Z5966,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u37 Z2285 37),Z7058,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),Z7792,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z596,(R (R Z4758 u8 8) u36 36),Z596,Z596⟩,⟨(R u85 Z1482 85),Z6285,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2437,(R Z7296 u30 30),Z2437,Z2437⟩,Z3304⟩,⟨⟨Z768,Z4918,Z768,Z768⟩,⟨Z1657,(R Z6529 u30 30),Z1657,Z1657⟩,⟨Z2649,(R Z7440 u30 30),Z2649,Z2649⟩,Z3577⟩,⟨⟨(R u91 Z967 91),(R Z5413 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1972 37),(R Z6768 u30 30),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2903,(R Z7683 u24 24),Z2903,Z2903⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,(R Z5761 u36 36),Z1035,Z1035⟩,⟨(R u121 Z2096 121),(R Z6819 u24 24),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),(R (R Z7711 u30 30) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4552,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1377 27),Z6016,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R Z7109 u24 24),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3203⟩,⟨⟨(R Z668 u69 69),(R Z4792 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1554 27),Z6333,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,(R (R Z7345 u30 30) u104 104),Z2465,Z2465⟩,Z3351⟩,⟨⟨(R Z802 u8 8),Z5085,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1787 u36 36),Z6593,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2689,(R Z7467 u104 104),Z2689,Z2689⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),(R Z5807 u56 56),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2170,Z6839,Z2170,Z2170⟩,⟨Z2999,Z7740,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z504 74),(R Z4636 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1395 27),(R Z6140 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R Z7129 u104 104),Z2382,Z2382⟩,Z3258⟩,⟨⟨(R u74 Z710 74),(R (R Z4863 u8 8) u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1592 91),(R Z6469 u24 24),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2557 18),Z7366,(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3405⟩,⟨⟨Z819,(R Z5183 u56 56),Z819,Z819⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6626 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u118 (R (R Z2803 u86 86) u117 117) 118),(R (R Z7639 u24 24) u30 30),(R u118 (R (R Z2803 u86 86) u117 117) 118),(R u118 (R (R Z2803 u86 86) u117 117) 118)⟩,Z3742⟩⟩,⟨⟨⟨Z181,Z4292,Z181,Z181⟩,⟨Z1233,(R Z5864 u56 56),Z1233,Z1233⟩,⟨(R u44 Z2229 44),(R Z6862 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3101 u108 108),(R Z7770 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4712 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z6248 u24 24),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R Z7151 u104 104),Z2418,Z2418⟩,(R Z3285 u56 56)⟩,⟨⟨Z751,(R Z4887 u8 8),Z751,Z751⟩,⟨Z1645,(R Z6509 u30 30),Z1645,Z1645⟩,⟨Z2623,(R Z7425 u24 24),Z2623,Z2623⟩,Z3475⟩,⟨⟨(R u22 (R u18 Z888 18) 22),(R Z5375 u36 36),(R u22 (R u18 Z888 18) 22),(R u22 (R u18 Z888 18) 22)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z6736 u24 24),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R Z2855 u117 117),(R (R Z7661 u24 24) u104 104),(R Z2855 u117 117),(R Z2855 u117 117)⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4464,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5972,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z7063,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3170,(R Z7804 u104 104),Z3170,Z3170⟩⟩,⟨⟨Z608,(R Z4762 u8 8),Z608,Z608⟩,⟨Z1527,(R Z6304 u24 24),Z1527,Z1527⟩,⟨(R u44 Z2441 44),Z7301,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3308⟩,⟨⟨Z773,Z5021,Z773,Z773⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6540 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7445 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3591⟩,⟨⟨(R u91 Z979 91),(R Z5562 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1996 101),Z6773,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),(R (R Z7689 u30 30) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z992 18),(R Z5676 u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z2009 u104 104),(R Z6781 u24 24),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2936 121),(R Z7696 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z335,(R Z4500 u56 56),Z335,Z335⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5988 u30 30),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z7071 u30 30),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,(R Z7811 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z639 u5 5),(R Z4768 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1538,Z6311,Z1538,Z1538⟩,⟨(R u44 Z2446 44),(R (R Z7332 u24 24) u30 30),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3314⟩,⟨⟨Z778,(R Z5038 u56 56),Z778,Z778⟩,⟨(R (R Z1733 u36 36) u38 38),Z6562,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2676,Z7452,Z2676,Z2676⟩,Z3614⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1041 u82 82),(R Z5774 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2117,(R Z6825 u24 24),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R Z7723 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4572 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1382 91),Z6110,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,(R Z7116 u24 24),Z2361,Z2361⟩,Z3219⟩,⟨⟨Z675,(R (R Z4828 u8 8) u36 36),Z675,Z675⟩,⟨(R u27 Z1565 27),Z6344,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u104 104),(R Z7352 u30 30),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3372⟩,⟨⟨Z808,(R Z5151 u36 36),Z808,Z808⟩,⟨Z1811,(R Z6606 u104 104),Z1811,Z1811⟩,⟨Z2695,Z7479,Z2695,Z2695⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R Z5819 u56 56),Z1180,Z1180⟩,⟨Z2209,Z6846,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7747 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4656,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1401 27),Z6153,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z7136,Z2403,Z2403⟩,Z3264⟩,⟨⟨Z726,(R Z4870 u8 8),Z726,Z726⟩,⟨Z1625,(R Z6485 u24 24),Z1625,Z1625⟩,⟨(R u118 Z2578 118),(R Z7373 u104 104),(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3445⟩,⟨⟨Z824,(R Z5281 u56 56),Z824,Z824⟩,⟨(R u37 Z1878 37),Z6658,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2821,(R Z7646 u24 24),Z2821,Z2821⟩,Z3749⟩⟩,⟨⟨⟨Z187,(R Z4384 u36 36),Z187,Z187⟩,⟨Z1244,Z5882,Z1244,Z1244⟩,⟨(R u44 Z2239 44),Z6874,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3110 57),Z7782,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨Z1447,Z6260,Z1447,Z1447⟩,⟨Z2430,Z7163,Z2430,Z2430⟩,Z3297⟩,⟨⟨Z757,(R Z4897 u8 8),Z757,Z757⟩,⟨Z1650,(R Z6516 u30 30),Z1650,Z1650⟩,⟨Z2639,(R Z7432 u24 24),Z2639,Z2639⟩,Z3542⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R Z5386 u56 56),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,⟨(R u37 Z1959 37),Z6742,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u118 Z2889 118),(R Z7673 u24 24),(R u118 Z2889 118),(R u118 Z2889 118)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),(R (R Z5713 u36 36) u56 56),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6785 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R Z7701 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4524,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5997 u104 104),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2329,Z7076,Z2329,Z2329⟩,⟨(R u118 Z3195 118),Z7833,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4781 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1547 u86 86),(R Z6317 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2450,(R Z7337 u24 24),Z2450,Z2450⟩,Z3319⟩,⟨⟨Z784,Z5066,Z784,Z784⟩,⟨Z1752,(R Z6569 u104 104),Z1752,Z1752⟩,⟨Z2681,Z7457,Z2681,Z2681⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R Z5783 u36 36) u56 56),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u74 Z2150 74),(R Z6830 u30 30),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2976 121),(R Z7729 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4588 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R Z6125 u30 30),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,(R (R Z7120 u30 30) u104 104),Z2371,Z2371⟩,Z3234⟩,⟨⟨(R u74 Z698 74),(R (R Z4849 u8 8) u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1572 27),(R (R Z6452 u24 24) u30 30),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2499 57),Z7357,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3380⟩,⟨⟨Z812,Z5165,Z812,Z812⟩,⟨Z1815,(R Z6613 u104 104),Z1815,Z1815⟩,⟨(R u37 Z2714 37),Z7485,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4228,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u85 Z1186 85),(R Z5843 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2219 u108 108),Z6851,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3052,Z7758,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1420,Z6164,Z1420,Z1420⟩,⟨Z2408,Z7141,Z2408,Z2408⟩,Z3270⟩,⟨⟨Z732,(R Z4878 u8 8),Z732,Z732⟩,⟨Z1634,(R Z6492 u24 24),Z1634,Z1634⟩,⟨(R Z2591 u82 82),Z7384,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3462⟩,⟨⟨Z828,Z5297,Z828,Z828⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6676,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2831 u56 56),(R Z7651 u24 24),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3754⟩⟩,⟨⟨⟨Z191,Z4416,Z191,Z191⟩,⟨(R Z1248 u86 86),Z5946,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7053,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3137 121),Z7787,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4752 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1476,Z6276,Z1476,Z1476⟩,⟨Z2434,Z7169,Z2434,Z2434⟩,Z3301⟩,⟨⟨Z761,(R Z4901 u8 8),Z761,Z761⟩,⟨Z1654,(R Z6525 u30 30),Z1654,Z1654⟩,⟨Z2645,(R (R Z7436 u30 30) u104 104),Z2645,Z2645⟩,Z3572⟩,⟨⟨(R u27 Z945 27),Z5402,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),Z6747,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u118 Z2896 118),(R Z7678 u24 24),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5749 u56 56),Z1032,Z1032⟩,⟨(R u57 Z2074 57),Z6791,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2944 121),(R (R Z7707 u30 30) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4540 u56 56),Z387,Z387⟩,⟨(R u27 Z1362 27),Z6006,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,Z7081,Z2348,Z2348⟩,⟨Z3200,Z7839,Z3200,Z3200⟩⟩,⟨⟨Z660,(R Z4787 u8 8),Z660,Z660⟩,⟨(R Z1551 u86 86),Z6326,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u44 Z2454 44),(R Z7342 u24 24),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3339⟩,⟨⟨Z796,Z5082,Z796,Z796⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,⟨Z2686,(R Z7463 u104 104),Z2686,Z2686⟩,Z3639⟩⟩,⟨⟨⟨Z113,Z4096,Z113,Z113⟩,⟨Z1167,Z5789,Z1167,Z1167⟩,⟨(R u74 Z2162 74),(R Z6835 u30 30),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2980 121),Z7736,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4612,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1391 91),Z6133,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2379,(R Z7126 u30 30),Z2379,Z2379⟩,Z3247⟩,⟨⟨(R u74 Z704 74),(R Z4858 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1586 91),(R Z6460 u24 24),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2537 u117 117),(R Z7362 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3386⟩,⟨⟨Z816,Z5177,Z816,Z816⟩,⟨Z1854,(R Z6622 u104 104),Z1854,Z1854⟩,⟨(R u118 (R Z2800 u117 117) 118),(R (R (R Z7635 u24 24) u30 30) u104 104),(R u118 (R Z2800 u117 117) 118),(R u118 (R Z2800 u117 117) 118)⟩,Z3696⟩⟩,⟨⟨⟨Z175,Z4272,Z175,Z175⟩,⟨Z1194,(R Z5849 u56 56),Z1194,Z1194⟩,⟨(R u44 Z2224 44),(R Z6858 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3096,Z7764,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z544 91),Z4692,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z6236,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R Z7147 u104 104),Z2415,Z2415⟩,Z3277⟩,⟨⟨Z744,(R Z4884 u8 8),Z744,Z744⟩,⟨Z1641,(R (R Z6501 u30 30) u104 104),Z1641,Z1641⟩,⟨Z2616,Z7390,Z2616,Z2616⟩,Z3470⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5349,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1894 101),Z6693,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,(R Z7656 u24 24),Z2850,Z2850⟩,Z3784⟩⟩,⟨⟨⟨Z300,Z4448,Z300,Z300⟩,⟨Z1252,Z5968,Z1252,Z1252⟩,⟨(R u37 Z2290 37),Z7059,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3150 121),Z7793,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4759 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1483,Z6287,Z1483,Z1483⟩,⟨Z2438,Z7297,Z2438,Z2438⟩,Z3305⟩,⟨⟨Z770,(R Z5013 u36 36),Z770,Z770⟩,⟨Z1658,(R Z6530 u30 30),Z1658,Z1658⟩,⟨Z2651,(R Z7442 u30 30),Z2651,Z2651⟩,Z3579⟩,⟨⟨(R u91 Z971 91),(R Z5414 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),Z6769,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2910 u104 104),(R Z7684 u24 24),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4020 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1037 u82 82),(R Z5765 u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u121 Z2100 121),(R Z6820 u24 24),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R Z7718 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4556 u36 36),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u91 Z1378 91),Z6021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),(R (R Z7110 u24 24) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u118 Z3204 118)⟩,⟨⟨(R Z669 u69 69),(R (R Z4795 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1558 27),Z6334,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R Z7347 u30 30),Z2471,Z2471⟩,Z3352⟩,⟨⟨Z804,(R Z5111 u56 56),Z804,Z804⟩,⟨(R Z1788 u36 36),Z6596,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2690,Z7474,Z2690,Z2690⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1175 85),(R Z5811 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2172 44),(R Z6840 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7742 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4640,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1397 27),Z6145,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z7131,Z2388,Z2388⟩,Z3259⟩,⟨⟨Z713,(R (R (R Z4864 u8 8) u36 36) u56 56),Z713,Z713⟩,⟨(R u91 Z1596 91),(R Z6472 u24 24),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u18 Z2561 18),Z7368,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3410⟩,⟨⟨Z820,Z5184,Z820,Z820⟩,⟨(R Z1867 u104 104),(R Z6628 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),(R (R Z7641 u24 24) u30 30),(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩,Z3743⟩⟩,⟨⟨⟨Z183,(R Z4300 u56 56),Z183,Z183⟩,⟨Z1234,(R Z5869 u56 56),Z1234,Z1234⟩,⟨(R u44 Z2230 44),Z6869,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3102 u108 108),(R Z7771 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4716 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z6249 u30 30),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z7158,Z2421,Z2421⟩,Z3291⟩,⟨⟨Z752,(R Z4888 u8 8),Z752,Z752⟩,⟨Z1646,(R Z6512 u30 30),Z1646,Z1646⟩,⟨Z2626,(R (R Z7426 u24 24) u104 104),Z2626,Z2626⟩,Z3489⟩,⟨⟨(R u22 (R u18 Z890 18) 22),(R Z5376 u36 36),(R u22 (R u18 Z890 18) 22),(R u22 (R u18 Z890 18) 22)⟩,⟨(R u101 Z1936 101),(R Z6737 u30 30),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2856 u117 117),(R (R Z7662 u24 24) u104 104),(R Z2856 u117 117),(R Z2856 u117 117)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4468,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5981 u24 24),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z7064,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3179 u54 54),(R Z7806 u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4764 u8 8) u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1529,(R Z6305 u30 30),Z1529,Z1529⟩,⟨(R u44 Z2442 44),Z7302,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3309⟩,⟨⟨Z774,Z5022,Z774,Z774⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6548,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7447,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3593⟩,⟨⟨(R u91 Z980 91),Z5567,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z6774,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R Z7691 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z1003 18),(R Z5689 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6782 u30 30),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z7697 u30 30) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4504,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5992,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7072,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u118 Z3192 118),(R Z7813 u104 104),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4774 u8 8) u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,Z6312,Z1539,Z1539⟩,⟨(R u44 Z2447 44),(R Z7333 u24 24),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3315⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6564,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2677,(R Z7453 u104 104),Z2677,Z2677⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R Z4040 u8 8),Z88,Z88⟩,⟨(R u85 Z1079 85),(R Z5776 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2122,(R Z6827 u24 24),Z2122,Z2122⟩,⟨(R u121 Z2973 121),(R Z7725 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4576 u36 36) u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1383 91),Z6112,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R Z7117 u24 24),Z2367,Z2367⟩,Z3220⟩,⟨⟨(R u6 Z680 6),(R Z4842 u8 8),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1566 27),Z6348,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7353,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3373⟩,⟨⟨Z809,(R Z5152 u36 36),Z809,Z809⟩,⟨Z1812,(R Z6608 u104 104),Z1812,Z1812⟩,⟨Z2697,Z7481,Z2697,Z2697⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,Z5820,Z1182,Z1182⟩,⟨Z2211,Z6847,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7754,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4659 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1402 27),Z6154,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,(R Z7137 u104 104),Z2404,Z2404⟩,Z3265⟩,⟨⟨Z728,(R Z4871 u8 8),Z728,Z728⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6488 u24 24),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u118 Z2579 118),(R Z7375 u104 104),(R u118 Z2579 118),(R u118 Z2579 118)⟩,Z3446⟩,⟨⟨Z825,(R Z5294 u56 56),Z825,Z825⟩,⟨(R u37 Z1879 37),Z6660,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,(R Z7647 u24 24),Z2824,Z2824⟩,Z3750⟩⟩,⟨⟨⟨Z188,Z4396,Z188,Z188⟩,⟨Z1245,Z5894,Z1245,Z1245⟩,⟨(R u44 Z2242 44),Z6876,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),Z7783,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4741 u8 8) u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6261 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2431,Z7165,Z2431,Z2431⟩,Z3298⟩,⟨⟨Z758,(R (R Z4898 u8 8) u56 56),Z758,Z758⟩,⟨Z1651,(R Z6517 u30 30),Z1651,Z1651⟩,⟨Z2641,(R Z7433 u24 24),Z2641,Z2641⟩,Z3563⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z5390,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u37 Z1960 37),Z6743,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2890,(R Z7674 u24 24),Z2890,Z2890⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R Z5734 u56 56),Z1021,Z1021⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6787,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7703 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4528,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u74 Z1345 74),(R Z5998 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2341,Z7077,Z2341,Z2341⟩,⟨Z3196,Z7835,Z3196,Z3196⟩⟩,⟨⟨Z647,(R Z4782 u8 8),Z647,Z647⟩,⟨(R Z1548 u86 86),(R Z6318 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2451,(R Z7338 u24 24),Z2451,Z2451⟩,Z3321⟩,⟨⟨Z789,Z5072,Z789,Z789⟩,⟨Z1759,(R Z6570 u104 104),Z1759,Z1759⟩,⟨Z2683,Z7459,Z2683,Z2683⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4084 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R Z5784 u36 36) u56 56),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u74 Z2152 74),(R (R Z6831 u30 30) u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2977 121),(R Z7732 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4592,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1388 91),(R Z6126 u30 30),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R Z7122 u30 30),Z2376,Z2376⟩,Z3240⟩,⟨⟨Z700,(R (R Z4855 u8 8) u56 56),Z700,Z700⟩,⟨(R u91 Z1580 91),(R Z6456 u24 24),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7358,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨Z813,Z5171,Z813,Z813⟩,⟨Z1817,(R Z6614 u104 104),Z1817,Z1817⟩,⟨(R u118 Z2790 118),Z7488,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R Z4240 u56 56),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u85 Z1188 85),Z5844,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2220 u108 108),Z6854,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u44 Z3069 44),Z7759,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u27 Z524 27),Z4672,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1421 91),Z6168,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,Z7143,Z2411,Z2411⟩,Z3271⟩,⟨⟨Z733,(R (R Z4879 u8 8) u56 56),Z733,Z733⟩,⟨Z1635,(R Z6496 u30 30),Z1635,Z1635⟩,⟨Z2594,Z7386,Z2594,Z2594⟩,Z3463⟩,⟨⟨Z829,(R Z5308 u56 56),Z829,Z829⟩,⟨(R u101 Z1889 101),Z6681,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2837,(R (R Z7652 u24 24) u104 104),Z2837,Z2837⟩,Z3756⟩⟩,⟨⟨⟨Z192,Z4428,Z192,Z192⟩,⟨(R Z1249 u86 86),Z5960,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2276,(R Z7056 u24 24),Z2276,Z2276⟩,⟨(R u121 Z3138 121),Z7789,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4755 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1477,Z6277,Z1477,Z1477⟩,⟨Z2435,Z7172,Z2435,Z2435⟩,Z3302⟩,⟨⟨Z764,(R Z4902 u8 8),Z764,Z764⟩,⟨Z1655,(R Z6527 u30 30),Z1655,Z1655⟩,⟨Z2646,(R Z7438 u30 30),Z2646,Z2646⟩,Z3574⟩,⟨⟨(R u27 Z954 27),Z5405,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z6764,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u118 Z2898 118),(R Z7680 u24 24),(R u118 Z2898 118),(R u118 Z2898 118)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4008 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1033,(R Z5754 u36 36),Z1033,Z1033⟩,⟨(R u57 Z2080 57),Z6792,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2945 121),(R (R Z7708 u30 30) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z396,Z4544,Z396,Z396⟩,⟨(R u27 Z1368 27),Z6008,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),(R (R Z7107 u24 24) u30 30),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u118 Z3201 118),Z7842,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4789 u8 8) u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1552 u86 86),Z6328,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2455,(R Z7343 u30 30),Z2455,Z2455⟩,Z3340⟩,⟨⟨(R Z799 u8 8),Z5083,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1765,Z6584,Z1765,Z1765⟩,⟨Z2687,(R Z7464 u104 104),Z2687,Z2687⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z5793,Z1168,Z1168⟩,⟨(R u74 Z2163 74),(R Z6837 u30 30),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2981 121),Z7737,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4616,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1392 91),Z6136,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2380,(R Z7127 u30 30),Z2380,Z2380⟩,Z3251⟩,⟨⟨Z707,(R (R Z4860 u8 8) u36 36),Z707,Z707⟩,⟨(R u91 Z1590 91),(R (R Z6461 u24 24) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z7364,Z2541,Z2541⟩,Z3390⟩,⟨⟨Z817,Z5178,Z817,Z817⟩,⟨Z1860,(R Z6624 u104 104),Z1860,Z1860⟩,⟨(R u118 (R (R Z2801 u86 86) u117 117) 118),(R (R Z7637 u24 24) u30 30),(R u118 (R (R Z2801 u86 86) u117 117) 118),(R u118 (R (R Z2801 u86 86) u117 117) 118)⟩,Z3727⟩⟩,⟨⟨⟨Z176,(R Z4276 u36 36),Z176,Z176⟩,⟨Z1199,Z5851,Z1199,Z1199⟩,⟨(R u44 Z2226 44),(R Z6859 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3099 u108 108),Z7765,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4700,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z6245 u24 24),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,(R Z7148 u104 104),Z2416,Z2416⟩,Z3280⟩,⟨⟨Z747,(R (R Z4885 u8 8) u56 56),Z747,Z747⟩,⟨Z1642,(R (R Z6502 u30 30) u104 104),Z1642,Z1642⟩,⟨Z2619,(R (R Z7423 u24 24) u30 30),Z2619,Z2619⟩,Z3471⟩,⟨⟨(R u22 (R u18 Z884 18) 22),Z5366,(R u22 (R u18 Z884 18) 22),(R u22 (R u18 Z884 18) 22)⟩,⟨(R u101 Z1895 101),Z6732,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2853 u117 117),(R Z7658 u24 24),(R Z2853 u117 117),(R Z2853 u117 117)⟩,Z3786⟩⟩,⟨⟨⟨Z318,(R Z4456 u56 56),Z318,Z318⟩,⟨(R Z1253 u86 86),Z5969,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u37 Z2291 37),(R Z7060 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3155 u117 117),Z7796,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4760 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u85 Z1493 85),Z6288,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2439,Z7298,Z2439,Z2439⟩,Z3306⟩,⟨⟨Z771,(R Z5014 u36 36),Z771,Z771⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6532 u30 30),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2656,(R Z7443 u30 30),Z2656,Z2656⟩,Z3587⟩,⟨⟨(R u91 Z973 91),Z5559,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1974 37),Z6770,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R Z7687 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4024 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1038 u82 82),(R (R Z5770 u36 36) u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u121 Z2102 121),(R (R Z6821 u24 24) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),(R Z7719 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4560 u36 36),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u91 Z1379 91),Z6105,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R Z7112 u24 24),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3207⟩,⟨⟨(R Z670 u69 69),(R Z4796 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1559 27),Z6335,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,(R Z7348 u30 30),Z2477,Z2477⟩,Z3353⟩,⟨⟨Z805,(R Z5123 u56 56),Z805,Z805⟩,⟨Z1791,Z6598,Z1791,Z1791⟩,⟨Z2691,Z7475,Z2691,Z2691⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4152 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1176 85),(R Z5812 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2175 44),Z6842,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7743 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4644,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1398 27),Z6146,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z7132,Z2389,Z2389⟩,Z3260⟩,⟨⟨(R u74 Z716 74),(R (R Z4865 u8 8) u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1597 91),(R Z6473 u24 24),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u118 Z2568 118),Z7369,(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3432⟩,⟨⟨Z821,(R Z5187 u56 56),Z821,Z821⟩,⟨(R Z1868 u108 108),Z6653,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,(R (R Z7642 u24 24) u30 30),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨Z184,Z4304,Z184,Z184⟩,⟨Z1235,(R Z5870 u56 56),Z1235,Z1235⟩,⟨(R u44 Z2233 44),Z6870,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3103 u108 108),(R Z7772 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4720 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z6250 u30 30),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,Z7159,Z2424,Z2424⟩,Z3293⟩,⟨⟨Z753,(R (R Z4890 u8 8) u56 56),Z753,Z753⟩,⟨Z1647,(R Z6513 u30 30),Z1647,Z1647⟩,⟨Z2627,(R Z7428 u24 24),Z2627,Z2627⟩,Z3495⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z5377 u36 36),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6738,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R Z2858 u117 117),(R (R Z7663 u24 24) u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4472,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5984 u24 24),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z7066,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3180 u30 30) u54 54),(R Z7807 u104 104),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨Z618,(R Z4765 u8 8),Z618,Z618⟩,⟨Z1530,(R Z6306 u30 30),Z1530,Z1530⟩,⟨Z2443,Z7303,Z2443,Z2443⟩,Z3310⟩,⟨⟨Z775,Z5026,Z775,Z775⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6552,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7448,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3595⟩,⟨⟨(R u91 Z982 91),(R Z5568 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1998 101),Z6775,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R Z7692 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38456 ok38456)
