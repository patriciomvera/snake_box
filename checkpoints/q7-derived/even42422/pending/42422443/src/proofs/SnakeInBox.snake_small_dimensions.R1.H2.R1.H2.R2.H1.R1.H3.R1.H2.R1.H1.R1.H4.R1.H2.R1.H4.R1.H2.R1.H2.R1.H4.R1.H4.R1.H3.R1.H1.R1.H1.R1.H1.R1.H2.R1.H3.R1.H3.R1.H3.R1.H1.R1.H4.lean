import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s40154 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391763) (lf 129755660517446) (lf 155655)) (node (lf 6912598055) (lf 878307492936286266) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 16577003528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 7231862345302922264590) (lf 893035) (lf 893035))) (node (node (lf 1269899) (lf 3293515) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1135033563021803622) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 1153019921233346586) (lf 15101206729) (lf 15101206729)) (node (lf 958563) (lf 8117306064141126238228) (lf 958563) (lf 958563))) (node (node (lf 5838725143) (lf 774702703288090648) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 8264952078723155656732) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 14899634270) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 8560181047596826542106) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120958896808090) (lf 1008913529518686238) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905971885) (lf 9150593961442522431532) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564942032) (lf 7231970428395444469768) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 8781532987974186729532) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1204363) (lf 3227941) (lf 140751448047696) (lf 1204363)) (node (lf 11342766245) (lf 1008913531800387648) (lf 11342766245) (lf 11342766245)) (node (lf 1044945627757707400) (lf 891811142040076302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399517228) (lf 107761669537806) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7600842271574514024582) (lf 3342685) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 702645112269930520) (lf 417811) (lf 417811)) (node (lf 12544308438262509879316) (lf 16577429564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023635) (lf 7674737328758622568468) (lf 2023635) (lf 2023635))) (node (node (lf 84122774184073) (lf 1116976279800709144) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1008892085954936860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 1044956071842349148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 8707854079378573721626) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 1035935127954047016) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 9298023806540972556346) (lf 4228243487) (lf 4228243487)) (node (lf 15906709701) (lf 108860778528776) (lf 15906709701) (lf 15906709701)) (node (lf 70926889590881) (lf 8560289152679581302844) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 140752253354076) (lf 1543577607)) (node (lf 7181033517) (lf 13423370352) (lf 7181033517) (lf 7181033517)) (node (lf 1794187) (lf 846775146168942612) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567834702) (lf 8781587005880947834894) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 9150395792063801491480) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 1044942877702815812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 140747421515796) (lf 16980582645) (lf 16980582645))) (node (node (lf 120407194837147) (lf 864776899690758172) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 9372080983420424912926) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 78074452492296) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 8781532974780047196196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6510092317) (lf 1008900883859898412) (lf 6510092317) (lf 6510092317)) (node (lf 11806492703664705601592) (lf 116561655234644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029942616135) (lf 8707854069482969071624) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751841) (lf 9445669822222513602628) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 8781695135152958406748) (lf 22541666164743)) (node (lf 7315365933) (lf 1135024766928781398) (lf 7315365933) (lf 7315365933)) (node (lf 16040730831) (lf 806234503587856410) (lf 16040730831) (lf 16040730831)) (node (lf 62129856946281) (lf 9445777878926756741134) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564839) (lf 8264898035527627112476) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 1112516664597741638) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 7231970438291049119770) (lf 2023655) (lf 2023655))) (node (node (lf 6241361947) (lf 1116999920441557020) (lf 6241361947) (lf 6241361947)) (node (lf 95509714830349899516968988) (lf 6862999537914772619308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 7231817306008113594376) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 130852890460196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773132750418941878306) (lf 1035935128356700206) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521409602) (lf 9372063005305799114848) (lf 178126521409602) (lf 178126521409602)) (node (lf 66528037642343) (lf 7305577264003856629774) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 8707908145663846449220) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3375385) (lf 8781641079862801956934) (lf 548883)) (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 1062947927477813256) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726115) (lf 8117306060842591354894) (lf 15906726115) (lf 15906726115))) (node (node (lf 17985536028) (lf 3244369) (lf 17985536028) (lf 17985536028)) (node (lf 1071961176664227982) (lf 138547794247792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 1112496871106445348) (lf 5839151123) (lf 5839151123)) (node (lf 1007699) (lf 8560136008302017871892) (lf 1007699) (lf 1007699))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 837755300114546716) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 15570231400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 8560226083593100328986) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080595983) (lf 1134993976845107230) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808194401697964) (lf 1008916279371497518) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925347) (lf 8560136001704948105224) (lf 1925347) (lf 1925347)) (node (lf 2105473) (lf 8560181066288524214332) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3424553) (lf 8781641085360360095824) (lf 1597587)) (node (lf 15637749927) (lf 1116998270033264704) (lf 15637749927) (lf 15637749927)) (node (lf 876623) (lf 9530433550) (lf 876623) (lf 876623)) (node (lf 138554371817644) (lf 8707745986390446866446) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13959807112) (lf 3342687) (lf 13959807112) (lf 13959807112)) (node (lf 1466515) (lf 8486213926217247342616) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 1112497972765573188) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 114359142055956) (lf 2056371) (lf 2056371))) (node (node (lf 101165338640532) (lf 878288799225069596) (lf 101165338640532) (lf 101165338640532)) (node (lf 855787295844221082) (lf 1035913683719208988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 1153042462899437660) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889361469) (lf 9445777885523826507802) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999886538786652302) (lf 1144021519011135528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 109964048597056) (lf 12953575599) (lf 12953575599)) (node (lf 15637979301) (lf 8560226073697495678984) (lf 15637979301) (lf 15637979301)) (node (lf 70926889394241) (lf 108864805060676) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 140752387571806) (lf 2617368583)) (node (lf 1342130966965370924) (lf 139651400097918) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 891811142442729492) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 129751902421006) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46730922074131) (lf 3375481) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 109961364242456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1071964470836232243) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072821) (lf 8781641052375011262484) (lf 2072821) (lf 2072821))) (node (node (lf 8043492070650799079562) (lf 954848892238331932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 900818892795314216) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 8781289765007005958152) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 8707755005684329529380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1297089473536049180) (lf 94567329038380) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17248559293) (lf 1144037464077221984) (lf 17248559293) (lf 17248559293)) (node (lf 128108608643271) (lf 8707863076682223829000) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410592) (lf 129755526299716) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1188972293469052934) (lf 3260741) (lf 8781695136252470034526) (lf 1188972293469052934)) (node (lf 130304812884133) (lf 123154631360608) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 1112497969947000858) (lf 13893165199) (lf 13893165199)) (node (lf 62129856913489) (lf 6936669407425293664276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 6420241642551826022428) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 990906279244038224) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 8707709964190497603610) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 499741) (lf 1144021518205829148) (lf 499741) (lf 499741)) (node (lf 139101174472891) (lf 9297969755648862617644) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 8191047997842755108872) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 8707854084876131860516) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11611185315) (lf 1144021519413788718) (lf 11611185315) (lf 11611185315)) (node (lf 954873085387358340) (lf 1144052852273938544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016103) (lf 8707529813608332689422) (lf 16712016103) (lf 16712016103)) (node (lf 3178765) (lf 9445795923012080205892) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 8707908146763358076998) (lf 1138821)) (node (lf 1384489) (lf 1135009370007896122) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1153019920025387016) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764565946594) (lf 8781388847497343172622) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 1581231) (lf 1135043454868357240) (lf 1581231) (lf 1581231)) (node (lf 14698602707) (lf 16577232932) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 7674728321559367811092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 109964250251288) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 1035937875927810076) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 15972810803) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 120956614574106) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228112399) (lf 878297596123529256) (lf 4228112399) (lf 4228112399)) (node (lf 9298023808193998979228) (lf 9297996781644673400884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772442787) (lf 107761266884616) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 122058407919676) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 101716168319113) (lf 1144019867797536832) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972610) (lf 1044933529370951694) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856929839) (lf 8191246159524894654478) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 3195245) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 6641602569237720039448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 13154803780) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056518695862450) (lf 8707800032884510294036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 774704902311346204) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 9298275991627431346204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 1112519964743286878) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658419772) (lf 8560136017098110894116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2080612377) (lf 837764098019508268) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 9371954901322555981888) (lf 12819325087) (lf 12819325087)) (node (lf 16443285669) (lf 120955406614536) (lf 16443285669) (lf 16443285669)) (node (lf 70926084087873) (lf 8781541999571487998020) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 130857722298476) (lf 13355786375)) (node (lf 4094009381) (lf 1117009268907638868) (lf 4094009381) (lf 4094009381)) (node (lf 6375989319) (lf 990890334245060628) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 8560280120191559106574) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515699) (lf 1035911484695953432) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 1153057307447263300) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007221) (lf 9445804903823055896596) (lf 2007221) (lf 2007221))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 1035937876733116456) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 7231790284410349322248) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 8191291207615796346916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 303139) (lf 1135001673426501676) (lf 303139) (lf 303139)) (node (lf 565315) (lf 139651399532656) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 8781695088973470040072) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157563659344150720) (lf 8560280149878373056580) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 110511187370119) (lf 3211591) (lf 9445795942803289505896) (lf 110511187370119)) (node (lf 4228243471) (lf 1117015865977405536) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 16577151002) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 8117261028144852451348) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957683957892) (lf 3309953) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 900814493943431196) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 1044949470746050640) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 107762474844186) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241361941) (lf 783713205909569566) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021037) (lf 900825490133614636) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838161) (lf 6936714436824497684488) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 8707908128071660404772) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12148088997) (lf 954870335466537012) (lf 12148088997) (lf 12148088997)) (node (lf 12027736546106338197510) (lf 806229004821676040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 7231817309306648477710) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 8191291226307494019142) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 122059750096976) (lf 1138823)) (node (lf 57727112224777) (lf 954870336271843392) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 806234502782550030) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 8117414147233648443406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1216014783430770703) (lf 3178845) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105564794618024) (lf 1144052853146370172) (lf 105564794618024) (lf 105564794618024)) (node (lf 1744981) (lf 882808889044140092) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8560172037099036901396) (lf 2007251) (lf 2007251))) (node (node (lf 1677910025) (lf 1008913529116033048) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 8265096193911231774748) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 17181335680) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699))) (node (node (lf 87421577519247) (lf 109962438205480) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 1008916279774150708) (lf 4362592287) (lf 4362592287)) (node (lf 15906660549) (lf 8707745983091911983112) (lf 15906660549) (lf 15906660549)) (node (lf 70927023743073) (lf 140750105870396) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 122060555403356) (lf 13221798021)) (node (lf 128105521160329) (lf 123158725681248) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695883) (lf 1071955127135223822) (lf 1695883) (lf 1695883)) (node (lf 69826572574767) (lf 114358739402766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 774702706307989528) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 1112510067393658948) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131061) (lf 122055723565076) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368998033204142098) (lf 810733704162213916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 9371783745845017919518) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 1153057310265835630) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 107763145932836) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509813785) (lf 109964250415148) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 9298276011418640646208) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867595432100) (lf 130851011411976) (lf 1099005867595432100) (lf 1099005867595432100)) (node (lf 141304359002305) (lf 8191291225207982391364) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8707863122861712195676) (lf 13355901063)) (node (lf 7315365933) (lf 1008923977362178134) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 1112516661242298388) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 8707863079980758712334) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182981059645553180693) (lf 3219847) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 2023609) (lf 8264852999531353325596) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 16577511494) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 7674584209669826576410) (lf 974951) (lf 974951))) (node (node (lf 6241361947) (lf 85771236016156) (lf 6241361947) (lf 6241361947)) (node (lf 68723570745373) (lf 1116985074618597416) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918370892693662) (lf 8559955857719852957704) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131228) (lf 120957285662756) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1017911383462019235) (lf 878300895061114926) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 1117015860944175200) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 9445804897225986129928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 8560289157077627813956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 3162443) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 1144037459110920259) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890756686) (lf 1044919783932100634) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323209296) (lf 7231862348601457147924) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1677910023) (lf 878287699444989976) (lf 1677910023) (lf 1677910023)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057755) (lf 1112519963803762768) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 8707745992987516633114) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730843) (lf 109961767116830) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 1008916279237279788) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474257) (lf 8117306057544056471560) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824415) (lf 107764756545596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6641602578041397330052) (lf 1116999922052169780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 882803942382665736) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 8559982882616152113166) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244303) (lf 9445669823322025230406) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 130855172161606) (lf 286727)) (node (lf 15503532199) (lf 109963646165050) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 999897532694511624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 7305649321597894688782) (lf 909419) (lf 909419))) (node (node (lf 2195484) (lf 3342667) (lf 2195484) (lf 2195484)) (node (lf 16040452239) (lf 1144040762276560998) (lf 16040452239) (lf 16040452239)) (node (lf 123159329751240) (lf 846775147242684452) (lf 123159329751240) (lf 123159329751240)) (node (lf 958547) (lf 7231970434992514236436) (lf 958547) (lf 958547))) (node (node (lf 10268893331) (lf 878296495538143256) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 7084387479601361141788) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 16577708126) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 114359544709146) (lf 2056315) (lf 2056315))) (node (node (lf 990895282651873428) (lf 86870747643934) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668560) (lf 103363220307976) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099733975230) (lf 9445615774628938547260) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335435) (lf 3309861) (lf 8191345275000580702288) (lf 1335435)) (node (lf 92919941079177) (lf 1035935129564659776) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 1112497969141694478) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 8117450176030667472910) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171593) (lf 3162463) (lf 1171593) (lf 1171593)) (node (lf 1482931) (lf 9150287705672744402968) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 1112510066856788028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 108861583835156) (lf 2023603) (lf 2023603))) (node (node (lf 101715094446217) (lf 1116999920173121560) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 9150593952646429409308) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135028616763703452) (lf 1112516666074136668) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732019293) (lf 8560289133987883630618) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 107213658914856) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 1035937877941076026) (lf 8523341871) (lf 8523341871)) (node (lf 15906709669) (lf 8781541966586139164680) (lf 15906709669) (lf 15906709669)) (node (lf 70926889590849) (lf 8707908141265799938108) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 127558247841886) (lf 2617319431)) (node (lf 3959808035) (lf 136352864755832) (lf 3959808035) (lf 3959808035)) (node (lf 1925259) (lf 1112492471986126868) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 120955809267726) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 900822190256504856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 1044942873676283972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040053) (lf 8191345242015231868948) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776339) (lf 878307490923020316) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064438813) (lf 900814494748737576) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 8117206978352254140424) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 9445615761434799013924) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6510092313) (lf 1008900880973979692) (lf 6510092313) (lf 6510092313)) (node (lf 12953575613) (lf 1117009269243183188) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 8781641045777941495816) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224751809) (lf 120959433146436) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188972293469052934) (lf 3178821) (lf 9445777921807710224476) (lf 1188972293469052934)) (node (lf 12684992677) (lf 1144031962425442390) (lf 12684992677) (lf 12684992677)) (node (lf 14027448463) (lf 846775146571595802) (lf 14027448463) (lf 14027448463)) (node (lf 70926084202605) (lf 8781713106670514438158) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 3539325) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564823) (lf 8486258964412544385052) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 1062958375723958342) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 103364428267546) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569883) (lf 1134992877333479452) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 7674539163777948139528) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 140748495257636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315075283132653602) (lf 107214061568046) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 21743837250) (lf 9372081019704308629600) (lf 21743837250) (lf 21743837250)) (node (lf 62129454243881) (lf 7674512145478718750734) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211529) (lf 8781695121958818873412) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3408153) (lf 8560289158177139441734) (lf 548899)) (node (lf 15503581351) (lf 102263910432826) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1062924286836965384) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 8191093037137563779086) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3293521) (lf 1171471) (lf 1171471)) (node (lf 1433773) (lf 138551552344176) (lf 1433773) (lf 1433773)) (node (lf 14430150867) (lf 936838887815667748) (lf 14430150867) (lf 14430150867)) (node (lf 1007667) (lf 8707709960891962720276) (lf 1007667) (lf 1007667))) (node (node (lf 10671546515) (lf 864774700667502616) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 8265006121918684200988) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 16577790056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255266875) (lf 8707800036183045177370) (lf 8255266875) (lf 8255266875))) (node (node (lf 6375596059) (lf 1144021518340046878) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697948) (lf 1008901981559586862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859747) (lf 8781496930589865377800) (lf 1859747) (lf 1859747)) (node (lf 70927023841401) (lf 8781541995173441486908) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597603) (lf 3457321) (lf 9445723872015111913552) (lf 1597603)) (node (lf 12416524453) (lf 1116999922857476160) (lf 12416524453) (lf 12416524453)) (node (lf 745539) (lf 16577052686) (lf 745539) (lf 745539)) (node (lf 1957999) (lf 8781532962685419290638) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 711652311524687896) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 936856486645727300) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859795) (lf 8117504222524730900500) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640520) (lf 756690508633669660) (lf 101165338640520) (lf 101165338640520)) (node (lf 1126004373065261234) (lf 9150620974244193681436) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 1112516666208354398) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329366109) (lf 7231970443788607258660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999903581552459926) (lf 878297596391964716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1008911877164236864) (lf 12953575583) (lf 12953575583)) (node (lf 16443613381) (lf 8707800026287440527368) (lf 16443613381) (lf 16443613381)) (node (lf 70926621089889) (lf 8191246189211708604484) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 129757942218856) (lf 4764852231)) (node (lf 1342130966965354530) (lf 1008922877850550356) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 1112497969544347668) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 130851414065166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 1135017067461705752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1071964475467087940) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 9445723839029763080212) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 900825489865179176) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 9445372551661757775880) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 9445624768634053771300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297089473536049176) (lf 107213927350316) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17248559289) (lf 126457259884646) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777095) (lf 8781650052977196253192) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410560) (lf 130855037943876) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 145138219417609) (lf 3293509) (lf 9445777922907221852254) (lf 145138219417609)) (node (lf 129754989961380) (lf 123152819290179) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040845519) (lf 936847139119169562) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202577) (lf 7231817312605183361044) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023575) (lf 6641602571436743295004) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1112510068198965328) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 8781496940485470027802) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 761885) (lf 878294296917508126) (lf 761885) (lf 761885)) (node (lf 103916399665309) (lf 7084387488397454164012) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313297) (lf 8559982879317617229832) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 8781641061171104284708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12148056227) (lf 878304193998700596) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 9445399576558056931342) (lf 15638257865) (lf 15638257865)) (node (lf 3195149) (lf 9445804930211334963268) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 8781695123058330501190) (lf 1204357)) (node (lf 22542605918217) (lf 1135014320964337722) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1153057303420731400) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 7231970431693979353102) (lf 1941613) (lf 1941613))) (node (node (lf 1215997190170861574) (lf 3424599) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1417385) (lf 1135043458626453624) (lf 1417385) (lf 1417385)) (node (lf 14430134419) (lf 1062947929356861476) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 107762072190996) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 954870333587488792) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 109961632677916) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 15973376110) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 122056126218266) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375596047) (lf 878300894658461736) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 15906709731) (lf 8117450172732132589576) (lf 15906709731) (lf 15906709731)) (node (lf 70927023808625) (lf 127555966140476) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 9445777915210640457808) (lf 13221568645)) (node (lf 12416524425) (lf 1144021520621748288) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 1112516660839645198) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 8560181040999756775438) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (node (lf 93091568007182266614972436) (lf 6862963498122637312024) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653364932) (lf 13154312260) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 8781587009179482718228) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615379) (lf 878296495806578716) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548349) (lf 9372062967922403770396) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1062977067421630568) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 8707709969688055742500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362330141) (lf 878304193461829676) (lf 4362330141) (lf 4362330141)) (node (lf 17114325179) (lf 1116998268758130752) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021586628) (lf 122054918258696) (lf 1099008067021586628) (lf 1099008067021586628)) (node (lf 116061638501487749844697152) (lf 9445624786226239815748) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 140753327095916) (lf 10134610055)) (node (lf 368677) (lf 1135023663659057236) (lf 368677) (lf 368677)) (node (lf 7449731143) (lf 1112510064172433428) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 8707854072781503954958) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182836931263069331474) (lf 3506553) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564857) (lf 6198817663272125448220) (lf 1564857) (lf 1564857)) (node (lf 1108007568553853078) (lf 936857586157355078) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443416757) (lf 6936714446720102334490) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378261) (lf 1008892084880957468) (lf 1946378261) (lf 1946378261)) (node (lf 33538661785629) (lf 109962437984296) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 7674512142180183867400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 8560226089090658467876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 811043) (lf 1135014320024813612) (lf 811043) (lf 811043)) (node (lf 581699) (lf 1008923971792142422) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 9445777875628221857800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 8707854102468317904964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342520453) (lf 3227975) (lf 9445804950002544263272) (lf 11342520453)) (node (lf 7449600047) (lf 1135030260728823904) (lf 7449600047) (lf 7449600047)) (node (lf 1513271053890756686) (lf 990890334647713818) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153425) (lf 8707556838504631844884) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7822230220957885309060) (lf 85771235647516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 8264916049926136627228) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 1112516665268830288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 8117450182627737239578) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241624093) (lf 837756401438113822) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212113) (lf 7231862342004387381256) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358887647) (lf 9445795905419894161444) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11342749829) (lf 1008913530995081268) (lf 11342749829) (lf 11342749829)) (node (lf 12027736550504384708614) (lf 1112479277041090568) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016073) (lf 7674539167076483022862) (lf 16712016073) (lf 16712016073)) (node (lf 3326221) (lf 8560226107782356140102) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 127557308317776) (lf 1204359)) (node (lf 10920940896786378440740) (lf 963877535526600768) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1044949476249747652) (lf 1112479277443743758) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639378441600868458) (lf 8560136005003482988558) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10671480967) (lf 3195229) (lf 10671480967) (lf 10671480967)) (node (lf 434227) (lf 1144052856904466556) (lf 434227) (lf 434227)) (node (lf 51132995624981) (lf 1112496872717058108) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 8707745989688981749780) (lf 2007219) (lf 2007219))) (node (node (lf 1677893641) (lf 1035935126880305176) (lf 1677893641) (lf 1677893641)) (node (lf 4228358203) (lf 8265105201110486532124) (lf 4228358203) (lf 4228358203)) (node (lf 139103053717661) (lf 17181892736) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 140747824168986) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076311) (lf 109964250382376) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523358271) (lf 1035937877538422836) (lf 8523358271) (lf 8523358271)) (node (lf 15906660517) (lf 8781532959386884407304) (lf 15906660517) (lf 15906660517)) (node (lf 70927023743041) (lf 8560280145480326545468) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 882795696851320965) (lf 3457327) (lf 127558113624156) (lf 882795696851320965)) (node (lf 8560118005452542083208) (lf 126457260105830) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794243) (lf 1071934784626606094) (lf 1794243) (lf 1794243)) (node (lf 62129856700463) (lf 8117504219226196017166) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 3375473) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9297933715856727310360) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 999906881429028932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 127553281785876) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501156891) (lf 878300893853155356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 1008893185466564638) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 5682236760618164142088) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768221) (lf 8117450188125295378468) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6510092319) (lf 954857688331354156) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 1099008066618687652) (lf 140746616209416) (lf 1099008066618687652) (lf 1099008066618687652)) (node (lf 141304358969569) (lf 8560226106682844512324) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8781650099156684619868) (lf 13356032135)) (node (lf 892973) (lf 1035945575126450262) (lf 892973) (lf 892973)) (node (lf 7449731087) (lf 1112518860265586708) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 8781650056275731136526) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1112510067527876678) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 1946378261) (lf 85769423708188) (lf 1946378261) (lf 1946378261)) (node (lf 95507501207548606221221916) (lf 1134999473396514856) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371950412022486253726) (lf 8707529810309797806088) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131196) (lf 122056797306916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 878307492130979886) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 1135030259722092640) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 6051198666989325418510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 8707863109667572662340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490266249) (lf 3195211) (lf 13490266249) (lf 13490266249)) (node (lf 11745419407) (lf 1144037463741677664) (lf 11745419407) (lf 11745419407)) (node (lf 184725470445649) (lf 1062947928685772826) (lf 184725470445649) (lf 184725470445649)) (node (lf 13577380161132188991568) (lf 7305649324896429572116) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838675991) (lf 711652313336627224) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 1153057308252569680) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 8781532969282489057306) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730837) (lf 109964250300446) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472877) (lf 1035937877001551916) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564942032) (lf 8191093033839028895752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578693311) (lf 8117450201319434911804) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1368103) (lf 1135014320561684532) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1112496869227397128) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 8707556835206096961550) (lf 1925227) (lf 1925227)) (node (lf 3260687) (lf 120959567364166) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 140750776959046) (lf 548871)) (node (lf 11745419427) (lf 109964250529850) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 1112516660436992008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876643) (lf 7674584203072756809742) (lf 876643) (lf 876643))) (node (node (lf 2195500) (lf 3178833) (lf 2195500) (lf 2195500)) (node (lf 131403384938639) (lf 136348770959472) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1112492473059868708) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 103364025614356) (lf 958515) (lf 958515))) (node (node (lf 10671562903) (lf 878300893584719896) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 900822190524940316) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 15570108467) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 8117504225823265783834) (lf 8523849851) (lf 8523849851))) (node (node (lf 120958896808084) (lf 107212987826206) (lf 120958896808084) (lf 120958896808084)) (node (lf 139100905906333) (lf 9371954890327439704108) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589652176) (lf 8117414143935113560072) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881518900173848766) (lf 108864268189756) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597579) (lf 3375401) (lf 8560280156475442823248) (lf 1597579)) (node (lf 128104447402149) (lf 105562445316160) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 9529876494) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639725) (lf 8191237152325639897102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712271) (lf 3211615) (lf 1712271) (lf 1712271)) (node (lf 1532083) (lf 9371648634557661675544) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 1112519962461585468) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 8560181044298291658772) (lf 2056419) (lf 2056419))) (node (node (lf 828746454143238280) (lf 1135014318682636312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528627387) (lf 9298167905236374257692) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135030266232471708) (lf 1112518865097424988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492573) (lf 8707908122574102265882) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1116999921246863400) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 1008908578629353530) (lf 8523341855) (lf 8523341855)) (node (lf 16443580613) (lf 114358336749576) (lf 16443580613) (lf 16443580613)) (node (lf 70926889525345) (lf 8781695117560772362300) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 129757271130206) (lf 4764803079)) (node (lf 1342104577880981538) (lf 136352865214584) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1053962173398139018) (lf 882803943187972116) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 110621361578709332299202606) (lf 122055320911886) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 864774698855563288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1112516664463523908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114389) (lf 8560280123490093989908) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073901723) (lf 109961632899100) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 8264916056523206393896) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 8190993954647226564616) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719085) (lf 108862657576996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297071879068287000) (lf 1008913530458210348) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17248559295) (lf 1144030867007455316) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563847118798886) (lf 9445723832432693313544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224555201) (lf 122058944790596) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 145137145552902) (lf 3195205) (lf 8781713149551467921500) (lf 145137145552902)) (node (lf 15906218149) (lf 1144031966183538774) (lf 15906218149) (lf 15906218149)) (node (lf 14966972615) (lf 882803943590625306) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946257) (lf 9445795893325266255886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 756690506821730332) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 13960110160) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8117414153830718210074) (lf 2039929) (lf 2039929))) (node (node (lf 237589) (lf 1135014318951071772) (lf 237589) (lf 237589)) (node (lf 106115557187757) (lf 900818893063749676) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 84671522357256) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 8191345250811324891172) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681447600162) (lf 1116999921649516590) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14295834821) (lf 1135043453861691504) (lf 14295834821) (lf 14295834821)) (node (lf 66527500754985) (lf 81373390077966) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 9445777908613570691140) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1161964990027153414) (lf 3490073) (lf 8781650087062056714310) (lf 1161964990027153414)) (node (lf 15503515783) (lf 107214866874426) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 1112518859460280328) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943843) (lf 8560027918612425900046) (lf 16040943843) (lf 16040943843))) (node (node (lf 25840603750407) (lf 3342673) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953444521) (lf 139647305891952) (lf 12953444521) (lf 12953444521)) (node (lf 14698586323) (lf 1112503468176310308) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8781496937186935144468) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 954873082634993692) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 15839158380) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563215) (lf 774711504212951080) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808194401632412) (lf 7084387492795500675124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 114361826410556) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 8560289163674697580624) (lf 7158066364012550996100)) (node (lf 11342749833) (lf 1135012668542779456) (lf 11342749833) (lf 11342749833)) (node (lf 876611) (lf 990890333842407438) (lf 876611) (lf 876611)) (node (lf 62129856929895) (lf 9445615749340171108366) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 9371657641756916432920) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 1112503470323793988) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 8191291198819703324692) (lf 1859763) (lf 1859763))) (node (node (lf 101165338624136) (lf 878294296783290396) (lf 101165338624136) (lf 101165338624136)) (node (lf 9224227824150620029082) (lf 1116978477548830748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 1062971569863491678) (lf 53332690001951) (lf 53332690001951)) (node (lf 68726792364093) (lf 7305757420083579682852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581552459918) (lf 810742500255236140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 9150593972437638709312) (lf 17114341567) (lf 17114341567)) (node (lf 16443613349) (lf 8781587002582412951560) (lf 16443613349) (lf 16443613349)) (node (lf 70926621089857) (lf 8560181070686570725444) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 130857453863016) (lf 10134560903)) (node (lf 1342130966965370914) (lf 1035944475614822484) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 1112503467102568468) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 140747018862606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 516135) (lf 1144024266716463128) (lf 516135) (lf 516135)) (node (lf 1108007568553951430) (lf 1112519962998456388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 9445777882225291624468) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618171440365453450) (lf 963856091493089308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 954873083440300072) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 6051198663690790535176) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 114360215797796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089473536032792) (lf 1116987274916986924) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1153027620231151800) (lf 1117019164847833190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777063) (lf 9445732839631948070920) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124213952) (lf 140750642741316) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 10268778631) (lf 3342661) (lf 8781713150650979549278) (lf 10268778631)) (node (lf 1433647) (lf 123158389456992) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 12013748250) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186217) (lf 7305604288900155785236) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 6862963500321660567580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 1112511167710609488) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 7305793443383040573466) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241624093) (lf 774706006654812190) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 900822191598682156) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 8707556831907562078216) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 8781650068370359042084) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 806222407751811080) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257833) (lf 6051225688587089690638) (lf 15638257833) (lf 15638257833)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 9445777909713082318918) (lf 1335429)) (node (lf 57727112241161) (lf 1144021520219095098) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 806225706689396750) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 7305757407988951777294) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1216014782356905990) (lf 3490135) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1581229) (lf 1144050654123114616) (lf 1581229) (lf 1581229)) (node (lf 14698569875) (lf 882808885621522483) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8117450179329202356244) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 1008889888743620632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1117002669220626460) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 15972884590) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 127553684439066) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375858207) (lf 878304193193394216) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 9298023803242437673012) (lf 4362592315) (lf 4362592315)) (node (lf 15638225093) (lf 8191237149027105013768) (lf 15638225093) (lf 15638225093)) (node (lf 70927023808609) (lf 129754989428796) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 8781713142954398154832) (lf 11074183301)) (node (lf 15637881001) (lf 116561655914580) (lf 15637881001) (lf 15637881001)) (node (lf 1794255) (lf 1062947927880466446) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 8707754993589701623822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 900814493674995736) (lf 103916265447589) (lf 103916265447589)) (node (lf 990909030104334484) (lf 16577495108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389599349) (lf 9445669795834234535956) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707987) (lf 783712106397941788) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026805) (lf 900814494077648926) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 1112519965414375528) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672121417788) (lf 7305793448880598712356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509813789) (lf 864785695783780396) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 1135012667536048192) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021586596) (lf 127552476479496) (lf 1099008067021586596) (lf 1099008067021586596)) (node (lf 141304359002361) (lf 114362363281476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3309885) (lf 140753461313646) (lf 11208351879)) (node (lf 7315234853) (lf 1135023667417153620) (lf 7315234853) (lf 7315234853)) (node (lf 5302181903) (lf 999897533499818004) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983758) (lf 8781641049076476379150) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981046451145187346) (lf 3539321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515687) (lf 6346391615862070296604) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 1112503470458011718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 7231862351899992031258) (lf 991351) (lf 991351))) (node (node (lf 237595) (lf 1008913529384468508) (lf 237595) (lf 237595)) (node (lf 68723570810925) (lf 1117002670025932840) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 81372987424776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664395965) (lf 8707800041680603316260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11208532131) (lf 1144008872681259052) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 9150621006130030886998) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394310) (lf 8781713103371979554824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227907) (lf 8781641078763290329156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13490004101) (lf 3293511) (lf 13490004101) (lf 13490004101)) (node (lf 7449468943) (lf 1135030264486920288) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 999897533902471194) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380161132323242088) (lf 9445426601454356086804) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 94567328669740) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9297933718055750565916) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1062963873282097232) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8191237158922709663770) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186389) (lf 864777999202385950) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 9298023798844391161900) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 7674584199774221926408) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 9445804912619148918820) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12148121765) (lf 1035935128759353396) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 846775145363636232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016041) (lf 84671925010446) (lf 16712016041) (lf 16712016041)) (node (lf 3162383) (lf 8707800060372300988486) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 129756331606096) (lf 1335431)) (node (lf 10920940896786378440712) (lf 1008911878976176192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 936859236700815496) (lf 882803942785318926) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639371844329750572) (lf 7305793436785970806798) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (node (lf 483379) (lf 900805697581842456) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 1112497972228702268) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 8781532965983954173972) (lf 2056439) (lf 2056439))) (node (node (lf 3825410057) (lf 83572212760600) (lf 3825410057) (lf 3825410057)) (node (lf 4094124059) (lf 9371909845535072895004) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266232520916) (lf 999920075568562268) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8191345245313766752282) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031887) (lf 954870334661230632) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 1008905280094470196) (lf 4228341807) (lf 4228341807)) (node (lf 15235326117) (lf 9445615746041636225032) (lf 15235326117) (lf 15235326117)) (node (lf 70927023611969) (lf 8707854098070271393852) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3375413) (lf 129757136912476) (lf 1105927)) (node (lf 3154485283) (lf 126457260564582) (lf 3154485283) (lf 3154485283)) (node (lf 1925315) (lf 1153019920428040206) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 8191291195521168441358) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 900815593186639896) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 1112511166905303108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566517) (lf 129752305074196) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426366930962) (lf 837755301926486044) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504365) (lf 9371954882630858309662) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 6936615357632695353352) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768189) (lf 8191237164420267802660) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4362313753) (lf 954870334929666092) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 9372081002112122585152) (lf 8657575997) (lf 8657575997)) (node (lf 1099008067021340836) (lf 8191345235418162102280) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 141304358969537) (lf 8707800059272789360708) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 9445732885811436437596) (lf 7305658333200028598407)) (node (lf 4094009381) (lf 117660831318102) (lf 4094009381) (lf 4094009381)) (node (lf 14027448519) (lf 1071955127537877012) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 8707908115977032499214) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 6862945485923151052828) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 999907980940656710) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 8117306067439661121562) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069845) (lf 107212853608476) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919622172) (lf 1144006672785473576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 127554355527716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29139809902627) (lf 109964250431534) (lf 29139809902627) (lf 29139809902627)) (node (lf 1613893) (lf 1144037459111051360) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6936642382528994508814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 8781650085962545086532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793297612932) (lf 3244363) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 126456924340326) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 1071955127940530202) (lf 14027448521) (lf 14027448521)) (node (lf 974965) (lf 7674584206371291693076) (lf 974965) (lf 974965))) (node (node (lf 2080563219) (lf 878294296514854936) (lf 2080563219) (lf 2080563219)) (node (lf 8120705081) (lf 7084360458003596869660) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 14765416540) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 7674737332057157451802) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103364630364308) (lf 963877533244899358) (lf 103364630364308) (lf 103364630364308)) (node (lf 139101174472861) (lf 109962706419756) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709958095056) (lf 8707601867903835865096) (lf 123709958095056) (lf 123709958095056)) (node (lf 140203773386943) (lf 8560172059089269456956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3154452519) (lf 1144021519816441908) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 891811141637423112) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 9445426598155821203470) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 122059079008326) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286739) (lf 3326229) (lf 8560280150977884684358) (lf 286739)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 1062924286098300936) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 17985536028) (lf 3211601) (lf 17985536028) (lf 17985536028)) (node (lf 131404458745999) (lf 136352529055856) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 882803944261713956) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 8117414150532183326740) (lf 974931) (lf 974931))) (node (node (lf 10268893319) (lf 837753102903230488) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 15570722920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 8191291202118238208026) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 1144008871808729132) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892579) (lf 8191201120230085984264) (lf 1892579) (lf 1892579)) (node (lf 9408965512754617893054) (lf 8117459208518689669180) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3408169) (lf 8707854109065387671632) (lf 1335443)) (node (lf 11342766217) (lf 107215269527616) (lf 11342766217) (lf 11342766217)) (node (lf 745551) (lf 12013649934) (lf 745551) (lf 745551)) (node (lf 16980484269) (lf 8560172033800502018062) (lf 16980484269) (lf 16980484269))) (node (node (lf 1712265) (lf 3318163) (lf 1712265) (lf 1712265)) (node (lf 1466531) (lf 6862900447727854010392) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 891820490371940420) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 9445624759837960749076) (lf 2056403) (lf 2056403))) (node (node (lf 84122707067016) (lf 711654512359882780) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393243) (lf 9371954881531346681884) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 1071977665580089436) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 8781695098869074690074) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 855771350710796430) (lf 1135014319756378152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 954873085050912832) (lf 12953575611) (lf 12953575611)) (node (lf 16443580581) (lf 8117504215927661133832) (lf 16443580581) (lf 16443580581)) (node (lf 70926889525313) (lf 7674737355146901635140) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 130856782774366) (lf 1543626759)) (node (lf 1342130966160048162) (lf 138551888470140) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695823) (lf 1112496870032703508) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 127552879132686) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 15944596496403) (lf 3252619) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 1008916277895102488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1112518863486812228) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8707854076080038838292) (lf 16712114357) (lf 16712114357))) (node (node (lf 6862900449933387776138) (lf 109964250284060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 7084360464600666636328) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 8559928836122088685576) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 8117459195324550135844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1297089471254331416) (lf 1035935128222482476) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953559225) (lf 123158725001312) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777123) (lf 8560289124092278980616) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956119745) (lf 127556503011396) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 145138219294726) (lf 3227973) (lf 8707908159957497610334) (lf 145138219294726)) (node (lf 15906349229) (lf 1035951072684589152) (lf 15906349229) (lf 15906349229)) (node (lf 16040714439) (lf 891811142845382682) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202601) (lf 9445804900524521013262) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 9150341751067296202780) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 16577593424) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515496) (lf 8560136011600552755226) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6241361941) (lf 1144000076588236828) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187741) (lf 8264952087519248678956) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 8117261021547782684680) (lf 6510338129) (lf 6510338129)) (node (lf 70927023726687) (lf 8560280132286187012132) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342749859) (lf 1135014320159031342) (lf 11342749859) (lf 11342749859)) (node (lf 13490495621) (lf 1144050653250650224) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 8117234003248553295886) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 8781713136357328388164) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 9445732873716808532038) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 1071955126732570632) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863536647) (lf 3391829) (lf 43433863536647) (lf 43433863536647)) (node (lf 1433769) (lf 139651063988336) (lf 1433769) (lf 1433769)) (node (lf 14295916691) (lf 12013830180) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987))) (node (node (lf 10671546503) (lf 109961363873816) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1008916278163537948) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 16577822828) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 9445669799132769419290) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375596055) (lf 878296496611885096) (lf 6375596055) (lf 6375596055)) (node (lf 9298010295745849426076) (lf 837768494254080052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 120958896275516) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8781650092559614853200) (lf 10000343173)) (node (lf 15637749925) (lf 1135014321366990912) (lf 15637749925) (lf 15637749925)) (node (lf 876635) (lf 999897533097164814) (lf 876635) (lf 876635)) (node (lf 69826572574827) (lf 108861181181966) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 900812294651707416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 13153894451) (lf 134705007206549) (lf 134705007206549)) (node (lf 1728691) (lf 8560226080294565445652) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 1134992876326748188) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701855) (lf 1071978765091717214) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419804) (lf 103365099356196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552427150) (lf 878300894926897196) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325103) (lf 9298167925027583557696) (lf 12819325103) (lf 12819325103)) (node (lf 15906414757) (lf 9445669789237164769288) (lf 15906414757) (lf 15906414757)) (node (lf 70926620958785) (lf 8707755023276515573828) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 140753058660456) (lf 11208302727)) (node (lf 1417261) (lf 116561319690324) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 12013699092) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452495) (lf 8191345238716696985614) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 1008889886931681304) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 1153029268759904324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007253) (lf 8781713109969049321492) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 1008916278968844328) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 6936642379230459625480) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 8117504231320823922724) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 1116999921515298860) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 136352864600176) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 8707908112678497615880) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564758855778496) (lf 8191345268403510935620) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13490004103) (lf 3162439) (lf 9445804944504986124382) (lf 13490004103)) (node (lf 3154436111) (lf 1117015862219309152) (lf 3154436111) (lf 3154436111)) (node (lf 16040714383) (lf 10335739930) (lf 16040714383) (lf 16040714383)) (node (lf 62129722695761) (lf 84672327663636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 7084324429206577840156) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 1044949469739221043) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417144) (lf 7674728324857902694426) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 4093878293) (lf 878296495940796446) (lf 4093878293) (lf 4093878293)) (node (lf 103916399599773) (lf 9297996777246626889772) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838173) (lf 8781343808202534502408) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 9445732855025110859812) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11611218085) (lf 109964250480692) (lf 11611218085) (lf 11611218085)) (node (lf 12027664488512300269574) (lf 1112470480947937288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915977) (lf 6936669404126758780942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 8117504250012521594950) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 120960238452816) (lf 1597573)) (node (lf 31338833158153) (lf 109964250579008) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 806229005224329230) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712109) (lf 103363622961166) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1216014783430647814) (lf 3539287) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1581225) (lf 1144050657881211000) (lf 1581225) (lf 1581225)) (node (lf 8043744303020015894674) (lf 882808893070671932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 8191237155624174780436) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1008889885857701912) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1144024266984898588) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 16577839214) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 129752707727386) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 954873084245606452) (lf 4362592303) (lf 4362592303)) (node (lf 15638225061) (lf 8560172030501967134728) (lf 15638225061) (lf 15638225061)) (node (lf 70927023808577) (lf 130854501072956) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 9445795929609149972560) (lf 13221666949)) (node (lf 15637749897) (lf 117661167542358) (lf 15637749897) (lf 15637749897)) (node (lf 1925327) (lf 1112518859862933518) (lf 1925327) (lf 1925327)) (node (lf 69826572574799) (lf 9445624756539425865742) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 8264916047727113371672) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 990899682174271556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131093) (lf 120956211920916) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404224882845128286226) (lf 878297595318222876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026797) (lf 9371720695450234617886) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 1153057309863182440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 7674728330355460833316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362330137) (lf 878307491996762156) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 1144019866925006912) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070576468132) (lf 129751499767816) (lf 1062977070576468132) (lf 1062977070576468132)) (node (lf 141304359002337) (lf 8117504248913009967172) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8560289170271767347292) (lf 13355835527)) (node (lf 499757) (lf 1144030866671910996) (lf 499757) (lf 499757)) (node (lf 7449862223) (lf 1044933529773604884) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 8560289127390813863950) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645553156114) (lf 3187075) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 13289021510) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 7305649328194964455450) (lf 1040503) (lf 1040503))) (node (node (lf 4093878299) (lf 1035935127148740636) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 1008898683024703528) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 8117233999950018412552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104127525053) (lf 9445669804630327558180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235063971) (lf 1144021519279570988) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 1035951067114553440) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 9445795890026731372552) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 9445723865418042146884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11342651529) (lf 3342663) (lf 11342651529) (lf 11342651529)) (node (lf 61026049777679) (lf 1144037459983581280) (lf 61026049777679) (lf 61026049777679)) (node (lf 184725470322766) (lf 1044919782925033498) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577312605488510992464) (lf 6936714443421567451156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 702645114081869848) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 900815593455075356) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817045) (lf 1112518864292118608) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 8560172040397571784730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 878307491057238046) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 954873083708735532) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490641) (lf 90169080578056) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358756543) (lf 7305793462074738245692) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12148056197) (lf 107214464221236) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1112492471180820488) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638012073) (lf 8191048001141289992206) (lf 15638012073) (lf 15638012073)) (node (lf 3211535) (lf 8781587036667273412678) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 130855843250256) (lf 1597575)) (node (lf 10920940896786378424328) (lf 1008911876090257472) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8560226109437932765320) (lf 1112496869630050318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788193594314407980) (lf 7674728318260832927758) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745353871) (lf 3293533) (lf 11745353871) (lf 11745353871)) (node (lf 417827) (lf 8264843990133075312664) (lf 417827) (lf 417827)) (node (lf 12544308438262509879364) (lf 12617932860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 9445615752638705991700) (lf 2023651) (lf 2023651))) (node (node (lf 10330428896601853558792) (lf 107212585173016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341787) (lf 8486511165991677591580) (lf 4228341787) (lf 4228341787)) (node (lf 1008927827197329564) (lf 1112511168515915868) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9372081034554964132026) (lf 8560280126788628873242) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076303) (lf 963877533915988008) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 9298167918430513791028) (lf 8523341883) (lf 8523341883)) (node (lf 16443613417) (lf 7674737322161552801800) (lf 16443613417) (lf 16443613417)) (node (lf 70926889590897) (lf 8781641074365243818044) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 130856648556636) (lf 1006706695)) (node (lf 3959808045) (lf 13422911600) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 806229005626982420) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8560226076996030562318) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 900818891721572376) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1044942872669356083) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 130851816718356) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 878304192388087836) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 1144001175227334686) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 7674485120582419595272) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180253) (lf 8707745998485074772004) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509797401) (lf 963864887586111532) (lf 6509797401) (lf 6509797401)) (node (lf 8657575993) (lf 1008922878186094676) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 8781587035567761784900) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8707908158857985982556) (lf 1122313)) (node (lf 7315234853) (lf 1117010368419266646) (lf 7315234853) (lf 7315234853)) (node (lf 14966989007) (lf 1112519959777230868) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 8781695092272004923406) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466519) (lf 900812294920142876) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 1112511167039520838) (lf 6107586587) (lf 6107586587)) (node (lf 2089207) (lf 8191093043734633545754) (lf 2089207) (lf 2089207))) (node (node (lf 4093878299) (lf 1116978478823964700) (lf 4093878299) (lf 4093878299)) (node (lf 95509714816837451367415836) (lf 900815594528817196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051153) (lf 6936669400828223897608) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 129753378816036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078370853) (lf 1008913530592428078) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521409602) (lf 9298276029010826690656) (lf 178126521409602) (lf 178126521409602)) (node (lf 1908841) (lf 7231790287708884205582) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 9445732872617296904260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171595) (lf 3260747) (lf 1171595) (lf 1171595)) (node (lf 12819226767) (lf 1117019164512288870) (lf 12819226767) (lf 12819226767)) (node (lf 15101206735) (lf 1112519960179884058) (lf 15101206735) (lf 15101206735)) (node (lf 1007733) (lf 90169885884436) (lf 1007733) (lf 1007733))) (node (node (lf 5838659603) (lf 774702708119928856) (lf 5838659603) (lf 5838659603)) (node (lf 3825541145) (lf 900818891990007836) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 16577691740) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 108861986488346) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120956816408724) (lf 1008893187278503966) (lf 120956816408724) (lf 120956816408724)) (node (lf 103915996946589) (lf 1008900882047959084) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668572) (lf 8781388844198808289288) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 8707746011679214305340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912548903) (lf 864793392365174842) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 12013600776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742819) (lf 6936714440123032567822) (lf 7315742819) (lf 7315742819)) (node (lf 3326223) (lf 127556637229126) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p40154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc8b04813916e204a8cfc03300f91d2639e87490d614676028840b0801464e8c98084a3331cb48cc519b806e03aa8ccc26102e6465e30f908b010d465615482a70059464e845861e9167229c459861ea32315b481c518f8b961024200518d911a228423a84270a0d08e611c812300f9462e01b84ad07d146260b28082a30f15b423d51858112422c30e4559914e22ca2aac559086a15528c1c437087e154a8b4c10d099d211636f83b310891e0e36f878286e30dc4389875aa1fb1c1436b878d0c721da2542c2a301be0c241634a2d81020ca61528328945328b45148a910f4e2a12537c1d110411fd603287f511ae1f820d6d169035a43f45374883910610c28c0c865110d45fe042917d88ea45ee3f9885711190ca61d883288dfb1b7437e5179810a1fb403387e5918e1f928bbd177127a0d144975177868e0d644d8497192e225b411f8972a2eb110421c8557121615428b9c7f722a723644584a958f362a52853c6dd214d2a563d68a94a147428c158512f862a429a50ec17f124d242e040807f075604440d348fb91f628748a9891491f744bc47d890aa25f070c8975171804a008c0088019087204248684a8d8f161e7c546516f952a1e345424321853a0c828b6c08100fe45ae16b82d3034d239647388e4a2d306b4514516789ba065c09c5165815e04e28b1c7f710cb236443251618272457e84887e887c30f84041515d8222456e24584d087c30f848acc7f310ae21b28abc873118e1fe2471c8a311ae221242fc85f10c2238a420c8cf1081455606782b0909b239c42648fb837623ea8a9c1b7038625fa8a8c1f1070d453e0b08e6aa29b02041b690f0a297080c2ec514992be1e4c4b351478b261ac289dca730561442e36e85f50df5440636e910aa1ab2a1454a879914dd29a61db8658944b43545348a850f5e289286ad10121aa1eac50e50d58f5a1ebc5344a3194624352898d1310f561e54546512b8daa1adc84486ed112344ec44850a184360b3c8508824946344ac5185137876644da158c29b0561451636f870d0efd223e46f888ea28725043d68958a25b44b408f51098a3244228a0c2a306ee0c1436682c6a2130204884513f8bce28fa89ec0810042004407580ef0706060289dc8e7119128b651687a30f3e2892516ca890f5a28b2893c3010daa449a460d125043920ae460882aa273020403f8547035120362a3880ca26f02041528719066129de4b1879f12b128c651887af14ed44d642e88cd919e2332899c6c90eb944c6534879314ed44be0dc8974a25b1f6c46942cb85460b2a895c7950f2e287288bc081054a445a894c70d0eb5449e10e86ed224b20ac46088d0a2470a8c18282c69cd30554734512186ee0e044da87af138129ce41f88ca835b06b453987a3143906b63d087af145906a60d482e30359447e0e3911d8fd6236440d511b8d4a1d6288cce6902c23a1a3eec7dd10bd3c7e0aa8f1ea22f0e9c19451158dba1b0c88782d50df5444e36e86c706161bea888c83f1015443e2c385d8a147216c41fc8df107d211638c8782842b0bcc14d8219042a428c15947df8fbe21141674829919e20a2456c8e71159443616790a11011442e36086fa917f230445f510986fa0602883c6a905d9441603f80a8a2071b4416450b98e1a42e43ac510194521ec4537480d822a0bb23edc7db101942161529084a1ff0a9436f87190d610b1615182c485930a8c16450858e32421287ec7a9152143ee12d86010c3d43e64738890a1ef1c343c050f583aa083a402c8b7100943ce27381488ec70a94195869d05d90b0e15182c28ebf1d8c34a875ea1e30a94389832e968f0bf417b8b46a1df1b8c084848b099d434e36e86c321a543b635285b4a1d70a9419450e98d961d82873c2cf21422162865c6dd219516f637082070b1e175a2dbc6950d4e12da096c5b70d2e16f2093c12d05ae049a872cbb117ba1eb45f050e385a60b8411d50e197662f943c88be6a1bf1b3c2d950dd8f7e0eb43c150db87960f141764867918e219a380c30f0e0120e613c82cf1072233c424440187ae100286aca9514de1e7451444bda1aa0b8c3c244b5896a1a6425e483b8d2a1a9c259476d8dae0e8c3b6827911d6230441d50d98622435e084812aa1ab1b7c26786a70efd434e18986fea1a304140818553088200b2867c0e50971433618a8700a1970c5437f50c98416161c2eb50c78d861be2862c1110a9e0ee426786a70f05430e46b882ea1830c141e650bf8fde42f645b889c87c70f441f150bb8432078a85cc2670eb942de13a80969067086403347d98fb220ca85ac607088942ce1f187d78fae219a858c86b1047229c41150af89d21ac2418c8d9106142b604b908da11a20c2855c4ed088920864108084a153011403350a78d821bf2461c8df11851f5e3eb87ed010921be46b886ea14b180430e50a3859e20f4850c8e71089427e08d81c6a13b20bc46b87e8a137012c04b5099812e425e2148246a12b1fa4849c8d70fe9424646b880ea11f2044846c8d90fed422e45988a70fe120860f187ed118e2082844c4850981421e235865ca10b0ecc198508387661c64196508188de02820f3c1e703e600b283fc30d025541f610585dca0f7080c2eb50798212133a83bc23504520bb25eac6d90db62f5283ac2f1066a0f02373c6d50dcd2b0617882fb1581) (ReplayFast.packedGroup 6 0x19294ac19701294a4e3a286b0a0eb1fc43f487d9212641d2948c7f70fd6021a947c7d3251515262488549099d4a36861928b8fd20222944c7d10f9e4a1e3868786a50b0ecc38c8786a28f167c8a352838b0e175a84bd097239d4a0622d8275239d49fe84e8246a4fb122c267527b89b2141a93cc4cb022949de3f98082a4eb21bc431475d8d961d72939c86f0fc149c63b98550a4df02bc0ae8138a4db1c74196526b8216043c0165269a1260252933c7210c4149960e88246a4c7172c1fe50ab88d642aa930c3e924bf1b3c2da525d80a200b292dd23707c5496613a8246a4af12fc1fa525589b2220a929c1d50059494626d813aa49f12a4358524d885e1422925c59d0b621ac2924c49d07bd491e36185e90b0e16d2921d09109b6490c09c5245a122136c09e9243801220028f1c4db23c549062e083f0a47f02e40a4523d8812462a8d3c467234d47fe01f8094a3af119c1ff51cf807e025a42fc85f0e6547062348057014146e605c80eaa31f01e41ff516f8aae44a638c83b3065543460cb9167219f000404a50b3804e03a2844c5cb080108ce02b8860844f089c11982eca0eb025c00182469fe30a948ff4a8d88d644a2478c1050255239e08390d091bf112490f48dd889211da46cc3d12165235e30791c0847300bc11c48cf88d6474a463ca8d22dd231636990ce897b1b7c25e45c58db217121efc3d107bd131636d84c489831b6c26048ab8db64222375c6d50dd51bbe36a86ee8dd31b5437446ed8daa1bb2261c6db09851dae36b876a8ed31b5c3b443f587a60fd21f6c3d307d90fce1e983f287e30f4c1f842af85360aba159c29b05650fbe1e983ee914f0e5483a48a3854a473a44acff10892475a430c467231d215e23591b8905b21844164691919e1a42167c8cf059d20d642b8834902f215c40b480790ae201a3ffc8570ffd212646c8848910322ac44a40b591be02d243fc8df11b9213e46f884e906f239c41b487d914e23c242ac8a710a90036463800c90e7231c439480191ae20023e9c8d70fa521ee46b88a28d232314348443190fe10c243cc87d0861212643d8430908f2204218480190f210c2167c849059d1f5642382ce816b200405a400d8faa00323e9c7d3001946a6040807f0351426e22a909aa25f1b7489750fd874643f28a5c6e1229545a62499168a1ef1b7c87b510b8626442a88ac5e92229443e370910ea1bb1b7c86e50f3810243ca5a3c301168d431636f90c4a19b1b7486650c78dba431a380c6dd0e01432637090c8829702040a541478102051a0a6c0810299053e040814e880b0f5c20243fd87ae0ff2840c07f2101028603f80a08eff1b7c3bf4ac185fa2b02198c2a506610cbe152832e8f0f1b7c3c347818dbe1e020a4c0810291125e1ec84968dff1b7437f46fb8dba1bea37cc6dd0df11e1636f878481870aa406142c785460b1a2ecc6e10bb141f6370907c8bbb1b842ee45d58dc2175283dc6e120f5175e37085d68bb71b842ed440387ae100a1ffc3d707fd076615381d8a0f31b8c83c44cd8dc6133226ac6e309a9133e37184ce89a71b8c26946a38d4646a28c5c3d52315434e2fa90d297ab1b545ea523b8932147a8b0c15b015e458404452398ba6083a91bc8650fc548d62338444a41f13949075233886a147a918c27b21e922e645388b8a45f16542d286b0a45b18048c2c25b230948ae3b3864283bb0774069522988de0a0c32c522780960f4c3f187f710e201940338095012e0fbc07d83a103fa488a912c04d009e0bb2911c06700ca0bfc8505221911a01943f3c8570fcd487e23b921d910e486e3f58082a4331b243ad5217884e4856396850891870b3c34888c3108d484e3648760a4230664176520f89c61ac27f8cff108a2114c817520da3b21952905c7d91029212e1678861109547463e691d10f9d204646c8810a41305b40ab8f04a40f1bc43e843e987aa0fa2902c15502d63b92901c7e30fd723643f551b387b211127c1cf7b0e4a3e0a841c081236522de1529082913b227445b8868a403138428f4f1d82be05cc78e51e18e2e1e0a417d1e1105d47fe8e78520865b0a941d8832ca3fb1ca481e51fb8ade14228fcc2a5065947de35891d907b61112457c8cf115d47d609e8007049547ce24586b0a3e30f5420b918aa3df141c44d8886916322c446c8886a3db104c24151e587aa479428e51eb895612948ec51e9820a41fa8f3c7ef103a07328f2c4ab094a476a8aec6e322b9200e4638802a3c702bc09e480f901e478646b88629127233c449432b854a0caa8efc80f11ae20628eec31505d9207e42b881ea3b74764222515b8dc6456a8ecc60f0c1a1ac27f8d1d71fee115c7f851d7889a112c806512989c246e48948556a3ab00a422251d38ee6196a8e8c6c10ec1473e389832aa39b0f6c35851cb8ac214228e4c4ad01d5471e09182eca2cb109c8b251c587aa10548c54853916e214a3f9c8570fe5470e0af8086a3831dbc32d481d916e207244dc8d9113546fe226900289a31b8c26851bda17a14228dcc4e10ee646e28ddc4e1237315d42ab51b7810202e487951b582d2021a8d9c0b909da05228d8c429232546be37186df0ab546b637186df0aa146ae18e8f96a3530b7435685d6a34f172c32c51a581061fa43f588d711b2203c3f181390002019a8d1c0eb06ea03ba8d0c1552312)) (q (ReplayFast.packedGroup 6 0x61c2a9545d82c2136c09c545b82e25114a2cd0bf0a0d515e26c844b109151563f687eb10ce221c1ef847509321574292545380960fc29aac15326a951460a8944f8aba071a8ded1bd0861513602583eea4df136c937544ba2f611e2a24c88508e90ade09182b701d1511e300824aa88b05c40415443808a0fbaa20c161010550fe24e8171287b020ca1dc7ed10ce0f7a888c2b32222047aa1cc6950df950de10585d6a86b0b9c2ec543389da052a102c02d232a081417654318e1e1c44222542f87461da2a16c41100a24222a15c70d0f6e1d62a14c6b90dd947e61d391f8a84f0dd41e654258e0a1da2a11c6930d4212e29fbc6b70f2e4fdc375432d827e0cb2a10c6070c51507e3868782a39713648e5541d89c2506e2358444a833097c0425417889a19a423b53c587a64f12843c773210d50560229413a48219a443988dca6e34dc44705411a43a4f1aa07c3b90f0d50363358472a81742549b954098e421472a03c5fb280b1c84314540386320922a00c675117a22bc44993ff8b8a1a342605183886e460c2a883b90f014d969b2923ea7fb01143f1888700ca11d40df92dca7f7139c28f53e7a7ce360a9fcc6e927ef44d41e0524f8aea49c2258c4b1249d4fd62d08f94a7cf4f9c20e53f3a2f64f1a9f3cf8d08464f969f28f8508924f9c9f8cf8f27df4f1c9f6c88727d71fac9f4c16b01054f9e22484ad0b4a16842ca8ca1193e3e54907860104b602143f887eb0ab2221c31084750e42157428e53e59f0a4f8602293e0a7c74f0c23a53e1a63a3a129efc4e7029949c62359270a7bb49a43f053db82c2136c28353d98fd64f5e12d8084a51f094c0e8928ea7ab1aac30853d3910e11d29e8c60b0c1212ac25286b0a79f425494053cd8ffe22329e5c80111094f260c48094a78f15b423a53c5a48217f443c53c38fce223205ac0b50fa94f0646e93afa75e221a73bc2531ced4ece22493b311bd4efe1298a6ea77b08641298820a777011498e53b98e9614729dbc7f10fd2208c43783f10bc6078a9d8c1d103c54b1e22493ab258e4ec2439c87311114ec602287e310e24ec29dac46d0aa54ece02280830fd21fb443787e527630fc42f190a8a75f454c30e53ad8c3a422c04253ab91ba4ea68bd8084a74f0f5c2c58587005a100c200846522d14e962ba8520a74711640c98098a7431194877537d87ae4df29cfc5cf05d94e762328400a737424c9c1539989da06ba9cbc6070cb54e56291870f0c214e4e3ff8882a72311548ff938fa2c60f8a841c19f21054e063689380a71b02dc176532b84da4caa9c5c11701dd42c685881e2a7130e7441c5275a4ea0f8a9c3c4eb09d24d72425c84b11a94e163008800a707012c22a809490f321cc43c538183ea0b129bfc423231514de29b84bf07fd4df623391daa6f718041235379829a4bac0a453778e4a15bc286537585ee1ba29b9c27521354dc6414821c900b21a443688050fce4db69b680d4a6df148428f86cb0e1e1ac29b6c00100c94dae24c83dea6d302bc98f53678e320ecc3c05365876205329b1c87f0e614d860c9856326114d7e27884ef26bb16642d586b0a6b70114920927325b54d6693d92fb0ffe22829abc03f26014d5601f92db0fc61f84408909326014d4e0c491fea6a3081c2c781d8a69f102c8c5534d805e12b407580f10da2048c162534b8222134a9a4c871268f1fac8c45345831646829a1c6c90b694d0622b8800a67f0c24163533da2b2022299dc3af06554ce625392c4a66f068c0d282eca66b124c268527b8ac649ea999c17701720532998c0f103324b82997c445029a1c6c195532d89c21472995c18701414ca605d9327898e125a992c0ab000e03c415581e4a64707ac0165321907a0aba98fc18b09ba04e20eec1dd0fa54c760b2929d25b54c6e3018246a633014c02a82eca483114c9205211833a4842977c0b925de48fa98bd2c508894bbe0a6819d25dd4c56254924aa6271f7c412821ca6234764855528d8c02096c946824aa61f1dcc2c248979096225a986d08d01314b561eb92d4a617061c04a5309a5f6071c40e87faa37305dc8dc5307806208b403e530582420bb2981c05b05d94bee22c92faa603062497fd16501294bf605780d4a5f7064c04a52f987620caa97bc04b08aa06240aa92f5812a425404152f38ea212bc29152f18c0e42ae04090aaa5df228c29152ed8312024a975c3b111454ba610c90a8a5cf096c46c52e5881600dc25692e381d603c408292e1861204aa96fc03f00c94b768ac8082a5b7046c03252d9a4ce148a96bc3f122ae0252844c46721114b563039234a5a7020c40287eea5a31b1c95652cf832e4582966c459032e0262965c0e90da603aa8acd15907c54b263fb92c78fd60212962c60b0c121ac2961c0e901d61b4c16252c18c52111439084d70a154afe36882caa57b02bc0ad9166a57707e42d682c6a5730fc413685bf0cb14ade12992598c06074492c52b58fe6220a959d20f0d62182c22252b187aa1112957c6ab099d469e30391a6a52b116494a52ad86161bf2955c0bb092d03ce1f89157213503b6079801301d94aa60018820a46f08641f1923700cd4a9e2cc85ab07ca483c29192a58c461112951c4ef0d6146ce3a8873f241e46cc35852a18b7e0fc294fd29701054a769018082a537480c042529990ca0f8a94bc7ed0fca) (q (ReplayFast.packedGroup 6 0x20403f954911ce05546fa48e7aa92294c47380df061202040aa816902d63c0c7718f11089e0aec8908edb0aba5536129917eaa9722c430f554994a6239c06f807f015201e44a25547926a110c040843900fe37d413a865b1e31294e1848a53020a029c0954a53aa8e294c47380df061201fc0aa9541124e54fc2b985771c863934aa489630e52385c15f82bb0dfa381c4af82530f46552aaa4c8e701be01fc8a6893d063a385c15d83812a92381aaa5c92f06e62502529c8e701be0394529554984a624ba529c4410a3e10e403f81552a8225444938e43037615bc529953f12825524726554791ce037c0728441010210e4aa3851f1e2205ac4a889270ac606ec2b78a531e26250478d95498f72155aaa3c07f010237d447380df2a8e3b8c12b8169124e24bc0c98f130aee3c6c14a83bd1281551e04088e701be551c788816b09022512aa3c08111ce0aec76d825300fe37d406f80e5088215cc2918f130702064c4b6554584a63d628b8c3af21d5239e8b888e6aa87099c314554182aa0624493553f8312062c7225171814e049a473c2ab022e54fc18484430882020421c88e71cde3c0c227816501061fa43f687ef0fd6424c401881d110e034c0008095012e061c13a8f190252042497d8f1322e2156c2ae8773039a11e42c28f1b077a19c47718f172a7b099ca27c7570c51448604084410a421b343ab83810e9e3c5c78d86fd04b644844e648e782aa020c15581172a7e54f418487e921a23ae43f7881d022e00940118011087204a408488e70312513aa9fc08100fe37946fa953d815e056c96980d2aa77096c0444a53aa7613fc2808a52aa77252427e8962aa730f5c1ec94a0aa6f1ed485355358d8a432a8abd157248122a63ff88a8aa6705ac043553180620ad411881f8aa5f1d5435840b1816203dc09c54c38082530aa96c5210a3e11143aa8743094e4732a4bc459292d54ae35891d907b65072a94c56d08f1549e0ce80b9265d54960b3909eaa470eec1c8552183b200b2322c0571116191445c842f0c81190e3218096a48b0c743019244aa3f10f401653cba79611ca0c6c047031a0252a8ec6c715093dfe12b8f7eaa374b2c25980eaaa33061c1dd81c88ffb21dc3ff93728c871ff445c8642aa2f00742de8400aa2b1174207951180a21002939c5870ba901a69398068902b01148549273248110b62158009085a544418e88152a271f641255511863a058c09e42c3860e0b0aa87c2bb03f1543602b9088aa1705d48414223844607540fc5509816e048407750bfa17e021aa68c60329a1541e2d6859b0d615416a2594448c8b11a44458885117221ec29c8535030e12fc050840504da16fc32255038abe54062258478a9ff11342258fdca7fb11249fe54fd884a117421054fb8e5a17f48cb54f983263e8a0c8c19123fd53de94c8886a9eb11343328478a3ab0204278832723a9513622a944ca9e71034241854124c54ae62268476908f51d41f148138096424c43792b9012d10c63008259063a10c442388130fb204f40039446a9e3056409c545f82da158c26c92148a6f136443d90930ac64bec0c9803d0a6d513643790930096513404a84bf28bd48de01f9236a9df01141f854ed8e42186aa75c5990b56483c28e54e98852539e12f861c913b054491d450587be227428254e58222133aa71c40707d153860b594df8a1249de93b88a0a9bb030424b54db8aee120aa6cd15f0105535e1e38298a77313842ba93b8a8b3516404354d5a712092a080c10111554c0e02c9302a9a7067c0a754d18ece1902a67c67308f5533601f931ca99701e409354c989c211942a854c782be4342a62c04500c9530e02187dea9830c7478b54bf804e005407754bda24a1bb2a5dc1cd2973486c40d54b780f204aaa5ac3ab294552ce0ef8f3ea9630eb4a5154af86560532a56d17d292952ae041844f22f952a68be8082a46b0f5c91a53e3a7c601923fac7f523fd529e0aa8082a94b015c23483fea4c7119c93154a3861a0f32a50c10909a1527e17182d3025552761ff847f08ca160a8ead1d502994be60a692f90291212e1ca884aa9371154a265499889e11d2a4bc19723fd52560b78082a927097404454918eae1d542d9548f8d6e1baa9eec5150d961d629cec54707721e125e6c4d1273a133a5b1c1d508761104018804f00592d861a7835306862e325aacb61067e2bac19a8aee867f2d8419c833f16c52d465e68b550bc22d42903c26528413e8e01f93dd00cd2dd612d82571f452dae057947f02792d865768b6106962daa5b7c747240d2da6a478b7516d20cd45b7548fa91e2dac1a08b62a91f0cec1a68b60a8fb496c032410781ca51f2081c107020600b2a46d18108e9522e2278096a9131d3c29250d1a122424c22c90d0a90f1fac4438476a90b164c9075483821a00b2a40c5d1080951fe40987ef011151f636982c8a8f700fc049468b91ca1b5c1d1942f0d161f7aa3cc44f013151de2278476a8eb460423b53758d724dd2594c5e51651236e42688da979b179c2f18bcc8faf1f5c1ef5473887e10d4a38c6e10dbe1952a37c03f00cd51b602c8400a8d700d407452cd8bde1bfa8b3c0af259a423c8b354698bd6443a9c6c03501da03ac151938ca8cf489403e546588c2120aa31c615100149a601f92690fd1518683a80868a77061c25f853aa8bf) (ReplayFast.packedGroup 6 0x1fa484990910092061c33e82952ac6020403f953f25f63c4a33ec1891e3501262218081012a024c024845908b609b478d8f13119e3c62262d347110d0dae15f88e70556020403f836b098a0e0c0c0880b11fe27044298f990cfa06e43dc896d22ea06a2429c0810302202c39080870fe221540e1836090a3020418e8f1a9017095c7cc874b09bf096c7ca44c586d6137c1ba84c50cfa239c221862911f645b415f808100fe094c12d8f5f20a60af43e887cd0dfe1dcc3bb822f034e0a6417382888cfb239c47f89c1038626d226fc441010205f40c080e70a391316473837513fd0dae1ad88e708860204262862909be0ccc1ba836b0cfa202c8d4825304b63d7c78b90450576241c75e823f22cd202e12d82bf0102414c12985751ebe0aec0bf4683872a0bec1e0885911ca20245318a9901f61a0a404c7090ed51a0e42d887f10b2239442e88930e0e1dac12d8a630e621a0c260467d857e239c040807f11fe27444da89b105f60e54383867d12da06a489c852713aa1dac47787dd078119f64da88e7036e23fa26fc443098a18a415f835b0102060426f83052aaa1a3c33e896d03123c6c2ba868583263c4a33ec685031219f2347c08100fe06a41d58575079919f64c1898912e61864a6044df8102060422184c50c52239c03f84df0aea46a433e86852a7e25d44c1898906a21a1e30c8f948d0b020412b8ee28cfb23fc4b681b71369137e15f80811f323c6c12b80ac898b020426242bf81021e2496884df057e28a48a184c58706131226fc78925a20c1426f837506ee29dc4af44df8f120f341d688c709be19f48848a9115121e4c54c467da292256226fd13121a9131628c8180863f00fc94e8066859f0c1c36881f105910afe3c492d1144904ce00180468167103484440b18d8e03e2056c35b01121fa48499091008e000c00381890093556c09c404781121fb43f4909121261fc43ec835b11ce020403f910506be23fc47a892f0166470c1ba885313a226d414e83950e0e0bec02390d1016204cc000804b009206244b681a905f6061c09c84df015a44e42a189d5137e1b5c44b84c482670dd44da885311ea239c47f835b0886020403f800d015e04cc4b68093012a06a48b6826d089e116c16782bb057e3d8446795691ec50b3e0408ea902fe15cc056c1c31381011e14e833306b6020463783211db6214415d8e6f008e003405682cf04de4262023c04700920b3a059c35f125e239c47f808906b6020403f817d0302039c4dd831f01663b8c33e83bd036e070c78d896d138215d40d4467d81021fac44387ef103a1fc442a835b055611041b087210a3a15740e481931e2615cca4c8f02816702243f480b101650c7e17f82fb131a0a5c4da40b1a122424c05840b381121fc43ec831f010224bc0c084f502fa031447a87e92122424c221807f0166047c0c4805f28f64a048ff896d015209b421381a922da04ec2b9831d13823e5c0e188cf136a12861d583cc863f09c418f82448167202c447880901121fa484890930fda02cc33e86850fbe09bc02492ec8167128434686870d121a3c05988c30092003249ac7e921261fc43ec909686bf0a5449a826706be0d6c88289352ade55c41328f2eaae30c7449e8a2d2a810d7e49a910501121fc43ec82ab06fe55c4ab782651e5e557418e835f04961c8451486031ec63d843b987caaadf0204ab755718fd20d6c04082651db643447ad556f84ca3b6a49ac93503ea09aa4ffd1a911f5241e4ff8907036e25caab6c0812ad653049bd82751f2e0c7478c556ba88e092c3019050aad31e2437e8a28aacf0c2c16340f986161bfa058c0f90161530604094c11f2924d688280890fd20d6c8e1837306fe25044b18443010210e4131828b1db624d44ac90d104ea1e9c7ad8f6123a63d8aaafc7f10fb24adaaaec30b0d8e0b12886c4551025230e461803f008e443408f48c3801a02c405988c286b701fcaaf80811bea239c008802106b605440ad81611bca390c07584ad09321f5c710435b80fe0d6c70381d12abe44161558a9581121fc441181e486b701fc0408df506b6385c15d8de502b62a54aae8e48952b01fc0408df506b6385c15d8de502b60aac057955f01121fb440180d70932034c3f588870fd2424415e82b5220a004454a8e43093a38841f485a9082a391c916866f1c712a568e1807f010237d422085230a3a0dfc1ba855d136a4da40db8e4512da45942b98575227238e472686fd152a11e28e1c383070224ba429c37f06d626c21add55f00fe02046fa88e70556057c18e88531c92470c94687f10fd2001c42a909106be0d6c09e81370e5a1c9c1dd84dd030e390c7268e452ac715d447d485380fe02046fa815f2ab90d7e0af831d01120d7c42987eea20b01fcaaf80811bea239c15595631bca0aec70b815f063a02243f887e90fb22154848835b06be1c8488283bd1c9a559472494470e5a001c72181370af206dc0dd8914aacb110c1328628aac701fc6a080811bea056c05780890fda200cab0c11b01a5557e03f80811bea095c12d82531c2e392470382bb1bca056caaec07f0b5e4b747105143a286257a058c0f70162556e2138094aab31b44162555782aa05ac788555586c6445aaa9c15502ca39baaa8c4432a9f1d3431455499052086a890c25304ae3b6c15d8ee294a700fc94b808491cf)))) (q (q (ReplayFast.packedGroup 6 0xa7c12b824aa9e3095c04254c1820a06baa47c75724a54fe61f19181282d4ef638d8610a74b18f429c53698c7214e2471c8e30a714d5e08484c92a354c3636885b2a613221c4ea4a6994d2195283dc5870bda41ea97ec0352a1d4bb63378846913b0f7c44e8082a5a70a8414d9560a36f05dc8db529d8af2120a936c4e526b949a622494eea4a7139c0bc8522a40b158c26c945a9fe315cc7f851db8b7e495c2a951cd862a1bf28e4d529238745eca99516582a645928d5c45d07fd45c62328444a2cf036c016514d8a2211128a4c44b0abe11d2531c44b14c5450e01f92faa2631364284512183a24ef2884c445220b0f648e650d582a64da285cc0d1157d201e2b6849d0236059c8c687e7100e4db2858c11b2133054c97e50978d8a1be2637d10d0fc1078e00181e295330f54252850f23b52a46226866508ed2a261e984d908a2200253bc03308160fa20a2c14524d929ce85883e294c7159c23a4a2d8296053c05c818493ab113c9e349bf88b202524ddc4d9268126d633788dc9313064c984465d88ca11ac2ea46578cba10dc32b42af855e29cc9ba49838172051a4bac3d700b6494a4b9c17102de3612329c109025119363268653088925b6383873292cf02044a6c1692409252636980e5267d242e18086e8920f0c0ca4748ff917e19d247ac2f90bce1ae43d693f891e713d42be48ef84a63b4a474c6b50bce1ba2473c1fd0435234e35e82b0855f1ae415748c3860a22ae36682c4912f1f0c18790a6912745b447848538d821be2428c08122e1202e38383208d1f0edc3c246838e0a1daa1d7c3af066119f61d7865a86b71b0485c408f81023c640aa835b0aba19f43418db900fe392c347804b200602240408f190fd2023c405901f21220004221818928ba15c409b903f20aa0c743a595431f2d023e3418db9014e407c428905101023c6433e868f01121fa4300807f1c961fc43ec800326f602340479243207e55b486890470fda219c401804b200600043418db906b61574220801100320a4c2b8905510a61d3c0bd851d1d7e126406a83df022e3f2c205807c90a341440408f190cfa1a3c04487e90c0201fc72587f10fb2000c9bd808d011e490c81f956b063255b43418db906b6011c053901f0ae241541e4874f0711202e21c8809881e120a347c6831b7219f40408f1900fe392c04487e92126062404a844f014e407a341c0811e3201fc725867d01121fa48689047212600fc02f835b0aba110421c944d20061a0c347901f080e23647e5468f889e4f22341c07f015210e4241435b86b619f6129825b1ec241442d7835fa5ba3f2a1adc07f1c960d7c6dc803f01023c640c48047002200841ad8089207e1fa43f79093212220749ab8095038e3afc213811701d204ec0bd91aa86bf029c03f8e4b203e02a4227835f22fa021a321c44f06d749a4041435b81023c6426d953328b21fbc24c881d06b50d7e02380230022093c1298f61045a07e21adc0811e3201fc7258047002200840c491a1038e4e2c75f42bf91ca1da209ed0c321220924122842f000e04f2099c295136103e622d930d24b102b622d8642808f02040239553015a055489040ad8042011c0a8801111ce0204aa980eb0932555c256815501021f5c778404984a6096c7af404791ce020415f835f11ee02b478d8047036e06e44a089510f7e0a44aa3404781020afc0568f1b06be249c023824f01f2096caa88f16808f0afc1ad8133008e021c3f4909321220122167c08100fe06a4220857512a214840e182fb128102b61af867d015a0b3c1b58187145a24f40238683063a3e3a341c4db28fe53c2023c007008d0dae1af954106b50b3e056835f06b6550407cc24f06be110c51680f912c645dc12d86291f2903e615f835f145a24f416788e711ee0bec4a0833701f10bee040807f0352110421c890b0f8a1ee42a842cf90a23e62056c8e706be23dc15f835b066602b48a68377127a2504aa080f9810201fc0d4852705f60e541e081c310b2254447291391012259a056c35f06b6550433e835f11ce110404080110872008403f8187035202b449780f9057603ac24c954509b60b3c1c68319226e0ec409d81a72122226428381110aba1542167c2bb057e094c1e48f6281f30d7c0c380ad125e1a0c040807f0352149c8b6867d057e0aac1b580af0d1e2504485894d01f2126496980d681f3239c47b80fb129222ac36882cf11020b2449588d30b520bfca4780f912bd1a3e040807f0352149c4b183bb071a44dc1d88967034e0cc41cd87050ed603d408885b711d225344a4889311551a0e056835f088624bc341825b0c523f22341c35f125e0afc1ad88e70022008404187e92126424434180eb06d602bc8b28137047e0262341c35f11e612641f0467d91ce0d7c47b82bf06b61104040807f015a24bc33e86830312249c0d488531f9a096c04190530fda1d5c433936b0a451a0e4978441010201fc405852112c6020c0c487e9124e43440d4916d145a1a3c2a19139127a45dc34189408cfb0d7c056892f057e0d6c47384410cfa225c405852303121b4c493916d058d225e497808100fe062449381a910a6094c12d8f630b5e414a429c4410e9e4e921b5c25b06d519f6008802123910dae76095511d7902b612780ac86bf0dac127813301020dfc0c082bf06b6239c1af8089000e) (q (ReplayFast.packedGroup 6 0x4c7475156c787924b4287ac05521e95b160b496c0ad87411c0cf8f18ad830c74a238007026d5afe3e092d0ad7b0f2414c56bb889e221c44288890fd6424c3f2808323fe06c496f56b9822e57e2b5bc6712c895ad64379442ad67198480d56b189e61112b57c4d7029d5ab69a08173251520be417931a8c3f1c9c30f56ab8b96498ca36865514d2133c353878298ff31f463f82ecad53116440056a784c60a62b52c93501095a8e330866320654cfe368933ead43014420140ad8ece02b2b4fd30309961012b4ec66f28ed5a6e7c6816f1d5d1fd601f87f4ad331b7c32b562d857658b200ac027002a03c2b4bc2a3054a0e1ab4ac4d91b0d58b6b1692fca9e753cc80b569389c2513230fc6630c3d5a4636e86df0f9d5a3e22795cead1b4f3c042568ba1264a0213bc45b007e1fa43f690930fca025404b827700c95a263f993d6acf7405c24e8ea8a0ef119c2e5967b28da59e483b56878bfa199430e568584da0a62b3ac7cf0bf21d94b3a568388b65a0613a9075a0ea0212b3fd59d029d59f645191290f9953ce0b994f2acf7119c2e590890bf251b402d86f705da59e614087750cad59de2fc85870b7509de07b83a104ee488a09ec31d02be04f494556758b7e191ab39c7eb10ca2272b38c57928c959be02b83feacdb05ac8fdc72523f559ae28e8521287712640a8943aacd3139c0bc8520abf30aecafc55fb82ee57ea996c573265951d6332844d28e9599e3329594accb17dc212565f886a11b4919965f0a4544c62b19130abe31d3caf85663863a04f2aefc4ed2bbd59860bb9082acbf1d3c2c1548982f65222b2ec44922fd588605b9620acb70e9c1b488a2a32f05c43929196819303240325659a4224702a6cc15529b24c7ab2bc3db03ae00b2b2ac2a301dd594e273814ea63f055498f5463a8c61422b28c6c90b75593e39090faac9b0ad418b564b860a0bb2b24d3d9110d591e225906cac8b15c423d5643a8e646ba0aec4db093a05742835641857203b2b1fc4d10ab558f626d8d64ac771b8c36f855482c71cb40b18508ac731d3c3e85321a9864c82b1bc6cf096558d61ff96338bd61012b18c11b1d5158be96d8ea8ac5b009ca35562b8bfa114c40048058236492424e8167100958a61d68784ac4f221c8c3552b8e761d1ca9556258e360cbab11c3ff080a172c21255b382ae0c74ad95621817206aa86bd16901e203ac18490d6ac3f172c202461f8bfa187ab0ec5750a39586e3bc871eac1303dc88840c981921f4a9c5c0ab2715048e0919608ac331dcc2ba87ceac2f02f40165615a24a1ba2b09d3c72079584634d86ad0b65583e0178121016e03aab06c2e10355582e0ba814cac130ae4a355607824202dc08a539f82f6147a8c8c60104aa4992218c4db02c610c2427c567232108e62088239273e1002118c0310462213ab02c02703f1580e0d29601850e4702aeac4692ba957fe8b4802cabfb0aec1c440d7800e035aafdc4e70a4543d62e690f4909f0ae40fc47d5909e1f52afcc0b902ea51aaafbc4e7029556462769590abeb0aec09455f3a6de1112af8c1790a4957be18c838ea75f4ebca8055ed82d20722914c6072451549e2739526a667139c99955eb8ade57a61de81c8abcf05940aa816b1ce14c8e0fb93229cd305a40b28e68abcb053c15480c12589578e0c295910301578626d81610a11577e0cf95dda102576e00d814eabb3095c6c555d7887e18a2aeac6e10dc6015c20255d3891612caa1dd43b0111544e0af831d2a260222ae8c4db09b235a2ae7d3a908ed566e3ab959b2a7957363708404a637074498d55cb9b7219ac6dd55c982d649eaae3c4532885474e23682830c0e474aae2c2571b11570ea7b8a62ab83094c7a655bf84a63d4aadec2531cf956ee22584dd10014d0626c8603268156e608d92db0002034aadbc045248156d626d84d91e0d56ce26e818b027556c615182a5071d56be15482a5029956b62268ebeab57042c082946aa0bb159c2b8905cab5315c47cc55a788da067c14580a0ab4b1264a2c55a38d9e12e2acfc0b902ea567aad0c0b92b3f00d415d80f0ab3b13c4951559b887e1482a80c5672a01549e03f91b702ee549aaccd44b0105565e2128400ab2b02142269486ab27005c01581f8ab2302e40a7558f898a505aac6c4c508f5562e34a86a50b7156261988386ab0f101421055858b061482ac1c6e302220bb2ac0c389027e0e42abfc74d283d55f612b8f98a453172c9144c8b9916094caaa557b82aa4b72abcd0db053148ae22b922aaaef1b242dc5575a9ee2372ab9c55d08f555c60b592dca9f70f8c8c09148a9f345eca945357821a4d5a922c163248953ce13094faa7ef1174a79511185ea44429d3c69f274d4c0617e93f682a7054c98052e5a5ca462a07cc27501f1534622c94f896c3115ca68433f96c20cfaab7c449278d4b3e26e92ce96d7056c5b5556d84be4eb2157c2f7055d23a63cf88e8885b002c21642b7805e0adaa13c305284d49e602c9278a77b16449de5509805e5422111c0310445514e22a9452aad7117ca6d548188ce5202966c6c5259950a617b9428a3c705748f148c386ee230aab4c7c1225d041e1848106aac704248ad51698dc645a2885c6c32215556e21b8628aaab0a7414f95518c06092aaa3c55d0a41550e1eb8444aa271fc43019512aa37218c1f1550f853a) (ReplayFast.packedGroup 6 0x4b6a92dd399029946ae1bf80ee91df23bc46c4f3384ae3cca867c49d207923be47796cf25b93a2e0b281691d153e76a8985730fd2218c44e4ddb8ce63e62618c22b04420bb2477c049056e177c97388ef25ba0f74127815118625a4a477c04911de093c15b85df1bb53a060c490cf28b9376e6ed96d09cef05a40b58f9c9bb7376c96e92e702a237fc92d97089bff05ac6e04ddb85764b9c1ee817b07c6075c436821104561fcc3f3946f010605546b691b72dce57e2618c22d03ad0f861b3814e856f0adc1f096d31d75103e028840f23550f8673b80a707c20adc6ed8c3111b25b4c75485a32dd2094c7404c31ada60f842d18ddb056e23646ff8c312b7908262248474840b081410482ec9cef236473b83e1056e168c96e82532db139deb6988d907c20adc2d18e7704a6353273bc2b707c20f8c4319093049e376c73b85a31bfd39de3ab94212db537fe12b8e769bb70adc1f088d92da6376a064c2571bfd018606481e1000201840694d7184ae35c2b6bc29924030b5490055bd8b4656f2618d5a118615a0eaeb95a10a41377612b8ddc9bb7168c1298dda87c35a0c05388d925ce0f8480e561384ae3e321f0c2b72c264b9ca1f96d107c240f2b68d2e72d250f8615b968311de113c127823725ce0f44b6783e1010612643f487eb2126221ca4c855d0ae2414cb5e95f104da3c5c0c48098ad9f0594b09569384ae3e52b41d2e71b6e0adc477803f263a584e9738ebcab830c748b15543807e4bec82154fda9fa550c21055458ae24012a89c45f0ae65a4a91dc15f1ac948061698288a2c7109c21491f49fe30744a894c23831637ca610cc2118461ac27d0c43f0a453c862268e5a9c1f180cb4142b7856e2362606d2e71b6d1f8e394850c856f095c15b87e3181a386c70780a71b11383e01f92dd02a205540b58ee71f364ccc8db84e707623fc47d083e322c64bea606cc0d0fc6168c1298f2e981b30dc3f1c2b7014e30343f18f2125ba093c1ee815102aa05ac70782bb07c621b43f397091ad65c546df5067a3d20e42707c24f1c1e3dc63ab953d2bae182497985b89e431f8c60692dd049e5c5cb8347e3981a0adc9738dcf1cba3c8410894d128de0c7c83387e302a205540b588651e4a417c1ef84e70ae648ea790d2dd049e4b9c0a896d71ee130366068211045e3c84b82925b28dd3c861178f20981b30342d192012a8a5c125f9c24f0eae54f42cf95b12bae148c25392c504a62fcaaa2c2b725ba093cae0816b0b465512ae0c03f02f61d5ca9e959b0b3e56c4aeb857307c6148c43184a721264b1497d8d02a403168c790c2531c0d303612792e711de012401a82bb2dea4bf4013858b0b4e4b740a8815502d65b5c0788d6d1b82303425396cf266537e62b992009833055479048efa5ce392215bc0a918320adc7c988ef1bf2406a7b3c18928b937e6b748df902f640ea707c2531ecd37e661896e9207523be97390311bf24b9cb74905f02f6093c1ee81d71ee10ade97382b71f1a3e54ad096e91f1e168c707957b11dd383e27383e310ce2224a4c855d0ae25c4c29042b7856e383cad0c15125b9383e2d18e0f2b8151ae12787572a7a164c2cf95b12bae556c221843d0a46129c95982531919383e96e824f1862113c11b816b07c6218c4339093111252642b881b5013209b4b5e9040986b0db407842b7a5ce0adc0a8817b01061fac443901d089e584a15bc237005e093c9738c3519ea33dc1298f5505764bf4111802725ba0adc074815502d6048478596ed204d30d62278c351c1d46061298f689c1f4b9c1f191812c2530d6abd8237005e093c97394f714c6012415d96f525fa088c0138f17208a343c15b91b7033630d2706c41107fd37ee1298f489bf308b47b84c37a5ce3e52618d59b0aba0f8c8c09498983302a41278c191c7e386c6188c3304a6383411682bb25fa088c01395c325ba395c0a8815502d60adca358df91ca204848db8c3583420bb260cce17186a168c60c4c35a5ce4b7461b8c3502a205540b58dfb1ca6383cb6895a0ae2f0aec0aa816b1bf23944b8ad5f9236e1d5c8f49580ae271d2c7cc571184a63d52b87c2531af1306e1298d7c837f06d40df87f498334b740aa816b04a6306c60c8e091bda1d5ca9e859f2672494ab86c7390d6135c61298d709e67094c7994dff84a637fab85c55d08e95c26b6b821128dd3dc61298f70ae0f094c706570584a635da350c6a10965383e1298e0ea57319ac95c570383264e0ab79d0932de55c061d6865aac33436cb0c56ff8e761f32b7ec0a71f195bee0b48f8c902711542358812add709f4b75565585525952b2fc17b2cbd5be60ba923eadef1b8436e85f8adeb0a8c15381f8ade746dcb78c18727055bbe28b84b4addb0bb41919332add70a0417656e9a7da2752b73d5ab02555b960b281691a9d57be15d95eeadc7426c31a9452a2c306248b04d5782d605946ab56e183125b02b6fc4610cb54ec610c93b0adbb429c37e86c50a454bae8db933325d657eab6dd2811d7d5b660b581651d01592e151964aadaf0aec97e802707c651ac43681170fce4b7a918c0570442174c9184a53810a1fac44387e92126113c52991ff2dab06e4a4c41d7806a0aec97e802703ae437c07856d382ca4b72b5dd6bb28ed5b4699984a7095e165cb67c3270d615b3643787e8ad9752e40e356c9807a))) (q (ReplayFast.packedGroup 6 0x554494783190156582c781565f89ae3d3c0e895510fa60c6405581352c163c1296cc17b095a4b629cac07f02f612b42ca85a52cbe483c9ca92b0ab8f028cae397491f7a409c2d493e920621fa443795b6ae93180c22983d327ae1fa443788012b6e5d242d4901aae933edc9a084db1f72542c77755c787d6571c9eb962f1f79571e0bd82630fda1f9464550b381e2009c97e4c8b857600d402290a900ca084408b90b325f9170e0348f8d2e92031412b8489a36a1fc43ec8c8b04e7095c8da87ed0fca1fa443787f10fb2011422983d32446571c1f890a900ca074498d95510db6170c10b81190fa609cc18e848901695d267c681db244558be8c5950f8b52108a911c603008a114c12b91b50fe21fa43f687d910de1f94a8795b729de019436c85c30232488c139831b049156fe05d9754a8d74f4ca35554782f61d5c1f1886310ce200444484d72a8e11d2a35c3dd2e9651acab89748a8d701a4b17974b02f65d5c94c88712b6e0f8c43687f3010a51acadf5757808a01a497397571ea95d362d19024ae975d2c2d183e310c621bcadb901aae974b9c80e5749ae9a3d3ab17d3d32e9535d6ba68f369aa7028cba68d7480d35da403480a32e9258bc6a981652efa4b746c7577d8146354c0b28da90b5e36ac330922caeef067c050562f808a5d24bb497771d5e56dc43b87e72c5d5dee12d861caef356dcb6693e8aeef4d6c80d577190e21faca9d5749aed201a405197712e925dd62d192e71b555d26bb880692ed2011497385a32e915dc6bb4973900d25da49dd85a91d214ed6276819f27695da6bb480a32ee25dd49fc8db4aeeb50549dd8ebaaee35da405192e700d24f4cb6985a31ab5531644388890fd621943f2808307be0334a6254098b62167430d920f28115da603497692ee15dce2b695049b9f19943348dceaee3028c6aa8453014646243f58887281a5d7cbb0ca911b6d5d7e051975f2ec23642bb4d3bb282a3aec9dd85a31d7a572e12d966680d3028c03495cb2ed239f49dd8d74aed3028cbb4576f8cd2487abb4d3d32da63532ae5c06907ba5d3403484530c56028c973970927a6094cae7917f1b6e36c4ae585672dce36cab1cc3c92c714f4e94c93fc898b15749e9406980d2028c6bb93bb1cfd01a6262976900d15db610896bcaed750c4358526d89c649b2bb4c25308a60214ae787f10fd21f6443792690c6a4c6abb3c0af251d5876270961cae5b0a3c05057158316435426e971483bb1c849294069898a5cb40ee963100d25d9c1e99017203a4fa42fe825f0fe21fa4b1587d91376135c26d90191e0611b40cf95da83bb1314b1880692e5a0774bb3c5a120354a5e90785750a3a1f3425287710d61077694b9631008a0f4c80e8ea904be02140b287e90fda58ac3f2880309ae018c0ee80ab000e02bc7818179029a5d9618c928ca52f58c40228f8d2df6097494b8088898b5ce426284530146355c04187eb110e5d7e9e38db0898b5cb4b9c84c52ebd56ee2b395ba898b168422980a32ec619a43358d59098a5d82bb1c2532b9d5d861ea80a300fe11d4531855d1b6630045ff8dbb08da13843a592b10a3a182425584a525655d7e0518db708a6199412f95ceaebb0c640a7573981463692aedc1d12322511c13683192bb60282b96d72d2e7150362b8940cae7b0944b9e575b89b62004a8d5759a2b2524ababc45307a65b44042860303a21fc43f487d90fa62004aa8813506324ccc7855755892e21bc25f95c6aea705a496e57518eae05ec133953d2bae556c2c9859f087a148c25392b2ae9f13b40cf8148ae9b5d1c7da574badf64b72ba4d31d1d615d1e12988d8ae8b09740e88a94ae87067cac85741814635dab9fc0b92c155cf618e9550ae77136c0ac91faa78b011422993c4902b086440a573981463642034c045043201a4920573784da4c6ab9ac30104355cce38a8610ae634d0444c9130ae5f1b34165572da7763a4ab08d6f504ca5842b95c3d500664652b94c15f292556ee26e818b02aa115ca6c808300121fa43f5887b2b76221c29c862f2a015c9e1298084acbf12b4b2f52af8b7a07649578404ae4b162430886950b695c8e2b88478ab2b19a4aca57218d4e1d6ab8fc10909a555460e89550ae3b160c5ee571b84ae094c7955719855a079254ac16f055a2a52458c8b12d0d5b0612c96c0a417482c09b5475a8ea0f8aabbc3db087a55dc314571780625bd2b8ac811114a14e288cc69f03b13b960ad8ee4983305ac60c5109872256040bf46258e7e1d4431291089e63094c12b8f309ce344640af81731ce139ce0aa81651ce55c4e1298c92ae23555c96e559b82f6566ab87c15502d63c127b8c26702f63dc2b73c4e10aea5b9ab84d3ed2add5c1e1298f508c8322e43205705820a06aa417c82f07c55bb63ab966896c3199c5b056e78e9659aab6dc543099d5b660b2922ca13b40c47578f5302ca54ec84e9190aa5f1d3cb3447438e8654ba6fdc25b1bf55b4612d9710a0bb15b482e4e6d82ca055473651078d3a441a57ac34d15e9512ea2580849e67096c79956cf82d605a470c4bcf82d65c3a5a9c16b02aa359a5a8cb51179e2f2c2f28b52a0cf05440b2816b02aa354c6d38d6305761d5c8db90672bf15a4e27391b725d64ccc97983b1094e228c9628628827704dc09d80072b7b10bc1254ee982aa05a477452db807e) (q (ReplayFast.packedGroup 6 0x207427b812708ae015c2348409080217242e7966f2baa18ac03f86630c7618dc2e181cd038e0eec0c380a12e5a09fc14589170996131c38786471ae51c3e1ea861309c2358cb9984448b87028c093805708d2102420085c90b9e59bcaea91890fde20743f688030fca1fc43ec81650236184c80c84cb098e03542e180a12e5a09fc14890210c8f33946c391910ee2492c7a645c38a9e067c0bf8aa481ab157403f84e125621c3c08d80d901aa0aac0558001015e018c6af821118d6155c3b8861089ef015c2348c8b081210042df816523121fb440192d30fde20743f287e90fe222e408d85df0bfa028c98e806b26da001402180411002049c2e184f71591170e2fe81c7030e0284136828b0c8e2ad436b825f183513de3318165191610240518127153a135c02b8469080217242e7966f2baa46243f888b90bfa01fc2ae84f71202132c263870f205605fc67485c28e1f157424c92b10a3a16943878ce50d61240633189009b0f0bb437b87cb062e16a42d28749059535ce2c28ab784b62ada6b1d1bb232216a47ab45c3a1b6067c2e180a12e5a1bdc136967498d7061c0cf81a5038a31acac183bb0dee0c5a6afcf0f033e053c9b385569203240480c4917a32216a47a8490180ae11a420484010b7e46243f7881d0fd242443f888b90fe605942fe90d5120215f467b81c7122e061c40080a10a6209b43234cf78ac6405a480c05708d2102420085bf0bfa184c3158cf7038e061c050826d0516191c29888831202354e2d496d099ef11a4204966f22d2015c20085c90b9e575403f855d19ca408478184e7256233dc17184c903324dbc050814f02f20a44b3e4cf780ae11a4aea90db0b861bdc94487cf04fe32361dc91c099172deca3a8e930cca1134a439188983707340e382f9073242825fbc2ab2a452f3e7a789bb1ea12dee9738fb48b874844176827f014112260c38335038909ce05c91b702ee4cc48dc4069891209cc03484530146170c5bd95cb19162fdc60d9417110e1fac0418dff0b5e2f3a60dd3ef1b7d2fde22995951b7e470c9e34b7b814616842d49761110e1fac042825b18352c460bd85228b8709ccb9c44898b86122413980a316222dec6cb8d9317974fb4a0b4b7bae124fe46df4b1187d6028c2e1841f091209cc034845307a618ac6d38d531b1e36a40b592e70b8236ac13292730c062dec58882571f1a05d4bad8d628b871224139845301465ce42e193ef1b25170e13984892e72170c05197092e8e35e22e1c4530146170c6c9816b278e221c3f5808704b6168c6cc45c381465c2497385a31b81122613980690146170c2448bcb17ee35cc1298c8c97ef323467b95750cd23dc4ae24bcb87d6028c244841f0b8609cc3158c8d24e62fdc6cb85c10cd22f2a5fbc069049e09cc0518cf71b0e2fdc0bd875705764a641c8888707924fe495c8dd297ef114c6c48bf517ee19a490f815102aa5a4c6af4d8788a60ccc0b4976f2b8933de2298dcf108d32362298c8d2b2a365a646d17f2b9e15c42b386691b9e374cb738dc697e749cc5e54489814601a413985c30912168c6468d7102f62fca646c07f014601a413985c30912114c6468cf717f62fe4ba88d8099ef45fc2ae85710ace566c7cc96e71b0d32362298169010e1fac44392b925ba5d7a5bec59f2909122624480a31b320f8c43388892ec11226229848901462df4973825f1ae52df633295ce891319941f580a30912098c20e825b16f91226051848925ce3602244c2590911170e139806907d618ac0518d531b1e170c20f8da925ce17046d5826524e62dec12b8f8d02f6419c58845c381465dd2244c5fd191909ce0348453091209cc9f7941519ee170c81d4cf784e61684229848927de09cc67b85a9207a3d647aac25f2ccd33de229848900d209cc01b83d5008a12b42d485950b4a33dc7aa9031110e22243f587e501060214032815504be045c8dc8f16a0634ae4548847520a61574a444f558b5218ac6478c91272933de67b8f55110e1fac041808502d2097c7ca4f5588a601fc5488a6308ea343c6868f95208a1574907816908da147404194310fd256fc3584cf79ebe33dc7974f538e5a186a785c0b90301323633293c084e71224a358273282a3f1a139c06928d61224646845300fe4fbc13982670b463c2c79d804504a64eac04291790cd61fc41088fd70fb25cdcb5e4f0b84ce05ec3ab95b1196a5d42139c48928d63234a358069018a180c2d1971b275602143f887e90fb221bcaaa926904e618d49328f2a9aeb05547794cf784c2599a646d5cb1f9121d601a8263045e0aec85946418c8221d2645c3eb26fd170e1f580a326fd1226a35804500d2114c1e9807f0c06170c6458d750912099c2d08c8d19ee3c2c1298815204a02140b587f10fd24a3c3ec88010156554426b84db0632582c7844f0b9ea65de47a74cf782f61d5cad88cf6991b323440a8cf2891303147c69613091133de1ea817b0eae462c25692a719eb10d42914c8b83b609949118f8d0b4616bc7dd95b710e221dc3f587e727d2322c0bd8fb68b87180ca35804500d2114c1e9862b0b86571c6ba96d125b23d5467a8cf7102a40c49ca902727d205ac3f887e9251e1f6440080ab2aa2135c26d83192c163c2a96cc603008a114c1e993d70fe21fa42ac87d91002135c96c965f02d6136c02283d31e9a) (ReplayFast.packedGroup 6 0x319a44ec44927fa1fac43294f72e1622725fac0a308e2303c5fe860723a61124a9e8c1117ea15c4969c25722fd4ad66718c0918f6486e0aa921b27f934ce15292892666028c03f847105b60a9c16f82a907ae11a402b802d006a4b9c8dc92b5050647040d584e125aa324c8908d330b96588c2a78656a56b344c1529333256a55ec63a52b587ae01fc15382a900ae00b401a84691a1a138422683d100fe11142fd92b52a8e320e129825719054ad622696e72b9e19ac68c5289996255c467e5165a2ca497463652678fd254ea92ec1552447020c90fc7eb110e298a607c0a3181e01a45fe5165a2ca33f48e1c44b27dd46ee141846f0c0e19628dcc0a317fd459605182a505524ccc2738f0f029e061c62781510ace020c3f7881d038e046c5ff50b3854e0aa41eb925ca1470f5c15382a9005e4972850c2f1213b0cd485188a6a0cf13b40a7503182f23c3a7b8c2d105be04aa03ac5171e1d01be0378075232925b635e896c9eaf04ac0744f0f89ce56ba784c18b15b13b66075830901e137fe12b96ac9b57015c23483d700fe59bc20091690b9e54826c3c59f256535ce90e95289ac7422cb434273ab9609ca6a9c05708d20f5c03f8d5280d708640354d5fad2a36126a9d66f2a2e57fa67bc1551ac933a60aa8ee0958b132c26385c90b9e2b125bdd2670a3909ce13980691fd929ae3f493e88443015c23495d5044208ac67448b5895a05ec27093292562148c2c48742903320640e3461f81720c9cb054273808617f45bd803704e629ac30f88b52d665c3c8c24ce9a66e5cb2645c5b1219522d602b83d700fe02e40cf90832b2200b40a88319039e4a3230fc27307ae01fc02b8037232a11a4aea85fd081259bc20084cb0b9e22d4b8780830fe21564674861f0b0a150c2a090db238209fc17686f729da1f2a30fc8b52e1e020c3f8855900ae11a420484010b92173cb3784c709960f5c03f8037232a17f430f85a92e1e020c3f790bd0fe21564aea8c8b2042539c76c8f4f09b647ea5e7c28b2381187e2fe8f8d0c3e2f3a674c273116a5c3c04187f10ab2015c2348409080217242e7966f098e132c1eb807f006e4654aea85fd0c26198c67485850a86150486d91c104fe0bb437b87cb0b521c843a48f330c4133a645a970f01061fc42ac805708d2102420085c90b9e59bc26384cb07ae01fc01b91952baa2f3c8108c8b8792306e3a48b6e979f3e34130902100ae11a420484010b9e59bc26583d700fe4654aea90db24ce2dba45ac05708d2102420085c90b9e0f5c03f8037017222d2535c04316f609cc01b85fd0afa1d546458ce92e1e306c04186612ada1fa467b87550bfa29ac5e7826304b62dfa67bc181164133a605193d700ae11a431583d700fe02e401685bd080a17f43f4901b0cc255b4674816b202d33a63aa857d0bfa53cc7c6817521ae254c87795f9179d322e0218b7b006e015c23483d700fe1024b37840122d2173c2e488b5805a16a40ec427387ae01fc02b8037232a11a4aea85fd0146462c256840904e6322c27092b10b124ca467496a319ee22d43f9808302a205a429187431f1933de30e861b04c21c845888f8c99d313842ba851d0e8e5daa645d18b081217f460d8c6b98d65a2445a4c6b8cc217f4bbd4c1b9e1240b40aa800989ba536422b808300124ad25b7c7d10f9a1bdc3bb82ec95a30f1c37e4ac5a1b615d45b786b10ee25bfa55cc2632bf9187e130861e956f108c1f44ab5a9f24fa2552d6492a01245e48b92b08087572c02145c38b86030a48bc4cf0d4e4f5206ad4ed0a45010e754973901aa01a40218ff30cc25b62021c043023603540518165122e049c55a91c105162a9480d4ab58146049c06a819f02fe406c3308aa0922f46243f7881d02ca046c05181270afa1d540e3818723820a2c55b475599ee4062323d27d0a45010e234811b01aa322c2fe86130c56028c03f816523121fb43f787e51006207496981270c8e13849588755038e07340c38399238209b413d828b12024c74035936d2b72010c02082f30d7e245c330956d15a22ae436c8261264124062c685d68eab11a4645807f01aa191c27092b10aba1d542ae84690c2618ac2ab87150b1218423aacc8b01aa191c2708613023605948c487ef103a1fb440187e508d20f5403f8187033e07141dd806b26da084424c851d0a3e50c40be87550e9e027c4804647814618ac309811b02ca46243f7881d024e1fb440192d30fca1fc42ac805708d2575498e806b26da010c02084990c8e10143518ab50bfa157480d86612ada50247a646478c26028c0938647156b071c0c391c104da0a2c48b8aa58cc2096c55c491799e242740ed8c1a8c8f11a448b91c105225acc32349178c2618ac03f8111099e1a9c35584910c224ac2480c75b070a0a62387c6990d5616d206ac0a31b4a035475445c38d4e184227bc6d10d6103560348fed23121fbc40e81650236322c309862b014611a402b84f708ae049c2e180d5038e061c050828b1aa62ae206ac42700ae11a420484010b92173cb3795d523121fbc85e881d0fda200c3f287e9212205941ea861300fe157480c84c701aa1e248fd901709c2111438780a10aae09fc38a87808e1f061c0cf91651e0503560518127023603548108aa1030a05fc1e4819f0c8f2b140dd8aaa8b87028c645811b02ca46243f887d90fde))))) (q (q (q (ReplayFast.packedGroup 6 0x187a96cc40b00a24e9c69652cb81724b9295ac165223e462294fc033017205dc256934d186b30d492952898c1610dc0288a7726ba122c1ff524dabc650ca8b8c4ed01020f5c8b8521b9022424c74051f5a7a24ac28f5c573273d220e3fb8871110e220a8dcc05b2505220eb719476902f205c441515d87921f32861d1eb18a9428e3a694209e1f15dca324d2da4be29da694c57309c21d5c0bd852099c7072419d91308b1f081c2c785d899bb06249c14ca7810e1fc43f78559217a49343104c3582f602e461a933296ab028c15b4b038bce4dd257ec30f0d861f1c37e42b385ea033c1594afbaab6196a350c4b50172048c04086a115f620ec018922515fa048417681d5005a1b3c8824afd896a02e441d92cb2bf212cc24694ae8d431a4c3504afb8d5e1a6c259433f96aa0cfc5818afb066e2bf2581c349067a2c0a1a9c3531601324e6498ca7175a1e6c5f04ca78f321ec45dd4c938f5a1eac3c98bb098ff31fc820855f204131fe2b08565202d31f682490190ad640e21a9c33d06a62c1a3f3c86310da219c84987e711120254b6a92de98f719c47cc4c67814623ba631c25b1c1d3186392919298bb1384938915d10ad31561ea941c8a8b05ac0b28ec48a7f151429f844489271d2ca1040c38926043406149bf807e26fa41ac6c50df9205e40b883523e930f60378caa987319bc12f956d0852573a60ec05708d21002604c44f239d300ea7b847497eb12e428e4bf1a79a4dca5f6c60728392cd6a618858955f4edc9d5496f84a645e244ec2a50546099c62e46438f0e1f22092d2dd010a0544a2a408d885e142a037c12500de023461341378cde573a046c08d0c86093c44e813704b6324a09bc25f2e25023616d82df011a04bc0d381550312021c3f490932706190c4778cb1026e335a321c08d031205543218bfe811b02341e9804b166a25bc5298bf1155e30224b7cb35011a012c227896f0fd2424c5f6809492df25bc043815102812fb60468b3500960f4c0c3819312e231b4557c44f054a0aa40a08151010e1fa43f787eb212642f4443809525f6061c4bf814f17da2aba59ac24f22ca096c604889d2e250236636808d028205444bc87e921262cd412d8a5317fd2fb626b856d28c654a259acc09007e190c97d818712e1023604687e912de05044bcc151010525be63d941918c22274131824f236a318a046c44f212602344b78979012a061c59a497992f22cd6636897f854a0aa4b29497985b60b7c15281a70102050499990b302f200c464f8d0d04c2000c6278c9f152a323a4b7c08d2126113c15282a918ce0204273814f030e025401e972b11de329a046d093089e0a94154808d012a4bec0c3896f030e2abc6368051030e0a941548081029e5cac85184ed180650fc62a4971854a0aa463d90671a5902364b88d0d007a000c861844f05b60b7c4bc972b081610e4040844307fe069c639825b26f609d42b6853704da023463e897f18ea150432d49798d5a1a6c16e82db05a20b7c2dd85b3113a00c4a16824f216602047078c7e92e300f46338ce301025cac9738ca692df319c8338cdc80e70744b8c406f824a01cc0378c26826f0144b95840b12f101be0aa82db05be04bc0d3844f03120a24037824f04ce021c3f49093212202540008137063a327a037c189089e055415280830fd2424c8488099012a09b40008971026e08fc4b7806f16692cf60bd8bf4851311c40544073824a2fb460e807318da46243f790bd02ca061c06282a5055205040a7818509da099c59e8c2d185e0a248984b3d89ae05940c98d1d0ada1424144c7212bad01ce5f6807318da050616d82df054a0aa40a393992b5d01ce8c487eb110e1fbc85e881d0fd2424c0b280c508e20b7416d82a7054a0aa40bf81850102099c0a0814f0876135c2768b3d051230e42278095007a00b413395d706fa0a6403980a8967b099c23882db28421c843a6957f20ba16040e4850916762cf43cd8d288283099c040816523121fbc40e87eb110e1fa484982db05be06bc0a08c3d0c0e11ac9588cfd287e32c2624c7a7039130f66248c39854a0a8c6168c390ada1134a0681c9187a0eec62ec74d071130760928bed05b60b7c15282a918da139c0a78187035e30748c487e92126309c624c44f013209d46894c4184ae383a60ec2a9054a139c0a781871e1e0544040860725aa11ac95892dd183a329c6109188982b099444e4bed854a2fb460a933318d9305615282a9182a30fc22780811e1e139c0a88179029e31040c38257010e1fa484993830132312413a92d518b930869cd87e897db45945f696e919f92fb635686a90d361abc5f68c15182e30b401780812e1242cc610516588e2319602f80a8982300fca3e4c03854a0aa40c38189032631948338cba955f0a941548c7320ce347244ec22d2e2d0496051889d17fe028c16f82d107aa01fc15382a91806015c0168037024a00e46998c8f182200e416e82d10bbe08ec10c83e7155d34ce08d8c4e9823300c02b84711a0e218468982730b423432601c0a317fe0f5403f8c03006e465401e8cd7089200dc15182a927de303c07780f1022e054494f4c0f895a33f2601ccd723724eec627489d913a32c45fed6d3189d2fd63ab95b0913b459465882a525124ccc69980a3113a300c66e921b18e9227605192e7256a13845fa889d2af6) (q (ReplayFast.packedGroup 6 0x259c4a240df8612037c5944ae5963a253206fc297220e037c1608ae501c6177c4a48b510b0e0fa42d94ae5861252da06fc2970612037ca5b8b5081bf441c1848b2915f6166c06f82c101b60a442ef894905461b8490785230e96528c1708ae515ce175a594c6d1058d2bee14b830901be52dc57d8b2916a12bee4b38afa9653441c2cd80e30582036c14885df12920a8c5728ae712ea175a57dc95f227e24aa573c5d30c0e119cbc3865a95cb1b842cd8291052a49cc887860705c2528c467907f2e3e2d8c24b86b10e721dbc57d4ae395ce2ca457185e115c92ca62f38b2895cf2b9c59685e3165528461d5978493a345dc4e88a110686258abc3c6df075a592abc2cb1d034d496e1d589831299449e03c907ea22f05bc73851078612556258ed25b028d050e18483a702865e1c16247638a0614045254143874e0c24151978b163a0cac34e8143244a47a20a2c66520c1050e148911706120e9c19591072f162c7487581430d2a0b1c071897503f60a8c34e8c310e361a9489488a3028a1d8c4a49167041e10cc291865b2f0a0c2421982a31862252432d85d50bd20a54095805f2f1a5e3cbc886b52f26449c4ce57938a0605a47c7579194a22a5c4e78a8713ca140c31c83591f3d5e3e52a89a715261adc893578d925a252c4b289610d76449abc5d78715095e260b5816919452c76bc483a7163a48fc8754b1d886a10ecb374b1b874e0caa56bcad7163a2c6c2998b26963b14bc2968b1c95af2b6456b852b15b547e638991f8af130c241d382c72f0f1a5419557858bbe17523b1c1d50ec55e0e9919558a2cf038c8b3578182e24eca9b4d44d0fc120660c490d1103122960c984d9089e15b43fb8887114a02649b49528aeff185489851ed8aee47b2bbec72523955dee994924aaeeb19bc7ca976fa70e594a539c21914e55daeb1092e4aed34bc47c84873809649043348872aec3425497d575fa5924beabadc4552936539c25f843f24e13e762708f9c8c5b18b4a77575789ce59d2079c04b08aa03cabaad3e902d6479aba8cf79082e360aba5c44f10c6219c849886f1112571e9c1949b0a5a11d246ec44908d6539c8868f99110a19cc46e553f9f1a571c337974b2ea25d546c080a32a7d5d5612d92c6aea33e34ae3974b08924bb2ba5d2e71eed571e9738f7c83db07b4ae357498a2a12d2b9cc7150efd5cde270874b2772148424c973382a250f2b96c3d126815c5e24e945aae2711343349528ae1f101c6d050b580fe11bc85a4d639ac6021aa9fd2e71c265924a3b4685aa7e1a146fa410b908a0ee40d481af23c2042c0a6570d861e5b72b82c51906fa1d7ab7fc6b926ea4d8e9b188caadcf5b9c2cf92c4adcf18a42cf85932e195b561eb83d508415b4618e8ef6a1db1a5487656b38b160762b58c54326955ab635586a509e55a8ea1380eead2b17ac32b56938d2a1a942dd45918056076435586a50b225ac234bc6ab0d2e12cab44c1050a8e06aab3ac3d72ce93c8e0c981891e4559d622e84448cf318cc33c509d85fa1ae484e43fba2d200b41fd811309a522f631c86798ed219e445f88ea915f18d433c88bd115e23342e286810dd13ca67cc831d1e5159be875832b017213c4997531787aa4e1c98b521b889e486c4ea565f84320c7ab29c60708d64ac2b21c65b0caa082c2ec562b82aa58aaa4fd49f2e0958ae86887e9294d588e025957690e721cca3b508fa57a423ca4b560b82e252a2458c8b129e94f8e02293e2ac0f5134affc43f221957f62b995c988be120a85cc49921312a7654e80cd21712a7654e80cf15fd0a1e143908091b71c1c39888db0641571e18388aa8e6b1cd433f8736ab8b17a49415287876e4a1aadfc5eb250556e63da9144a3fb47f47ca87251f1d47f639391fc971b0d541a28b8cab63118c241513b886a10dc38f50e18d7244ec9ba4b91866e0d441a48b9097d34d9c8708be9176d565616a82e7025555de53193cd25f54b6601992d8aaab16bc7bc5547a5f64f34a80553b8066102c028807c9d0f05ac0b28e86a6cf1d949b3496d868225b287ac3d52aed089611290f4a6cb02e49b242b38d7e0aca44ec3c911394ca62749328aa5b11acb215399809a581a474c30111d14cd60889398821b043499a522788aa489aa91c17b2a594cbe040932ea54f0f54953464588ae191243cc60310f256daa90c715088953e605c93650d4153ce254922e8a6f14dc3f48082a9db1dbc32a54e780961dcc23580f38cb6195413685bf01e5530e22c90931002001497d423980a208e2a57c3d32c5552260b0845b0312490c53554858fd6221c23d4125849e049290dc887243622126c3c5931b0d51f6204907689f3221c27c94f4a7c711249f1547590761d72046c03307d2188424c808ca8d71aac34b84b6a8c7097c630c6630bfa3182a2ac41328c9503625693fd806e538a9eac40d28c94f06209918aa76f096cb4040bd80b202f41ff811121e54e7e1fe939ba8da49f29ccc54324f94e5696880e8a6ff51343f4511b8d92446c2dd536f84b63f229b6cbe921c22fae5f48beaa6cf4db48708be926cd4db63c9879b0f1a2ee25f5c7a717d52fa63d6879717d14d9e3c9878b17692fa63d18be8a6c30b7c35784cea6030e6c980534d82ce4d829a3d3470fed4cc627381770a3d192e325820b12012286ae488a126431fcc9f4461f89e2) (ReplayFast.packedGroup 6 0xaa42ae8483088e10d40a7805d27d2158c3f48c2f18ea424c9a9405da15201d468384130aba120c21c83d5014a0b7416f845d00ba465401b82a9054a0b6c4b881af086a053c35494650f0e1ab42ee847112fe305c6278aa715562aa4556839f0e121e6433c4c179a3a30b4628908f18e5303e6078c1719fa313e209918b1a65305eb65897f989e064c0c58c2d12fe305a627cc2f1a3a06244bf8c74981f4fa43f490931a02450c613497188260b4416f845f2bfa120c2bb812b0aba0a8c1548c2719fa34640b593e912e21fbc69990bd006e16840778d0d09324dda4b8c527054a0aa40b593e90fde20740e38187031216844b8825f194e1c948338c8091f70a9415484ed29a516d626c855f29bd0f9e84a89be854f1dcc8e84075a62e01bc67285df0d5a1a6c16e82db05a21abc16f82a505460aa409583e70bb21a8c22e84070906157403a801900220204220844307fe538c0d39361093257f42a084b70cb603a4145829102a2578c1c4872119fa49dc28640758d5a177c16e83e70bb2117420384830d461a6c1ea807507fe46549b0853d00724b542da40758d5a177c16e83e70bb2117420384830d460b7c168812b07aa1a6c35782a30552003ca71849900ea16d496a860709ae143c25b80e902a20a9c978818104ce33f493b92c0854f15742bf889d1906516467e40758d5a177c16e83e70bb2003ca71803d08ba101c241855d0b5e313c1538263052a23ec8c595fd00ea309c5ff8d012aa634cc4c448fb85be0b44095869b0bbe1bfc35486af054a0a8c15484b721d203a40c08c0f0aee23ea607c1510d5e1a6c60784b6989f1ab42ef82dd07ce176400794e3007a11742038483052e0a4c6278483054a0a8c63685172d2e0cfc64f4c6d85be0b44095869b0d5e0a8c15484b701d20544607c499184e303c9ac8d00989f16bc16f82d102561a6c2ef86ff0d521abc15282a3055257f42bb84b70eb203a455c818111f756442a38d0d181e34643928bbc87cf1a6c16885df0dfe0f5435686a905ba0f9c22e840716a20ff42008483051e08ec9b080190a7a16bc2a084450cae18421f3c69b05a2177c37f83e705be04ac1ea82dd05b601748ca8081034e313c14b8c6d090223ea636ca3f1486178451d4c4f8d360b442ef86ff07ce0b7c0958b5107ca59546138bff189e4d5463643e78bbe0b74168803907ce522e11d8b50a85f00fc129929b10654db60e882532d494c5e05290a8977b4d9c9b68bbc854f1ab434d82a7054607e401c85b2a2cf4e3c940512780ae11a4acb50a980de3392846d2b7211a4a02647c5a9191d39c659880849a5720b446a890a9663480c8544b2d8c024662572d08d29152b7e430800f0812498c30783e9091648ba542c3a101ee1f7a34fc5ab262d013e027907e8b170f9425a40e3962a2b7c2f38b1280db059474d404f80da0c24afa804e81b70f641ea8521097501c60388b23150a2c82038c07116621e9459640718f562b92027c3092206036c071810700ee50bc368806d06e60ddc15183c3009e01e42fc96f72c964894103925b07d218a4b3b404f80da0d8c1ba83092206036ca17807100ee041c07180a3142201e41e191030da21a7c02782912d8e161c2c5820e8d3f1b441b9837506c60ddcbc3964b0dc61b84b1d869f15ae2d446954071861239c40384fa189da5cfa038c30900e204a220cc25b1ce501c6b8f91270da201b41b9837506ee0c2415d978f025601c4bc584190b0a160c7d08cf522ee138495885bb07b6162c8b3441988321054096578babae18a42918585083210542c485b88d3f1b8434f96f716a25e2c2da578f80da0dd4184971f06ee0dcc368942f224e0aecbc78d0b02555e3e7d0918b289e59deb3b812caf1b0f5431485baaf17575cb9f8f1f2f073e84a27571f879201b2b63c3e90b7154e61d68782aa3f05ac6f354bd8e2e42baa5bc16b02ca3a52a17d6c700d94b86232841ea5475cfc30f92a2a4b7110ca8f51778882148a893c30901ca04a278fcf1f02b23c5288bc49d1cdd441e0b0815b1d953e0e4a2894700593c7658c86b716453b9631c942e9ce301dc0954d858bce242a592c1fd2e692bc65838af11649359e273851c98ff159c7db4c7d9ace057c6c24c7b9e3a3e42597cf991f2215947c6413d84ae04f2595cc7f18f92bc61a28af295cb1e845974a858f3e2caa4e8c0a316aa389a4b1c43b0a3d01b6893806c9293445c73881711dc901b6023806c8d0f2564497844313a218a43438962858b07f4b9a83010d6e52f20a1c1711d0501b6368806c820314cc080406d861201b409540df9f2a31ec7c6406d852a037c18482c702862b949998a85058a252406d80a3142201b45828af09dcf5a841ff84670b7901b611680db05465bdc2cb920f00da029c9918433220a54e428f85230f8a1c342ad8582960b05540b48ee695ef1b7436f87c895e30a445828af7047e2bc2572c309058e036c542814315ca528c970925b00da251cbc14d0b814e16125b1cb631f063e525b1c7290e4e3f4a595cb310f562c9257dc31d15f52ca65898b05162a2c5c3c98f2895cb0c241628ae5045a04aa572c0df15ca5bdc6854ae595ca0c2416282a321b607541638a8502864b8403682950522459c58ec933127e08fc49b4afb84ae2bb2572c309078a0b1c06d8a85028604ac0518ae481bf177c05880de95cf))) (q (ReplayFast.packedGroup 6 0x13b40a4432988d6218caff8f56859f0ca47c680431b06028c70b8ca1193e0b3c7c983f11ef25d441ea80330b423e546328f97285a3e145e58f8f0b520fa42d28f2f094a50648ec87e921264bdcb818ee321563e42632c3291f1a010c6c180a3059e3e4c1f88f790b423e5470b8c378bfa113c9db43f186523e340218d8301460b3c5aa432987e23de41948a6f814a23ba194cc6b07e23de404582b714de0ca46c14a6f94de0fc47bc808b056e177c02f96d5186e3e5c1f192dd10c6424c0aa91432ed23b8a537c3f11ef2029470b8a6f1f2e118424180a71b060adc01f92371e5e4c749038e8525ba05ac0aa8f8f1dc614549754a6f814a30dc70b43f198ca0fc47cb80a51c2e42345378f2e98d7029470b4c3798c630dc7ca4a6f8b523e4c2d78c6b1f290fc60538d83219a3e4c1f880a514de385c79785af1f2a180412d93d7275a1fa433690931f32450c7878f9087e343347c980a71b06101c7c2804518de3e54300825b014a385c22a80850fd21fb443787e507e2019c2f193aca1d3097c6404c6f880e3e148668f93014e360c23080a50b5e181c70b8f2f043231ba537d0cd1f26029c6c18219014a385c5378f9521d253447c850e98c0e1184241855d219a3e4c1ea92f11e1e57f47718181129a431c7c784db01c6537c149940494df029c6c190cd1f26086412f8a6ea19b029c6c185a90826519479780a50aba168470b8f95007e506412f87e921264bec7c88f0f2bfa3e647c791fd1ae705ac6534c738bfa31ca61bcc3718cb029c6c14c37a11a3cbc8b3955497975c247c64a118fd6589a403c4e7236e4d940d7432986525bf23f3c53904da1d9432d432981160b3e70b82cf1f0a012ca098f972aee3e4429b83291f2914deb2489b48653181c46e42cf9c2e0b3c7bc844f25da0ca47ca44df89ce02e49bc4329a7f23e5c96e95c30c0e05547c891711dc50b3e70b80431b06102c1678f9706523e542d78f2f09be2f2c7c744dfa3163a14aaf91888653010c6c182cf1f2e19a420583291f1e462cb6c8e8486535924b8942cf8086360c20584672a22174402883ff0bbe385c6508c9f09be3e3c8c58a771d0a1b3c24c848b231205948ec920f0fd21fb49589091100600840408ee302fa4af484c95411f220b3c088854f0652284499a8f990df228c226fc0431b06102c233844f09ea05ac29b8f911ae6010c6c1840b00a2119c1ff84cb07ae328464f86730cde3e647ca877325124bc432d97751dc60604b75916d2a81010e3f38f7900be11c4403804309be3e14211918b27c1137e0218f930fce3de440384df0fe2208c632866f186e3e5412785af27623cba632c0431f26137c3f58887282e3e5c23387f10ab2201c3f38f7907aa328464f847708f651dc225855d1c2e3e4403f84e117da4794b278f9489bf010c7c98807010a093c61b84df088e119c23484771f2e385cb45888489bf201c0218f93010a093c61b80830fce3de426f96bb1c2d30de339866f0cd23e647ca84931f2d137e26f91891d09137e03f81511942327c8c592a709bd010e3f38f79100e30dc91e840908e23194a868f9700864fd261bc7e727ca3de2403d3f108923e142268f97089e385c2258f91084e3e3c3f38f79050647049f4816b0ada061c0cf87e90fde1fcc7718181212220748c681392342071c24c80ab1d0a045c8cd47e7986e1f9c70b807f00be56848748e85024e201c8c4811b02ca23e47c787eb287a4334443849927722fb47cc92b91f2d43a63f38e17219a420cabd8ee2a19b570c7c847e7807e113c3f383e2a12b113c42350678ee63e427b8c37907993d5e4318867289a22242ae82089ea705e49ef4e0f817600d40bd82bb094e03c2699c45f09d2111268ec4912a0d341e21f92f3267133f62ba973680b7016c2e9840088e747bc239451388de144a081c103025133963008f52991f0f243e545138a2e144c28d91e49907181ca9e4c81a5364ba254cc4ab153131d62c38d2c98e71984ab64c6f808a31bc0334c6d8ad6533a627d3290d3d23c621294a486230c444784c3f8c0e15f4467858491230e9c3e283690799040635b810111221baa617c30f0df530b618787c71069305e1d691e091db0f3425083a70295220636291cc86ff0dfc0c246838a660e940808683110223b2607c6c72acd2ff609f809f0351044e0899482979b433486586c10f99047e07d811e955b122c5e647338d121cca553d739228a18a2404c0eb01de0aec0c046af88ba2022356c72129bd143e23f805d196111fe5fe92e71a1a2a9c00795a1262e00d400b8011215201d402e86ad0d360b7416886af05be0a8c09580ed09662ab428785730af211fc24093610dfa527422286070bba0adc2ef948a955b2a9c01a95a100ea0a8c16f82d1025603b4357805d0d3612cc24c959b19061f5a555c5df056d2a9e03a82d105be2a9c1278aab28762aa2555c07505a20b7c15182a91ead2a9e03a82d105be0a8c1548f5700ea0b4416f8aa7155304acb2a4aa780ba1a6c35784b30a2e146cb41497f8a2e12ca4b8c51509651c2684991428d53094c707439f84ea0506129907480bb017403ac0a72151017603a805d191e341a02ecbff1ee201d485480a51a0e104c0a082df05b625c40d7805d181d05060a8816b02ca05540a08c73231630fa02ec2df00ea42a405282db1a0e25c40d78413054a) (q (ReplayFast.packedGroup 6 0x3f0c74984b51b2205c4bc085b51f523f148b881831619118e01a85af07f212d40f985a316a216fc3708c590a22118c3ae8e93182e3f0a655c6e1002e00442cd85a30c461974222943109d2541a60bc06f0062005c008800f0b3616bc2d186230e4236440b897810b6a3ea47e2865d088a2f1e63783fe8ebb0fe401a80170c460f8c43688670fe622243ae8aff1d6d2f0e275950695ff5104a0b911722923afc8558eb88ebb1274326c03107c6219c444886d0fe6218c437806f07f2188c6d8941724d2020ca4a903f1ff605447888f8f1a42119c8ea95068a2312d47da90171d521274231cb4d1782179c5e143f98b3607cc60b864d08c62d442d180110c46005c37086c90b5e144462c8aff241e111432e873f0e961d5c01a83f90eba038c65596fb178e3e640b78ec099573e440b78eb8978f15943398bc698b3120c22e846124e5118e23185af0b462ca615b8fc6962b36749d98fb287f31b84009859b0b5e168c1fc849715fe541a1fcc3f9286a134a288c51108c600c40544b0d82ca2a7458645118a32005c0088623229a305c3a5875705b607cc00985a308ba118493990c716a214448788b051651144628c85110eae4de23dac2eb035d118e60b80170022188c3da95b108c645323dac74b0b46431c60b873f0eae0b6c01a81f318b211bc236846924e62d443da85150eba2c5458bc1651d752c5658a8b0f162e1e548274c598e96168c8638c170e7e00d401881f3002e0044007859b0b5e188c364844515fe50ec637920f07fe1b845a88c588f6b168c2d7803519563e647f287b51d9932ae2238cab1fb23eec7be8e990aca52b2655c3e310ce222422392dd02a25a6cb85923298b330146628cf31a6e316469a8ce1298a4ae260bc6c90c46168c2d780110062143c007859b29fa10d4637920f0dc2561a3dac16f25b9193e2318469083d19363a585a3218d0b6e28782da876f15bca6f42db85b61c3436f81f7006a00c40f980170022166c2d785a30c46189c36495071956193c3da84d709de19348f08c17076e07cc31382988c9b1c843a6874b0f72060c4a488b7067e3e443268f7b0ac6537a3dac445246a118420f464f8e1a1b7c01a80130f6a4514a078787250a1d343a587b92cfe59540c18949067e2b8c3278f7c99571b7ca5e8d3325c21112327c74b0e9a1c3436f80350026503c942967f0c9b252496e42db83e6189c32782db0f72193494382988c9b0b6c3db85af28ca2bfc327870d0dbe07dc0f9859b0b46188c31386c90c990b6e327870d0dbe07dc0f9859b0b46188c31386c90f060b6c326c64d2a0d193e38680170022166c2d786230d9214fc327846b0efa1dcc2418d1d15ff01bc23f8caa8c9f188c0f9859b0b46189c3648aff0f6a2d4432790f7075a5a2a3dac7b522020b4c87b4aff8dbe005c00886a30cba52f4222464f8eee1ee43a5874d0c46005c008853f006a16bc2d1864f2cfa07dc01a8627030a0cfa327cf7d1f3650fc744464d8e1a1b7c01a801303b61934adc9145281e1e1c94287890e9a1d2c3dc967f2caa060c4a48b512d49193601a80170022076cb4b87890e9a1d2c3ba87b90f6a193432788a3088a13bc0c18949162a0cfc57f80e3055d19360ed8b51053219342778183116e2524b52cb15067e0abc57f56978e1a3474a9c968b876e0a62a0dc2e10bb229a2690c011001e119c1ff849125a93476a0f801700221b7c3c094bd2835315e6908c57287e3302637c6e30e2234723b5d6a718de1d8233fc79b05e20f0442e885910822394158867f0ed5176e2ec85db0b1a1df4235865aa35703bc8d5955cacef16e413285b2acab0b843ba85d6ac9f5d848c4563b8812498ab0bd16b0941217e17c885f2acd585638686c10f6a1d6a3aec51b0eb9534e06794d2ab2f1e94acb5135a26a0e5a118c7130ec1048e11880270245087eb0a821e809b02040269616ac4f029403455ff9c8e028c6da55f59c9257ce0518db6ab3717ac93946ed8d6e1bb2190c12f0641565e27e8734aacf1e9c1e0555f82225b6a909c627242507b61c081ec872f0e5c1e055558bce54360ef82aea9db13842905487a90e021aa72c021002203a298cd3190141534e17a88d2a9a303440668904a8af1954105865a9153097404248a58b1e17641ed802c8c631364227856d114a515c318862f013222a429c54cf872e07f417c9312a917181c32a47e38ade1f8aa41c5710ce611e28fbc4a7095e47daa26c03307d150ee303846f28e2441490790b4a57b4af485a5407814a0adaa02c169059d4f963ab93e4a7eb383c92553f189ca50c429153e5a89e341cbc153e1889e512a9efcbd917b61e8c5d553a794ee12942558051081600cc21a844109ca4edc85993a70d6119062e086412b6d4f36252920f2be54ede37186e107f94d6627184e5245d4cd690784a523b24ac2788c15b02e23c4298bc2d705a606ba979c0d105614bb63ab9782a35746ac0754c35806e12b461a52bd89c6110421a8d86a53713842ba8c5d0a3949de2779506a3fb433431450e185ee43828f7c43d07b60f6421985a70bd653b4358519ba39a01f28cac7390e8a4412866c7410ea644127abc6cd058d03e612980f89e5f513c650c24f11b1152e2a594e48e67223c43f8733093d327e1d581ae98df099414c4c6b889e02549e689d498cb226c42494070a112f2e26c96a887e3) (ReplayFast.packedGroup 6 0x107c5e6ca6f10d611fc46c8bf9008a0f8c431886f24821dae3b58bcc97f32f1c16d8c131bae2f36434957c978f0f549738fcc9623064c97a42db87ae401405382da8cff0c7409d42db87aa3f3416d97531f310b6e810806f087a10ec0128433178e19fcb848bcd1a362c44a9184990aba0b6c1ef4bcda0425c248204bc787aa3f3481097092da610f47658f2f18cd2c4621d83db07b2410468d8d190e862c420aec15d213206e493742a988760aa25e2d09310de5b8a5d3c3d519423f325cbc0a72da92dde025975e96c317842f189a496632cc48da4b4d852a289a57fc9ed0682280257dc7e525b52bd6a7b89d495df2bbc19b833b13a52bbe4db8345145d2bae57589b7067a27b2575c337066a26ba4b9c973135e27ec1a289ea92e725cc4d98355142525ce19e834113a51dae21e84330ed521ae1eb900490d310f413391fc843f0c0410f476ba8e234e23aac3d707aa106a388ca2f13f60cd450946a38d9216ca33fc3d51f99193e2ef84208c9b048493c4227844e55e22b0c0fb060644b43754545909e1d52282c0511c1911f6442909308c709d4a3c444795d62bd457743f982de524a1dbc08109ce4b5216ec6992e410b6e433888904110aa6014814906de053a13bc6072dbd07ce0f992f8835b06b4510844483ef1474073852083e70aa406095068307168c2d7803105ba060c05284248307060c1db82770e721d341fc81f7006a07cc2d786270d921d740c280830fda1f9416d876b26760cfc74192db1c250b6e16e80310152120423e83f9006a09dc3a681850eba2bfc16d81f30b3616bc2d186230f860a4457193970dc21a8c29e85d707ee2d841738c9f15ae3f120c1c3b7030609dc3a683f9006a00c42d7872117f235445fd8973288a1fbc85e846316c244c46ca43b7830650fc96e83f908fe060c13b874d006a004c0a881731292310c3889378830709dc39c874d07f200d400985af0306314c6288e952a0e2d3496e418384ee1d3416e83f9006a00c400b80110b5e168c3118627076e32dc65c8f7b02de111c32784450e2243c40c18afb1de5111e1db85af07f2388c0188d93197232dc16e80170022188c054847d26aa11143888ef2876f4b741fc847f04ee1ce43a68035002605bc6518b4d2a0d09de1db83f9006a168c2a282dd0b4616bc1db803507f2111c62b8031002e0044311872125ba3f446628e991fca511413b87ef0c9e42f422294312396541c2748fd8888f0edc1fc80350062005c00885af0b46188c31387211b7e365c6ac8dd307c605c424e88690a0a42f46e392c108be118a13bc5a30b5e33046618cbf03b61c8471380830fde09dc85e8fe3239619fc7ec43b787f2005c008846305ba11f431183b708fe111496e80352ae2579c388816518a50ede231886b05ba0fe401a8017002216bc311872108fa11142b084d71972111c1db4561802e004431184450ac2143c388456188c600443118017088a135c435856107f200d401885af0e4219745bb8d930c9a36525bbc5af006a0fe432e80170022188c22284d708c621ac2b08721076e3f3c74a8ef3211e0294711456187f200d40f98017002216bc311845f088a13b42b0865d16ee143c5b04b778dc21b740bf8ae28ac30044311801708be111401a8031001e11fc1f192dd195619fc5b08c6f10c60594202886f17de312cadb8c5e8a0b13642b0850496c3005c0088623172d21ae1fc80350b5e3f341f1886d0fe64fa48c48eca8e231c4493b465d9e22453c74a453d97821752231c2dd006216bc2d18424888f32e40b88c4685bb0fe401a81f3002e0044007859b0b46188c2318aff088e21ac5b082d105ba44045a8865d221e111429e83fe96c307cc01a83f908c62bfc223886b0b4632ac5e2444783e62bfc23183f9006a111c435c74d0f8221aa5a6c151129213bc9bc486b830a038c3aec1691d0d111e5d384630aba0fe401a85af0e42111c3ae886b197631145a68cb690d707cc57f82db0b36168c3118b77178217545e2475d9f6e3a445a68fb8888f2e9c57f83f905b600c40f985a30c460f8c23f886b10c622e44379571178a16fc5b0875d177e2f042238da729de3fba5b0c5bf174e2bfc1fc859b0b4617545bb902320562d848144bc5a18e2d425e0c461177f515c8878654974f118c1fc8ba70c4e07cc2318aff00de1f143e08b510532166c2d1943704161d748874ba788e215ea5cbcd3308be50c4a834b778022003c311967508ba2f1a5a6c4d902e2537a586c03f2c9d118e2318aff87f200d42d785a31f8e151496e4a9d8dc21b745a8475d8022188c91a94730eb919fe16d8623195619fa3aec0110c46348491a87112a0d19fe23586548c9b1584a6f45118f8630ba231c3f903ee00d42d785a30c46189c36484b508c61b7437f90c7112e0b5c168874d0e72541c288864d1f1a19fcb3d8fb48cff2ddc5cb8349174d193600b80110026120c699843508ba134c24b45118c46168c23190c70e9a0b6c44b8bcd006a16bc1fc84b503ee00c400b86270e4214441f1886d10ce1fcc444867f1d6e189c3118017006200d40fb82db0b5e0fe425a8463112e168c8638721179a1d3428883e310da1fcc43388890cfe1b743268979153919361fc85af006a12d40f98b4d1782178c326467f8cfe12742b68bbe8cff2bfc5bb8b9717822efc5e28ba70abe0e6c1a4867e8a23)))) (q (q (ReplayFast.packedGroup 6 0x2fe462b4c59887a0f6c21983d718b2196467983cc9a7334e433686711f7534e67f086731f7934de1ea89cb1a43096c7bf4d1d81fa0a5414b8d1b87b60f540158017025a16cc15e81f89a3303a425c4cf385aa1762670c9f713f21e4c4fe4cd180be1072667ca170be62c52461c8c3162932de65b8a930f5e29d24b8c6cb12e1330e54b8791152532fe1dc90f69977180cb404cb78f461ea45384cab8a82133262cc43d07b610cc1eb941a96c32d8462c8a8699471b7c3869104993308fc5074c4389fa255260bc3d507ae01ec20f487d87aa0f5c65485c1199921ae549835114551ece1ea83d71eee17047c043438d8616e207ec50f087a0b6c07e8c17188618a487a886b0f660f64a83887d068521ae1eb83db0baa0f546548cc510d633321a1c0fd05b6310c87a8343192b00ac00b911318df442c0fc4343887a0b6c07e8c17188618a438983d707b617543d9843b07aa00a45988c6f0ed6326464a8a97142a17847be8fe306860cf4b68863512d227f40a789e9076a509a64ac793192a283c146823f13c9326653f8793150532561ea87930c6626942f18fe298df0b6c07e8c43166210f43148713150e2a3c5068797144e08fc14889e298870f6c1ea96770c4e1b0c6214c598bca268a62bcfe304ea389a629c9e313ca1e7c4f34c1781fa431c60b4c51948a179c4cd4c1787ae03f43d9850f086610f4a388c1710fa2efa60bc2db087a310c314487d887a0f6c012843323661c3489947b381fa0b6c21e83d508661ecc662887d174f51c4666487d87aa0f5c65486e110d717043338a7c86b7094c9f040fd85b6168c07e835b0f67143c434435b84ce0f5436e86df1912094c59841ad8ed62a3c5438797144d03f616d843d07aa10cc0d680fd05b20b9436e86df195a51c4666866b151e2a1c3cb83cd144d0c6e386876a81fb0f540d6850f087a168c16d83d908660c6c7c680fd0c52451c3d9870d13960d6c33585e90caa3e0207ecf8d07aa0f5c7bb8449087a168c795850f08760f6c012801f086600a412781d101fa1c848d9886b1ef602242b587f10fde1f6485e91cb0a1257847c8842f1dc2092cad383191c26053c0258271830e4bd207ec3d5049e3e341eb8f770892168c79585df01fa4f9c5e38bcc81fb07441ea83d71eee326464a83cf00be028c709804b010a20843f887e91046424c3e981e521364e0c07e82f304de09c4989431b87aa06b4287843d0b460b6c18d8f3710fa18a416d8295162a55742f989ef148e0d3450b487d887a168c1ea83d71e6a11241ed8025086646cc79d856b22fe1ece1ea971a86370b6c2878c1704ba0c6c313835b87b22cc4386914686370f5416d81ad0866143c1ed843d004a305c8d98c4b0e4209742d186e52aba1b0488287130e1a05a404487f110aa21f45d3835b0f66189c18d4c4b8ade15c47db4c1787aa06b421e85a308760f6400f86290b3e305c6258c5118a612e42c1852302fa569c0544c5388760f541ec8bf498a30b6c00b801f046e0a5458a85f32335312e16d80170052310c2f9955d0dfa0c548d580e90a2e2f32621c295162b2c545458a870f46289a60bc2db182e0b6c1ea801707b200a42c284b317f647348d54bfb97f629c453a879f14d9305e1ea94b7030a0b2c4b2893b0e520ab474a4c1392ca25743cf896097f72fec54587ab15252fee3d287a1150d2f3651c8a470f4a29025e3c55d22fd0d6e16d8335136628343cd87ad142a0d6c5074ba78e420b6c4d7836113ee1e6c3d689fd06b627e25a6c70d0ed62a3c3cb8a86835b2d3428781ac969b029c21e85a307aa10cc5fd8c8928e2333484680a5183d2cc64eb89cb0f26273a3b5cb310f361eb454b41ad8b460b6c3b581ad2252189c3128b4d0c4a2e9c3c6829514652e9e3128295145d1896312879b0f4e2a6a312ca8f0f222a2a0d6c5a30ed60b6c0d6862515160a5451387a3150e230e2f98a408c4b06b42d18017014e1dac16d843b07aa009421980290e421894435895d174e578c0c28a27118652d4a3a80ee974f10ec1ea83d7077a578c6c08f771ef6061c022856f29be029421392f51c2506b62d1876b0c4e06b2598ca330f2628aa0d6c2db035a0a5450b87a7148d2c5658a8a2f0f3e28aa58ac7ad0f4e2a4a0d6c2db0be6120414a81ad0f6222f63d68a70835b10f421d8433035a1e94517486b88760f54014815110d64de47bd81611dc121ae21d83d5005205440b9815f26f23bca3b5c2db087a0f541ec8629228e1c34b8d89cb13ae1e6c3cc8793136e271457e89ce86370b6c21d89d7126626dc3c995e309420c3c4e742db887a0f6c1ea83d9004a10cc5d382db10d62f1c3b58ccf19a236747f48b150bbe168c7a1862910d2451c8d98f990e061c4c3868fd704ba4fa4b8489cb1366275c7e0831b014a074445e89351c592c561ea876b05b636745e38fe919a2333c4358ba7087a0f6c1ec83d71fca2f347cc8169162a3f0431490f52a0e1c3412b853d13962cc45fcc5e3138d2f361ea8bc70ed63fa46688ccf10d11dae5e3905307c621b43f9876b0b4602141298f628ed70b6c5e3886b179a1dac81b93d31bad1dae23f8bcd18262fe416d8a41174e26e443583e310c621bc3b595b70cd236ba609cbc710d62e9c21e83db004a10cc8198d3720e25c2431491b320c52f365e6940697f30f5c16d83d5083e501c1ea83d705b6) (q (ReplayFast.packedGroup 6 0x32c48942bd949e03444fb40fd87aa12d2036c2db1c1a197431282bd02a21dac32e8ecd1d0e346403680fd05b60f5451789ed1f921c9474a80cb01a224344408a188e4f2d34393465d8cba1dac36e83db07b2227c3b586c11d9a0af40a880fd08760f54014875b0e2605340b28e8302be39aa779cb4d144119763b586c11d9a0af40a880fd087a0f54219875f0eb2475432e4ecd9a321dac15e8151002e00a4078888101d13836706876b057a054407e843b0d821c34651875905a25b72706c76b057a054421d80170052346476688810a4603c47064ecd857a05443b58d19002e00a40748e0d1d0f10ec1ea83d90a461b1425c4e0d857a0f54a5b4d1b9a362a2c3d88a749a371e9c3d48a6c9a334b443b5c06d05b62c543b5850f192b1b24651476b80da0b6c3b58a2705b601b43b58c9505b601b43b58a8698b310ec014814d18b20522661ccc30f461e5c54d4c958f2e2a3a476c1f50595142636583d507b212ca18dc6cd0e260db43ad42bd91da0af418d850900da0b6c64a8b150f5a1ebc28c8a6c992b23b415e831b0a120b6c68c8519192a29c268cc8ed1c19333e58a82da938b0f6c1ea930c91db23b415e831b0a1203f416d89c50a3258545a6cb4d0f621e6c53d49c5857a01b407e82db07b60f544e286c30f4e333a476c2bd05b623b44e287a700da03f41ed83d50d86333e46185b298df00ac00b8c6e917b325445e8a6c992b1ec43d78a86969b2a3c3ce8a6c91db1b7418d83db07b2227e3a182d1214d0e0e1ed83d52ca10af603680fd05b60f6c1ea82bd0b7604b43648cce857b0c6c284806d01fa0b6c15e83830a321b243ad8a210e1a1c9e5198799144d0e0e03680fd05b628bc1ea8fc90e4e3de215ec2630a120c6c0bc806d01fa0b6c1ed83d50706227c15e8ccf0b65227e51782db0056005c1c481f9221628ac3c5908514650e0e1ed83d529220e0c743431b8a1201b407e82db0056005c44f88ed145e1d7c1c18385169a07e4364910b0eb20c6c5134b4d80da23b451780fd07aa446a476c0fd11da22cc5a648ed85b61c840368b1505b603f41ea8b630e4201b44768263192923b666782da913f03f416d83d5113e2d8c68c8b4d04c623b2655c3d907ae32aa68cc3d505b603f45b187a70e4201b468c88c31a3534668858b4d85b61c8468c489f80da03f416d889f1d9a1b245a687589d9b227c706cd1905b534de1ed83d503be27ec690c6d10b7534660368b14913f227c4e24c4b8d8a12ca4e2c0fd07b60f5436185b30be6291a476c0fd11670f6c1ea86c30b75227e28480fd0ebe1b041c1838507b60f542d985bb0bea564a284c06d01fa0b6c4a188ed138a258428487a90f3a25944b486c10e1a1d62284c9c512c21424968893a8a1325544e2896111da01b44a180fd05b610f41ea801707b210cc01482ab189623e40748d1912ca1d7c36084bb0eb250ac4a591d50e2625a406783870f363a6c74a8e6b049e136c284889f0c0222ca68cc2ab138a2584476806d128603f416d83db07aa0f64390879116c625a41c58fc921fe1c943628e95019e252a625c9c512c201b44a182db2ad225943d3895c938b01b44a189c505b523b6036894305b623b44b089c58f5a2572476c06d12860b6c47689550f622572476c06d12860decab488f90a2a252c014801701d60f54968893b019e3a4a1bdc2db08760f5400b83d90052259429187a312c2220496886c51a310dde5438a8f0f162a2a1b4c795150d01b607e806d052a272c1ea936e80db01b44768c4b06d20a5407e875f1de60b6c59889c5075a15cca0f4369989601b407e82db08760f5400b802906f60da41be8377029a4dbc59889c512661c34aa993dd01e1312e44b806c91db01b407e82db087a0f542198c3d11da51c462586c1220a1c346164c4b80da0b6c07e83d511da10cc21e9471187a10ec1ed83d9005234841b4837d0e860534625858507aa25540b58d749a430a5416d80fd07aa23b470694a300da0d9469b97051a4227164e287ab139d34de21d83d5002e00a49bc80e91a42554c499436586ee4302036c36525a20d9407e82db07b60f5414a8d1d1de61b441ba85bb057601b21b2c0fd05b60d9469b8ecd052a3474779c3d51a413b361ea837926de3472743c22f2b25383621e84331b5f0ea4b804d39a22a196269bc30f0d861bf2685c3d51f9530b6148865a97f30c3c1d694390f0123b647686710cc63efa476cfbd0cd63f9a1b2cd0b1a6e342c616830d087623b4014814d06ca05245fc80fd05b60f6c1ea802b002e2fec03680f123d2029c11b858503f212bc2dd4d0b985a03f416d83db07aa005c1ec80291a1603c44408d39095e38343cf878d1b5e2a5a706c2db07b60f541ec8a930f262a6c6d7c3ad21fe528c1c78d9784c616ea69cc2db185a005c0148d0b01e2220460983d5129a20ec1e18331052a0e3a685c2db087601b4aa9888112ca148c3d289551a16049a616c0fd05b610ec1ea8017005203a40368d372aa6259449d88f90f4a255461685231296033c74a87251d3534de18786dd087a10ec21995af11da4754361910480db03f416d843b07b60f541ec80291826554ca5b806d029a148c14a8d1d0c322a4c367879321fe2a6a68ec9d319e7273c3cf89ca98b3151c4224bf9852a0a5c68e80fd05b60f6c1ea83d7052234dc69c80a51a42263c4d58c590baa) (ReplayFast.packedGroup 6 0x1e4c5238a49152b1b2423f8ca2865b29044cd832d142e1f143df8a47149223a446488e521fa0a444ee467b8c3219ea196c78913360c0452085e707b60f6423f832d148e1b243db8a4907361b9446a87dd07822a548ca86b10e7623d619986c911ea27bc661823113720cdc5024a95948210f421986e128e25bdc69a8633147923d619986c9066a0d2450289b90c4e08c2372c6e90d6e25c451a432d87761e2418086e514820f6c015801707b2007c014872111d2312c3e588cb11aa20fc3ee8b6f140a1c6487f8c530d9e27bc51a834d11ea555454a839913723e0c4bd836f065925fe1ea83d90d9e25fa68ec6c119460b44a9b4a2185461b3435848a7869226ca15fc335114e3e347ca88590cca0afa50ac39b072a285245ec8bd144228ac3d58a268e4f1c9c7794a6d87b60f643a48a6d0d6129c600b8029129603ac4a44a6d887600a4389873b029a25321b4c3690f321e4c538436986d229b24b8c3d507b225c268dc7b9296134664fb81df139533ce3c987ab14f517561ed83d718ba17525fcccf317f22a3a679c6390c7e29f22f2c30103fe1794695821c999f3d747b085c11e89330e0fa8c58996f10f49c08628993307fcb9a4c6f951627dc1a68a26964b2c944d3482996c2268453e85e714fd1c4641487108bb317645b089a098bb10f400b8025003e10cc01483d728ae229432a4c5987b60f546904c5387b60f6415184f691b70e5446d4c13921a27b45158a1b1826286257fc9b7069a26ba414c82915fd312e36e86df0f9517d65438a5d123e27dc6098a4e83df17d40f744cd88760f6421983d7099a134408885569827033c2b04a9b86061baa1a1c6bd0d6a27e207ec0fd019628ba15ec0cb057a2a6a0f7c43d07b60f541a186c303de18a42d94bfb81961e245228a0513de0d048704a658a5a29925f5c30117d52fe631a8a8293c318cc4f04829869a0cec4f542cd85f220a442e8b6f059a283c5f5c21d224a23a25b7c2f916dd0b3617c82cd03fe559c5e6c33b14112e365158a2311830c0447481ff118120a6466882911d208740ff8a7e96df0e5419d9566969b0e5419d83c0964b264c1a6899686870f6c1ea83428bb317645b085e714f92c560ed8d3695fb10fc8c146d585be1b52393c55d0e4d193605b864c952b1afc9794a4b87b234ca4f9c5e71649261e133954e85eb0bd48aa498580a23b9a48cc4152e1d244e1a88b8c91a71e6c5f548c589c247aa376c45f23d90a1618186ec844b0a1411245118d821442461c4152899152e248854a80b7119c02d40cb8e42032a45ad69116dd227e22a94e69103119445a486984aa576a41ec2592dc11e8e23396aa8ed7138cac247018116459237ec25d15291b5616b969e8d8b096cb6246258aea31721b1c2571fe10d6621f95e4836305b4af540cb85b60d640658bfa821701e420e40cb86b21b1415e82db0c4a0eb465587010daa1e7c52e80cb13ee0d8ca138a0d1826316414e86fd123e0c0c07d81b1130a4e742a3862b0216022c141829718a6268c0fe93888dfb10ec28185232aad032e37e83d507ae032c240841c81970b6c380879f0196247c03c86fc81971c0417b86fd05b60af41ac86250f3e1b141d6876b079a0ccc065883f119650a42ef878f887a10ec1ea802507ae53f4053841a81970f5446994d3018a032c52796ef18251dae38082db06b21e7c3628305078e27dc1678355052a34722ecc3db07ae177c5b085d914fd1c0616d83590ed6314c54382bd0c4a1b1421e87008ed70a4436246fd86b21bf454382db057a1894362843d0522314c380c29519e618a430c870119320eb438c833106ce3162380d1291f2a0d1450746fd85b61e7c5204625952e1e7c547435986b206cc15e8a490d8a10f421983d7052234e45fc435985b62f3403686c5061e0b6c15e835908fe0eb436e843d08760f6421983d70c4a1c04a5086fd0bde1a54a9c87810aa6196408296ea8c4b1b14187883505b618943b585f322251dae4f987a513ed189615586c5061e0b6c15e83590dba0eb41e6806d08fe21a421d80170052147407786251496246453680cf0ed61d8c4aa8f7118de22ca3b5cec70cda17cc76246258556005c01480ef0f4a293c312891e8d8b03f416d86c514421e9451346c5999e03f40d98a168c4b13f40678eb686f70f541ec86c509750d6654787a514f50d1e1ac8933068e26ca1acc359068a24fa1bbc1ef02590d8e18283a706c60f3215ec2bd05b61d941bd83768a070f541ec88c486f71e4c3c68a92857b0b6c1bd8afd05790dee1bd878d0f1e29b21bdca8b0f3229d215ec0fd05b628bc3c68a2681fb0eec16d8b1501fa0b6c68d8a47036717cc15e40fd85b6346c07e876b03660b6c3d383bb07b60f641eb910b0d8644548e68625149e268c48f8a7d195643fc35d82f90db207fc52e8a0d01f60a741ca833b0fbe20f48aa89f71186444a0d9c3d507b21b140d9837b096506ce1ea83d90a2e312a07ec2db0f4603f444081b3037a248a0d9c15105b6220465b8cc318b21e8c28181b3130d22060a880170052227c44092d101e1227e0a8801700524e52281c3b92d1103f607e876a857b0f541eb8481083503f615e81511d0e03f416d87a7113e140c527489f82a23a1c75b42bd857a4b443b5c2db07762c5215ec15105b60eec15e8e8716290af616d87a701fa0af232ed4d113e2))) (q (ReplayFast.packedGroup 6 0x25744a786390a5634c2066c029023e040402796bf019a0e0436689710216005c07588ec823f047c08096bf019a0a8c28c837f035a0b6415c8976835b0404b5f80cd07024e0208fc1012d7e033454a82db052a06b2066c04f152a0404ad080cd0052042c00b897101d64504366843b035a0b6c08f82c705b219e4389873b029a29c44a489691266258449f83372601047e08080292b42013c085801712e203ac8a08a95035a0b6c21d836d0e9e0534af392dc819b040401495a1009e042c00b897101d645043668a95019a0b6c95681ac819b00a4085801712e203ac8a086cd05460f6c1ec83d70f8228ac0668a1b0dc613443a482d7058d033648680fb12861e2421e8017086600a40758a190d6e033448384850ac2232402f90f914da02a4261947100d2317a080c04f07aa0f5c20e81010a321614014804f0216005c28480ef00f606141c2874d135d0406027810b07aa005c01483d7138a040407481b30e265d244a5893b128623e435f898b05e20bd406788430fb6260402f81b7023e24a4b58894e836704044148017005203a40d982db0e7a1cec4a441b3809e271454a81b30359040623f89c5152a28845198a95009e10f421983d70202515ca34865482030cbc02783d507ae040417382e905c244143a3841d152a00a4051978510b215f2080c3d7009e0f5420e83db07ae1774510832f138a013c1ea807b0bb21b24080874d1b2e0e1a080c029002e013c03c80e90d92441442082e50dc601ec3c48a21065e27142ae8a950ed2093c313921301461ed408083391f1a32944588f948ed3229cac9876904a63212197c82914b20b6c15283db07b20cc419782e50e9129661528a21138a2a540d647b58e8e15d43da9104905310ecad7802907b60f6452c88290e924de2414c43b005256bc0a687131442013c3708a65015201ec41482b694cb013c1ea83d7136d296621d95af005205343898a21138a2a54519c1ad05b5288636e86c12209271621d8029138a596c0a649c58f8a0a5423f8a95009e271451087570b0928863e288bd052a0b6c21e843b07b600942198ce1166228842c28583235e46ca510d1f907ae585c05193e702d20cf449f49c5852e26ba4dbc0a30839229e5758a01114e27aa4d7d59307050ce64c5893b067227aa4c5c34b066a24fa4c0c3d707aa1072085c3d507ae042a3aac755009d25f621d84330ee215424bbc3db07b246543a4826a86f725dc517837b13d925de4bb89fb0692274a4bbc35115fd22f6014843b0dba1b041ed83d90d621c4c0a68025087a10cc8d990cd05220a544a68b1c912310f421995e723aa1d7242fc12d138a564a42eca2f1456265c4f689b703be0dec157485b88fe4652377c3012e6a20b446a86ee90b310ec1ec843307ae58fa080ca2b1432286c5198977168e0402420c3d5284514062808a928ed326f44e789af12660344870436986d22a5c6798a8e8a6722f43e782da8a5f14bc53d8a65131514be29789810a5625f2297c52f0a662962372c9a521c2264a341c2970fa119e61ed83d9144116ce1ea83d92c6d14065438619139d0dee155835515fd036e21d80da83db1ad417e93630dd1070635a82fd226a1ba206dc6cf01b5013e0278a3903da285c52087b105b60dec3e687cf0d8229241cd96910866120c1ed83d908fe46543a486b10e061c4c50282bf13de00ac00b801f005207040e18f832a3a24421bdc1ed009e28e450b8a410f620b6cb4883db0056005c1ec801f00522a5452387d108fe16cc30981ef0d86266c87f86b105f22814381833b169a216c43f87312b2e1cd435e8a3509ea14044f7837b01ce3e0a2d9c1ed009e28e450b8a410f620b6c54a87d1148e0f6c1ea83d903de1b0c2d988b3133643fc2ef85e903b60be45028a3d169a07fcaa4885c872f0f6c1eb862b0c6641f451e41ed83da0a4414a89dd1372596c11f8a0483db291c0f6829113ba032c14a83c9137208fc8948a04865b159c80d41ed809e10ec21984cd0aa228dc0f68a3d149228e4295843d0866290432a8633208d07b60f682b18bd217520f6ca470f92032a027ca4105620cb4522839714921e4c16d81ed05fa0c0c17b8a17122227bc3e28503009e291c51a8109020a28dc341897a83db19e45228a4114921e4c16d879b07b60f641dd87cb0dca23543ee8769066607b450282a50e2621044f786cd0d620b94451484183da281438983330056005c00f802906960d247c189b90a32484a0f6c335066e27bc0f689b88ed30e6c3c983c0872f2904158832d148a1e6c3b487890f6e1efc5238a170d6a0bf437488d50fba0a4c14789b913ba0d441cb479b87b60f5c2ef85e1229628f23b4c2db0f5a19e614b8a16865b0ac4189832d148e1f04853432d85621c840f742b1948215741eb899b065a29143cd8a4701961e243e387bb142e2924382839b0562175462e8a3d0c66178c33c90130de353dc10442b1865a29143cd8a4701961f1c50b87bb14920e6c382899b14820be43c482b12ace216447287690c6617a451e42b19482266c3cd8a47065a291406587c7142e1eec524870507361bc415889ef06660d44aae81f513710ac617c80cb0f120f541ec86bd069a559c42f885d09ea210425982b1093a28d23cdc32d148a29043e082db1a3a29243cd8a17061e0a4444889dd140a08fc14a89b8865b0cb452082db0196) (q (ReplayFast.packedGroup 6 0x3f610e85b30a1e441407e810a843b2904027843d07aa10cc37086df28e228f452481fb8c663332085ca45148213d4027806d0f121c0c39d8a470d6a1cbc47088cd11d2266c3cd86e926ea0c0c4f78503122103f636785b3009e01b41ea850f01fa1cec65a910481fb290452283d507b6184c86f85df07b21b3c25c80c50b66013c0368789148e03f430c897f1372251c66189ef06ae438207ec0c5009e01b421d83db07b2291c3e481f721fe2fea066ca810c6a279a065d04503263922027c36907aa0f640fd86cf0972042c17c80c505ea033454580cb01fa1e241ea83d7009e1f4410e8a87047e32ac20e86b5123e297402f8560821707ec1b480cd019603f421985b3021608742f9929c82170f6c0fd86cf07b20be487f83d5097203141b485df019a032c07e878907ae013c085841d0bee17cc2f5805f0fa225fc655837f06da0b344d2899f068e23f21b6c0cd019603f43c4836d14550dfe06580cd145e24940de896485f30da406680cb01fa0bd43e541fb86d207ec10e82f58be6013a10ec0cd019603f402784810fa107ee06680cb01fa312c1b483db07b2013c2fb85f30bd61f443e5823f19562f540fd86d118a643fc3818771043a0bd41bf8a2b134a2a1c4918a5f141e29fc17c80fb053a2dbc1ca81ff21cd0dfe661861306d2033402785f70bbe032c07e878906fe265c4ca833b03d90dfe35a8cc30c2603341b485df019603f43c4890b119621fc479872e85eb2f5406680cb01fa1e245178a55124a269c5498a611502284c17e86b7153603ec0ff829d1095087606680cb01fa0da402785f30f9607ec1ed83d90da243fc10e95a107190aa64d18c9914f908761ed80cd019603f41b4804f0be61f2c1ec81fb0da243fc10e8c4b18a61dc41eb876f112a1f442ae8c031f19087606580cd15de28045098351136507ee066804f019603f41b485f30fa21f2c11f85eb0bee0c5c1bf81fb070244a20fdc0cd019603f46258369009e17dc2f585f30fa21f2c11f8cab062e0dfc1cc83db07b243fc2cf86b307660a94014801701de177c3c483d5003e0f5c2ba8547083a045402f82ed0bea07ec154837b070a087417a8a5514a22fac4ce4385809e0e147c642a98e320aa4894439987660a9421e802b003e10cc0148659041e2034942438187661c640668cab019603f4625843d08661e1c32c838117fa0a2c1c84381854a013c11f801f00520454b75421d86660f6c06680cb01fa0da402785f30f960f641bf90ff0d660ecc38c82a50fa208fc2fb8317195617ac62585df0f120f54015801f00520f5c2a3841d022a017c1768c1303f6083c56082a90a021ba446888d510561f7410e83c1073225aa154c2a9075d0dfe06680cb07020dfc23f83cf1f1911fe1c080cd0196013c1c283cfab420e2a1c2c0cd019603f41b485f30fa215743e58f9529ee033406580fd07ae2a4423a82090896419c7c5437f8702033402780cb01fa0da42f987d10aba1f2c62583d907ae0dfc7c6806f228e1dc43b7889518050e0606580cd0e210dfe066843d0196261c07e437983be27d21b9c5e7043d0db635a8a1b0ac224321b4c04f172e1d521a3c6b50ac10b6e367843d07b60f5401580170c525e3486f85f703f10b1621e83db06e60aecbc640cb81961b3c06680cb058a126421d83d507b212ccb998520858b013c24083d507ae107420d85df16a9070e0e1894a85671dc48a341c38cba23e4067893a835b0de40c240cb835a0b6c2ef81c3019a0a5c1488295057e0acc06583c9059e44a406685df056656841a342b3858a2a4a11fc481021506b60e180cd002e00a43de80cb05220a544f389d3065e06b496880f106ce08fc50941ad819a070c36f82db0bbe1ef4065847f065e06b4a65804e835b0a544e982bf052e269c58a829113ce295421d8925035a0bfc4738827107e0acc4fd86c706ea4414291889112c90b6e16d8297052a0ce61ea885e865f0eb418787bd07990af615e8a5512ca13fc53a42bd8ec6310c4a541c387aa0f5c0e1804f09020af420d42f5a19e3af215ec2bd03850b164d38a5513ce274c58a82c4857b013c2ef8b5505790b6e06682bf887a0a5431442bd890226020e1c04f019a0af43e4830f0be606ce36186fe835b005c01491a2823f36dc080c11b1d7903ae1ed83d50d4503360668a6f019a03ac240804e81d72a54080873901d611fc51040eb819a10cc080843b0a6613342a8847f232a0bac681852f014a327a066ca95019a03ac08f872705b5047e07580cd2d22047c854919481d7033454a80eb05b6225c1b440eb887a0a442198a950cb611fc0758151019a013c390843b079e0f5c08f874b232a566c8d681ad087610cc8d6843d0522196cae18d1f1a6215b45fc89de835b33ac676973119f1047e1eb804f07aa26dc47740eb819a2a5421d802901d6047c0d6853305220a541e493792cb62c749738ee8835b11fc0d68a210e261c0c1ec86dd023e0f6c3a487c30d821e240758a9514da25a44ae8943127e285415f8cc3127506b6510871307b21b7408f83db0e921f0c36080cd009e0f5c53689551266250c49f833727ce070c03c88f8823f033454a810185b60da444b872681d7033454a80eb02020b6c23f88bd0e4d040636e885a81d7033454a843d087610cc299836905b61d2c3a6847f232a1b8c8d6947105225e2449b896912aa) (ReplayFast.packedGroup 6 0x74c2e24301887a16fc2198659009e0f5451589f913ca18d41088f811996441419a8713141d083e0ff804f00da1e24b9a8825105a22b446a8b031b0a276434086350b89007e015801f0b7e083c30981c10706076c068804f00da1e244e7898f01d626ac14c830103fe325431a89f3078a0f2c4eb8211104a0bb407a868a83832d8406880fd009e01b43c481c108e212043e88291052a273c4c789ab060207fc45741c181a21b642df804f00da10f41ea802b003e10cc28781c10f921f4436f83c905220a5432c820f139e274c4c789ab21b623a418081ff0c6a44a407a88c9199226cc1ce87de838303f41ea83d719a203f411f8b610c2616fc027806d0f120d9c661828b052a1f2c625831719560e641b489a5134e2c944cb81c113210da62df804f00da1e241b48a9313f61ae42f24369859a2e321b3c0d1139e274c460898e81b703f4240804f08760f5400b80290a4203a406d82bd1f850d1e3668ca30a650ce6147865885b7013c1ea8cb08423013c21e83d508662e9a0fdc0fd009e01b41ea8cad09025a42068c24f087a07ec31481fb01a20844127804f00da0f5400b83d90e720b6c5b096f50b463314a8342db86da013c036874d0e72093c21e83d507b210cc87a837f228e325416c9471199a322445581df1a3218cc4fe41fb85b607ea17bc04f00da0f6c1ea83d90e92096c66341fb85ee093c0688211067207ec2d380eb068e16fc027806d087a0f6c1ea83d908662a1c1b38c950caa2a5c3198ccd0e923e021b3ca87042203f4027806d07b60f5401583d90a022a4c7ca92fd07923a6c3e887cb145608fc87f892302360b3217bc1fb049e034410880eb067203f4027806d07aa0b6c54382f710d6140466391ef05223f9c31a89e485ef093c16d8a8701a2084407585bf009e10f41ea8433192a195454b863304b23f9a16dc0d103f6076c1a381ff009e01b43c486ee83f7093c1a380d101fa0f6c1ea83832d2616ec62c82db0d6607ec199837b163625ca0fdc36705ee07ea1b3c24f009e0f5428094b313f10bde108824f009e01b43c483d507ae555448585e513f627c446888cb0c3222fc43f8faf1f2a19ec33a95970e6a01141e4962710ba38a49f181b718d507ee027806d0f122a1ca8689f681d70f6c1ea80170d365bd42dd40d1849e03f4027843d07b60f5400b836903f603ac068869b19825e342fb96f481a307ec07580fd009e01b406885f7182e120434140d183f603ac1b480fd009e01b43c483db07aa268c4d389a50c320bdc7ca83850b76316436789930dca2674b7f80cf01a21c1c47e892d132a08fc1b387d0870b268c07589a70c320bdc02783d5198e093c19c80fd00da1e24ac991ef18a63f9c381863503da2644148899685ef013c1ea89a301d6269c30c8cc7049e0ce407e806d07b60f641aa8345132626543688c5921fe47bc17b89a881d7093c2df80fd009e01b421e83db07aa005c1ec843301d60e0c2fb96f51346325432a89a90c6633347f38749070309647c041fb86d2093c07e804f00da10f41ea862903f617dc6608cc5232907ee21e824f0c520db400b81fb2dea0dfa0fdc9a30b7e013c036843d07aa10cc64a91950caa07ec4d4437f809e0f541288c8686db013c036874d07aa325c64d919486d3093c1a383578bbe013c036843d07b60f541ec843316c218a487a86c90e9a07c41ab947118ba46543dc90ff114e325a1abc04f00da1d3443e87b3232a0a9414b88a6868f177c127802581fa10f421d83d5004a0ce403d94fc864305a413080868607013c1ea8fb483ef10ec29081f712c50be60b58b1085eb028c71042b18ee21f2a10ec29102172fe44f18bf913c227a207ec0fd043a0bd4085850f220a28e451a804f08760f54158410b81fa28d40858a450d6e290417c82f5043a013c0368789087a0f6c1ea83d908660f5c6588fa90dce441446488d50e0623943ee8303148e0c8450290ff14923b944ee83971f96509407983a51c42027c4bd4321948e013c0368789087a10ec18c871f0f7e285c17e8b4c86070bd410e804f07aa32c4882806d07b60f648ca87490e761f147bc88f5142d042e17a821d01fa28d4027843b07aa042c51c850f220a0ac6158870d148e147427e8fc2856328e4027806d07aa29242668a3712fa14ac7e2410b9482013c0368789087a10cc3e387bb0f82285c5248a470736434c4cd82b1147a195431985e3284a23ac08588fe85ef18cc7f342f58d86291417a82f70da227ba17aca4105f2291434a86b3043a03f451a804f00da1e241ea86eb1192232c4268fc706063a4c3648a4718a6167c2d389ef1f923ce406882ad128e1ccc27a872305e90c0e027806d0f12291435986eb1196223c07e8a35002e0f6401483d7018a128c2428a3729421b4407742f9948a1e6c62842f5809e01b43c496ff0c3226e40c281ad06de285c0bf8a05072a0c820fbc04f00da0f541ec86cb09761cec88241ef832618c207ec6cf0b660f6c1ec81ef21fe2814027806d043a143c882873b148e0f5425c80c50f1210ec07e87bd0f76285c0fb89ef0d7a42820f7c1ef0baa17a407e41ef949210f42198a3d0caa2904319804f00da16cc10e850f220a1cec5238789087a0f5407e81ef1336178c0858fe70c5219d445d828b11ca43f44ee410b809e0f543098619116626e414a826303ea285c7c0834d13dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac41e587710dfe1f22107c06f27721b3c24c874b29da138457b820f086e181c3058609258a3f2c0e984a70aa63a4c0c391890fd21fb4849880308c6388405193b51b2242c4778420f82a21d2ca9e8629059e093c13280871e721fc40e887d90dfa3a4c0bb8ef1063a04f4aa8826d119e3f2a106c74b1a063f142d785990b563d6c907851d0a42126425693d102a23ae4a9e80831f221fb415686fd01af200c06b420b8e960494b4142078ce659120fdc19708b2058497a41f78086360a0fac60925621a5a0f6c08109e24df20e9c6cf23e5070e2079515118641ec877953a8383136c8d041ad82ae20f2097d2eb0eae57ea085d21d257103f618381f12ab103ae00b8207041a00b206dc20b2b890346170805b0f0d01ee00b91e12a421e0a036d10f16a1013e0d5931880570554014d29119b9009622e840707fe46e41fe401f8cde461a00bc01f002e17cc07e401f8f1e03f200bc0fd07aa0f5c00b801f090217ac20d401f805600a402787d100d9005e0158029009e01b43e8801f14fe00a451182fd00562a0435a80170c26013c036878918961f2c37588cb10fe009462987030e322f3439840258052013c036802b01fa1f2c24083d507ae009420d402b8052005c00f836d0056288c03d82a3054a27d419a8a0880f7007c015807b14ce005c027806d0e8a10ec1ea8433232a328c37191ad1506296c2958cbc80f7007c0158a7f0052288c17e8017009e01b43a580fd07aa0f5c2ae823f090225c43db8a7d123630f45268a83232a1b8c654821103f632e452d84530c5e19a407d912b15125122015c017009e00ac0364029802e013c036802900f600ae370802a80f7013c03680290f72005c148810b05b608448ca402b85b64652014c2bf002d009600b8613003e03f4027806d0f120f6c1ec85df0b3e17ac87f8a7f150227d4504870706825bfa00bc0fd004a17dc0128029003e03f42f580eb14fa26844e380d10c322a0464a82f701b60a4401480eb003e009407e85eb138e29f44d080d10c322a040158017070607e417b8c9515061b2453f8a2300f625c45269301069e0cdc4ab8a090a3208c206dc43d0866195402783d502160e02068c0fd0bd6271c027806d07aa0f5c6638faf01a247bc7f396271c521ff4a2940d1809e0f5462c83791e7d009601280298052093c00f80a5009e0f541eb8fa91c420214b669452805303f41ea83d700521072066d2692d9a0212014c029049e054400f80870fd221bc02783d507ae3ea4a2982f48053330c181824f0052005c07e807901d2013c1ea8e930052005c07e807901d2013c1ea83d907ae070c25c9423096a1a6c0fb855d2cba3ea203dc2a3009e01b41a387d0803f0704068843d0c52074c068807b009e01b41ed83d90da207d406d8c530e0604bc65b83050f9643fc0668a8b144e283419d801e819b01ec06881f501b6314c027806d025e32dc18287cb0ede0f6c36883d921fe03f43e8848107aa16e42fb81d307ae107402f8d0b05160332097c43d009e261c036401f81a2007c027806d0f122a1c54581ed144d033631a80d10b7e264406682cd13b5036e368804f00da0b646258cb7058a440a068c07b0546013c03683d50382074c3a6919505b233142d188aa80f70704068807b01b616fc027806d087a0f54219874505b646546519471199a0874b4840db81fa005c0148971047e03ba03dc0db0382034407e804f00da005c014812f01de08fc03d412f92fe013c03d806c81a307040e980db01a203f4027806d07aa0f641eb812f188a3a646238e8f232a5b9c0d6855d0902597474841ad8b3e013c036843b07aa0f643e88bf5035904be0e081d301b6007c027806d087a10ec1ea83d9041e18a409787d1035a568c28e412f92fe03f411f804f00da1e2415489fb13f224144f88343050a232c447887f055e013c0368789030a06b40bf833306de27b409788db13d50aa6027806d0f120aa45288a550d724dd4465887f057a06140d6817f06660dbc50c812f11b6281a15ec04f00da1e2427a93b90e6e1cbc1a687030e0a286486e8a56855303f411f804f00da1e2435f80cf124a248c9ba88cb111e21fc15482af89ea1cbc344849e855303f411f804f00da1e240c281ad02fe0ccc1b7890d025e236c484420f81b60704027806d0e9a1d2c0c241c1809e0f5400f8fc881b7007c0e080da83a70d5c1498b60838303f402783d5002e00a407880e9047e3f24027806d08760f541ec86cf09661d2c29040db803e0344027806d07aa074c6228c471d3646540e080db1d22083c1eb804f07aa3a3c224843b188a01b462391950a463a545e382bc841f0f541ec95a283a70f541ec81c12b46070e32e81c28383532c07e407b857e1f4200fc61301a203f4027806d0f120f6c1ea801f150e272c66189f700f62d849ba88cb107e07041c185bb15161b3c52781d329a6438448f80c52995074e14a8c6e838316fc309801f150e03444e58cc300f62d844fb804f00da1e249ba88d11056076c154407b81fa0f542fb8376803f03f41ea83d7003e17dc03d8420803f184c0e0838303b62d8406880fd003e0a4414589cf131e03ac0ff8c952e6a14cc4168971047e23544de82851205007e30981c10706076c3648b61009e01b43c4801f19860a541318301041e264c4cb899126ea0abc31a820111920cd41a588ad251a) (ReplayFast.packedGroup 6 0x168481e453f8892097c0668f552b9e45fc2df903f087b19c414190410cae1dcc4274381ae12390a046c08d046a0e042d095f28703028c22483d304be50641c087f10fd21fac3ec88871b720a0c0b5849b087a36ec6d988cf0bf620040e8944709b60c64aef8d64846b028c6d8408d811a1684724408d9c86017422483d304be506411a87f10fd21fbc3f585590fb242f44438d41046e00cc20b96f702d6126c21e8e4d1c8a1dcc3009191100209b426d86571bea17349a88017011a436c2f487210f9508d61c08e4a845311b4114823505b514b61508503ae123f0a150c2a10a06094c222450385420fac2388fc72bfe017c9dd85e48543094c04287e92126140c309852d00965c0c15085a10db90a862d082a11f9514b6037853f054616847104503810a1fac44387e9212601bc22486b30a061c04b819383030e14b42aa8db31b6e215c24d8dba8aab426c1368237006647c420b83e92dee16942ca84a5245e47642aa846b0ef2196a2aad70325ee11248228eb91e26126c0b2808120924cd439d876f22760744bb2452d810a1fa48499383030e5c0c38086b30fd6221c3f8855908920fac2968db92cce36da296c6f10a5a151c2aa90512572414a2aac49b2d0e41522a3c41700660fa4252922f0b2a169411b85750e761dc494b855507960f14ab194668a5b4114b4390468a070fac04287eb110e1fb43f287e910de42443f887d9104601bc22483d30a8e18ac375852d0dd201148bc94ef2886019423b917f042e084c36c81190ae2140ca0046e99a8257d46d9807f09360e646dd85fb10ae4a6c0cf874f03a2092c3748d648dd7017c051803323e2105cafa8c2b07d237942d28595093612949078e4d245e4764312873b0ede1c7c72290d51bea0c9c03982ce8a8f02143f588870fe21564224847114c61bac2a393bb22fe157438384e10e1601fc034846d20a23afc95884ad0bf62dea385ce491eaa392a383d0451eaa411a375c05f014657d4b438e4a8d6702143f588870fd2424c3f8855908923f2424d8fcd0d665c0c9c18fc5030e215cb438fca8d67112404287eb110e3f2424d8fcd0fd221bc29686eb041e3f1435994428a5b487c0424445889245fc04287e910de526c84993830a5a1fac441904d088a410a382ce610cd6397a381c44922fe02143f49093270621bca4d852d2b9e2f147e284451f950366156816f01b1056e0ad97668de3343cb438d168ddf04f46f846eb9f923d547e546e9863a0b3a316c3d30c5914a629488008c5b2004437862c8d771ce43e546918aca36ea302c16b2b310cb61969042893719c4b91424583a20914932870b085e1814a6f85070d76126c34888e100e61cc2373d17b22911b963d381cc8dbb3f147e483d90da34bdc77846cd88d61dcc46b86570d721b2e2df92570ab51b1e18c80ab2d5d1af630388ce8d7313a491746b78eae508235ad50f06951ace25f82c48d47221410342a78bea0a9a345ce51014636fa344c8ad21f24ffa341c8111062055e0c4831d02ae04ea340c863249119ee30385af221a11ac77a4679ac824e3217bc46b05ed17d623585f48cbb11ac2ad463589d60e0a319c46d2eed18c614887ce8c330ee49cb45f7811602a22fac4eb0c1e0e0a2f9cbf12add0b9617582e5034e46ba2f6c11b1bc91796211918b1d751766ba08e068bab2044418813a8b7755dc7ad45b38b4236d22cfc57120a9133626686f08ac3159c82345479b7201a46a0453f88e2168471080691f9514ce270846d070514be2b8856720dd14ae2b885671edd144e33887252a9654a2284c0072e31140e10e82be8a0311241e984d927265c0a1f6c6d90db60fb227fc19f1b2913f605c9365072d13e614e824a899b4e440dc8c1086df0dbc14c44c39fb20f6477b44bb82da1f8a25ccfc30b4240ea259c46b28e242bc1c144a384ae021a24fc2632d7912161338741284111fe22481d104a62abc042444588d61124042917f0fd21574b03443d8b6a2a2430a9502809b19c4026443b87920f1c16d8844809b15acacc4017802e013221bc017254910ce00b93f08863005c9354205802e0812089c0170225040e00b810287f7005c85a43e1802e0fea1edc0172cdd0f6600b92f087af005c29f43d5802e2fb21e7c0171b0d0ebe00b9322874b005ca93439d802e4aca1cdc01728610e6600b941c872f005c9974395802e4c421c2c0172155079e00b81e68707005c222402d802e00b21c0c5fd0cca097ca0c91930fd21fac27c94ae86ff19a4bb1437b8ee615f21bcc4ed07c20fc21bbc75706db11240929299110e08242ae968284a3094492c43698cca4dcc8b98ce486530ca41f14367a252195a1abc607113d0d3e21684308697005c2d8846f00fe0fa42ce851315324f321a3c6e12d310a8e303846f28e20a8a1a1c253258d0cce128807286074c3c2ad43018abe582a17ec55d04150bde3b98bbe85b74cdc98c42cd89c61294a6e42c589c2493a15fc1d104aa1804a6a9190857b005ca10807f050611bc8dd90b52ede50c4887935d05ce0b5417084ef009d0abe0b99214855319c4392856b236211e2152c5eb07d10a8e00b92bc854309d45729258850b080c97e423f802e02e401b802c843b0a7c15087d284231b4c18382c88407080c2f6910e841f0bd46c8420d8aba1d2c57b806f0ace08349dc86cf041e16642d084a5252e)) (q (ReplayFast.packedGroup 6 0x17cc439835702d6388a2f9c9d10be63f422dac0a316aa21cc1ab81510b6a5b3a351c10f011a1d542d781650d451d56046810f0b46028c3aa87630b5e377c4398e988ec7028c1bb8b550cd221cc6ee93aa8d4718ac1ab86a28eab043c046872f0b4605940518ebb10e6547a397c10f011a0d5c05185a311be020c3f48bc51c8d1a8e04685a30146274496e80830fd2424c62b909a86af4874a0b410f80de0234051810f11de0d5c39786a31f9208b4256868b02d23e52351c0a311de01bc351816b1cee306469286348e5f01bc087835702ca3af2381c16b02ca3b1a351c16b1fa50d5e037810f06ae4142345c2630e5d1a26051834286af01bc087805f089257d4a5480830aba1fa43f582a10d9a41121a1c8ef1f91043e04685af011a0d0c0a8810f06ae1a240b481550d1633342618f808d170ddc1b684df1dd51a261ab8343021e1a240b28e9c8d130ddc33dc1690ed10d5e04685a30686043c1ab816b1fa90d5e1ab81510ec616d65aa808d08e20fac344435782d60594764410f811a099430383570b46513c345810f02d205545828ee10cf616d2345c08d0c0e0994a2785a302d205942da8e891d0619ee339957486af02340a8847107d605ac0b481650d160d5c2d1804b07d6023430384710cf62d54abb87030d130994091822d05761a221abc3eb08e202340b581650d16012ca5b8b552aee55d4761867306ae3b2a345c15104ca028c116805f2d9e379c2d182bb02461a2c344c5ad0446106c37f806c898709941afc17b27c90d0e1af808d04ca08b430383430b46124ca2786a325ba130c08787551dee1a247be4755a5ba012c23883eb2aee043c3aa83d5218e106c521913f13311d5677a8f910d13095c01444c3811a0d0c2d182650926181ca2786a325ba012c3448f7d1d32095cb27802909851a2696e804b08e20facabb87551d3e3a5c33986888eab012cabb92dd0892237ca5491890ce615743f482a11fbd1a8e051844913a24b747168e130ce61d521a1c7b325ba1e6c33d85df068612e233dc04b0c0e55dc1a18fcf1fa211ac1ab910d0d463f5a1a1d2f70096023430389d52aee31ac4428187212621bc33d910d2136514c05c843504da0d0a3cdc7b325ba012c303879b1d2a4624b2787e910263f3a3d9c0a30f364b74711479b889250423c7c61f0962567a3b4c1651d19128e0b984a28ec705ac0b48f9e821f181c1c2810e8eab095ca434737895e4ce239ac28308d6089411796a7078e0f0c1a382da8e67139c0bc90f302960304193924a872b1384040839521865372398c4ad186a4baa397d2fd02f60aec00a472780721ad2391c7890b051c66256843327e91c4623584e1058a15d43a786e323c91c2e0118707808e07e2344c3d5083628fa087c08109ce05dc8db80b907f64d940d7810f075e56aa31ad59f0c3e4c5227cc60d09620fa214fc29f09f116ee2e6908682c7136c0b1436789c247d2107c60b0c6903ce07588a4811b5c24079808d258e505410787071eb23d84303953d04ae010a1a1c5bf2df20d9c0a740f381e61a24025820f0b7503ce38383430c0e1a24079820f011a11ac1ab910d110a31b47b14343811a1a2443983428dbb093c63240f38d121b74383808d10e6083c7ac8f611eb6181c23583d506ae0f64a9e80f31ec63b6c16788b70ce60c745054707841e02342248f5f009204da36ed6230d111b3622487f710e2221cae34689841e176223fcd7f014638421a1cf61041f02341a19709011a083c23f8235846a390a107c20f0d12023422486cd08fe1b72381c8dd1f211c061ee820c8dbb181ca9e83dd059e0974ae7917f0ce6083436e46f18eae0f244c392ed18964f42366c47f0d9a19a4375cdb90146392a36ece4d014636ea344c08d08fe023461c95f4841f023434486cd0ce61b74ba38fc3041e093c12e85b48dbb19a4ba38d9b014611fc71546cd88925d8a344c08d18721a24b93420f8e06083a344c7ed10ce0f8c7e4462dae960f8a2dac607092654f47cc45019b8a474c6de447f809611fa150c46b2c0d023604693d305420234ba082b685435c9c8ac808d811a3d7479c85010541151e02284490fd21fb43f5886f0fca221ca77944300ca019c23b8a6308ea03ec08e81ff0ae2086ca0088250c5a43e424384c08a031404022808d08924f5c3f487ed0fd6151c43787e5110e149ca77944300ca019c54880fb023a07fc10d86891049151e3f5888714c63d6a280c08d1eba3ce415085470a0217647ac856d0b6a185e12d95328b6b3244025806f08921fa43f5909310de221c84d9383093653d413681871ec61b347b045018b6a3d6c02585472a8e5c0c3fb87eb1eb2140430b95328b6b151c2da86dd0d651ba60b584490fd21fbc3f58a89217a221c89886152a511b76300825b15121b663f495328d67382c0518d7a8b6b38240518d788a8f0a84037844907d6176402585b5192235dc8f88e7f02ca462497a87eb030e221c2a3849b1ec516d67ad96230bb10a862d08f5e811b094c04680850fd6221cab7408d8542023481d453f8e4216d2046c2a1011a14fcb74825300ba012c22480850fe21fa43f58cff0b421564849886f110e40f484d93832e06126c1368187207241043669687207d17960e6811728cd14fe150808d04a63f0c296c0850fd64c221c0d1db0cb10236150852d011a0e04b84853f0aab) (q (ReplayFast.packedGroup 6 0x38e205ac01507d6090405a8e3f1f76028c20f80ff1f1a05cc96e40ff802a38fc1f591bb0b1e028c6d480450b7e0a0c6788cef0c560f4c13382851eba49d40e8825302d64fa4a7783f31ce22d7c94787f10852084c10b80ff0fb2535205ac241002a08d47c68173016a08f4051961325ba3cdc6408d8e847b005411e40b5802a0fac150841f047a099403f846f050646ec05a939685430054051823da5ba387a11ac241046a08f400a95711e6e363c1298c80847b0054051823c846b099c00a83eb054246ec11a42a18b1e0a12120c0151d520054a1f8e1f01464eec6c7423d9c7608d6ab88e1e843b428c95d421b8ef21dbc2bf41ffad5a0e0a0dfc08102630604573410f810202e401640dd8f6e507a066c08126be0e0a063c03501de3c2c33c40b5806a163c101910f053207e4075832f01ba038a046d1bb0dc20af2033c2e1221e29a200ac10f018e04c40338015011a11c41f5962f016a5c24066825b2cce40fa0a2c66f0289033608780b52e12112412d80cd2b9e45fc72185bf087904c6033808d0b5204c2063c0c7016904c609893bb021d04c608780b504b64b1c75d40c7818e4f5a07dd3bb1d6d02d6224810f01f6031c05a808281f7019c00a808d08e20fac098962f01f606fa098c10f277604c20dfd709207904c607d81311d9e589c6f44131ae12043c0338015011a16bc9dd806f007211c41f58ec71bd2316c35a410f821e06fc00a813103fd082625892aa83ff2a446dc41bf821e06fc224813108ea07fc12d93d9010e1fdc0da938283ff112409884750aba06fc00a87e90fd60a843668db2837f005408781ff037e572c6a441bf83fe043c0df8a910dd506fe0df81ff110e1fac0338015011a11c41f58069231258bc6ae41ff802a350403381bf021e0174046801507d607fc44389b50b523014238872683ff02340df8067002a0fac3f5805d231211c4b17847117de1c9a0dfc13108924f1c11a4131910e4f64087c067002a02342d78db6821b017431a40fb811a16bc03340f79aca058463e406781ee04340878045011a076c22483d30fd21fb43f5886f0fca221ca2194ef00ce019454889b508ea0bfc0ff80fb0436209445690f90b8a1a342ff8529098103de9eb810e818f011404681db08920f4c3f487ed0fd621bc10e87e5110e0fb4a77806708ee178c91340b5816a06fc23a40b5810a020c022844907a6221c4428889212621bc10e87e521364e0c1f6944300ce01940fe80f707420bfc120823d10921f4c2438131018e02d2087c10d0892043c3f5888708ee1fa443794ef008a1fb43f280670bc602340ed8546821f020c087810d02d2010a087c10f04123f22087c085049e043c04685a30d6e04341048fc7282a3f2a104d3d3021b0434104808b11de082496e81510116043c00a837706da1d2c15b887305ea362c0b7815f1aba137c6b242f581160adc00a9575065219cc3168dcc8413082400a8c0c8413043c00a847104120bd415b80691b710bd6104836d0e96005417a93ab0cd219cc6ec42f5802a0ddc10495d904ae589c69e420986da1d443a5873f00de005404685a30b3655d4a1d8d4b0ce6351a087c10f04125c242668fc28413043c025808b002a5c246c988ef056e504c6e186072aea19cc6e2889f0c5a36f2087c50327a65c2400a8d4329ee00549738dc1041211c403485670ae214046e1410d9b22005600a810d0b520232086c10f25ce111408681691ef10436222810d021e4b9c29b82f5059e098419080290fd25bcc7784537821e4b9c22482f5009614dc2cb92f704b6021c8e487e90dd21994849886f21364e0c13681871f9a3f147e58ef109da421c23587730d95165e08792e71f8514de222810f25ce184c23887890ce215c45b185850ebe2f6a222c10d002a01d408792e7011a08b413182bb0b2e169c111853702a205ac43a962d024604842228e0f196a130e3a186b105da0c941c7444582a235d465c92a306461a82086c015011a16a4222804b021e4b9c22485b523120594b2792f50fd6061c443849b021a3f147e6885706d330dc7e5410d8892043c2da844502ca012c97a818725ee593c26192e707d606147bc8fc51f863bc427683f128660da408691290cba3f2a2dac10f25ce3a4a261c015011a16a408792e70986023400a85a90a6f11140468263021e4b9c116844904b6021c3f487eb2126221c84d849b04da5af47e64445811a00542d482f5821e4b9c17a4015802a501422240158a6e11143518075011a08b42da859d02d6005478f8d230f1d005622283eb0a6e0234116815104c658b497e86a3057600541f285b12196088c03645378a6e2c5c22245378a6e043a344d3f3064116d6256868a888b16d4087825b0d121112351c10f011a08b4309847107d61cbc351815103ae05a4a9f41d784c6075a397c6a3021e4b9c0b285371d311a8e08792e704b6021c3f58887136a3f1a2f9c66f0be51a2608784490cde096ca4345b5821e017c12d85b5010d17ce12d95ce8b6b1fac44389b52bfd130e0b28e92821f023426185a9021d0d5ea059444821f028c1ab810f209621cc72444c38d120d5e03786a306ae130c04685a30b5e028c087872f02d216d45aa8f7c8b6b02342d7941710e6221c94c8e12898702342d185af045a11c41f583770986106c54e8cc486af02342d1808d0b5e1a8c08785b50146) (ReplayFast.packedGroup 6 0x9e41038fb484f30204028972b04f24ac2194c56d1c8509e620593b726bd081e1508399040e09e464183b72af637b42208dee84f30e6413c820700de0e8471042798732320c103843b1c023894709844b0ace09748bf420785420e641db942d088a09e41038c83160a3cc404187f10fd23e4c1c08f14840f33f464181251db6055490e82071ec509e622282a107320edc5aa8c83024a0ca40aa921d04f214aca4c43299da63b7c0b49222824b113c19484930e960492222c2a107320edc03784490742320cb8d8487088a021c0b48f2a890f1fc43f487d921223de40ab8ef087430a8423383b709c20b9453b84ab094a16641d086b088930e6464182a107320edc21d8449088a3b540aa971b010d11263f4844902aa43447e24449876e3bc2222c8a919d2020a21dc2a107320edc0d4806f269e0fb49d38e6902fa4b541f0c685124d0e8639f877928420a2c9cb439987c20e64ab897471c110e661f0806f05420e8421d8e2307da0e6221dc3e100de10ec1f68e20887715b415083a107c201bc21d8e2087430f841d08e23238638921d0c06f05420fb41d043e187c22bd4ba38f58888305a4bac443d805e043a1f0c3e100de0fb4b748fc287c30a841f096e91f860e6603784670c0e102c8b893b7129a0e64bb743f3805e0fca21dc46700a2181c53b840b22e216648eb93b7129a06040e9976f12a2161461f8739051650821fac0230b210f86b7482a11f860e8603783e112ce0e821f6c3ed05410fce9a8810e87db119c0288a77081616648eb93b7090a074a1f0c46700a2181c0198a7708164ac42d591d7276e12349af84b722d241e4267818105ae4b0a1d0c46700a200cc205919d23ae4d441f08399881601bc233860728e203340c0894486db4c5c25042f58ae2159c80742a180520a841b68c831fda0e6412982f48733380c76b921b1e8d0bd60428e2f05ea3fea1c0c7d92122055a1b6c02906ee0a840428e2f0fd242443f887d91f0a055c77f42f5889e1fa484890931d023bfa150c2f500523d147f68253190600a430382a085eb00a41b6837705ea3fb21bbc25304ae3cb217ac0291e8a00a417a8607253e0a861c282a1109e45fa1b6c0291e8a00a4751836d06663e121b6c8230fe24622194c8d9089e09746ed884685eb094c04287ed10ce0f8c7d442cba21e195a15ec0291fd90a86225844f1c6109e6249824f267904ee0b981611bdd035e15683f90dfa035c3f640ff864e0e2a046c31d2b7a2daa014c0290c0e03fca9e85a3011903fe00a80290b5e5bec96e82a0816b177c027c08b056d00a630380292a7a02342ef82670b42143c00a804f016a1fa4849886f01fe0db4141846f2376028c1a393970b7e173413c95df0efa04ea13cc015057903fe303953d011a177c2d0845500964e0c84d818704da30fc07f846b09da0e0207fc04b0116005407f413b887608a414c40b5ae4e4fa47a7404f8c0e00a4a9e808d0bbe099c2d0850f002a013c1b6828308de46ec0518347272e173413c86072a7a013c04685a1002a04ecab88fb4809f0234287860708aa012c02793e90fd2424c4379383213602d40c3826d08d654b461f86590b7e0fd425f8553088213a419442798efa08a4a6b82da827700547db927504f1013e00a92f71e0900a6027808d0b42013c00a8f8d02d204ec04685df00520db48dd80a3047a16fcb0980890fd221bc15ed01908a253bc6d2423d8506067c11e4279802a408c6d38e3b08a2011495091ba8277013c09d423d88d613b49cb9129145904ee09d85a1011904ee046801501162aac7da40738ad257a2027c0290102181c27383fb073200547c696132df638e4025801501121fc43f4882321264e0c0c391b7009e2ddc03940ff856e0af2027d2fb1d5900a607f827908d6013c00a8f8d2412060404685df0c2618acb09802902760a0c11e413bac263e3490486130c5638eca99813d0fe21fa413687d9027500a600a9613005109e60278181002a3e34904808d0bbe184c315961325ee0fb4141846f047b4e5c45b8015047904ee9cb88b7027508f604487f10fd21f6409dd091063a598c09d8b0915da0e8433b829311762b7441b81fd04f1013e02782cb05ea181c1cc807f09c211aca3880151f1a143c1f5815f2c2608f425685990b562efc3bc86b11c724aac22a804b097e0fbc3418870847b02243f4910d04790bd602785a10bbe181c1cc807f002a3e340af961301121fa417a836c8597181c027839909c211ac00a8f8d02be584c0be82cb125e24e41458295272e250489b83351279013e00a8f8d02d20ddc1f5850f002a3e34303961325ee0fb4141846f237651c402743ed9c7a51fcad943778a1e0a8c00a8f8d25ee0bfc71e436d856e387a194c5f5228d0b2e16586d30ea2148a17fd4a722be56ca17ac60710250af697d8fb8854300547da42358bea12ca07fc0151e0502360468015202d023607f8235011903fe1ec808d0096115417c80fe850b166401b860708d651c45df877909622ada039c0731ea108d600a92f71e0503fe00a9018816b012c00a92fb19ba3c1a046c01507d602d402e808d048238fa046c0b500ba00541f5808d1f1a16bc11a8241002a381407f8d3e848311bc141860728e246ec03f976f019a013e033910f05ce0b540274235802a028c71c40ff84ba3202046c0b500ba00541f58267011a)))) (q (q (ReplayFast.packedGroup 6 0xfee1dd8b9116d10e6640d881f10ca46341ef8fce870302e401a94f901e10cbe03880a886274e5c1d682988583119c3039471057a0a0430c42bdab064c0c8eb41eb8172020416082b92b3a4d9498183ae80e301dc2d7846701460a0c8e09397077201c4189807708ce0a0c9cb91c1014616bc22040c785064704233939700ee028c03f85af088200d41dc81ab086207acad5407180ee119c1419397225247041dc923104ca181ca38850f033e48440cc822b05320f2ca51832f2f0e1604a0f8071018e1d740c2905d15e1031e03b923108ce181ca38850f05064704908826504560a641e593970772528c0cc9787033e1e0c2d7883b018d01c614191c108ce4e5c1dc819f283e3e447cc95a900e2112c23a917b057901c63ae818500e10af601a80b912f203a2151c38f071a0c1488142a196862d2c1a48b48850b1c74195423d823600fc9a64213a25219f41954157884a475a046c3b9283d01de0468f4d00ee023415e40778426055c0468077234e09b42d085df047a363c9b68e1e8483567496a4213a452055a0f1c50f0541055e04680771b4a094c0ab41b5807e07ea0abc08d050a406a092c72903620ef40c3975d06b90236014808d03c63d12039c19302d201ca046c077005202346d0808d036a01dc09291a704da16842ef83b7190608f4120412582ae06d41db808d00de01dc6418125054635c41098c83076e02143f48d651a8243440af82ce8547119c3039471076e0f5427084b3004200641368851048216ac2cc84a10e7e586a120c43b1ac1084e6418d451b8e36546b8844f2b9e45fc33987011b99049664182b7024a0f8c69d8d3d10da1fccb9441e38732055e0da806f00ee0a82046c029036a078c046815700de0a8c641821304ba16847bb42138b42294c70e415780de0a8c555408d83c606d4014808d0896320c1bb856722fd023610981e3036a01bc03b80290c0e320c1bb80850fe21fb43ec87e50482055c1c2808d050b08641c0408d80523eb47c48f01050a07440468ea482af38c40ab900a848301fc1ea82411f55084e0f181b50052320c1bb88d883c706d41db806f00ee320c15083fb03c6084c8d385a104da5c6c04287e9212630243778e1284270edc641862b2242112c3098f31010a573c8bf87e90fda159484987e50cea22ec7238c09292e51bc96f89bf18ee31e410b82131509078e03b806f054201bc0f183d5003212346419121090d12ce1ea801900421384233860728e24e5c32c87790ba212843a885ab0d9e109428e854123ad128627086b1098e475c24b84a508491236233860728e2172ca4584050ef2131c8a3448789c2119c1ea83b70c0e3cc404287e90fd6424c4438e47089e00fca3b9499181202542ae826d030e155c35e86590aa644a486383f71486280c222c7ab1e51078e1fd8c831f2222a43f687e50fe2208c12e84450432078c419444584ba294c71285a11cad0fee89082b68543119c3039471076e01fc8dd828324520a841fd85d123824e5c271839d077216ac189c1ab022223c20dac1b506263d6218fc8870fd6529a189c1b500523d140da83132dd2381a189c467050647049cb81870eca0c4c2af84d909190c4e1508f5a836b01dc18981b51b610a862338486847b48a415b41b5863e086415081b52b860c4c11e8e430a4e119c303807f050647049cb81870eca111495884d7109e123622588e308e911162258c7f2a990c7e0da83132b8612e20dac313088a113c01f848d043220cc18f8fa30fca22240da9498891b013c25c4449a0ae08cc7e7444580ee08f4189912108ce111422485a11ca2415c243c28307f647042a693968893388c9148fd0888b119c1ee82b7050648a48e0939720ae11062a788f0887704f46c0431386260e621f6c44f2a990e6603b80a886270c4c2af844b2a990c4e189839904790e862a78404873315b42338283272e47040c3922900fe181c82191d30a9a067c9588f1f27d21fbc3f5881d110e11d423d842729be4b746248fe4862708f403b83132baa01fc233860705064e5c8e0818707720e842b6839887430a0c8e08467272e01fc30391d30a9a4ac49f487ed0fd6219c44383e318da36721ccc06f27d205ac3f487ed0fde4244433881d07c607246ca92b100f6135c4c394df1f220cec92880cd1ad10c4e2b6831282c3058426d91a4862708f410c807f08ce181c141939723820ee418992b10a9a47844c38f9104ba0e0695491788627119c141939723820ee48dd85d30432177c0378077084a30fca528b4f0a9e4314ac1829705260c4c3e88b790e9a09747c84279897e14d211ec23d00523fea11ec0770702470c13c95710c0e11bc141865b068e46ec0378029073217342b693e90fde42f42d08fab23a61df47d9822905b60e847bb823d0e52578477643a184ce535a1ccc06f005209047d64279a24209e21c0c0291ff600a4b748e2e854300fc4b7427980523682103c03f05f1055e01f883281fb28449f44077814601dc10380fd054201dc1db82071e9a320c7c696131c72524c3f490910fe21f640ab8f0281fb320cb7d4077840e405c0b592dd040e0a84a16901b040e09e47da807700ea0fb203bc2a114ee102ca16894d030203f4a9a807701c503f61038f8d0542119c20593b700a2475c2cc8a772a7603f4149829700ea508419f871303a509e630382a108ce) (q (ReplayFast.packedGroup 6 0x3a2165c2030671090617083ad07520b2a115c0bb257507ae607830b017648941d741e386620e3455c817e822b32a466a8cdb29f6337a082c2b71f5901e67c68f871f2253ec7bb4027804e01c62d18076804f01e403a802700e20f5403c8077062e1d2c863875708ce0edc878873f0ea2008403f84e100a20cbc2cd86b1098e4c9c28d8515094e154c8b596171eae28947cc8265067d01c6233807900a20cbc03b8031004e0edc2cd860704ca320c051822d182a481c0388493053206a42d6873f2366160c358802100460414b7592bb02420452082c031004607e418489fe80e3119c3038265190651c46d784930b5a0f34115807080f3009c0f180a880e3166c1688305241e4b540088104804f119c0388051065e01dc018802700f208b4120407980ee01c4116802700f20f0c0f543138326308a180c193031637c20f5c077004e09a4851807100625bd459585ad00f230bc2c0859b0602119c028832f0b5e017c0ed860701460f1c2429207035254e41be9457086212d4af38ae116423c745938b230f260dca03cc07700e208b403c40bf8e820c941c4407980ee009c13490a300e2119c863831300ee166c2d68031060207ac13496f508ce01441978607062e1d04abf950728ae0bb426483ff017e014405181a900f2045218bd20700ed07ae028803104d2119c1699531056a008c18b81eb25aa1d042798491231d090613486072dea055c385923483d709a40fc838900460cc438e92d483cf2f642438bda82af13a45e140c78f4a0ed2038c071004e01dc2cd84670c0e16bc2879471090a541c2d684c7046a00641fd407180e201dc01382692146119c30384852a7230b2038c077004e09a4851857b00ee166c233860728e2143c2d68241240e009c2428269214612e40388151018e196c140833102ae0e1c15d84b282af181c233807728e2143c24a40c784d2507c4229151062501c603b84670c0e51c42878027090a541c13490a30b5e130403880bb08ce181ca38850f00ee16bc0f580c703ce30c400c84c902ad130625c80770a1e119c3039471004e12562429507144a4b5424a81e788ce181ca38850f00ee07ac0f380c6897301dc2d6802704d2428c37c44b3a20e059473a44a187625802246cbdd17b61e445d540c7818e5a9a160c2c117510cd65b88b65066a2db21bdc7d106f61f2a180c46700a20cbc04090b304810456264811480e30c04038401380265812243c78b17b909060408240857b016c15e44418f9a1f443ba91dc8877030c01643b58f561ec45dc4353a25219f48754349a7be0d245ef87ad175d0d263d387a50f3e2eb219bc78d0f4a2ec2143c19d050d0cbe37195cc85f71aec94987ca85830d2419b8b8e836f0ee41da865a80e340ac75a943f1f81009e03b802702a201c40db41f18fde2074af641eb88ce0a0421d86192381009e013875d00e201dc0dbc5af25ba3ed2074c299018f0a0c054402788ce181ca38850f004e0b8416982810876470490880c6804f01dc01a80711f1a119c30394710a1e09942d7859b004e03a40f582b902d243ac98183af2aca24f4497833712820d943dc82fb28ae10c2074c07704ca143c233860728e2009c01a80e9036e048c1119304836f01dc01a82650a1e119c3039471004e03c42d685af084a574ca5280a8820b008c0fc40f5992643945ec87971755033e5918793164d02de5838af3066e2c2a038c0f500e2143c03b82650b36181c4a68181016e16b4067832f006208b40db92bb03f245ac99f9123020a08d20dbc607004608d2067c0770b5a02dc07a846700e210ec8758181129a09942d780a9036e08b406741b7a246213c2be8b0b160e2bcc19b82ce820b23dc49381b71281033e0d490eb030225340678079109e15f486580e315e60d4c56c8f231c35033e02f81db109e12d42be8b19153e2c0456c80cf0d7e582205bc0f500ee119c038843b21d606044a6860728e2143c13285af006a009c05b81050152014411681230c9a110421896eb004648e2082c07704ca143c233860728e210ec01380350b5e45acbc2930305ce1b5408295ab058220240f883af259a257c4ac892b0bce2ca205bc1a9090d009e01a801b004e02dc61881f905720bb4b759238890f143c05481230882213c2be8950888300d44ba8430887701dc1328313045a02a2218c2ed26064d5c1ff939908490fee21283fe81eb0f6407a43998f9616121aac2cf06a30fec5b48913172a0cf45d04301a5ba3f7c7eb8e9f058f112c1804213a6ce2ef45f488d30f3e2eea0f3c22b2606079a0f9c1f304262e7c1a48bae84270d541a88b9283e72d9c5c1834d16e503d603884670c0e51c428780770b36084c3ae818501ea16b4ace82c703e60b5c98b86a70296133c894857d15ae0e6207ac213030a1d7403884670c0e51c4287807704ca166c0ed80a900be00c4116822303f20c4c01385ad2b3a052498b82c1035e162c07a8105109e15f437f8f1d16322a7c58080cf2221084e167808100ee02e41978051075e084a1ccd0392dd23912109c46700ee0994116831300a210f40408035017225d430394710a1e084c1cc431385020c4a109c0770b5e166c28784670c0e51c413285ad2b3a0e040a88081086e02e41094399a97e54248e34213909e51c424c883b042659fc0c383fb0732112c23a888d103e07221ccc3990391) (ReplayFast.packedGroup 6 0x93c14e81f101110a760c3818b179e3bf2146c1eb004e3e3414287670ad21e24391802706023e320a5c027017e072403981eb1f1a0a143b383bd0ad21e2415b85df0cce0c1414e830b04ca0a340a58187032646dc70297451bc50c2e7c6802704ae0c2a14ec02703d63e3414287670f125bec18981a9066a099414e8df306c6381219acaa7166e2b6c28c8629168258941a28b38850b0ef42b48169053a39040518dad01061fbc40e95ed039a061c0c5811b1e1a46dc75941eb8f12009c2b482850ece160c3c48267154e1d5caeb833b0a3a2f8c367879f03d62b445f0428584ce1d5caeb802719f2080c75985830eae009cb76851d1e1a126486a880f07bd01ce3c48583017e1e242b481c9004e3efc3b383351f1a0ef4182828500e601fc0348fa708d209e45d882950603095c180407382d2387c039881b0fd6168ca498f36866b009c7df8457195a099c1018e912e2a080477741c9866a02fc0e48f8d202e0cdc1e8816d0e525cc219bc569004e40a426c80ea866b02fc0e48f8d077a1e242c08569004e3efc3b38335060907263c485810ad202fc0138267066e0cec3b390291f7e13643b3856902d62c849f4971729be1fbc7598791103a05d40e4818b1e190cee3c4830517ba0eec8a2868f0692442c14c4337866e1e242c080bf004e0cec19e8667067e01a433385690f12009c1a990251fde0d7c3c2868f19190d7e1338b8504a6168c7a74353ae5a29aa19fc33f06a638ec702972d02d6094c945435388ae064c13a86a901323d3c9f587f6867f0cfc2d18e3e867f115c0c9827501321fdc3f593e92e990cf601382670ad240a426c816b27d25c5ca6f87ef1d661c843d3881d2bae07240c3818b2df23c3219dc5690ece1e34814833989b2538219bc0bf066b009c7db87890b0205ac26c8fbf08ae1d9c2b487890c064fa4a6f87e90f4e200453c9629143d0c065538b8484f35ce43bf87170705052e59f836d176d02feae18301029602fc22585650f12009c19a876700d211e444388850fd621ec19b833b00ae11a413c83390c890ceea788f76867309b42df91c10a76101219acccd2b3205a40b28f811d3a099c1014301ab8619ac339814b00fe02fc2b2806f0f12009c6668fe3014600546cd8fb124ba11a477d83011f020e941de81691d3a020c08d91e686031d5c0bc876b079d052e05f814b06021d9c22585650f12009c23c88870fd602141278334866f009c1338335954e5c72180c565004e0c04225856508f25664443815102d21fac4328085049e0b3c9b592ec8603112c7158ccd08f248740b4816527c23e0474e824f040508062c196ec829708040a5429d80e605a4a5c42018ce60ada0a5c66b0ce602fc0378789004e38ac7f1814b1f0201cc0b4881b0fd6524c2d18f408297009c666875704ce168ca9e82031e82182c8a382531d3a1dac96781791df502fe2b28789004e160419a87670cd62f741828785250a58a43bf91450d1e0b8c170839307722e941a486a70d4a2f6c5c58b3b053a01c419d80bf238213542ee83bf031e062c5e98bd710161b6c10087d4817f177c2b2866b0ece2f741dc8b3b0e2e1b7c03785a3017e0adc18040bf8d4a1a54169814b2cfe578c05c8267059202fa19ac44b0aca009c19a833708961594a7b8478866f18147ea43358ce6112c2b28027238641848bf82530b463daa192d3ed2a050c5e21394de84f311a402b866b0aca115c3b3888b110a191445c887b0b7e48ac202842f04f10c2e5538b868613009c725430597ba58a45d542a187ce0212146d58b0efd03ae39480ea81eb324c07a828d0f5e1e745f3428d81ea324c5db87951765033e06787ab0f322cca142cfbb0cce3efa13ec28521d602041c140718f0a1dfc16986950df5009e038802684835754b2c423fac4a0d4a11ac4eb0d7108ae2298640843b055440c4203967a0d7a03bc45300ed07ae3d3833683a7149c2a241bf8dc6074a08ac4650da90416040823e81e7312c94b40e9806a202203cc5870a7901de1e9887880db0b842ed403198ea5452014c40b2511009e018806d0052009c18b87b90a2201dc13285af0e721d34303818305ee2efc146843908de03a418480310052009c18583170f72181c5df8439051a01dc0c183cb078a099439c95070522489432b80f30b1e02ec10e406d80ee099401880270c0e0bdc03680a3060901b603b8029004e0c2c18b82650b5e00c439c874d0e961c84054822d05320a0413e88a3022a01e4a8381050836443c0df806d03d60a82082cff32016401c26c855f01d705cca6f403180ee16bc01840e98616107c0828a9d00da2d44a8382d503aa08ac075403181d200a4013830b062e01dc018846f00fe181c1418daf0cb6507c303859b0b5a08d2018c24108d603a4013831700ee181c1328daf040600c4116829106ca19642c781f884070904014802706160c5c074851100ee107c08286070b3616b411a8a43147e44fc2f08999040628ea120c0a900ee08b4018826501d2009c18b8241283e0d940fc858f0522195a146c203051a195a160c181067d03a60148027062e01dc31385af01d208b414c827d08360b02184cca919aa570c66f42c1845a028c2d7830881d3009c0748203237602a2074c3170c4e03a2150c33505420b042f18ba3067a2e6a185c06f19a50c26863806d02090c1601391bb0406))) (q (ReplayFast.packedGroup 6 0xcde2388336874337ec8bf43018742119c20493b706010e8623584092c76172c9db84c715be19543bc922e86031024a3e8300862f0984146404d8ad61c9418b804c87031cb4653434f88e2009c78b4337804e400215fd77b1eb90ad6a0b93c300d50aa626c94c284870fc4a1980c100260c9c27b41e384b20d3a0a5c5cb0742195a0a1c25d2b9d00360068d90821f50643f588870fe2156433794e92a5102be226908d04a6389c33495ce801b0a2400680d307023f2c7e483b705064fa43f7881d0fe21f640b5856d011647040c381c7023a046479c8cb3195e00d68c882bf03fa4efa006c00d015e11c405480d3006a052c2d193e90fd6221c3f790bd02d615b400a810f1eee050c7d7410f8ada015c234810f0506172c84084050cae298c2a78fc4821f015c7c08fe728be0cdc7ee810f2e8605669de917082974fa43f58887002a11c40a58fb11f5a009c00f8fae82974fa43f490910fe21f640b5803508e2015c0a580271f024fbc12b91270b7a043cae08efa82974fa43f588870fd242443f887d902d6052c1419081030e05640f181bd14c63be40cf8fda83c7007c7e341599f2a007c7be414ba7d21fbc85e816b0ada3e047f38143a42e4fba057c471015200340a180af089a5042057c01508e215b40a58d511b0236346cd944500ae009c14187ef2102366485e818728be13fc057414b828600549f487ef103a3f2c1418fa90ada47040c3835f038d0036238800d01510076446881f110e204444d815927b651740e3849927150036287800d01a605ac2b6826327d21fc43f787eb0fb22074443814b045e168c97e81cf003a078c14190812a325a9a0f1cfe704b64dec154826d2d7a3faa0a5d3e90fde20740b58015068a15b40a58fe31f5a0a0c91891c1030e071cb5c84f527d21fbc85e807f0ada098c77b925d2bc23f6439081a5266e17d41e381e282974fa43f58887002a098c238801f27de298c636814b004e0a0c7d78fdb1fd20884b5e414b84c611c47d894ff0442052c893400d8a1e0034069c44d27dd00361448015068a00340698e8f1d3a015c918828321020a1c9088199186209061e396a681a7003427a94b7002a098c2388fcb004e11bc14180d31b1a48c48e08241033e0f1c15a8d950a7e4422069d4450fd6221c3f7881d0fda1f942b680152a4a046c0c391c101423ebc01e825b0552018cbb68fb2801b13d4a5b856d002a098c238817f001a3a74735802727d2497474d87eb1d2e221c39a801f1d310036a2287e90fda1fbc8488803217a034c013846f050602bc0c3800c815f51143f7881d038254946b0400da38202847d78eed007a096c05791e312622ba4121800c81a7366c77d811b015e5784baa80d30e422fda1c7c71d07050e062388323804e3f2a134c2bb04d2567c0ba83810d421a5cace83230ea60e3a1c0c2bb07010fce23284112a2201441f9443189da493220fd38524cd106e20580512d422ab453b44038ffe5bc21fdc44b208d0e2e225838a82df0ab40b780d287cf1d0431443df8dba1fda1dfc427085e41d21dec0151c5d0ede00a8fa8876b5a4460d43af87fe545c21d43ad85c24a0a1d4c0151ff50e4e00a9002855f00cc2d0840b14ee01442d584b709160abc21c83fe8717113c790414382e6050a189c3130c850e1e6108086867705dc19d437da3be54921bac17b2ed50dce370840286db10e42c3919c86cb13642af828c86bf046c7494345abaa32a219fc17909ce46dc19ed365298257e219dd23f26ca583c0d743379df6058c7c0433588ce587a189c7d1075a1f22185c459040d0c1696591b686032b7c3d142af80a2123c245898500590a76942838a851b05cc85f82ae850b13640b5856328b10846b188da481af05bc06b4201882e434ca9d8a7721de17a4b5041f1820e084403e41eb8812172c233939b2c75079e2db81be83bf16bcaac40718f122f74b14914500e20d220e4c027209906f612b867e817f116c9a9407380e6406405f80730f12009c0de82011f2207247ee8169021506f60138073037a07260679046837b3f7477a81550215033ea7b92b8817f1e242c08b2b00e602fc0678fb9204605ac9f487f10fde215440e90bd037a3e4439484bb29be127426b8ead0172095c09241bd82d6009c817943f1d5a05d40de8b210cce40b20dec26702ea168cb838af2819f1e242c08b2b00e6009c823866b019e3e441de8bab052a095c5bf40cf80e61e245958581004e411c335826706761d945bf810b02ca05ac76180cf052e0a445c5863f04a62f5c7b285a3029716f497e40cf8f122eac24680f5037a44bc56740bf8f1216045958073004e02fc7c88c7b03020ef45908b0b2c52033c593830f079a0ea457c8639208d02fe01380730f1216045958267017e3ee4817902307a256d40b581c92c52077c333814b205a07ac5c241df8f12009cb14826716fe2c841be837503ce2e74361910b185e2d5c2d181df1ea107260b58027205e099c0e4833b0cce40b40f887a729bd07c61338b7303d7168cb8341c982d6052c5d5879129bd052e3c6862f0c6e46f205fd0470cd611344238fcf02d6042a039c0bf039201cc0f58f8d077a15a40138285029601a40f8828d049e028c0b480890fde2074af681cd030e46dc5e78ea10236367a146c1c9017e0a3403941f1804e07ac7c6828500d20ef42b496fb051a) (q (ReplayFast.packedGroup 6 0x13d4287801d00d6068c2b684c901fa19bc3388d6b1ba6136c84388cf062e174c2e891d909764cdc86d87490de60dea00ec037016e0a2402b82832102061c1198471004e18ac045850f0ada5744089831701b604746b48dc70cde043c35982bb003a11ea08ec6e70c2d044e23880272386372205bc28900ae0a0c840823308e2009c287819f016e36dc6d986e7064a51143378d58816f015c1419081033e06641198471004e18ac23495d5020a02dc0ba810d01ef4d441a78404816f13d405b842f1abe13646e48365233102de2b680b7062e036e25d83251f2102de6e48f950dce128a04fc00d003e0a24287809f016e036c07b8db881b7036c2d08453030e044c6b781c11ab9044e2b6963d089a35948d08d590cd212e206dd5d101b603dc6b78d5d268a372a07bc4f52bce15b42498db681b716846dc847109ea15f42b695e702fe07fc6b28f091b6502de2878289016e11a4aea807f09ea03dc6b78b5309b615b4089806b01b6375412d95330fde1fac85e88872bc247ec23d87211bb219bc1e48dd1081216a460e922f248e0ac2089c28909ea143c1c08dcb1baa0c943378dd10b5235fc373941881ef02dc27a80f70ada2d4c03f95d508d211341fa806b006e124c25c866b1b9e375c20482bf07923074a5281130b9e17241da87490a8217a43e540f7816e13d41c084f516a615b42498dc92b7635b205bc0b71b7212346db856d089a359407b81472a0903de6a78257248a1b6205bc0b70ada13d44a684692baa01fc07b8d6f1b16136c18b8dd5189e1264aec945881ef15b427a894d08d2575403f8471089a04741398d6d09b603da08ec44d09ea07d42d08c4f09ae12642838473113219a424840b79b7257442b684f5129a060423880b704e61134ae880f6816f113427a84710b4215f44a981ff08ea4704443828b18c9027e287800d003e0a2423480572baa01fc04f80b7023a067c8e084871b724704136856d08e209cc2268d5b1816301c25981712312042c6e787f10fde16a441187d9217a35f41298244823b0a246dc811d08e209cc6db411d889a02dc08e8495028f19a42d9411d89ea355a05bc46900ae575401b8175021a0414a859351023a307204fcdb908d213d4246809f033e4704218827f04f9027e0a3809f1b920b1c6ad409f89ea051c0c2875d0ada13d4238857d016e067404f8af907b6053205bc46923822c8413f8291051619a413e85a1016e36220a3c05709ea04140a3819f2e86420c2168158828f11c41398057020a113427a81471f2a095c8e482bf1b9d051e02b8105017211a42d085bd028e10140b0842d03320674ac184cf03aa12a40fb442d88d257548e0827f04fa4d7caf141618b4211a402b85af02c103de27a8f951ada03dc3018257063a10b440b44c988e2009c6db44c1aefe0aa225dcf951b1619bc1808d8886cb098433783651b8d0e7e301839e897311e444387eb2882359225ac189038112cebb98d5a892b36cc2af9598892719942269598892336249228d6a891f257c4978939127a0a5484e894083bf4edc01a40d3806e3b640ef80f0803f034c00f438f8e360e3a229c46900ae575403f84532381121e2d0845287eb13d49c381f4870300dc234805700fe16842d78d53091e124424381ab05c20fd4016916907021012248c46900ae01fc8e0827b07ea00b48b495bf0809123eaea8175091e4d7c91f448f82ea06642348057210604141a794a5080a10242de448d88e209ca01ac5ab00690ee608d92b483ff11a402b807f0c5611c4427857d013e2be424381ab05c20ee4593863f03fe2c7a243c2e7022210140ffc5d7120207fa229d38725620fc63258405098e1a7a0a6c4692baa01fc13e814d25620304305935c87b7254c0ce819f089a18ac26b84f10f0e2c9c31c863d279509f6195871b04f907d61078c4f03ea12c21c0c5d712025ab4958434f806e435c25484ce828f420c05c8057020a00dc23485bd080a435c25484cf05c606641ed8146857f102460e85a926a107de01b96b303be5654077416185ae0b54957411d880a0f9486b40db841e313c254935c80d712a4994404d986e38ba021d4171ffd00d696280cc803f00341448035008601ac9f487eb110e007c826806b0a1e4fa437385a902d601342048c1d0b9e52940b5856d2baa411c82a8f610996436c12f80db070207da06dc409294a131c2658c1d0b92173caea8749076a150c2a091c101b61f2a035c4692baa01fc287811d23864fa43f687e50fe605ac2b69051208e41349f7918d093216bc7b0806b0236313cad6411d8b424142021c393006b0034144816100860a0c8e0818704665754045850f0ada4fa40b587f10fde1fac373804d0fb2207444381c72a4a007c6828ebb02320474684904f2086233c307860d096200d415f4043801a0a2400a816127d21fac443801f2386010c0b1c5a91ffd010e9f482830ada05ac3f790bd009a00542388027069e3ff477f900502c65784843877300861c841e492470f950d3e9f487f10fb211bc7fe8f45033e13b4434416185060fc48e093e90dce0584229856d08e2009c27a8c1905064fa43f687e50fd242443f991c1030e0d3c8c684db2342517424c80ab0002019408b80e91d7905868e081870466121c2388027069e058482582191ebd121e8e0845388e2009c0cf904488771dcc8ae43f1802a) (ReplayFast.packedGroup 6 0x3400982890506009c8e08043015e0344225904481a311c40138283238202bc05b95d522fe11d412788870fd6020c0689189020200ec75e410182d23e540ff870281a3054460c8ee91ce6575402b8037095a0dd497290d709420eac05d94810e860e32057c1872baa08cc03f8471004e412c81e85f522423d7c925806b098e0404162834f0ae2414a021c01305120a0c8e095d50466015c287800d08de01fc02180af026e112c821866f1872112c7ad85b101a2152ca40920e826f0a0c8e08187046604dc01d85f308e20cb41dc8eba826f08cc2f98f1524ba410a057c84f015e19bc06ad64908f502be4278449089609fa021c28323825754237807f08e2009c0cf804309c231542fd80af0cde02f4068c25b27ae46c43f58721110e55cc8f240bd8cde04dc23b88870fd6454c041815101aa1062057c07f050647040cf818704664f5c3f887e90fd61f6484888872d6e3c5482786c50e220b3a021c2832382067c1198043085240ec33795572309010e2f9903a807712b42738177186a4bba009c00d0a1e004c0218fc300760edc7e58469002a0d142388425183a5294057815901a21d5c0ec84e702f202f432340d188e210942348c1d00fe076427383a50706049c1af860b0c96240406882c683b33f14add8ef082b311a403f84e1041e0e0c304864b238206fc148403b876e3f2c7e180af002a0d14234805708e205640fa82670b461d5ca9e82032bae164c305803b1b5659942f5840522d206fc92d851d03b2160c13d96bc83eb11347e282cf0ace4b4a0acc015068a044e234805700fe0f3c2639633294902be2468fc88087004c006850f002a3f2c02181131c46307c70e8e27282e221c3f58083231205440b481551bbe384c6f884e7236e4f5c0578e291c02523c19e8d0722e1044e7e58fc70cd25aea021ce210086036e2d1908d1e71010e61b8fc88027003414480130752036c23880150b42108c8c59003002a044c8c487eb110e010a089c0151d45036e1c9801508e209cc80040138512003428781f50026091412882b102260fec06d820d0a5d044e238807f08d257542d78373089a036c2ae820d029a044c334832c829b1d5ca7540db88e201fc23495d506e60ad40ac80db0b0605349fd42b5abaa11a403f8365183a0ad494191c105ce583215ad0c918390ac61c095d508d2015c03f80b708ea45fc44387eb0106054415f82b51d1600e46a9841909ce1ccc9588199056210142c6861107ca10ca15ac381016e11d444387eb0106054415f810123120ad476742bf88d2015c01b84ad21ae0afc20290c923810afe01b84ad21ae4b9415f840487031134b234373895612942cc839c84a30914aea846900fe149c27092b104a2083c30493d10592313c9dc8187034a0a443c094a5299215741b28427089a3afc8d096c286cb11d444387eb010605449534251a0a21134128904b2b1e3af215ad04b056a3d7a128c46900fe138495895d52cc201ac25688812e4a3ba41288355810615748be429189c20a42164c46900fe138495895d500ae0fc48e04291898e150c1ce87510a390916aea846900fe10242d4923d26b2168460e94a52562172412286110d4e1a541cd871b099e0b5c08882c923820a44145838906a23e521a7d2b51d790b1e5668abd0c722b22122c46900fe57549ac92b1081230742e485cf294a168491e84cb0c220e6c12290511d7a414c0b2810a848b15d486d88b4802707d428782450026572c82382ab8896159c13fc25b22fd04562b383b88027184caea846900ae01fc27092b1058e00e4ae580130346067c08a83af03ee10142de858d0b8600b20fbc4e12baa11a403f84c70a860f94128411589c201ac256924b04a210cc2ba815101061fac44396b720a9004e16395cb044216c4234807f09c24ac430995d500ae470413d827f05220a2c3258115080a0bb4263834f024e0d54399867b04fa020c0a787ed0fd602ac0098803110e167492582ab2d6e0e6cab081f71da10d562d8803909c24ac406196570c220e6c38a81f70df25934109817d1cd22b8c839434f8b6211a403f84e125625754b3084ad11020ae492582512c4a0e6c38a857506a21be41098f98858f12348268c391ec10afe1d696208563152c48b4251a4960e6c28e42458a1e09142048c1d0b9211a403f95d526b24ac4a52923d0b52184c30886a70d2a0e6c38d84cf05ae044416491c105220a2c1c48354848b143c309846900fe57549ac92b1081230742e494a5247a16a429386110736123412d80850fe21fb43ec88031ec23afc08d919104da47042a196c3217214720fbd0db01e507d60fa81f683ff04348c041f783ee16bc81e41f78aaa40fc7ac844d06fe40ea0fac48d207d035625680d483ab1b8c1b941c19cc619ac73241719cc619a472e41618e0a19a43398e6682b3093c8bf40db8e960834aad86292bae036c291814d82a252a206dc0db27a1051e72a86691ca103f63ab82670de2160c07e414384a6382208ec7f10fb23d7c82882511c91044e238852b02862cba087c52319ea0cbc90740fd8a42149421a926d01b70f949db40b78ace411204fc56720b1007e2569330801b007c006801d802a3682006c00d003e0a2402b8471013e009c14182332102061c05b801d1b6e03f43378d6b0382356200ec0b70512015c1419081046611c4013862b2baa))))) (q (q (q (ReplayFast.packedGroup 6 0x30e061818f03fa416c0e58f6b0b52051455241cb831e030c0fe905b03ee39540c985671a4e0034688838b00a2102c02f941904be1fa43f793e1212620743378145031a4beca3c82370006467c08b81cb299e20820fec18f018607dc33285fd03fa096c9d741fd986e393a0c7c1f7018607f40c785a904b607fa0c7c18f03fe097c7b68f5d0cde0c920ffc16b2a6607d43f487ef0cde42f483484c11cbd063e2ef800d0816014411b919f022e15b40b58d110716003402f825b2a6607d465387f10fd21fbc30a87d9212620740e381cd03fe064c0c78c3b08fe4efca67919083ff344472d8d2f1eda06349df94cf0281030e0ff903f018607dc072824f03fe098c0fa866f0b52397c7d2810b889e1a22061c1ff04b607dca9987e9212642440fa866f044e030c793810b1cbd030e0fb800d00de07fc12d953303ea089c3f7881d0ada05ac232919d081601441ff84c70996184c0ea8471046a08dc8cf8117038e07340c383bb018608e42f4922f194e1dec39083990aad030e006840b00a208dc8cf8465233a4d441ff84cb00de00cc23880c302fe04a4016820b0b0a2542113c00d0cde19c40378613209a11948ce935100a210f420583ff099608dc8cf8129041641520fac56d03e9082e232919d0b92173c205805107fe131c26581d505a6480437b822704d648bc3a48771191d07fe0fe81f703fe093c12f80e5041507fe0fb81ff1161082e61b8e0883ff30dc19441fd8cca113412d91c881cb0034205805108ca0ffc265919d006608b498385870b52545c2eb81f905aa04a40728a7683ef028c00641f5a90a54ca0f5c03701c20fa20ecc4ed0705068e3b988cf0cae10fc1fb927082b301ac275924a829b159c7e241378ada159c72741198eae556cb1a4113804e40fa085c44f1d010356273817709f9033e18e81890baa1fdc9e480030002482c125407389c211ac1728575058a215c3b984cb098e069ca9583ab0f99007623584c70b964832006c28902160034238850f01aa009c00e801500e6225406782f51805033e2388027112a044a039c01d08e2009c1ee8137029a033c2978c0300e60462067c0cf2532221c531941720d50536aea83dd08e201cc2388583029a221c5be9672829b298c824413782261134238802707f50466226844b20dd044e08c820a803b33f400e801508e2009caa28c03002a46fa00ec47107ba5754089801c81ab003406a92e72b86411206ac00d01aa04dc06a800d02160a24b30957b1e2d052e18e825922c504deb698ebc82330f8c2ae948c8217003408592e7023204dc23880272386411209bc47102160034013801525ce4004238800d0216009c477828325ce47040cf8c1925b9046697380bc822b136403b410b851203540069571207a40fc1d4810b022a4fe4ae19056822b042c1ee8471224e43249fc92dd2382067c78f410b889a042c4278c028217168c3019711033e47041368f5901fb094c0e8927f01090356973800c80272184b1d8409001e006437183e9218607aa006c00d0026364200ed127084a0564a52400d80260074009800d08e2143c6d880fd004e042c04581152bea0c0414191c1007236d4aea834b0cde03542b385711b6636ec0fb82c4822b11c404580272bea143c04583011b6a30e42ec410b9a820c0423880271b6e03446da40fd8a1e00340098db1021604646a08db92baa11a42d7807f0b420454238844d0296068c07e813724da4ac49e88355029904de238811501fa35c404487eb110e04da0d1c07f2baa168423484e102ca0b2410792b127a2182404193b905221fac2628afc829711346ac837f1a9904de22694a9282e04dc6e341199b6e35042468db88217004c0068db1022a04646db8db91aaa0594a55820d021636ea07ec15101fa5b9209bc20d0d2104660098c371b71045691e81011b6a33dc90e94171b7104060bb830481a35924b4e404180823a4a05ec471004e40f2057c11b1cfd010e2fa806b249501069aa8ef080772b2c1a08ac2802700ec00a8fa90076004c23880271f9200ec02082ab1f8901060068013051200ec7e182832382015c00a834508de01fc238850f2c06068c0a5842500b6529415e84c72abe010c020812706be2b1a021c4e10ae24df47e686f32c31010614191c108de015c0a59603002a0d1428782bd05de5294263955f0a9e149c045862b17922e2436b83a30086088415c8b4f173207f414d88390eda010408c92212d6d010e2388027025900ee0098289002a11c4013800d0a1e010c8008283015e02f41418015075200ec06881871ffa045475140d180760054b649080817b00547fe925d1dfd02be00a80af085203440cf80bd1ff503460578429084e01fc00a8471075217d405e80d102a205547368c69006e462c25692e30202108a068c187002a020c3f887e919b23bfc3ec909121864684b6081391d463e14055803702f64b8a05ec4e100fe17d4237801508e2009c84091af0036003c02a8727218637ec1f48085084651a491787f10cae125c2ac854116f502be00a80bd033e02bc7fd40bd875201fc62a85fb09c217d400a8471004e02f4057818701a205440aa8e6d1e0231a401b84ad25c6040605d922e81a3005404187f10fd21fac77f87d92122221c0de849b1f0a1c4480240af89c211bc00a8471004e46bc42b87272a8a0e82021c4710a1e) (q (ReplayFast.packedGroup 6 0x1d401380ff01ca4c1a06bc0d70052030c0068051081650b403a80f3260e039481d40f3801a11c40148027009a030a06bc00d0052030c028840b00ea028c33780f304b6035c98380e5214a3864845832081e70b3c00680c300a2102c01491d700b6035c9838109089e19bc0ea807501ca0c843f887eb0ab2221c23c849b0aba410487d90db0e421102072c0510816475c0848467233a17440ea934f274e16c453b8129037e4cd487782d322da183c3bc827d0aae145438f40d7801a00a4a168471004e03fa061c00d0146035c00a80c31c2a096c06fc56d0d12109c14640c381ca005406180df0b523e2206fc44f0d12035a061c44f01ca005406b800d08e201d401480270066096c13580c302163e2464e810701be105c11b87ef0c0215b483a881d02d603e4b4240e58cde005406b8b2d1f09030e2278471004e030a06bc3a9002a00340518e2f002a035c2d48fff01ca1fac443969c81cb00541908f8481af113c006801508e201d401480270066096c13580e501e6462c1f492bf093212ac252808501ae1fc43f787eb046e1654b7b8823103a221c358849b023a040c7c281431e960ccc75341438e7605a40a1411d804e430c31289ad1392037c7a582ad1d4d03ce00a800d082e3ffa072c66f2d1d035e7c48f5d01ae3a9205bc749098e15f2026d42d01fd00a601480f3028900a60268029001a00540a380b7001a013402f86eb00520034019804d02c200540a3811d082e0fa4252849923e208dc03a844f02e20144a9d81d503e2045c91790511ec23afca0c87ed0fd6200c443909909363c64072905482e301348014161802a0134014800d028e058405bc5a9045a02dc8094161828e013400a800d0052047420b91f1059e003401983e90932013475f804d01ae3d820a3c04d002a003401485df028e08b480180b7a69e29dca9d859d016d051e2ef804d001a03fc8014145809a0e4a08ec0ff2025013600a804c8207159c7fe404d809a03cc014811d0b5e0514081844d06ee45fa0a2c029095a03cc037875702f6148c66c926c823b01342d7804d005203cc00680a30b42113408e8669028a38ca08ec103001a028cac68e7b06b63782081c3dd041a5512079c06f001a00a4070c40b00a24d3c53b81d527a212949ae873f0b3229dc2d080b72a760a4c31440b7881600cc08e80b70ca6042416a85d7083502de02896a107fe4a0c21c818e809b02dc80080b7001a028c02640b7801a00a453b84a50956102c02881d5269e01d4051844d0066038407f822d260e1674925811d02064cfc0fc824f052a051c74580870fd6221c95c816108f202dc079905282c3113465d8170828f358c0b281691d0903ce39d80f28207098c081411daa2e4e844c24103823a10e423290ef130a54c4081411d80a20ffca8b95310ca503fe96c836d1a5903860708665001a00a49a785a900ea028c0e080ff1d163ccc7ca811d010d050e07c81f30a2e111a07fca77094a102c02881d5245e1cec9a780330b5207c42ca84ab079203cc1009639191e145c14e40e58e760f240bc80fe81c300a400685a9014611340708e49073e3d7a070c00d269e3d54b6c8e7e805307dc01483a901ca00a422680e10b42050c00a8e330cd22ad20a1c44d03d504de226839e820f506479640e181c20396014839281c303843348665089a00a400a8e3501ca404207cc3bb078a0f2c2f240e5873e16a47a440e1889a2ad2061cdfb2391027e83d92fc805300a400680a301c20e2c04f85a10b5e0394061905b1ed6159c1f640e5801a028c1c581370286051ca2540c38b5e1684061819308fa072ca8040c3873e3d9204fc029001a028c070838b0186102c02881d520ca027c072905f0cd211e490e8e7718321c0c086808125b1039600680a31ca641640c985a901f23da2014c0e1018600a400680a300be039453b85af0932041c23f8e5b04a60a12083c56d11420fb47b640e5a0da03944504029801a028c070838b00de102c02881d5020e16840148a770b5e12640f58ab50cd205847ae8e57130e0a1412e8e1a83d716bc2d08ab5039719a40a2c39f1eb9041e0b5800d0146038406196e91cb24fa43f790bd24f6039624c8a7681c30384006840b00a211941ff84c700de0754072935d011e083a072c0c320a2038608380e1089a003405180c30b5e0394729824f04c6180c13a8e7728c1041e070844d001a102c028846507fe131c265919d0146030c03781d5028a041c01482af26ba0334107907b2506467c17081eb034e390caa0839f1db9041e2268106828b113400680a30b42041e7b4839f1ca5038600680a301c2039412780c304c616bc73b80870fd6221c3f7881d0fd2424484987f10fb2102c0289307022e11342b691c9038e5c4c0c385a902e2072c3018275280610c2070c44d001a102c028846507fe131c265919d0146030c03781d502d615b455a866b0cd241ec8cf8117028a545c94190c905aa0b849f481290fd21fbc062843d2126424440e81cd07760a6412781cb14ee1a7c133810701c254d413e848e839705c47408f24828b0034205805108ca46742268ab520f6467c1ff84c700de07542d085a5245e17a40068465233a173c205805107fe132c05180c300de07540a281c18cd611340e0839f1ee5063e16a8102828b436c3b8820b0f9604a439e823107e63e5413588ab0581) (ReplayFast.packedGroup 6 0x47642c38655044e15041fe42b1a23e021a155c23708c2101c9fe81ed276e4c5214ec05d06010396244814e81af08b4a9d80d701c905260a4814f06f20dba14dcc3501a9076622f81d8852312646fc40298e7e00a42639506851b05944c44289abfa09fe053842084f7099c1f340e180ba0382017c02f29c509de27784f12a0d09be86c92fc84d30434afc82eb05b204aa12cc4ed22de5642128c45f14961a7a0dec5af04d10466133811882bf057c0de41ed8d4e07b2113c407044d08de34d8236846b08d4a45424584ee009a0b6d465004d04960b68124848712ac99a41ed8d3a07b211cc46d05b5057624e815c846f1a4c34c8695249505be12e83f90fe21fb441188030a1205ba11ac461004d08c63118390844f1174200939f001e538a10fc48117a1087613285790e9618a42d6860b0626434c37f830f2dad084622e840700720094a71859d0916133c106c2e70bae51b2105d21904260d447cc42018af254ba0ffc57329d900a60148552801b003410841fd801a5bea0fbc00d206907d60068f0283e7003475741f1801a33ea0f7c00d19cd07ae0068ff483cf003475841e5801a40720eac00d204d072e0069018839300347da41c1801a3ab20c7c00d1d6505c60068eaa82c7003475a4161801a31320a6c00d1d51051e006901e828b00348104143801a406a09bc00d1fed04a60068ea0823b00347f94113801a3fba084c00d1fd9041e0068cd481f300347fc40f3801a3d32068c00d1b49030e0068e7c816b003471e407d801a38e2037c76700e1014623284e1070500bea3581e6805332fc2a84015a02e003600680a3005e2aac0fb84710052005418480c280530144006801500524fe44e84051801a028c017c0f9002b014405a801508e2030c01396e9207e014401794f7002a113c23880c3004e520c23a82fd20a900be00a802e80a3030c0798015802a030c2d1805101160adc9fc805180523f1c00a805100de487403e406f818601bc014800d02d605a46ba94b7197209a47bd407d80525c4c7e1405180523f1c334805128ee030c00a8265089e00a444388851062424c18f860304ea118c9d48097030e095c00191b71dc209343ab817b2bdd014633480150186166ca3b80c3002a0994006822d00de00a444388850fd6424c8c48c4708c64ea40c381890326095c7358e97023a3a0a017c4710392030a00ad6e9002a113c0948051005e051c6014051802a11c408980c2805f00540a2808b08e2030c01382b719fa19cc2cf83ed1ee90056227839f020e05141e88015005e3d6c0f78f58802b0514334808b056e04dc014800d018605143358669002a01bc7ae8f351e863224208805108ca141420084cb098e17242e790db02861ddc2f482fa805f05140178669009d00be068844f02120e7c06881450cd200540458029001a3cf47ae8f35032608dc208805108c61fdc3fd87eb103a462473c802f00fa045c090821d038e3b540a8880681a30514334808b056e05143358669089e05341cf800d00a21194197806f00523d740688f42829b00542278029073e3cd20a3c4710186009c2b040f388e2009c0794145a12a04a60838128828700342088051018601bc23285050802132c26385c921b60bb437b82b305f504a601484710646030a083c44f073e041a08ec1790485030e0618c670019042e15d8e0f02f6130a081c17503ad030e06180291f910346208846508022b141ff40c3a5ce030c00680a301f1030e973800d018600a4081802901a23f1a084c0290299041e0148f38820750b41b440c3a5ce030a07fc28100da59e207cc0291c4103ce0148fca818700540148fa8817b05ec38c40b788de067c18193b4805300342388029004e02f405180b71c9102f6b7480c3017a003407c822d2a7601d401480f301af098c06b40f988e200a4013800d009a030a05ec0b7017a00a206fc1792bed030e00a8029066e02de07f85a9001a00a403a80c301f203fc08184f504c608b406f80a31866096c00a81f51c6619c4205805108ce475ca9d8e61233a322c05b4103818603fc131800d045a03e406f8075014600a4081942d2a76035c72840ff801a11c40148027006603fc081c00d01460ef407cc0df0186003423880750052017c22780f909ea040c0ed822d04c6041c2058051285a119c8eb81d52a7646742d890cb0c02096c05b858502d615b42898ca717022d14395821e816f174423883c9016e5af2083c0c30206003411680f9002a113c06f860104b6144c2d48263202a5af41369074820700342388029004e00cc07f80f908e200a401380151bf614b207cc0df018600342388075005203e411682630206102c028942d08ce475c0ea953b233a035c2e885b10c02096c86593ad0ce2418c1e4849f016f19443e780b706f5040e07c801501be058a07cc00d08e200a4013803301f203fe205942d08ce46742e8926081f311c40148027002a37ec06f844f01f219c4300800d00be021483a87f104de156441187d90c423d140e893bf288e0794179937112d903e630093ac81bf096c300866f2759035e028840b23ae0424233919d0ba207549a785b114ee04a499a80232a61030e00680a308e200a401380c3285a035c07c8b7501fe037c70d40ff81f2003401480c3285a035c22786891f2503e633780d7165a0b3a079c029001a50b4028840b08e2))) (q (ReplayFast.packedGroup 6 0x30c497e41a7811601040c880d5010e13b41038fc303763de439682611ef2022c020819101aa3f0c0b5808709da02e41ec8081037254cc0c387f10fde564442a881d063204941ae8fcd0776069a103c3d905d506eeb7c81870375021e043808b040e1a1418f93830fee1fac148955701050a46045868527061fdc3f5804104e3529c04180851e2e31c40b4824f04063b8a103c08703221184020808b01aa081c7d48ffd03c63fea103c207047a0852103cfc91f8a081c7e142158096115482282f920790356040846101aa139c3038382810f022c0438685063e06ee9c193d90fed06e69649382810f01040c88613011603540dc82cf02d2098404387e90fde424c85e81bb0326517c9c18ffa8377022c4778fc4837301040c886130116035423081b903763ea40f18ffc837705ac1e984550376135c12d93850db106ee025845504e25be20dcd03905663fea0c8c1c9004e0baa0c6d3e90fde42f43f687e50fd2424c3f888550ab205ac01f82610e5a0ae4214842f06d606440c683170a1606ec0dc836100c61afc10a41e387a2078a074c16b287a12640748f66848b47ec21782be840f158c103423d804e11843038244840f05ac025845507a6064c26c92fb07be0e1a0f1ca6b10f6424c5e585fb05d9057622a804b25ad052e0a581e281d70f4492a404185ce03ac0ae820707b20102103c15d01d60b9c303802708c23a4c7e2908f1de20a0411e8fc282bb03ac18d8d9081d7057418282e7040e0f6473780270c0e554c0ab818905223b041b58eb70ade109ca6f80eb0e42086c7424305a99a0572103c30505ce181c013846102ba3ae422c82072c563adc1408e6e860b0574182815d007e0b9c01384610c0e0a040b280830fd2424c848808b0d0a4bec97f8f12860b2c34402903883073ff411e8ffa82bb057417381831aa90916886951a824313642b18120836f09b4122415d85ce009c30381b707b2059414883d923121fa43f687ef2122200c85e81831b6205746b242919e5e50f40be8290836f0b9c1888323036e46240b287e9062621ec849802708c2181c18282ed0d5e3fea0dbcdb31b62064c2b184d9036e1a02191c2e7004e11843038281063636cc190d62b1ac90c7e7fe962b1dfd0c6e0c182e686230b9c188804b2c9e0c4ea1f90388623012c22a802708c2181c04582810d0a059497a4305a126157401384610c0e064c9d181b704da135c1228383010244e450e42e7860a0b9c7494309a6d24b6a182d2e71d7a0b9ea6682e68607056476042fd82ca180412d922d0c421e9437242fba6fe462217ac04b05e7593c6d942ef814e072215ac60104b60ad2176c4590326158c26c87e727450bae04588ee85cf0b9c053808b11de3642173c08b11de0722172c6a50e1a590a170c02708c2181c2d08bbf00ce01ea16ec5cb044d0b6e017840e83f31154300825b27ae41d43f4826d221a0d1c30781f885b3180412d919285ab180412d82c98e4a19b48c942c78e42086e133942081cf104ca32846101ce183c10d865a82b311843b9857702b107e6437910d293610fc0fc42c588c2172c20683fd0caa51b42a442c1881a41dc9ea801d0afd0afe392866d0c350ae63968620856b19b48cb42a7a98e4a2a147d17514610a0604084e7070504860db87e881ab048406a41b3804e05b420385a10b56181c2309471095a1664907851d0e96088a0c1c0a7004d01e601384610c0e55ac3b9840700f219520abc02708c2181c35e956b0aee1dcc32a81570bde18c20abc0272ad615dc3b981b30e8a118430386550d7a51c40538421051e17441fb85b924e2060cb0881568367009c23086070caa1f343e485eb061e06ca111cbbf00ce507a0ffc4591b46081c80440358b42117420393fd276e009425493610069075e80688a1201104be273808107061cdc09741b788b2424c43d80990a7209b43b28244835f126446141a78aee0a9a0bbc3d70a8219241fe40d588c20352096c49927f9048623084e7206203b40908280820300dc256810102ee02e461a95fb2c5e03c476c88aa82470204bab41218ae646b2085c46109c215cc8d6817b118a07fc25784a70e8647642e88659051e075c09640ed88c202042738177017246dc9999365072e06bc19394c105d647dc15a80ed2bf615e418d40ff82f61a2c15d82632c5a12bc09182230242042a039c46b058a215c08881a7036e03fc2218072850315cc2308081057109be270857308c212b400f93c1118a4cb43648a8d04de0b142a88779243109be08881a709a203fc16e425584aa4ec2102c60d229500768448019001e006c93184cb0b964fdc00e865705020a3c10286f50bf1040e27695f92df20c440814159913e5d6c21f88770806155a073c037082653cc1f4406b88c2101c035829d276e492c13482630576039c02181590ef2054401194e5112609bc2ad42ab853a0aac4a680e6857b0a7411b826308c2101c9fe93b7090612a42bf859d24961d241e4821b191e2ae4869871d25fa008c9be42b98bea0ad6273808123ee4cc2073d3fd08c2101c0738482853b101c9fe84a905390ace12d8b7684131dcc2bb915c81d302ac0744031a85a00c2073cf0f01cd07e630691d9097e0822073c4a9046e00dc9db924b23b2086c32d828f0516010c01181f925fa039c11f875f0d0d0a7636784610906017414e93b724be) (q (ReplayFast.packedGroup 6 0x3d747ac810b05720b5439082cf04123d8a049c601021a048a026c0170086184c02480850fde42f440e87e92122424c3f887d90ab218040158013003a0174a2a83010aba013401f809324ca09b41a380e701521bb407d8ffb1d4640140b5952502a647ec0c380911dfe04d6215810281f718040e8824b007e424c1e9845527061f4c9c28187026a040c7378f1b02360bf2054c03f01f63fec1858ffc8127007401594550aba005c04287e92126004c0498f5902d61bb47b18725194d01363098049010a1fa484987f10fb235dc6d080a907a611540259383030e040a015c043003a017400b825b01e60344300941903a200fc3f887e910461f6484982550496050c180810907a611549c187d3270a061c09a810303e9004e021801d00ba005c30980490056004c026803f010a1fc43f487ed10461f6484987e502ae05dcafe840728de3ffc10c8f4482ef00fc04982552a85055e00b86130092544c84980fb0125013600e805d008600ac00984610c02005c6bb8db5283255b43f493bf0cda21bc2f18dbb28a6246494e40138056005c3098049003a104c9e080132bfa013401f80850fe21fa43ec9093012603ec97d8ffc81f7424c04583d308aa4e0c0c381030d09024e97d8f5a809b355417a8da08057005c3098049003a03cc06894190fe2208c12a8143002600aa021c01d002e184c053804d04b603cc015c109009611541e9941900561fc43f481f50fb2424c9858102802f005c021860104b60074053805d0b5211843098093021a02143f887eb0ab21f6414f80fb00d608dc0ab810b0e4205dc7fd82d50572401410482ce82ef07e400e415989520fa207dc25b003a029c2d48093021a02143f490930c020174230803901f6101ca71802f09063c3c24c86cf096e52742ae84e900324eb40bb855b030e47fc21381590cda4104a2d8ec082b340eca2d8eba81f700fc07d815905aa4c741818ea282b3180412d80850fe21f6414f87eb02af00742d481db1a12489c7ff40fb81f63fea086c60104b636c46da82c90265024e300825b003a029c02e8613024600fc04287f10fd2156484992fb2072340c15c82cf01260af40868ffd25ee3c4a091cdb11b6654cc15487e88087005c12d801d014e1184309808b008615ccafe84e1080e09bc091803f010a4c743f495131d45048e6aa80d785f63682021c25b003a16c4053805d08c2010ca068731015202140fc87e90e123ff2054cda100563592021c25b008600fc04287e921264bec049d31d1d71010e00e85b1014e017401c8db31aaa064c96782f302ca0e1c6b2803d1b42246409181ed23ae538c30681be802f022c054860104b6035c00a95330fe21fa42ac82a90396005c049822d215207bc00e82630c6a4bf40fa80230056010c08440178c02005412d95330fe21564116801d029a16a40a182d5028a005c24f809385720b3a00bc601002a096ca9987e90552072c84987f10fb242a40f7801d007209b41df937b0492458400181cf063207d40498017030e5bac14595310861035e85481ef003a16c406b810908aa012c01581f502ae11ac1ca829b097e05349a483ee82af139c00e808b0396593c0a684ad067504ce00e8dbb1e1e056448c406b814e01ac1554113825232040f9410b8c021882081c1d1270a1f4c363944681ab03e40948113056a047205cd4a32d45021e02e80418c0e51c4066401d803a03a40438041034e0f64778818902aa055c7e680b91f86136c9f5856f103606c47bc82670d5a508205cc1c90322431c7e683d91de2119c2b98d2907aa08fc7bc8a25063a095c099401d81d23f240e48087034e068c6c880d51de205540c4808306d61fa43f78427212642f4a3d826d003a3f0cb3680b91f9900760748041010e07246588cb5034e00747e480d51de2055404187e921221fc43ec81ad02163de200ec40d003903560748fc9034e068c6c88cb5196632c40e480870082031404580d51f860b040b58fc7031a3de47d08319251a07440818f38834f03a40e4804101163f1422c819303463644185836b1f86055406a8ef0834703a417741119b6a410c78a81b5207503a6074811105d60f64b8841a19e2a413c26d81890ade537c0d8872104360b3a0c8c5cb032104460748111024a01041758d292ea60b3a074c1110342069c0dc80870082022c0dd803f03461a14aab836b010611643f487ed1e2640e484990910fca51ec13691a7208648dc7ad8065022e03a20d1c08708ce181ca388111024a020496a82c50346410c91b8f5b1a0209da0ddc08708ce36cc0f18db0837336dc822830b2079069e08881250116010406a81a104e21fa4849957b1e26450c6b241a1822206820d1d38f22850686053812483234fdc11a4125804e079205cc57703463c3a043c1910082021c05c81250342400477f815703120554a5390050fe21fa43f787d9212220740d38ffb09b615bc0d894df058e3e120d3cd2902be3e120d0c6d125ee08f478b41258172022c309812511de3ea2092c6d10223184c17540b9810e0f6405c82eb1f9102e604580410322035404384ed01720f6423081a719b23fec66b816b27d21fc43f78855103a06e47c28261024a40142bb877324e2155c08884d103421a64353876123a21f2418795830dfe5bac2dd41b999ae33642768fa12df20c641d8819b251a073c0e88f4504c6) (ReplayFast.packedGroup 6 0xa4c56a40919b720134048404fa7d203a43f4404382ca010c22c819306d6010c027810f1b7246243f490930231010e027810f299a36e4090810f299a013c8c487e921261fc43ec8db908b636cc600804304ea180c95b8099012e35dc0c38189000635941269171063216b41ac405ba11a3d6a017c5df004a131c203805d005e004422e93b70d3d013e087804301be004c00e8407009e02a402d8db71b620f6425a8d6480b7007402180df080e02a478780d70bbe431c087804f00261174062805b01da047c686903d20a63d7c25a856f00723c5cbaa802f0b620e140f683bb07fa1d64324821281db02a406f8043003a101c02785af07b23d6425a8eda81af02a406f8043003a101c02780d70b420f6481d84b51e29035e00e801320963434180405b83b600fc06f810f00860074203804f0026031410c80d700b6047c81e806301c7480c9f4405b803a010c06f840701523c3c2ef90c7021e013c02d80c507b205940bf80e3059e438c11d8293052e121418395888153037c0878043003a101c027845d276e004c16e81b90b5e05b43038017012215fc02e803f130e02a4167811101af03b41fc404fabfa0132021c0df021a010c02580fa8087593c027804301ae318c07e90450b5e3d6a06bd4cd01be03c4053857309c2117c06b412198c636da078c0df01e20484086c04308b600fc0869347012d043613a804281e3010c1ab80df01e200fc07dc0a71b4103c69f487e92126010c22d90b681d321ec849845b0219010e02780e901e203ec22a804b008604d681f82f9208d010e0b280df0026029c0218091042a005c58685a12cbe410a07dc0f101d2013c06f80fb014e060c04840f181d203c4801801320023fec1ec84b51dfd03c606f92f701e2004c05393bb0269048e78b8f150b5e50bc76d40f181be4eec07840e9809e059406f810f01d2117c270857302464bdc09c83091b7104e62b984e108be004c18481359b6e0f646b24123818a049c2708da12006046c00990012ca6320c1ec817d11ed03a60878165009a03a48068da308b2064c1b540e9809a012cb279046809f013c00e8fcb01d2043e05380de81d3013c6c8810f009e048c0748fc28247043c02780df25b62c343f095131f89043e0278fa881f740340eb81af03fd03a6a0593e8809f03ec8c487e910de0f7407480df021e012cb27804f24823e74823410f81f646243f4909307ba03a406f9003009e177c0878ffd023309d49d1410f87ba0a2207dc0fb0232043a090c0a71b610466a059188821f50fc7fd40fb87ba03a406f80f107ba03a49dd900281e3029c6dc40e184a620ba06fc0e10392037ca1f801481bf46243f490930fe21f64065814708b6310413a8603059e025c04c8003030e062412681f50632037a070c0cb018a03c407d80d1021e042407082ae821f03c42d780f30196051c02580fc821b158c26c819305524e949d140fd88b609d485692b681f703ec57d87f881f7032c940814681e307940658c63028d03b63f687e51065036663181e4819b051c065c013024902b684680f28153118400e86070199027e6318fc881273f1c7e28fcd04ea180c33380ac810b07dc03481ea80c301f40a38093000300040a380610b5e00040a38061014601a40848469010a168c13281c9084a3074a8b809f2da60532042c2cf04ae05a42d7933d03910186034810901e6018430181ef04a6028c068875704ce11a402b807f2152021489080fd0fde050c136881d079e04648e086990d4e1aac2718203037e061c087851d001a5142030c0f300d2042416780a301a211a412e816901121fc441187d900c207240e8973d03ea04042d0814d02860ab410c81e080c30974068816901121fb440187e50fe21f6441187e9215207bc1e881d12e7a07d4097814d001a0ab403080d88003051c049800101e600540b585af25ba0722000c1470002024e13981e48003005405180d1028e01a49f481090fe21fa43f780570fb2207485e82532aa24c6c13691c1030e024c16782670152072400081f50c66072c2be854513864d02000d3e90fda1f943f4909102d6136c09c80010b4220cc0a140a981460344034810900ae00549f487ef103a42f412987f10fb2554498d826d2382061c04982cf04ce074430187e902d642a40f78a7306a6050c0e5819f034a07d411492432d7a18ec0a285850ade2dfa049c01502d60d8c0fa8633039615146714017802e3d62048c013037236cc6d8819302424fa2026c043002604940538461011601343038c8305020b3c34281690122095c04487f10fd21f6484990912286057c78940919b6635946b882a6809b004c8228db71ebe00fc97d87f90fca0134419904a809b004c6db803f024a0074a2a93c10aba047c1468ebc8087004c092801d014e16bc0dc8013024a007405385af1b6e00fc822803925f61fdc40880431e2e56cc847931f059e3af405582bb095a05ec07840438026022c00e85af024a032c8228459014e36dc02e80ed023e1fd2015cf5b03f63b6a00bcf5b061635da009c601002e184c024802b003a11840218013010a1fc43f487ef0ab2208c3ec90932122207485e804d012600fc0bb80a924ca095481d816b01f63ffc203829d09063c3c75d855d209e54940a991fb030e024409a8f1481f7424c1e9845527064bdc0c381031e2902a630086130092)))) (q (q (ReplayFast.packedGroup 6 0xc6407240c98ac643540c5837c8027004c06440f1802617b2076c013027503a600996ce81cf004c6fa40e1802637f206fc0131bd5036e0098dee81b3004c6fb40d780263782067c0131c5d03360098e068197004c6f240c58026392a05fc0131c2d02d60098e20815f004c71640ad802638c2054c0130169027e0098e248133004c7194097802638da04ac0131c8d024e0098e60811f004c6a0408b8026382a03ec013185101d60098c2a80df004c613406d80263092034c13d2656057a030c01300c1016e3a792532c3a06aa028c01300f9013e0f38129004e01a40c7404784e604da021c013004e018201fc0131c8900d60098e48803f1d2c00f402b8026393200fc4352ab6093cb35401d8c56149c2b4806e802f390c009c04f0bee004c01580168027007400b801f002642348b38f590b5e3f0a00bc04f002e007400f8db100863554009845b04ea180c83a86a92912093c12b8d771aca360c04084ed2df2066cafc81750576076483f8230803f0074027801708be004c22d804309c215cc8d6801f1aaa2ffc694812f0c06360c6b2923b04ae033a00fc01f0ff21f943fb87eb007e013c00b84e10ae6007400980432ce6019484680351d2616bc05740359a5253c4167401fa502004a00ec08b003a0d0c00e804f1b6e00fc01a801703ca15cc0218ebd0026503400f93c120023c5c8259157017d00d602780130242004c0158c63207900ae00993cf27d100766318013809e005c021808b019a00d4009801d00ba011c6db802b1a1e00fc025903d00d605ac9f490010fd2115497b909325ea473c78b818704da020427695912df2039c2fa9129065601b432b404ba81a09ba023c04f006a005c066801d00ba010c045860707b2012c1ea85732a7a168403980210022011c86380511aaa04cc2568a25051e4cb468d80ee80a300d400e85af009e005c0668607009654f4167825702d257f420385a1007e02243f487ed2a261f947ff88331e89012e0278017019a117c01a860728e200742d783d900ba010caab804b00a236c475b8f59009a094c0e88779011206dc49a4051806a0074066804b080e05b42ae804f002e168403c83d92aae16bc021805b00a24fa43f7881d0341016e6aa8d651aee4ff426d82532b49014601a801d019a012c203816d0aba013c00b83d90b5e010c9f487ef217a50bc73f8edb025a4f6a025c035003a013c00b85a10b5e0f6402580511b4250bc7a24051806a013c00b83d9003a168497b804f006a007400981231ac9012e7ff92f71e2900d601a900300863afc0278017019a117c045804b209a1034a6d95fd20aa40fc9f4816b0fde42f4028905126ee12649fe805a80a3013c00b80cd0096413401a9003081a57f481f845f011e345c0218ebf1a2616841078fcb02d6014424c943c80a34ca48a3404b809e00d4801808f1a2e010c75f8d13002e033422f804b041e01347e5957125ba40fc0a880510e6e37e2026c4070121012e045804f006a400c0218ebf002e033422f905111de0134a068407207e536c16a9054806b00d4309808b0096016e4778fca8097013c00b804b006a4bdc78c84ed00863afc22a803f019a117c03a8499095a40fc9f4816b0fde4bd485e818726ee5be402d825880eb03340218ebf006e012c01a92f71e320fa4209904d00ea43a47b04075819a013c00b8d1500863afc025845f04d20b3c0c6829b207d00d622a804b009e005c066845f008601d46898ebf1a2e023c02690510b42413401a85af1ec21a7c9c392e90176125c3f084bf2d6900d60218ebf00ea013482885ab1a2e344c25684a9258a00d2048c03702b24d7203ac0cd009e005c7ce9571207d012e0278db8806b012c22a808f019a04d497b803480b715dc82a404f809e029c066404f809e029c0e4845b04ea180c63181e50b5e0504079404f814e180c13a8075008605340f780e101e608b46318c4103ca0b3c2cd80ff002a06f4a4481f4809b00747e5403583b23c62015cebf00263af200bc017009a36cc015804f1b6100ae090802b1b224e3c0688c0117fe010c6aa845b006a012c6d0845d025e0c8201ac095252a061c8db8d648057010c6aa80d123164f0448c80351b69005e00b968d0099005e00b804d012e0134048801701b20264015809f27825034631904b200200d62e080348057005c0268091013e013400b80d90c5601242d4821118c640f482581152001005e0268091002e168406d4017802e0244026803f0126005c048804d211a3ce47e281c90c56022c10e830b1f85005e02685af015a016c3158017080e00ac6678f45006b064c0ae402ba11a013200bc04d012202648c585af015a18ac0158035009a005c185903b102a3fea015c04d211a00fc0158f588133010c74980431d72053431580991d7a17f40548e7f0b52084475d8ea30cc24f142e0822b0a620572054c03f2ec2506204cc0430b5e423473f409798c64112048d167009b010c048804d1d7e411c22c809701323e5c054816906d502a60c38197236e3c6204cc091009a411c04c962b1e310266048804d012e411c0218ebf011646dc0c382a104a60cfc7b04097a08e116401f8134809b004c04b804d0371025e065801d08c2021c04580cb003a01342d0860708c2044434281a90b5e005c10c809704ce261ca10857f0446101c0b64097aaae0b3c0c0825d15a6) (q (ReplayFast.packedGroup 6 0xbf401a40298006014400594550051000e0388003016a00fc065849d240900c600b80510047029c0024003807e002400b802300a2000c00281c301ae014400280651185000e011806f0006023c06780510066002416d400380a2118426c800900e6101c16e80cb00da01f40188095023603240738075019a086404b94452eaa05bc2bf87f10fda1fbc3c488230fca207404380632a4a01240ca800280eb014401c94e30932516a039c023019d01c600480168047008c0658009002e019624c9204806301442ae94648047032c02888c3011e0114004801702360144461808f0023038c032400980a201cc049800900460b74a2a85a90b4215740658011007e033c01880cd006a0f4c22888c3011e059412f9419008a046c15887f10fd2061c34287d90205004606580510012024c0119455082601cc008808123520fa40b2851707c1008e028802300b3029c047403180a2118403780751531008e01180cb2776033a011c051001211840498407276e008c01892d509c6139402e935c8063024c02884070012008c230816d00e659c48638019002200ac1ff94e324fa14541718071052a5082011c0230062024c02884070b3a00e4a71800908c24edc03782428047024c0288031080e0164028800908c2024c203801907fe01cc01c94e324fa145417180232ce2431c0158071052e0a543834059812e0022018c09300a2101c039800908c200c402c84010ba2497a02cc05924fa497c2e883fc806301440498009080e01ccb3890c70e1e11841f4800f07fe10042e893430022133c171807b012e0b5c88190ed0152494c0688031052a084c01540318aba014400480930062023c151838902a20eec07894ba815309ac1e6827d0415025ea3280508013024c0288073012e070c06280090bbe084401280cd18e600d204bc09f011e031400480cf26b6032a004c095013e025c06580a9011e024c2d480f100e600fc066803502de002405f40a981260094028400980a2024c20980c50bfa00240738179040200ac3318b12812f0594065401d80a2029c00e4073812601440568415011e03c409384070ae602a4a2a805d015e020448e891500e6044449087ab01be4eec04b40af80a202a422f857309c246b402e90c31bf205440568415011e03c420380830fda1f940328045019d02b6afe805081530144053800a8127024c05a409f814e0142049d6d3019501c61098a2900f5007e2bc801f090500be0aa816901b5009600e80c5011e168406780950b5e02a200ec00b018a023c22e801d080e16bc02e93b7253a089c2d085ab0b3241ec8638025241e083425e927d29c6004421b80950056033410c8114803b0074014c5df02690076062800b007e025422e80b5025a00ac2b487670cce01c400e8481147e09e2005c00b012600d404780c5005e00a404f85af019e02a640a80cc813f0144afe802f0c9e00a6028802f0126117c2b984e1235a023cafe8407006a02d40378cfd2242033401481208127014422f857309c246b401780c5011e1984639808b00ba033404980cf281a5b6406540938cc217f4adb93bb10e2032c8a984ad2811022e97380b4805f014400280170ae6117c24182b7005d002e00b8005800a002c04780c501d6024c97380af0116027c0b580a90bbe084405697712b6d02be030800b25ce02d422f80c5011e03ac04993e90fd221bcadb87ef217a1fc42ac816b0016033c20394db048a00aa049c0610016001408c803f015e024c2bb92e7026d02be0028119007e033400585a925ce02bc2bb8137805e572208cc00b04b60314630800a81d70314005946300160314639800b01d6031412f83d10bfa50643eb87f10fd215643ec861d0c4213ec400863b232103ae0758061000a0464097c077007d0466ae4803e81d700bc03040778aee00aa017c1190129000e001802f042e0bc40f0402f966a0f02002c0c50016023c030802f00ee033412f80eb0bfa198404a93e9050a1fa424c89bb0262001498e80ca81d717f4ab6407780c2136429385a9042202549e280ce805f02d422b85fd264203aa005c137011e031401784d900c204e404a80770016022620380ce801700d4005826700c2023c062802f09b2149c27a93e902d6158c1a987e929be4d04390955b0c52120c305857f113a0f2405a8c4b0122049c078890e801704e404a802f09b2023c0628077019e04e4030802f018a02fc6ff83d102e6095c04480b50016180c3f887d9048e009425f80890fd221ec22b84d909ea04bc2ae94590a6a126431c93fd030a256a074c4f5049e099c0749458827300d42d08137805e03141a980b4826b0adc05a402f806a00bc04cc5df056e168405a402f818a023c09a802f2ef20252017c0ad005e026209ac3eb012a00bc01f4133a4a605e43a182cd01824d2c8794131882600dc1f440d1871e0cc200ec767043e0072047c0d1014a023a097c45d080e120a096c5790e960482026c0a500c100beab880b509ea017406785df00c2101c01284c708be4edc01785ab009a4b1413d820f03be04c2094c5a9156d048e0a28725024904866509682823f046cbaa4119882602d208ac66716ba2d643c58b5a8223425c429932c821f090c3068280821b0ba488c4107802a0a140e540ff8506089411796a7078e0f0c11c4001804e000207ed5d5020d03ee03f853281cb) (ReplayFast.packedGroup 6 0x195c1a38009004e143c36085f123b21d6c06081791ea65c341b88298805721140468030802f000c141802f002e00ac005834708de00b400e80331ace20d4169966925a209f401a82ce805f002400e8144802f000c0058283068e11bc016801d0a1e00bc140860f2a72195c2e6803b074e0cac1e380168077000c141801d001600bc016846f0502183ca9c86570b9a139c004850f068e007c018819d2422592c1e3830d059e160c01ac003000a4ccc23784e70012143c05191e5001a107401d8abe8067002400e8582805f002400e8583005d00c6aee8002805f0d24063802f0f521e845d9402f818e2ed43d78be4805b002c00481cb001200745958061002a048c19c402b8006028c18a800903de143c237801f025500a6001846f11ad008e0b581d4803b000c004801d00c20a0c013800b0146023c0f281cb002a074c26c93e902d64b9c18b87f10fd20724a6f82cf10461c841e4837b0c022a240848233238202c40a1958104aa098c079401d8012007403040138006011c009401d800a000c23784e700524ac430680a300120404093850f05060d1c087801f004e008c2ae800b001a00ac269872702660b3413582cf03fa00748ec91b50e8e1fbc55d881d039a0eec1a6829905862ac2015c00300ae4704143818700b60b3c0fe801d038e44748da402980120092011c009004600960e492e70021008e00280030012143c0078283068e11bc00f802709ce002c0518101021e479495881272be2147c3a391d902a20b3406084d300ae47041438187027e003400282cf0a1e00748da87ef103a07141dd8023007230c401681e90531008eb97826b156603945584021a5ce079a00fc00305ae0b8c0cc9318803754940f340178006484498c4013810a000a008c12500c1003e02680028017000c276819f01460044005801b00ae014c0a7800900c20a0c05b84d10d4e003c21196950766004a007c0030022002c0298057001213b403080b722b6003c1f4800900c20f640e492e703c9004e001819f09da053c23691af11f608a40a4832a8023000c0528003000a004cb3080a308da13b40cf91af11f6005c05091c10036003c01e8423029e03ec008838f07d2162486183670c21005e00b8002803b095c16740198006079c139818e8027000c00480130c66005e14180608027000c004966108da13b40cf91af11f6006c007803d00ae014cba7814f02f202740088013000a000c236838f01f605e4276819f2252156c26886ab0b421842009c005021e44a4b4a83e88023000c051808f03924b9c98e804e8017000c3198283009900260528002800b01fc001c0050132000c01480510006002c00483eb07ba09fa005c00300120fac0028051003e025400580c5005617043338bf28017000c028800508c2181c1408f2f005e4b72001c00b002202d40018051238a00940024011801600241f5800500a2000c230860728e202d42d584ad0b5e166400b920f070600646948573265a004c16586270022270200cc05108c2001430380030b561664a388017241e0e0c010800907d6019c5e084ad006e06cc2bc80dd218e45dc0bd802b017228a200bc003095a01448e2803705be0b445544011800a181c028800907d62f042308281000634a41ea932d05ee22dc0098627218e27344e4898d1362179c222400b806202d400b809f00a21184002860728e201740088079218e008c00c848504ce002ca104019800a0f6402884610c0e51c4001818104a20f9401080d28023001400c826700a21184303805d001251c41f580031782010407680110ede0b840108181128a0f940694011800a166402e800300224d7200cc05d00a21184002860728e200241f5800328420b945e080670b3201049ae957f002312c405d818101a5002e00180050b3212c4004808f008a0144128913d022e0042004c009012a033c002800b0c0e014416280b300324b52004c0330012000c028801d016900ce028800b08c200143038009050255ec0734009801202d4014d571002d002600b80050016181c028846100660024a388003006e00a41f48097093215742bf80e900ba508439c80908067177c002805100f2431c0448023812e1574011402981120142011c00507b205ac02884610c0e51c4001803707d212649f487ef00ba42f404882510a1a4f6c3bc88c701c1002e062800b002e01443158022803b5034067400b8c56001400e80ce800b000c0288029000a005c8e280350066012c005403380060144a0680cf07a600fc228873101ce055426e841e8053022c01a4005813e00a401a806f09ea000c028800511de02d401980cf27fa01ac24c88a1007d00ce02893e90fe21fa42ac825b0c020b540858a89057200ac390812f007e10ec05f4029806a096c04a800300a200a43c4809f000a0adc05a813128aa1264142812e8053096c028802b0e4a016404a805100be0adc00280b528aa15746b9400989ae136426d838301020362001c009002e014402c8029012a032c0198003100a046c028845f016a01dc2418407019e01140084033819600cc16a80348067017c001812702ce046c005800907b200cc0bf8aa08067017c001812702ce046c2b78789001600a400483d9218e05fc55187ad023d00a604f80cb005250fc05a40298006032c04785a1005251143f7881d0fe21564028811b00ee))) (q (ReplayFast.packedGroup 5 0x1804051808f02aa020c3f790bd0fda1f943f887d9104607bc00281cb00c201141e9850f04be4ba40a181d102b64a3c125814d063a00dc1678007028a5cec00a84ad02f64c92003c003006e0a0c01490870b8e12c41524005801a003c26e800507a611440aa841e800b00140048108800b0024030800300ae003c2938009001a028c000828325ce42040e4949f0466050c0aa94d90106001c3f88823000a03cc12f800a800b000c0028009001e137414180572102061c00691a1029a00dca6c80ab2baa11a4293850f04b60bfc16782bb017a03bc24c8106801f002400081f4801b000c05280108017000c05190bb011d0006004802500060074004850f014600b400780010202005c009800d001607c2006c7270005002e00180090002028c0168101001e005c01c81290006028c004802d020200741f2800b0b06049c006802f158d005e001800900320b3c12b80170146023c00d81130185006e0018009003a028c011400180060024000400f8012010c001800500ae003c1418633005a11a4140860f0012143caea84e7003200742c1921923c9006600f80190006001400f801b001e0024013846f01460074287802b006205840b181e7004219b40e482d9021e0772018c0270047023c08d802323124eec3f887ef03d6156440e82fc8057000c051808f002e0024019811c803f000c00d800f0012009c051808f002e007400f8023005600c4019c045263a07ca018d3bb02e20b540f3402b81aa07aa011c0f92776058a00fc0030036003c1418017003a007c02a809b000605d4a85846f2df2260c21f8845221e197a00fc003003a542c30f800f050e1e0c0048b2b0b0205d400d8283004e11bc00b850f0146108c587801f039209a40828037021a163c27c865e803f002497380228037000c00782830012009c00b801d0146023c02b91c10c66061c01885811656006c015801f039210949738023161d007e001850f050611bcaea801f00ae18cc051826901ee0412015c003001200742c080a30055006e595815102ea020c3f7881d217a00cc00d81d480672cac84f816303825df40b84031801e05e4001828300ae18cc0048027003a028c2c180190057049c00e8009028a000c0518009001a005c0178a9f005605940f9402f8ad2072a015ca9f02ca079c3368ace8033000c00480a302020092009c0030012028c04780192776004a00bc00900c2000c00e8283002e015c2e591c1066a431432b40178006002401680a3011e005c99981092776053200bc003005e0a0c00e802d09ce002c00b802b0012596c2c180f5028900be001828308de007401684e70016005c015865b0c1e) (q (ReplayFast.packedGroup 2 0x3f4002850f08de0a0c97381c90212072c02b8233238201a40a182cf04aa03cc918822104824cda000c009000207d40018009001a4b9c0e483eb000a143c0518061039607bc141815501061fc43f487ef0fb2424485e800701e61c9c00a973b029605141679087119e0f2407f82052d4d001e001800d0012) (ReplayFast.packedGroup 0 0x240308003001a028c047800f02aa020c3f490910fe21f6441180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40154 : (runProg 6 (evenMask 217) (s40154,get4 s40154 0) p40154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h114 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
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
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s40154 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3403,(R (R Z7779 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4472,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,(R (R Z6004 u44 44) u108 108),Z1814,Z1814⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7085,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3668,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1183 88),Z4704,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u72 Z2055 72),Z6290,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2916 57),Z7209,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4063,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5120,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R (R Z6634 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3103 u108 108),Z7366,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4228,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1544,Z5491,Z1544,Z1544⟩,⟨(R Z2485 u80 80),Z6829,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3259,Z7695,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R (R Z7802 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u88 Z1016 88),Z4528,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1868 u108 108),Z6134,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R Z7130 u44 44) u108 108),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨Z352,Z3749,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4917 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2140 u44 44),(R (R Z6508 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2937 121),Z7257,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z593,Z4110,Z593,Z593⟩,⟨Z1470,(R Z5174 u120 120),Z1470,Z1470⟩,⟨(R Z2379 u102 102),Z6658,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩,⟨⟨Z766,Z4296,Z766,Z766⟩,⟨(R u27 Z1570 27),Z5661,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u114 Z2579 114),(R (R Z6849 u44 44) u108 108),(R u114 Z2579 114),(R u114 Z2579 114)⟩,⟨Z3276,Z7723,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R (R Z7822 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u21 Z1046 21),(R (R Z4576 u36 36) u120 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1902 101),Z6190,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2827,Z7150,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1353,Z4988,Z1353,Z1353⟩,⟨(R Z2193 u44 44),Z6554,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z648,Z4146,Z648,Z648⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨Z2414,(R (R Z6741 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3193,Z7529,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z793 16),Z4342,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1628 u24 24),(R (R Z5757 u36 36) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2600,Z6871,Z2600,Z2600⟩,⟨Z3302,Z7747,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z149,Z3620,Z7838,Z149⟩,⟨(R u6 Z1115 6),Z4644,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1987 101),Z6238,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2860,Z7169,Z2860,Z2860⟩⟩,⟨⟨Z498,Z3876,Z498,Z498⟩,⟨(R u91 Z1387 91),Z5081,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6588,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7343,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4180,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1526,Z5431,Z1526,Z1526⟩,⟨Z2438,Z6769,Z2438,Z2438⟩,⟨Z3209,(R (R Z7550 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z904 u2 2),Z4404,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5851,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2652,Z7044,Z2652,Z2652⟩,⟨Z3351,Z7763,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,Z7785,(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,Z6018,Z1847,Z1847⟩,⟨(R u101 Z2732 101),Z7089,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3691,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R Z1200 u85 85),(R Z4714 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2080 57),Z6364,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2924 57),Z7244,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4076,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z5134 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R (R Z6639 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z7373,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4246,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1548,(R Z5544 u36 36),Z1548,Z1548⟩,⟨(R u121 (R u114 Z2519 114) 121),Z6835,(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,⟨Z3264,Z7701,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,Z7806,(R u65 Z32 65)⟩,⟨(R u88 Z1022 88),Z4542,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1880 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7134,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z3757,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4932,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2152,Z6536,Z2152,Z2152⟩,⟨(R u121 Z2941 121),(R (R Z7265 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4124,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1494 u85 85),(R Z5183 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2383,Z6670,Z2383,Z2383⟩,⟨Z3174,Z7394,Z3174,Z3174⟩⟩,⟨⟨(R Z772 u80 80),Z4312,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1584 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u114 Z2583 114),Z6859,(R u114 Z2583 114),(R u114 Z2583 114)⟩,⟨Z3280,(R (R Z7734 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R (R Z7826 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4588 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z6198,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2843,(R (R Z7155 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z463,Z3858,Z463,Z463⟩,⟨Z1357,(R (R Z5017 u36 36) u120 120),Z1357,Z1357⟩,⟨Z2211,Z6561,Z2211,Z2211⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7281,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z666,Z4154,Z666,Z666⟩,⟨Z1511,(R Z5342 u36 36),Z1511,Z1511⟩,⟨Z2420,Z6746,Z2420,Z2420⟩,⟨Z3197,Z7536,Z3197,Z3197⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4354 u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u88 Z1647 88),(R Z5773 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2623,Z6875,Z2623,Z2623⟩,⟨(R Z3311 u120 120),(R (R Z7751 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3637,Z7844,(R (R Z165 u2 2) u36 36)⟩,⟨Z1139,(R Z4658 u120 120),Z1139,Z1139⟩,⟨(R u101 Z1997 101),Z6260,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2865,Z7177,Z2865,Z2865⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨(R u91 Z1391 91),Z5088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6606,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,Z7350,Z3074,Z3074⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4188,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1530,Z5441,Z1530,Z1530⟩,⟨(R u16 Z2445 16),Z6774,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3233,Z7554,Z3233,Z3233⟩⟩,⟨⟨(R u114 Z916 114),Z4420,(R u114 Z916 114),(R u114 Z916 114)⟩,⟨(R Z1760 u102 102),(R Z5871 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u114 Z2675 114),Z7050,(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3372,Z7767,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z7791,(R u65 Z20 65)⟩,⟨Z989,Z4506,Z989,Z989⟩,⟨Z1854,Z6026,Z1854,Z1854⟩,⟨(R Z2748 u85 85),Z7093,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4722,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u121 Z2102 121),(R (R Z6376 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7249,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4084 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R Z5152 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2358,(R (R Z6645 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u121 Z3137 121),(R (R Z7377 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4260,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1552,Z5596,Z1552,Z1552⟩,⟨(R u121 Z2532 121),(R (R Z6841 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R (R Z7713 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,Z7812,(R u65 Z64 65)⟩,⟨Z1029,Z4550,Z1029,Z1029⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6154,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2810,Z7140,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z417 1),Z3811,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1330,Z4953,Z1330,Z1330⟩,⟨Z2163,(R (R Z6542 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u121 Z2945 121),Z7269,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,⟨(R Z1499 u85 85),Z5190,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,Z6684,Z2398,Z2398⟩,⟨Z3180,Z7518,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z778 16),Z4322,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1591 91),Z5737,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u114 Z2587 114),(R (R Z6863 u44 44) u108 108),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3284,Z7739,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R (R Z7830 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u21 Z1100 21),Z4612,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1969 37),Z6210,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7159,Z2850,Z2850⟩⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨(R u91 Z1378 91),(R Z5047 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2220 u108 108),Z6568,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7292,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨Z1515,(R Z5377 u36 36),Z1515,Z1515⟩,⟨Z2429,Z6754,Z2429,Z2429⟩,⟨Z3201,Z7541,Z3201,Z3201⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4362,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5785 u36 36) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,Z6879,Z2632,Z2632⟩,⟨(R Z3316 u120 120),Z7755,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z176,Z3644,Z7850,Z176⟩,⟨(R u21 Z1162 21),Z4664,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2011,(R (R Z6268 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2873,Z7182,Z2873,Z2873⟩⟩,⟨⟨Z510,Z3891,Z510,Z510⟩,⟨(R u27 Z1395 27),(R Z5092 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6615,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,(R (R Z7355 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u6 Z689 6),Z4198,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1535,(R Z5454 u36 36),Z1535,Z1535⟩,⟨(R u16 Z2455 16),Z6795,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3240,Z7561,Z3240,Z3240⟩⟩,⟨⟨(R u114 Z924 114),Z4436,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R Z1788 u36 36),Z5966,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2682,Z7058,Z2682,Z2682⟩,⟨Z3378,Z7771,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,(R (R Z7798 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1005,Z4520,Z1005,Z1005⟩,⟨Z1863,Z6114,Z1863,Z1863⟩,⟨Z2768,Z7122,Z2768,Z2768⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3742,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4730,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2117,Z6495,Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7253,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4096,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨Z2371,(R (R Z6650 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 Z3144 121),(R (R Z7381 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z761,(R Z4274 u36 36),Z761,Z761⟩,⟨(R u27 Z1559 27),(R Z5610 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u114 Z2573 114),Z6845,(R u114 Z2573 114),(R u114 Z2573 114)⟩,⟨Z3272,(R (R Z7717 u44 44) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,(R (R Z7818 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1035,(R Z4564 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1897 101),Z6162,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2815,(R (R Z7145 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),Z3824,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z4962 u120 120),Z1347,Z1347⟩,⟨(R Z2167 u108 108),Z6548,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7273 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4138,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z5257,Z1503,Z1503⟩,⟨Z2406,Z6712,Z2406,Z2406⟩,⟨Z3186,(R (R Z7524 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z784 16),(R Z4332 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1598 91),Z5750,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u114 Z2591 114),(R (R Z6867 u44 44) u108 108),(R u114 Z2591 114),(R u114 Z2591 114)⟩,⟨Z3294,Z7743,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7834,(R u65 Z129 65)⟩,⟨(R u21 Z1104 21),Z4624,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1973 37),Z6220,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),Z7164,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z485 u2 2),Z3868,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1382 91),Z5066,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),(R (R Z6576 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7312,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4174 u120 120),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1520,(R Z5412 u120 120),Z1520,Z1520⟩,⟨Z2433,Z6760,Z2433,Z2433⟩,⟨Z3205,(R (R Z7546 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z878 u85 85),Z4372,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5847 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z6883,Z2644,Z2644⟩,⟨Z3326,Z7759,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3661,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1173 u24 24),Z4671,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6279,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2884 u24 24),Z7205,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u27 Z520 27),Z4052,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1399 27),Z5108,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2332,Z6624,Z2332,Z2332⟩,⟨(R Z3099 u108 108),Z7359,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z707,(R Z4214 u36 36),Z707,Z707⟩,⟨Z1540,(R Z5466 u36 36),Z1540,Z1540⟩,⟨Z2475,Z6800,Z2475,Z2475⟩,⟨Z3251,(R (R Z7690 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨Z930,Z4460,Z930,Z930⟩,⟨Z1808,Z5990,Z1808,Z1808⟩,⟨(R Z2698 u120 120),Z7064,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3385,Z7775,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R (R Z7780 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z4474 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7086,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3670,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u88 Z1184 88),Z4708,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2058 u102 102) u120 120),Z6358,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4064,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5127,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R (R Z6636 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3105,(R (R Z7370 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z722 u70 70),(R Z4238 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6832 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3260,Z7696,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7803,(R u65 Z29 65)⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨(R Z1869 u108 108),Z6136,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u114 Z2784 114),Z7131,(R u114 Z2784 114),(R u114 Z2784 114)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3750,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4918,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),Z6512,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨Z1476,Z5175,Z1476,Z1476⟩,⟨(R Z2380 u102 102),Z6660,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3166,Z7388,Z3166,Z3166⟩⟩,⟨⟨Z768,(R Z4300 u120 120),Z768,Z768⟩,⟨(R u27 Z1571 27),(R Z5667 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u114 Z2580 114),Z6854,(R u114 Z2580 114),(R u114 Z2580 114)⟩,⟨Z3277,Z7727,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R (R Z7823 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u21 Z1053 21),(R Z4578 u36 36),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1903 101),Z6192,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R (R Z7152 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,⟨Z1354,(R Z4992 u36 36),Z1354,Z1354⟩,⟨(R Z2194 u44 44),Z6555,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7278,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨Z1508,(R Z5317 u36 36),Z1508,Z1508⟩,⟨Z2415,Z6742,Z2415,Z2415⟩,⟨Z3194,Z7530,Z3194,Z3194⟩⟩,⟨⟨(R u16 Z796 16),Z4343,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u88 Z1634 88),(R Z5758 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2613,Z6872,Z2613,Z2613⟩,⟨Z3303,(R (R Z7748 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3632,Z7839,(R (R Z162 u2 2) u8 8)⟩,⟨(R u88 Z1132 88),Z4646,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1988 101),Z6250,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2861,Z7170,Z2861,Z2861⟩⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨(R u91 Z1388 91),Z5083,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6590,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7346 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z681,Z4182,Z681,Z681⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨(R u16 Z2439 16),Z6771,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3210,(R (R Z7551 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z4408 u120 120),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z5852,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨Z2654,Z7045,Z2654,Z2654⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3433,Z7787,(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4498 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,Z6019,Z1848,Z1848⟩,⟨(R u101 Z2734 101),Z7090,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3694,Z300,Z300⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z4716 u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u121 Z2093 121),Z6369,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2925 57),Z7245,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4078,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5141,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R (R Z6640 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3123 57),Z7374,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4252,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1549,(R Z5568 u120 120),Z1549,Z1549⟩,⟨(R u121 (R u114 Z2523 114) 121),Z6837,(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,⟨Z3265,Z7703,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,Z7807,(R u65 Z33 65)⟩,⟨(R u88 Z1026 88),Z4544,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1882 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2806,Z7135,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨Z1307,(R Z4933 u120 120),Z1307,Z1307⟩,⟨Z2160,Z6538,Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z7266,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4126,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1495 u85 85),Z5184,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,Z6676,Z2388,Z2388⟩,⟨Z3175,Z7512,Z3175,Z3175⟩⟩,⟨⟨(R Z773 u80 80),Z4316,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1585 91),(R Z5734 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 Z2584 114),Z6860,(R u114 Z2584 114),(R u114 Z2584 114)⟩,⟨Z3281,Z7736,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R (R Z7827 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4596,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6200,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,(R (R Z7156 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨Z1358,(R Z5019 u36 36),Z1358,Z1358⟩,⟨Z2214,Z6562,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7282,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z668,Z4156,Z668,Z668⟩,⟨Z1512,(R Z5363 u36 36),Z1512,Z1512⟩,⟨Z2421,Z6747,Z2421,Z2421⟩,⟨Z3198,Z7538,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4356 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u88 Z1650 88),(R (R Z5779 u36 36) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2626,Z6876,Z2626,Z2626⟩,⟨(R Z3312 u120 120),(R (R Z7752 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3639,Z7845,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4659 u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1998 101),Z6262,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2867,Z7178,Z2867,Z2867⟩⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,⟨(R u91 Z1392 91),Z5089,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z6608,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3075 u44 44),Z7351,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4192,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1532,Z5443,Z1532,Z1532⟩,⟨Z2449,Z6775,Z2449,Z2449⟩,⟨Z3234,Z7555,Z3234,Z3234⟩⟩,⟨⟨(R u114 Z918 114),Z4424,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u114 Z2676 114),Z7052,(R u114 Z2676 114),(R u114 Z2676 114)⟩,⟨Z3373,Z7768,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,Z7792,(R u65 Z21 65)⟩,⟨Z992,Z4508,Z992,Z992⟩,⟨Z1856,Z6028,Z1856,Z1856⟩,⟨Z2753,Z7118,Z2753,Z2753⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3719,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4724,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u121 Z2106 121),Z6390,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4088,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R (R Z6646 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u121 Z3138 121),(R (R Z7378 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4264,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨(R u114 Z2568 114),Z6842,(R u114 Z2568 114),(R u114 Z2568 114)⟩,⟨Z3269,(R (R Z7714 u44 44) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7814,(R u65 Z65 65)⟩,⟨(R u88 Z1032 88),Z4552,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1894 101),Z6156,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,Z7141,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z424 1),Z3816,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1331,Z4954,Z1331,Z1331⟩,⟨(R Z2164 u108 108),(R (R Z6543 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨Z630,Z4132,Z630,Z630⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨Z2401,Z6690,Z2401,Z2401⟩,⟨Z3181,Z7519,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z780 16),Z4324,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1592 91),(R Z5747 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u114 Z2588 114),(R (R Z6864 u44 44) u108 108),(R u114 Z2588 114),(R u114 Z2588 114)⟩,⟨Z3290,Z7740,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R (R Z7831 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4614,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u37 Z1970 37),Z6212,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,Z7160,Z2852,Z2852⟩⟩,⟨⟨(R Z480 u2 2),Z3863,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1379 91),Z5057,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2221 u108 108),Z6570,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2982 121),Z7309,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4163,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1517,(R (R Z5378 u36 36) u120 120),Z1517,Z1517⟩,⟨Z2430,Z6756,Z2430,Z2430⟩,⟨Z3202,Z7542,Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4364,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5819 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z6880,Z2639,Z2639⟩,⟨Z3317,Z7756,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3645,Z7851,(R u72 Z179 72)⟩,⟨(R u21 Z1163 21),Z4666,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6270,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2876,Z7185,Z2876,Z2876⟩⟩,⟨⟨Z511,Z3903,Z511,Z511⟩,⟨(R u27 Z1396 27),Z5095,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z6616,Z2325,Z2325⟩,⟨Z3091,Z7356,Z3091,Z3091⟩⟩,⟨⟨(R u6 Z691 6),Z4206,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2463,Z6796,Z2463,Z2463⟩,⟨Z3245,Z7565,Z3245,Z3245⟩⟩,⟨⟨(R u114 Z925 114),Z4444,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R Z1789 u36 36),Z5976,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u114 Z2687 114),Z7060,(R u114 Z2687 114),(R u114 Z2687 114)⟩,⟨Z3380,Z7772,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R (R Z7799 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z1011 u24 24),Z4524,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1865 u108 108),Z6116,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2774 u38 38) u50 50),Z7124,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩⟩,⟨⟨(R u72 Z331 72),Z3743,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4732,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2124,Z6496,Z2124,Z2124⟩,⟨(R u121 Z2934 121),Z7254,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4104,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u21 Z1449 21),Z5165,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2374,(R (R Z6652 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u121 Z3149 121),(R (R Z7382 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z763,(R Z4276 u36 36),Z763,Z763⟩,⟨(R u27 Z1560 27),(R Z5612 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u114 Z2574 114),Z6846,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3273,Z7719,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3540,(R (R Z7819 u44 44) u108 108),(R Z87 u70 70)⟩,⟨Z1039,(R Z4570 u36 36),Z1039,Z1039⟩,⟨(R u101 Z1898 101),Z6163,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2816,Z7146,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z4964,Z1350,Z1350⟩,⟨Z2168,Z6550,Z2168,Z2168⟩,⟨(R u57 Z2952 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4140,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,(R Z5294 u120 120),Z1504,Z1504⟩,⟨Z2407,Z6732,Z2407,Z2407⟩,⟨Z3187,Z7525,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z787 16),Z4334,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R u114 Z2592 114),(R (R Z6868 u44 44) u108 108),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3296,Z7744,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7835,(R u65 Z130 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4632,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u37 Z1974 37),Z6224,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),Z7165,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,⟨(R u91 Z1383 91),Z5072,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6580,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7313 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u6 Z676 6),(R Z4175 u120 120),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1521,(R Z5413 u120 120),Z1521,Z1521⟩,⟨Z2434,Z6761,Z2434,Z2434⟩,⟨Z3206,(R (R Z7547 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z883,Z4380,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5848 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,Z7039,Z2645,Z2645⟩,⟨Z3337,Z7760,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3663,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u88 Z1180 88),Z4672,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6282,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z7206,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u27 Z522 27),Z4054,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2335,Z6628,Z2335,Z2335⟩,⟨Z3100,Z7360,Z3100,Z3100⟩⟩,⟨⟨Z716,(R Z4216 u36 36),Z716,Z716⟩,⟨Z1541,(R Z5468 u36 36),Z1541,Z1541⟩,⟨(R Z2482 u108 108),Z6801,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3253,Z7691,Z3253,Z3253⟩⟩,⟨⟨Z936,Z4464,Z936,Z936⟩,⟨Z1811,Z5992,Z1811,Z1811⟩,⟨Z2700,Z7065,Z2700,Z2700⟩,⟨Z3386,(R (R Z7776 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R (R Z7781 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R Z4476 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,Z6016,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7087,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3689,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1193,(R Z4710 u120 120),Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z6360,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2918 57),(R (R Z7241 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4072,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z5128 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),(R (R Z6637 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),Z7371,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4240 u120 120),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨(R (R Z2487 u80 80) u108 108),Z6833,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3262,(R (R Z7698 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,Z7804,(R u65 Z30 65)⟩,⟨Z1019,(R Z4538 u120 120),Z1019,Z1019⟩,⟨(R Z1870 u108 108),(R (R Z6141 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2788,Z7132,Z2788,Z2788⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3752,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4920,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,Z6528,Z2148,Z2148⟩,⟨(R u121 Z2939 121),Z7261,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4116,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1477,Z5176,Z1477,Z1477⟩,⟨(R Z2381 u102 102),Z6664,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3172,Z7392,Z3172,Z3172⟩⟩,⟨⟨Z770,Z4304,Z770,Z770⟩,⟨(R u27 Z1572 27),(R Z5689 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u114 Z2581 114),(R (R Z6856 u44 44) u108 108),(R u114 Z2581 114),(R u114 Z2581 114)⟩,⟨Z3278,Z7728,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R Z7824 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4580 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6194,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2831,(R (R Z7153 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,⟨Z1355,(R Z5008 u120 120),Z1355,Z1355⟩,⟨Z2196,Z6556,Z2196,Z2196⟩,⟨(R u121 Z2975 121),Z7279,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z660,(R Z4150 u36 36),Z660,Z660⟩,⟨Z1509,Z5320,Z1509,Z1509⟩,⟨Z2416,Z6743,Z2416,Z2416⟩,⟨Z3195,(R (R Z7532 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4344,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u88 Z1641 88),(R Z5760 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2616,Z6873,Z2616,Z2616⟩,⟨Z3306,(R (R Z7749 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3633,Z7840,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u88 Z1134 88),Z4648,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1995 101),Z6254,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2862,Z7171,Z2862,Z2862⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨(R u91 Z1389 91),(R Z5084 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),(R (R Z6602 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z7347,Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4184,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1528,(R Z5433 u36 36),Z1528,Z1528⟩,⟨Z2443,(R (R Z6772 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3211,Z7552,Z3211,Z3211⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4412,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u114 Z1752 114),(R Z5869 u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2656,(R (R Z7046 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3353,Z7765,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3437,Z7789,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z982 91),(R Z4500 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1850,Z6020,Z1850,Z1850⟩,⟨(R u101 Z2738 101),Z7091,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z317,Z3696,Z317,Z317⟩,⟨(R u88 Z1232 88),(R Z4718 u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2096 121),Z6372,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),Z7246,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R Z5148 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2355 u38 38),(R (R Z6642 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4254,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1550,Z5587,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z6839,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,(R (R Z7705 u44 44) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,Z7808,(R u65 Z34 65)⟩,⟨(R u88 Z1027 88),Z4546,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1883 37),Z6146,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2807,Z7136,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),Z3784,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,Z4936,Z1324,Z1324⟩,⟨Z2161,Z6540,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z7267,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4128,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1496,(R Z5187 u120 120),Z1496,Z1496⟩,⟨Z2389,Z6678,Z2389,Z2389⟩,⟨Z3178,Z7513,Z3178,Z3178⟩⟩,⟨⟨(R Z774 u80 80),Z4318,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1586 91),Z5735,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u114 Z2585 114),Z6861,(R u114 Z2585 114),(R u114 Z2585 114)⟩,⟨Z3282,Z7737,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7828 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4604,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z6204,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,(R (R Z7157 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨(R u27 Z1371 27),(R Z5020 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2217 u108 108),Z6564,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2979 121),Z7289,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,Z4158,Z669,Z669⟩,⟨Z1513,(R Z5373 u36 36),Z1513,Z1513⟩,⟨Z2424,Z6750,Z2424,Z2424⟩,⟨Z3199,(R (R Z7539 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4358,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1655 u80 80),(R Z5780 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2627,Z6877,Z2627,Z2627⟩,⟨(R Z3314 u120 120),(R (R Z7753 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3641,Z7846,(R u72 Z172 72)⟩,⟨Z1148,(R Z4660 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1999 101),(R (R Z6266 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2870,Z7179,Z2870,Z2870⟩⟩,⟨⟨Z508,Z3885,Z508,Z508⟩,⟨(R u91 Z1393 91),Z5090,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z6612,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),Z7353,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z687 16),Z4194,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1533,(R Z5444 u36 36),Z1533,Z1533⟩,⟨(R u16 Z2450 16),Z6776,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3236,Z7559,Z3236,Z3236⟩⟩,⟨⟨Z920,Z4428,Z920,Z920⟩,⟨(R Z1786 u36 36),Z5958,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u114 Z2677 114),Z7054,(R u114 Z2677 114),(R u114 Z2677 114)⟩,⟨Z3375,(R (R Z7769 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,Z7793,(R u65 Z22 65)⟩,⟨Z999,Z4512,Z999,Z999⟩,⟨Z1857,Z6102,Z1857,Z1857⟩,⟨Z2755,Z7119,Z2755,Z2755⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3722,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4726,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u121 Z2109 121),Z6493,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),Z7251,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,⟨(R u91 Z1430 91),(R Z5154 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,(R (R Z6647 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4268,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1554 27),Z5606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u114 Z2570 114),Z6843,(R u114 Z2570 114),(R u114 Z2570 114)⟩,⟨Z3270,(R (R Z7715 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7815,(R u65 Z69 65)⟩,⟨(R u88 Z1033 88),(R Z4556 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1895 101),Z6158,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,Z7142,Z2813,Z2813⟩⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,⟨Z1344,(R Z4956 u36 36),Z1344,Z1344⟩,⟨(R Z2165 u108 108),(R (R Z6544 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2947 57),Z7271,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,Z4134,Z637,Z637⟩,⟨Z1501,(R Z5212 u36 36),Z1501,Z1501⟩,⟨Z2403,Z6696,Z2403,Z2403⟩,⟨Z3182,Z7522,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z781 16),Z4326,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1596 91),(R Z5748 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u114 Z2589 114),(R (R Z6865 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3291,(R (R Z7741 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R (R Z7832 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u21 Z1102 21),Z4616,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1971 37),Z6214,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u120 120),Z7161,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z481 u2 2),Z3864,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1380 91),Z5058,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,Z6572,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7310,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4164,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1518,(R Z5379 u36 36),Z1518,Z1518⟩,⟨Z2431,(R (R Z6757 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3203,Z7543,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z859 65),Z4366,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5829,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2641,Z6881,Z2641,Z2641⟩,⟨Z3321,Z7757,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3649,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u21 Z1164 21),Z4668,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6274,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2881 u24 24),Z7187,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,⟨(R u27 Z1397 27),Z5100,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z6618,Z2329,Z2329⟩,⟨Z3093,Z7357,Z3093,Z3093⟩⟩,⟨⟨Z703,Z4210,Z703,Z703⟩,⟨Z1538,Z5462,Z1538,Z1538⟩,⟨Z2464,Z6798,Z2464,Z2464⟩,⟨Z3246,Z7566,Z3246,Z3246⟩⟩,⟨⟨(R u114 Z927 114),Z4452,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨(R u114 Z2688 114),(R (R Z7061 u44 44) u108 108),(R u114 Z2688 114),(R u114 Z2688 114)⟩,⟨Z3382,Z7773,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R (R Z7800 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1014 u24 24),Z4526,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1866 u108 108),Z6130,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2776 u38 38) u50 50),Z7128,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩⟩,⟨⟨(R u72 Z332 72),Z3746,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4911 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z6500,Z2135,Z2135⟩,⟨(R u121 Z2935 121),Z7255,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4106 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1455 21),Z5171,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2376 u102 102),Z6654,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3150 121),Z7383,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z764,Z4280,Z764,Z764⟩,⟨(R u27 Z1564 27),(R Z5634 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u114 Z2577 114),Z6847,(R u114 Z2577 114),(R u114 Z2577 114)⟩,⟨Z3274,Z7720,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R (R Z7820 u44 44) u108 108),Z88⟩,⟨(R u21 Z1043 21),(R Z4572 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1899 101),Z6166,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z7147,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z3828,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1351,(R Z4969 u36 36),Z1351,Z1351⟩,⟨(R Z2169 u108 108),Z6552,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨Z2409,Z6737,Z2409,Z2409⟩,⟨Z3188,Z7526,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z789 16),Z4336,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1622 16),Z5752,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u114 Z2593 114),Z6869,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3297,Z7745,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7836,Z139⟩,⟨(R u6 Z1112 6),(R Z4636 u120 120),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1985 101),Z6226,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2857 u120 120),Z7167,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨(R u91 Z1384 91),Z5076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6582,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7314,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z678,(R Z4176 u120 120),Z678,Z678⟩,⟨Z1524,(R Z5414 u120 120),Z1524,Z1524⟩,⟨Z2435,Z6762,Z2435,Z2435⟩,⟨Z3207,(R (R Z7548 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z885,(R Z4384 u36 36),Z885,Z885⟩,⟨Z1712,(R Z5849 u120 120),Z1712,Z1712⟩,⟨Z2646,Z7042,Z2646,Z2646⟩,⟨Z3339,Z7761,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z191,Z3665,Z191,Z191⟩,⟨(R u88 Z1181 88),(R Z4696 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u72 Z2044 72),Z6286,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2914 57),Z7207,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4060,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1401 27),Z5116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,(R (R Z6630 u44 44) u108 108),Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7362,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4224,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1542,(R (R Z5469 u36 36) u120 120),Z1542,Z1542⟩,⟨(R (R Z2483 u80 80) u108 108),Z6803,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3257,Z7693,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z941 27),Z4468,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5994,Z1812,Z1812⟩,⟨(R u37 Z2703 37),Z7067,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3388,(R (R Z7777 u44 44) u108 108),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z7783,(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1845,Z6017,Z1845,Z1845⟩,⟨(R u101 Z2729 101),(R (R Z7088 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3690,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1194,(R Z4712 u120 120),Z1194,Z1194⟩,⟨(R u57 Z2076 57),Z6362,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2921 57),Z7242,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4074,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R (R Z6638 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),Z7372,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1547,(R Z5505 u120 120),Z1547,Z1547⟩,⟨(R u121 (R u114 Z2516 114) 121),Z6834,(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3263,Z7699,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,Z7805,(R u65 Z31 65)⟩,⟨(R u88 Z1021 88),(R Z4540 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1879 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u114 Z2797 114),Z7133,(R u114 Z2797 114),(R u114 Z2797 114)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3756,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4925,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,Z6534,Z2150,Z2150⟩,⟨(R u121 Z2940 121),Z7264,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4122,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨Z2382,Z6667,Z2382,Z2382⟩,⟨Z3173,Z7393,Z3173,Z3173⟩⟩,⟨⟨(R Z771 u80 80),Z4308,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5708 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u114 Z2582 114),Z6857,(R u114 Z2582 114),(R u114 Z2582 114)⟩,⟨Z3279,Z7733,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R (R Z7825 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4584 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,Z6196,Z1958,Z1958⟩,⟨Z2832,(R (R Z7154 u44 44) u108 108),Z2832,Z2832⟩⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,⟨Z1356,(R Z5014 u36 36),Z1356,Z1356⟩,⟨Z2207,Z6560,Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7280,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z665,(R Z4152 u36 36),Z665,Z665⟩,⟨Z1510,Z5341,Z1510,Z1510⟩,⟨Z2418,Z6744,Z2418,Z2418⟩,⟨Z3196,Z7533,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4352,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u88 Z1643 88),(R (R Z5770 u36 36) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2621,Z6874,Z2621,Z2621⟩,⟨Z3309,(R (R Z7750 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3635,Z7843,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u88 Z1136 88),Z4656,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1996 101),Z6258,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2864,Z7172,Z2864,Z2864⟩⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨(R u91 Z1390 91),Z5085,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R (R Z6604 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3073 u44 44),Z7349,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u16 Z684 16),Z4186,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1529,Z5436,Z1529,Z1529⟩,⟨(R u16 Z2444 16),Z6773,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3219,Z7553,Z3219,Z3219⟩⟩,⟨⟨(R u114 Z913 114),Z4416,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨(R u114 Z1754 114),(R Z5870 u120 120),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2665,Z7047,Z2665,Z2665⟩,⟨Z3359,Z7766,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z7790,(R u65 Z19 65)⟩,⟨Z985,Z4504,Z985,Z985⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨(R u101 Z2740 101),Z7092,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z319,Z3708,Z319,Z319⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z4720 u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u121 Z2100 121),(R (R Z6374 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2928 57),Z7248,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4083 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),(R Z5150 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2356,(R (R Z6644 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u121 Z3136 121),Z7376,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4256,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1551,(R Z5594 u120 120),Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z6840,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R (R Z7712 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7810,(R u65 Z63 65)⟩,⟨(R u88 Z1028 88),Z4548,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1885 37),Z6150,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2808,(R (R Z7138 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨(R u1 Z411 1),Z3787,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1329,(R Z4942 u36 36),Z1329,Z1329⟩,⟨Z2162,(R (R Z6541 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2944 121),Z7268,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨(R Z1498 u85 85),(R Z5188 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2392,Z6683,Z2392,Z2392⟩,⟨Z3179,(R (R Z7515 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z775 u80 80),Z4320,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1590 91),Z5736,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 Z2586 114),Z6862,(R u114 Z2586 114),(R u114 Z2586 114)⟩,⟨Z3283,Z7738,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R Z7829 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1095,(R Z4608 u120 120),Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R (R Z6206 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2849,Z7158,Z2849,Z2849⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨(R u27 Z1377 27),(R Z5038 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2219 u108 108),Z6566,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7290,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,⟨Z1514,(R Z5375 u36 36),Z1514,Z1514⟩,⟨Z2427,Z6753,Z2427,Z2427⟩,⟨Z3200,Z7540,Z3200,Z3200⟩⟩,⟨⟨Z830,Z4360,Z830,Z830⟩,⟨Z1659,(R (R Z5783 u36 36) u120 120),Z1659,Z1659⟩,⟨Z2630,Z6878,Z2630,Z2630⟩,⟨(R Z3315 u120 120),Z7754,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3642,Z7848,(R u72 Z174 72)⟩,⟨(R u21 Z1160 21),Z4662,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2000 101),(R (R Z6267 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2871,(R (R Z7181 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z509,Z3886,Z509,Z509⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z6613,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u44 44),Z7354,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u6 Z688 6),Z4196,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1534,Z5452,Z1534,Z1534⟩,⟨(R u16 Z2451 16),Z6777,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3239,Z7560,Z3239,Z3239⟩⟩,⟨⟨(R u114 Z922 114),(R Z4432 u36 36),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1787 u36 36),Z5964,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,Z7057,Z2681,Z2681⟩,⟨Z3376,Z7770,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R (R Z7797 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1003,(R Z4516 u36 36),Z1003,Z1003⟩,⟨Z1860,Z6106,Z1860,Z1860⟩,⟨Z2757,(R (R Z7121 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3724,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4728,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2112,Z6494,Z2112,Z2112⟩,⟨(R u121 Z2932 121),Z7252,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,⟨Z1446,(R Z5156 u36 36),Z1446,Z1446⟩,⟨Z2368,(R (R Z6648 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 Z3143 121),(R (R Z7380 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨(R u27 Z1558 27),(R Z5608 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u114 Z2571 114),Z6844,(R u114 Z2571 114),(R u114 Z2571 114)⟩,⟨Z3271,(R (R Z7716 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7816,(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),(R Z4560 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1896 101),Z6160,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2814,Z7144,Z2814,Z2814⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z4959,Z1345,Z1345⟩,⟨(R Z2166 u108 108),Z6546,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4136,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1502,Z5221,Z1502,Z1502⟩,⟨Z2404,Z6700,Z2404,Z2404⟩,⟨Z3184,Z7523,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z783 16),Z4328,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1597 91),(R Z5749 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u114 Z2590 114),(R (R Z6866 u44 44) u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3293,Z7742,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7833,(R u65 Z127 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4620,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u37 Z1972 37),Z6218,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),Z7163,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z484 u2 2),Z3866,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R (R Z6574 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7311,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4172,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1519,(R Z5399 u120 120),Z1519,Z1519⟩,⟨Z2432,Z6758,Z2432,Z2432⟩,⟨Z3204,Z7545,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z866 65),Z4368,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5843 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z6882,Z2642,Z2642⟩,⟨Z3322,Z7758,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3651,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1167,Z4670,Z1167,Z1167⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6277,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2882 u24 24),Z7204,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u27 Z518 27),Z4050,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z5105 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2330,Z6620,Z2330,Z2330⟩,⟨Z3096,Z7358,Z3096,Z3096⟩⟩,⟨⟨Z704,Z4212,Z704,Z704⟩,⟨Z1539,(R Z5464 u36 36),Z1539,Z1539⟩,⟨Z2469,(R (R Z6799 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3247,Z7688,Z3247,Z3247⟩⟩,⟨⟨(R u114 Z929 114),(R Z4456 u120 120),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1799,Z5988,Z1799,Z1799⟩,⟨(R u114 Z2689 114),Z7063,(R u114 Z2689 114),(R u114 Z2689 114)⟩,⟨Z3384,Z7774,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,(R (R Z7801 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z1015 u24 24),Z4527,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1867,Z6132,Z1867,Z1867⟩,⟨(R Z2777 u38 38),Z7129,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z3747,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4914,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2138 u44 44),(R (R Z6506 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2936 121),Z7256,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4108 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1461 21),Z5173,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2377 u102 102),Z6656,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3155,Z7384,Z3155,Z3155⟩⟩,⟨⟨Z765,Z4284,Z765,Z765⟩,⟨(R u27 Z1566 27),Z5636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u114 Z2578 114),Z6848,(R u114 Z2578 114),(R u114 Z2578 114)⟩,⟨Z3275,Z7721,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7821 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u21 Z1044 21),(R (R Z4574 u36 36) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z6170,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z7148,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R Z4981 u36 36),Z1352,Z1352⟩,⟨Z2170,Z6553,Z2170,Z2170⟩,⟨(R u57 Z2956 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,⟨Z1506,(R Z5309 u120 120),Z1506,Z1506⟩,⟨Z2411,Z6740,Z2411,Z2411⟩,⟨Z3192,Z7528,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z790 16),Z4338,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1625 16),(R Z5754 u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3300,Z7746,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7837,Z141⟩,⟨(R u6 Z1114 6),Z4640,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1986 101),Z6228,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2858,Z7168,Z2858,Z2858⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u91 Z1385 91),(R Z5078 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),Z6584,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7315,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4178,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1525,(R Z5421 u36 36),Z1525,Z1525⟩,⟨Z2437,Z6768,Z2437,Z2437⟩,⟨Z3208,(R (R Z7549 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z894,Z4396,Z894,Z894⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),Z5850,(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨Z2647,Z7043,Z2647,Z2647⟩,⟨Z3341,Z7762,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3666,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1182 88),Z4700,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u72 Z2046 72),Z6288,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u57 Z2915 57),(R (R Z7208 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4062,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1402 27),(R Z5117 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R (R Z6632 u44 44) u108 108),Z2342,Z2342⟩,⟨(R Z3102 u108 108),(R (R Z7363 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4226,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1543,(R Z5490 u120 120),Z1543,Z1543⟩,⟨(R (R Z2484 u80 80) u108 108),Z6804,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3258,Z7694,Z3258,Z3258⟩⟩,⟨⟨(R u27 Z945 27),Z4470,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,(R (R Z6002 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u37 Z2706 37),Z7084,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3390,(R (R Z7778 u44 44) u108 108),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40154 ok40154)
